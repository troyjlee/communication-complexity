import CommunicationComplexity.Probability.MutualInformation

/-!
# Disjointness by information complexity (BJKS), conditional on the pinned targets

This file is Stage 6 of `INFORMATION_COMPLEXITY_PLAN.md`: the Bar-Yossef–Jayram–Kumar–Sivakumar
direct sum for Disjointness. Every result that needs `TranscriptRectangle`,
`InfoLeCommunication` or `AndInfoBound` (`Information/Interfaces.lean`) takes it as an explicit
hypothesis; nothing is assumed globally.

## Main results

* `hardCoord`, one coordinate `(d, x, y)` of the hard distribution, pinned by `hardCoord_prob`:
  `d` is uniform; `x = 0` and `y` is uniform if `d = 0`; `y = 0` and `x` is uniform if
  `d = 1`. `hardDistInfo n` is the law of `(D, X, Y)` for `n` independent coordinates
  (pin `hardDistInfo_eq`). The inputs are always disjoint.
* `disjBits n`, Disjointness on bit vectors (pin `disjBits_eq`), and
  `disjBits_hasPublicCoinProtocol_of`, the reduction from `Examples.disjointness n`.
* `disj_infoCost_ge_of (hR) (hA)`: under `μ ⊗ hardDistInfo n`, a public-coin protocol for
  `disjBits n` of cost `c` and error at most `ε ≤ 1/2` has
  `n (1 − 2ε)² / 16 ≤ I((X, Y); T | D)`, for the full transcript `T` of `fullTranscript`.
* `disjInformationLowerBound_of (hR) (hI) (hA) : DisjInformationLowerBound`.

## Route

Write `ν = μ ⊗ hardCoord^{⊗n}` on `ω = (r, ((dⱼ, xⱼ, yⱼ))ⱼ)`, `D = (dⱼ)ⱼ`,
`Z = ((xⱼ, yⱼ))ⱼ` and `T = fullTranscript π c r x y`.

1. **Reduction.** Each party maps its bit vector to the set of its `true` coordinates
   (`disjBitsReduction`), and `HasPublicCoinProtocol.of_reduction` applies.
2. **Transfer.** `μ ⊗ hardDistInfo n` is the pushforward of `ν`, conditional mutual information
   under a pushforward is that of the composed variables, and `(X, Y)` and `Z` determine each
   other (`condMutualInfo_congr_left`).
3. **Superadditivity** (`condMutualInfo_pi_ge_sum`): `∑ᵢ I(Zᵢ; T | D) ≤ I(Z; T | D)`.
4. **Conditional law given `D = d`** (`hard_cond_eq`). Each pattern has probability `2⁻ⁿ`
   (`hard_eventMass_fiber`), and given `D = d` the pair `(r, Z)` has law
   `μ ⊗ hardCond d`, where `hardCond d` is the product over `j` of `hardBit (d j)`. Each
   `hardBit b` is the product of an `x`-factor `hardQx b` and a `y`-factor `hardQy b`, so `X`
   and `Y` are independent given `D`.
5. **The embedded family** `Π^{i,d}_{uv} = hardFamily μ π c i d u v`: the transcript law with
   coordinate `i` set to `(u, v)` and the other coordinates drawn from `hardRest i d`, the
   conditional law of `Z_{-i}` given `d`. It is defined for `(u, v) = (1, 1)` too. It is factored
   (`hardFamily_factored`, from `TranscriptRectangle` and the independence of `X_{-i}` and
   `Y_{-i}`), and it does not depend on `d i` (`hardFamily_update`).
6. **Identification**, proved once (`hard_joint_law_prob`): under `μ ⊗ hardCond d`,
   `P(Zᵢ = p, T = τ) = hardBit (d i) p · Π^{i,d}_p(τ)`, by splitting off coordinate `i`
   (`hardCond_sum_split`). Hence the law of `(Zᵢ, T)` given `D = d` is the image of
   `bitMix Π₀₀ Π₀₁` under `(B, τ) ↦ ((0, B), τ)` if `d i = 0`, and of `bitMix Π₀₀ Π₁₀` under
   `(B, τ) ↦ ((B, 0), τ)` if `d i = 1` (`hard_joint_law_eq`). The relabeling is injective, so
   the mutual information is that of the bit mixture (`hard_mutualInfo_cond`).
7. **Error event** `S = hardErrEvent π c`, the full transcripts consistent with output `true`.
   `Π₀₀(S) ≥ 1 − ε` because the inputs are disjoint on the support (`hardFamily_errEvent_ge`),
   and `Π₁₁(S) ≤ ε` because coordinate `i` intersects and, on a supported seed, the output is a
   function of the full transcript (`hardFamily_errEvent_le`).
8. **Pairing** `d` with `d` flipped at `i` gives both bit mixtures of `AndInfoBound`, so
   `(1 − 2ε)²/16 ≤ I(Zᵢ; T | D)` (`hard_coord_bound`). Summing over `i` gives the bound; for
   `n = 0` the sum is empty.

## Departures from the plan

* The embedded family is the law of a map under `μ ⊗ hardRest i d`, a distribution on the
  coordinates other than `i`, with coordinate `i` inserted by `Equiv.funSplitAt` (`hardJoin`).
  The plan's form, a sum over all `(x, y)` weighted by the conditional law with coordinate `i`
  overwritten by `Function.update`, is the same distribution; that equality is not needed and is
  not formalized. This form makes the independence of `d i` immediate (`hardFamily_update`) and
  reduces the identification to one split of a finite sum.
* The small general facts about laws (mutual information under a pushforward, invariance under
  an equivalent first variable, products with a pushforward) are private helpers here.
* The factorization sums the `x`- and `y`-parts of the other coordinates separately; the factor
  of `u` is `∑_{x_{-i}} ∏ⱼ hardQx (d j) (xⱼ) · a((u, x_{-i}), τ)`, and similarly for `v`.
* "The output is a function of the full transcript for seeds of depth `≤ c`" is proved here as
  the private lemma `disjInfo_run_eq_of_fullTranscript_eq`, so this file does not depend on
  `Information/Transcripts.lean`.

The only divisions are by `2`, by `2ⁿ` and by the probability `2⁻ⁿ > 0` of a pattern, and
`FinDist.cond` is applied only to patterns, which have positive mass.
-/

namespace CommunicationComplexity

open FinDist

/-! ### General helpers -/

namespace FinDist

variable {Ω Ω' α β γ : Type*} [Fintype Ω] [Fintype Ω'] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq Ω'] [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- Mutual information under a pushforward law is that of the composed variables. -/
private theorem disjInfo_mutualInfo_law (μ : FinDist Ω) (F : Ω → Ω') (X : Ω' → α)
    (Y : Ω' → β) : mutualInfo (μ.law F) X Y = mutualInfo μ (X ∘ F) (Y ∘ F) := by
  simp only [mutualInfo_eq_entropy_add_sub, ← law_comp_eq_law_law]
  rfl

/-- Conditional mutual information under a pushforward law is that of the composed
variables. -/
private theorem disjInfo_condMutualInfo_law (μ : FinDist Ω) (F : Ω → Ω') (X : Ω' → α)
    (Y : Ω' → β) (Z : Ω' → γ) :
    condMutualInfo (μ.law F) X Y Z = condMutualInfo μ (X ∘ F) (Y ∘ F) (Z ∘ F) := by
  simp only [condMutualInfo_eq_entropy_form, ← law_comp_eq_law_law]
  rfl

/-- Replacing the first variable by an equivalent one does not change mutual information. -/
private theorem disjInfo_mutualInfo_congr_left (μ : FinDist Ω) {X₁ : Ω → α} {X₂ : Ω → γ}
    (Y : Ω → β) (F : γ → α) (G : α → γ) (h₁ : ∀ ω, X₁ ω = F (X₂ ω))
    (h₂ : ∀ ω, X₂ ω = G (X₁ ω)) : mutualInfo μ X₁ Y = mutualInfo μ X₂ Y := by
  rw [mutualInfo_eq, mutualInfo_eq, entropy_law_eq_of_comp μ F G h₁ h₂,
    condEntropy_eq_of_comp_left μ Y F G h₁ h₂]

omit [DecidableEq β] in
/-- A product with a pushforward is the pushforward of the product. -/
private theorem disjInfo_prod_law (μ : FinDist α) (ν : FinDist β) (G : β → γ) :
    μ.prod (ν.law G) = (μ.prod ν).law (Prod.map id G) := by
  rw [law_prod_map_eq_prod]
  congr 1
  exact ext (funext fun a => by simp [law_prob])

end FinDist

/-! ### The hard distribution -/

/-- The `x`-factor of the law of one coordinate `(x, y)` given its pattern bit `b`: if `b` is
`false` then `x = false`, and if `b` is `true` then `x` is uniform. -/
noncomputable def hardQx (b x : Bool) : ℝ :=
  if b then 1 / 2 else if x then 0 else 1

/-- The `y`-factor of the law of one coordinate `(x, y)` given its pattern bit `b`: if `b` is
`false` then `y` is uniform, and if `b` is `true` then `y = false`. -/
noncomputable def hardQy (b y : Bool) : ℝ :=
  if b then (if y then 0 else 1) else 1 / 2

/-- The `x`-factor is nonnegative. -/
theorem hardQx_nonneg (b x : Bool) : 0 ≤ hardQx b x := by
  unfold hardQx
  split_ifs <;> norm_num

/-- The `y`-factor is nonnegative. -/
theorem hardQy_nonneg (b y : Bool) : 0 ≤ hardQy b y := by
  unfold hardQy
  split_ifs <;> norm_num

/-- The `x`-factor is a probability distribution on `x`. -/
theorem hardQx_sum (b : Bool) : ∑ x, hardQx b x = 1 := by
  cases b <;> norm_num [hardQx]

/-- The `y`-factor is a probability distribution on `y`. -/
theorem hardQy_sum (b : Bool) : ∑ y, hardQy b y = 1 := by
  cases b <;> norm_num [hardQy]

/-- The law of one coordinate `(x, y)` given its pattern bit `b`: the product of `hardQx b` and
`hardQy b`. -/
noncomputable def hardBit (b : Bool) : FinDist (Bool × Bool) where
  prob p := hardQx b p.1 * hardQy b p.2
  nonneg p := mul_nonneg (hardQx_nonneg _ _) (hardQy_nonneg _ _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hardQx_sum, hardQy_sum, one_mul]

/-- The definition of `hardBit`. -/
theorem hardBit_prob (b : Bool) (p : Bool × Bool) :
    (hardBit b).prob p = hardQx b p.1 * hardQy b p.2 :=
  rfl

/-- The coordinate `(true, true)` never occurs. -/
theorem hardBit_prob_true_true (b : Bool) : (hardBit b).prob (true, true) = 0 := by
  cases b <;> norm_num [hardBit_prob, hardQx, hardQy]

/-- One coordinate `(d, x, y)` of the hard distribution. -/
noncomputable def hardCoord : FinDist (Bool × Bool × Bool) where
  prob z := (hardBit z.1).prob z.2 / 2
  nonneg z := div_nonneg ((hardBit z.1).nonneg _) (by norm_num)
  sum_eq_one := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_div, ← Finset.sum_div,
      (hardBit true).sum_eq_one, (hardBit false).sum_eq_one]
    norm_num

/-- `hardCoord` draws the pattern bit uniformly and then the coordinate from `hardBit`. -/
theorem hardCoord_prob_eq (z : Bool × Bool × Bool) :
    hardCoord.prob z = (hardBit z.1).prob z.2 / 2 :=
  rfl

/-- **The hard coordinate.** Each of `(F, F, F)`, `(F, F, T)`, `(T, F, F)` and `(T, T, F)` has
probability `1/4`, and every other triple has probability `0`. -/
theorem hardCoord_prob (z : Bool × Bool × Bool) :
    hardCoord.prob z =
      if (z.1 = false ∧ z.2.1 = false) ∨ (z.1 = true ∧ z.2.2 = false) then 1 / 4 else 0 := by
  obtain ⟨b, x, y⟩ := z
  rw [hardCoord_prob_eq]
  cases b <;> cases x <;> cases y <;> norm_num [hardBit_prob, hardQx, hardQy]

/-- The hard distribution of `(D, X, Y)`: `n` independent copies of `hardCoord`. -/
noncomputable def hardDistInfo (n : ℕ) :
    FinDist ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) :=
  (hardCoord.pi n).law fun w => (fun i => (w i).1, fun i => (w i).2.1, fun i => (w i).2.2)

/-- The definition of `hardDistInfo`. -/
theorem hardDistInfo_eq (n : ℕ) :
    hardDistInfo n =
      (hardCoord.pi n).law fun w => (fun i => (w i).1, fun i => (w i).2.1, fun i => (w i).2.2) :=
  rfl

/-- Bit-vector Disjointness: the value is `true` iff no coordinate has `x i = y i = true`. -/
def disjBits (n : ℕ) : Problem (Fin n → Bool) (Fin n → Bool) :=
  Problem.total fun x y => decide (∀ i, ¬(x i = true ∧ y i = true))

/-- The definition of `disjBits`. -/
theorem disjBits_eq (n : ℕ) :
    disjBits n = Problem.total fun x y => decide (∀ i, ¬(x i = true ∧ y i = true)) :=
  rfl

/-! ### The reduction to `Examples.disjointness` -/

/-- Bit vectors reduce to finsets: each party takes the set of its `true` coordinates. -/
def disjBitsReduction (n : ℕ) : (disjBits n).Reduction (Examples.disjointness n) where
  mapA x := Finset.univ.filter (x · = true)
  mapB y := Finset.univ.filter (y · = true)
  valid _ _ _ := Set.mem_univ _
  value_eq x y _ := by
    simp only [Examples.disjointness_value, disjBits, Problem.total_value]
    refine decide_eq_decide.2 ?_
    simp [Finset.disjoint_left]

/-- A public-coin protocol for `Examples.disjointness n` gives one for `disjBits n` with the
same error and cost. -/
theorem disjBits_hasPublicCoinProtocol_of {n : ℕ} {ε : ℝ} {c : ℕ}
    (h : HasPublicCoinProtocol (Examples.disjointness n) ε c) :
    HasPublicCoinProtocol (disjBits n) ε c :=
  h.of_reduction (disjBitsReduction n)

/-! ### Products of distinct distributions and splitting off one coordinate -/

/-- Independent draws from `κ j`, one for each `j`. -/
noncomputable def disjInfoPi {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (κ : ι → FinDist α) : FinDist (ι → α) where
  prob s := ∏ j, (κ j).prob (s j)
  nonneg s := Finset.prod_nonneg fun j _ => (κ j).nonneg _
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun j a => (κ j).prob a)]
    simp [FinDist.sum_eq_one]

/-- The definition of `disjInfoPi`. -/
theorem disjInfoPi_prob {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (κ : ι → FinDist α) (s : ι → α) : (disjInfoPi κ).prob s = ∏ j, (κ j).prob (s j) :=
  rfl

variable {n m c : ℕ}

/-- The law of `Z = ((xⱼ, yⱼ))ⱼ` given the pattern `D = d`. -/
noncomputable def hardCond (d : Fin n → Bool) : FinDist (Fin n → Bool × Bool) :=
  disjInfoPi fun j => hardBit (d j)

/-- The law of the coordinates other than `i`, given the pattern `d`. -/
noncomputable def hardRest (i : Fin n) (d : Fin n → Bool) :
    FinDist ({j : Fin n // j ≠ i} → Bool × Bool) :=
  disjInfoPi fun j : {j : Fin n // j ≠ i} => hardBit (d j)

/-- Put the value `p` at coordinate `i` and the values `s` elsewhere. -/
def hardJoin (i : Fin n) (p : Bool × Bool) (s : {j : Fin n // j ≠ i} → Bool × Bool) :
    Fin n → Bool × Bool :=
  (Equiv.funSplitAt i (Bool × Bool)).symm (p, s)

/-- Coordinate `i` of `hardJoin i p s` is `p`. -/
theorem hardJoin_self (i : Fin n) (p : Bool × Bool) (s : {j : Fin n // j ≠ i} → Bool × Bool) :
    hardJoin i p s i = p := by
  rw [hardJoin, Equiv.funSplitAt_symm_apply, dite_eq_left rfl]

/-- The other coordinates of `hardJoin i p s` are those of `s`. -/
theorem hardJoin_ne (i : Fin n) (p : Bool × Bool) (s : {j : Fin n // j ≠ i} → Bool × Bool)
    (j : {j : Fin n // j ≠ i}) : hardJoin i p s j = s j := by
  rw [hardJoin, Equiv.funSplitAt_symm_apply, dite_eq_right j.2]

/-- **Splitting off coordinate `i`.** An expectation under `hardCond d` is an expectation over
coordinate `i`, drawn from `hardBit (d i)`, and the other coordinates, drawn from
`hardRest i d`. -/
theorem hardCond_sum_split (i : Fin n) (d : Fin n → Bool) (G : (Fin n → Bool × Bool) → ℝ) :
    ∑ z, (hardCond d).prob z * G z =
      ∑ p, ∑ s, (hardBit (d i)).prob p * (hardRest i d).prob s * G (hardJoin i p s) := by
  rw [← (Equiv.funSplitAt i (Bool × Bool)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hardCond, disjInfoPi_prob, Fintype.prod_eq_mul_prod_subtype_ne _ i]
  change (hardBit (d i)).prob (hardJoin i p s i) *
      (∏ j : {j : Fin n // j ≠ i}, (hardBit (d j)).prob (hardJoin i p s j)) *
        G (hardJoin i p s) = _
  simp only [hardJoin_self, hardJoin_ne]
  rfl

/-! ### The conditional law given the pattern -/

/-- The coordinates with pattern `d` and values `z`. -/
def hardEmbed (d : Fin n → Bool) (z : Fin n → Bool × Bool) : Fin n → Bool × Bool × Bool :=
  fun j => (d j, z j)

/-- On the event `D = d`, the joint distribution of the seed and the coordinates is `2⁻ⁿ`
times the law of `(r, hardEmbed d z)` with `(r, z) ∼ μ ⊗ hardCond d`. -/
private theorem hard_indicator_eq (μ : FinDist (Fin m)) (d : Fin n → Bool)
    (ω : Fin m × (Fin n → Bool × Bool × Bool)) :
    {ω : Fin m × (Fin n → Bool × Bool × Bool) | (fun j => (ω.2 j).1) = d}.indicator
        (μ.prod (hardCoord.pi n)).prob ω =
      (1 / 2) ^ n * ((μ.prod (hardCond d)).law fun p => (p.1, hardEmbed d p.2)).prob ω := by
  obtain ⟨r, w⟩ := ω
  rw [FinDist.law_prob]
  by_cases hw : (fun j => (w j).1) = d
  · rw [Set.indicator_of_mem (show (r, w) ∈
      {ω : Fin m × (Fin n → Bool × Bool × Bool) | (fun j => (ω.2 j).1) = d} from hw)]
    have hemb : hardEmbed d (fun j => (w j).2) = w :=
      funext fun j => Prod.ext (congrFun hw j).symm rfl
    rw [Fintype.sum_eq_single (r, fun j => (w j).2) fun q hq => ?_]
    · rw [ite_eq_left (by rw [hemb]), FinDist.prod_prob, FinDist.prod_prob, FinDist.pi_prob,
        hardCond, disjInfoPi_prob]
      subst hw
      simp only [hardCoord_prob_eq, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [div_eq_mul_inv, mul_comm ((1 / 2 : ℝ) ^ n), mul_assoc, ← inv_pow, one_div]
    · refine ite_eq_right fun h => hq ?_
      obtain ⟨q₁, q₂⟩ := q
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  · rw [Set.indicator_of_notMem (show (r, w) ∉
      {ω : Fin m × (Fin n → Bool × Bool × Bool) | (fun j => (ω.2 j).1) = d} from hw),
      Finset.sum_eq_zero fun q _ => ite_eq_right fun h => hw ?_, mul_zero]
    simp only [Prod.mk.injEq] at h
    rw [← h.2]
    rfl

/-- The pattern `D = d` has probability `2⁻ⁿ`. -/
theorem hard_eventMass_fiber (μ : FinDist (Fin m)) (d : Fin n → Bool) :
    (μ.prod (hardCoord.pi n)).eventMass
        {ω : Fin m × (Fin n → Bool × Bool × Bool) | (fun j => (ω.2 j).1) = d} =
      (1 / 2) ^ n := by
  rw [eventMass]
  simp only [hard_indicator_eq]
  rw [← Finset.mul_sum, FinDist.sum_eq_one, mul_one]

/-- **The conditional law given the pattern.** Given `D = d`, the seed and the coordinates are
distributed as `(r, hardEmbed d z)` with `(r, z) ∼ μ ⊗ hardCond d`. -/
theorem hard_cond_eq (μ : FinDist (Fin m)) (d : Fin n → Bool)
    (hE : 0 < (μ.prod (hardCoord.pi n)).eventMass
      {ω : Fin m × (Fin n → Bool × Bool × Bool) | (fun j => (ω.2 j).1) = d}) :
    (μ.prod (hardCoord.pi n)).cond
        {ω : Fin m × (Fin n → Bool × Bool × Bool) | (fun j => (ω.2 j).1) = d} hE =
      (μ.prod (hardCond d)).law fun p => (p.1, hardEmbed d p.2) := by
  refine FinDist.ext (funext fun ω => ?_)
  rw [FinDist.cond_prob, hard_indicator_eq, hard_eventMass_fiber]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))

/-! ### The embedded family -/

/-- The full transcript on the inputs `x = (zⱼ.1)ⱼ`, `y = (zⱼ.2)ⱼ`. -/
def hardT (π : Fin m → Protocol (Fin n → Bool) (Fin n → Bool) Bool) (c : ℕ) (r : Fin m)
    (z : Fin n → Bool × Bool) : Fin m × Transcript c :=
  fullTranscript π c r (fun j => (z j).1) (fun j => (z j).2)

/-- **The embedded family** `Π^{i,d}_{uv}`: the law of the full transcript when coordinate `i`
is `(u, v)` and the other coordinates are drawn from `hardRest i d`, independently of the
seed. It depends on `d` only through `d_{-i}`. -/
noncomputable def hardFamily (μ : FinDist (Fin m))
    (π : Fin m → Protocol (Fin n → Bool) (Fin n → Bool) Bool) (c : ℕ) (i : Fin n)
    (d : Fin n → Bool) (u v : Bool) : FinDist (Fin m × Transcript c) :=
  (μ.prod (hardRest i d)).law fun p => hardT π c p.1 (hardJoin i (u, v) p.2)

/-- The law of `(Zᵢ, T)` under `μ ⊗ hardCond d`: coordinate `i` is drawn from `hardBit (d i)`
and, given its value `p`, the transcript has law `Π^{i,d}_p`. -/
theorem hard_joint_law_prob (μ : FinDist (Fin m))
    (π : Fin m → Protocol (Fin n → Bool) (Fin n → Bool) Bool) (c : ℕ) (i : Fin n)
    (d : Fin n → Bool) (p₀ : Bool × Bool) (τ : Fin m × Transcript c) :
    ((μ.prod (hardCond d)).law fun p => (p.2 i, hardT π c p.1 p.2)).prob (p₀, τ) =
      (hardBit (d i)).prob p₀ * (hardFamily μ π c i d p₀.1 p₀.2).prob τ := by
  rw [hardFamily, FinDist.law_prob, FinDist.law_prob, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h := hardCond_sum_split i d
    (fun z => if (z i, hardT π c r z) = (p₀, τ) then μ.prob r else 0)
  simp only [hardJoin_self, Prod.mk.injEq] at h
  simp only [FinDist.prod_prob, Prod.mk.injEq]
  calc ∑ z, (if z i = p₀ ∧ hardT π c r z = τ then μ.prob r * (hardCond d).prob z else 0)
      = ∑ z, (hardCond d).prob z *
          (if z i = p₀ ∧ hardT π c r z = τ then μ.prob r else 0) :=
        Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    _ = _ := h
    _ = ∑ s, (hardBit (d i)).prob p₀ * (hardRest i d).prob s *
          (if hardT π c r (hardJoin i p₀ s) = τ then μ.prob r else 0) := by
        rw [Fintype.sum_eq_single p₀ fun p hp => Finset.sum_eq_zero fun s _ => by
          rw [ite_eq_right (fun h => hp h.1), mul_zero]]
        exact Finset.sum_congr rfl fun s _ => by simp
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring

/-! ### Identification with bit mixtures -/

/-- The value of coordinate `i` selected by the bit `B` when the pattern bit is `b`: `(0, B)`
if `b = false`, and `(B, 0)` if `b = true`. -/
def hardSel : Bool → Bool → Bool × Bool
  | false, B => (false, B)
  | true, B => (B, false)

/-- The selector bit recovered from the value of coordinate `i`. -/
def hardSelInv : Bool → Bool × Bool → Bool
  | false, p => p.2
  | true, p => p.1

/-- `hardSel b` is injective, with left inverse `hardSelInv b`. -/
theorem hardSelInv_hardSel (b B : Bool) : hardSelInv b (hardSel b B) = B := by
  cases b <;> rfl

/-- **Identification.** Under `μ ⊗ hardCond d`, the law of `(Zᵢ, T)` is the image of the bit
mixture of `Π^{i,d}_{sel 0}` and `Π^{i,d}_{sel 1}` under `(B, τ) ↦ (sel B, τ)`, where `sel` is
`hardSel (d i)`. -/
theorem hard_joint_law_eq (μ : FinDist (Fin m))
    (π : Fin m → Protocol (Fin n → Bool) (Fin n → Bool) Bool) (c : ℕ) (i : Fin n)
    (d : Fin n → Bool) :
    ((μ.prod (hardCond d)).law fun p => (p.2 i, hardT π c p.1 p.2)) =
      (FinDist.bitMix
        (hardFamily μ π c i d (hardSel (d i) false).1 (hardSel (d i) false).2)
        (hardFamily μ π c i d (hardSel (d i) true).1 (hardSel (d i) true).2)).law
        fun q => (hardSel (d i) q.1, q.2) := by
  refine FinDist.ext (funext fun z => ?_)
  obtain ⟨p₀, τ⟩ := z
  rw [hard_joint_law_prob, FinDist.law_prob, Fintype.sum_prod_type, Fintype.sum_bool]
  generalize d i = b
  obtain ⟨x₀, y₀⟩ := p₀
  cases b <;> cases x₀ <;> cases y₀ <;>
    simp [hardSel, hardBit_prob, hardQx, hardQy, FinDist.bitMix_prob] <;> ring

/-- **The information about coordinate `i` given `D = d`** is that of a bit mixture of the
embedded family: of `Π^{i,d}_{00}` and `Π^{i,d}_{01}` if `d i = false`, and of `Π^{i,d}_{00}`
and `Π^{i,d}_{10}` if `d i = true`. -/
theorem hard_mutualInfo_cond (μ : FinDist (Fin m))
    (π : Fin m → Protocol (Fin n → Bool) (Fin n → Bool) Bool) (c : ℕ) (i : Fin n)
    (d : Fin n → Bool)
    (hE : 0 < (μ.prod (hardCoord.pi n)).eventMass
      {ω : Fin m × (Fin n → Bool × Bool × Bool) | (fun j => (ω.2 j).1) = d}) :
    mutualInfo ((μ.prod (hardCoord.pi n)).cond
        {ω : Fin m × (Fin n → Bool × Bool × Bool) | (fun j => (ω.2 j).1) = d} hE)
        (fun ω => (ω.2 i).2) (fun ω => hardT π c ω.1 fun j => (ω.2 j).2) =
      mutualInfo (FinDist.bitMix
        (hardFamily μ π c i d (hardSel (d i) false).1 (hardSel (d i) false).2)
        (hardFamily μ π c i d (hardSel (d i) true).1 (hardSel (d i) true).2))
        Prod.fst Prod.snd := by
  rw [hard_cond_eq, FinDist.disjInfo_mutualInfo_law]
  change mutualInfo (μ.prod (hardCond d)) (fun p => p.2 i) (fun p => hardT π c p.1 p.2) = _
  refine (FinDist.disjInfo_mutualInfo_law (μ.prod (hardCond d))
      (fun p => (p.2 i, hardT π c p.1 p.2)) Prod.fst Prod.snd).symm.trans ?_
  rw [hard_joint_law_eq, FinDist.disjInfo_mutualInfo_law]
  exact FinDist.disjInfo_mutualInfo_congr_left _ _ (hardSel (d i)) (hardSelInv (d i))
    (fun _ => rfl) fun q => (hardSelInv_hardSel (d i) q.1).symm

/-! ### The embedded family is factored -/

/-- Put the bit `u` at coordinate `i` and the bits `s` elsewhere. -/
def hardJoinBit (i : Fin n) (u : Bool) (s : {j : Fin n // j ≠ i} → Bool) : Fin n → Bool :=
  (Equiv.funSplitAt i Bool).symm (u, s)

/-- The `x`-input of `hardJoin` on a zipped pair. -/
theorem hardJoin_fst (i : Fin n) (u v : Bool) (sx sy : {j : Fin n // j ≠ i} → Bool) :
    (fun j => (hardJoin i (u, v) (fun j => (sx j, sy j)) j).1) = hardJoinBit i u sx := by
  funext j
  simp only [hardJoin, hardJoinBit, Equiv.funSplitAt_symm_apply]
  split_ifs <;> rfl

/-- The `y`-input of `hardJoin` on a zipped pair. -/
theorem hardJoin_snd (i : Fin n) (u v : Bool) (sx sy : {j : Fin n // j ≠ i} → Bool) :
    (fun j => (hardJoin i (u, v) (fun j => (sx j, sy j)) j).2) = hardJoinBit i v sy := by
  funext j
  simp only [hardJoin, hardJoinBit, Equiv.funSplitAt_symm_apply]
  split_ifs <;> rfl

/-- **The embedded family is factored**: `Π^{i,d}_{uv}(τ) = A(u, τ) · B(v, τ)` with
`A, B ≥ 0`. Given `d`, the inputs of the other coordinates are independent (`hardBit` is a
product), and the transcript law factors for each input pair (`TranscriptRectangle`). -/
theorem hardFamily_factored (hR : TranscriptRectangle) (μ : FinDist (Fin m))
    (π : Fin m → Protocol (Fin n → Bool) (Fin n → Bool) Bool) (c : ℕ) (i : Fin n)
    (d : Fin n → Bool) :
    ∃ a b : Bool → Fin m × Transcript c → ℝ, (∀ u τ, 0 ≤ a u τ) ∧ (∀ v τ, 0 ≤ b v τ) ∧
      ∀ u v τ, (hardFamily μ π c i d u v).prob τ = a u τ * b v τ := by
  obtain ⟨a, b, ha, hb, hab⟩ := hR m c μ π
  refine ⟨fun u τ => ∑ sx : {j : Fin n // j ≠ i} → Bool,
      (∏ j : {j : Fin n // j ≠ i}, hardQx (d j) (sx j)) * a (hardJoinBit i u sx) τ,
    fun v τ => ∑ sy : {j : Fin n // j ≠ i} → Bool,
      (∏ j : {j : Fin n // j ≠ i}, hardQy (d j) (sy j)) * b (hardJoinBit i v sy) τ,
    fun u τ => Finset.sum_nonneg fun sx _ =>
      mul_nonneg (Finset.prod_nonneg fun j _ => hardQx_nonneg _ _) (ha _ _),
    fun v τ => Finset.sum_nonneg fun sy _ =>
      mul_nonneg (Finset.prod_nonneg fun j _ => hardQy_nonneg _ _) (hb _ _),
    fun u v τ => ?_⟩
  have h₁ : (hardFamily μ π c i d u v).prob τ = ∑ s, (hardRest i d).prob s *
      (μ.law fun r => fullTranscript π c r (fun j => (hardJoin i (u, v) s j).1)
        (fun j => (hardJoin i (u, v) s j).2)).prob τ := by
    rw [hardFamily, FinDist.law_prob, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [FinDist.law_prob, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [FinDist.prod_prob, hardT]
    split_ifs <;> ring
  rw [h₁, Finset.sum_mul_sum, ← (Equiv.arrowProdEquivProdArrow _ _ _).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun sx _ => Finset.sum_congr rfl fun sy _ => ?_
  change (hardRest i d).prob (fun j => (sx j, sy j)) *
      (μ.law fun r => fullTranscript π c r
        (fun j => (hardJoin i (u, v) (fun j => (sx j, sy j)) j).1)
        (fun j => (hardJoin i (u, v) (fun j => (sx j, sy j)) j).2)).prob τ = _
  rw [hab, hardJoin_fst, hardJoin_snd, hardRest, disjInfoPi_prob]
  simp only [hardBit_prob, Finset.prod_mul_distrib]
  ring

/-! ### The error event -/

/-- The transcripts `τ = (r, t)` for which some input pair with full transcript `τ` makes the
protocol output `true` ("disjoint"). -/
def hardErrEvent (π : Fin m → Protocol (Fin n → Bool) (Fin n → Bool) Bool) (c : ℕ) :
    Set (Fin m × Transcript c) :=
  {τ | ∃ x y, fullTranscript π c τ.1 x y = τ ∧ (π τ.1).run x y = true}

/-- For a seed of depth at most `c`, the output is a function of the full transcript. -/
private theorem disjInfo_run_eq_of_fullTranscript_eq {X Y : Type*}
    (π : Fin m → Protocol X Y Bool) {r : Fin m} (hr : (π r).depth ≤ c) {x x' : X} {y y' : Y}
    (h : fullTranscript π c r x y = fullTranscript π c r x' y') :
    (π r).run x y = (π r).run x' y' := by
  apply Protocol.run_eq_of_transcript_eq
  have h₂ := congrArg (fun τ : Fin m × Transcript c => (τ.2 : List Bool)) h
  simp only [fullTranscript] at h₂
  rwa [List.take_of_length_le (((π r).length_transcript_le_depth x y).trans hr),
    List.take_of_length_le (((π r).length_transcript_le_depth x' y').trans hr)] at h₂

/-- In the support of `hardRest i d`, no coordinate is `(true, true)`. -/
theorem hardRest_support (i : Fin n) (d : Fin n → Bool) {s : {j : Fin n // j ≠ i} → Bool × Bool}
    (hs : (hardRest i d).prob s ≠ 0) (j : {j : Fin n // j ≠ i}) :
    ¬((s j).1 = true ∧ (s j).2 = true) := by
  rintro ⟨h₁, h₂⟩
  refine hs (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
  rw [show s j = (true, true) from Prod.ext h₁ h₂, hardBit_prob_true_true]

/-- With coordinate `i` set to `(0, 0)`, inputs in the support are disjoint. -/
theorem hard_disjBits_value_false_false (i : Fin n) (d : Fin n → Bool)
    {s : {j : Fin n // j ≠ i} → Bool × Bool} (hs : (hardRest i d).prob s ≠ 0) :
    (disjBits n).value (fun j => (hardJoin i (false, false) s j).1)
      (fun j => (hardJoin i (false, false) s j).2) = true := by
  simp only [disjBits, Problem.total_value, decide_eq_true_eq]
  intro j
  by_cases hj : j = i
  · subst hj
    simp [hardJoin_self]
  · have h := hardRest_support i d hs ⟨j, hj⟩
    rwa [← hardJoin_ne i (false, false) s ⟨j, hj⟩] at h

/-- With coordinate `i` set to `(1, 1)`, the inputs intersect. -/
theorem hard_disjBits_value_true_true (i : Fin n) (s : {j : Fin n // j ≠ i} → Bool × Bool) :
    (disjBits n).value (fun j => (hardJoin i (true, true) s j).1)
      (fun j => (hardJoin i (true, true) s j).2) = false := by
  simp only [disjBits, Problem.total_value, decide_eq_false_iff_not, not_forall, not_not]
  exact ⟨i, by simp [hardJoin_self]⟩

/-- Averaging the worst-case error over inputs drawn independently of the seed. -/
private theorem hard_sum_wrong_le {S : Type*} [Fintype S] (μ : FinDist (Fin m))
    (π : Fin m → Protocol (Fin n → Bool) (Fin n → Bool) Bool) {ε : ℝ}
    (herr : ∀ x y, errProb (disjBits n) μ π x y ≤ ε) (ρ : FinDist S)
    (xin yin : S → Fin n → Bool) :
    ∑ q : Fin m × S, (μ.prod ρ).prob q *
      wrong (disjBits n) ((π q.1).run (xin q.2) (yin q.2)) (xin q.2) (yin q.2) ≤ ε := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc ∑ s, ∑ r, (μ.prod ρ).prob (r, s) *
        wrong (disjBits n) ((π r).run (xin s) (yin s)) (xin s) (yin s)
      = ∑ s, ρ.prob s * errProb (disjBits n) μ π (xin s) (yin s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [errProb, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [FinDist.prod_prob]
        ring
    _ ≤ ∑ s, ρ.prob s * ε :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (herr _ _) (ρ.nonneg s)
    _ = ε := by rw [← Finset.sum_mul, ρ.sum_eq_one, one_mul]

/-- **Error event, disjoint side.** `Π^{i,d}_{00}(S) ≥ 1 − ε`: with coordinate `i` set to
`(0, 0)` the inputs are disjoint, the protocol outputs `true` with probability at least
`1 − ε`, and an output `true` puts the transcript in `S`. -/
theorem hardFamily_errEvent_ge (μ : FinDist (Fin m))
    (π : Fin m → Protocol (Fin n → Bool) (Fin n → Bool) Bool) {ε : ℝ}
    (herr : ∀ x y, errProb (disjBits n) μ π x y ≤ ε) (i : Fin n) (d : Fin n → Bool) :
    1 - ε ≤ (hardFamily μ π c i d false false).eventMass (hardErrEvent π c) := by
  classical
  rw [hardFamily, FinDist.eventMass_law]
  set F : Fin m × ({j : Fin n // j ≠ i} → Bool × Bool) → Fin m × Transcript c :=
    fun p => hardT π c p.1 (hardJoin i (false, false) p.2) with hF
  have hc : (μ.prod (hardRest i d)).eventMass (F ⁻¹' hardErrEvent π c)ᶜ ≤ ε := by
    refine le_trans (Finset.sum_le_sum fun q _ => ?_) (hard_sum_wrong_le μ π herr (hardRest i d)
      (fun s j => (hardJoin i (false, false) s j).1) (fun s j => (hardJoin i (false, false) s j).2))
    rw [Set.indicator_apply]
    split_ifs with hq
    · by_cases h₀ : (μ.prod (hardRest i d)).prob q = 0
      · rw [h₀, zero_mul]
      · have hs : (hardRest i d).prob q.2 ≠ 0 := fun h =>
          h₀ (by rw [FinDist.prod_prob, h, mul_zero])
        have hrun : (π q.1).run (fun j => (hardJoin i (false, false) q.2 j).1)
            (fun j => (hardJoin i (false, false) q.2 j).2) = false := by
          by_contra hne
          have htrue : (π q.1).run (fun j => (hardJoin i (false, false) q.2 j).1)
              (fun j => (hardJoin i (false, false) q.2 j).2) = true := by
            simpa using hne
          exact hq ⟨_, _, rfl, htrue⟩
        rw [wrong, hard_disjBits_value_false_false i d hs, hrun]
        simp
    · exact mul_nonneg ((μ.prod (hardRest i d)).nonneg q) (wrong_nonneg _ _ _ _)
  rw [FinDist.eventMass_compl] at hc
  linarith

/-- **Error event, intersecting side.** `Π^{i,d}_{11}(S) ≤ ε`: with coordinate `i` set to
`(1, 1)` the inputs intersect. On a supported seed the output is a function of the full
transcript, so a transcript in `S` means the output is `true`, which is an error. -/
theorem hardFamily_errEvent_le (μ : FinDist (Fin m))
    (π : Fin m → Protocol (Fin n → Bool) (Fin n → Bool) Bool)
    (hdepth : ∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c) {ε : ℝ}
    (herr : ∀ x y, errProb (disjBits n) μ π x y ≤ ε) (i : Fin n) (d : Fin n → Bool) :
    (hardFamily μ π c i d true true).eventMass (hardErrEvent π c) ≤ ε := by
  classical
  rw [hardFamily, FinDist.eventMass_law]
  refine le_trans (Finset.sum_le_sum fun q _ => ?_) (hard_sum_wrong_le μ π herr (hardRest i d)
    (fun s j => (hardJoin i (true, true) s j).1) (fun s j => (hardJoin i (true, true) s j).2))
  rw [Set.indicator_apply]
  split_ifs with hq
  · by_cases h₀ : (μ.prod (hardRest i d)).prob q = 0
    · rw [h₀, zero_mul]
    · have hr : μ.prob q.1 ≠ 0 := fun h => h₀ (by rw [FinDist.prod_prob, h, zero_mul])
      obtain ⟨x, y, hxy, hrun⟩ := hq
      have hrun' : (π q.1).run (fun j => (hardJoin i (true, true) q.2 j).1)
          (fun j => (hardJoin i (true, true) q.2 j).2) = true :=
        (disjInfo_run_eq_of_fullTranscript_eq π (hdepth _ hr) (r := q.1) hxy).symm.trans hrun
      rw [wrong, hard_disjBits_value_true_true, hrun']
      simp
  · exact mul_nonneg ((μ.prod (hardRest i d)).nonneg q) (wrong_nonneg _ _ _ _)

/-! ### The per-coordinate bound -/

/-- `hardRest i d` does not depend on `d i`. -/
theorem hardRest_update (i : Fin n) (d : Fin n → Bool) (b : Bool) :
    hardRest i (Function.update d i b) = hardRest i d := by
  unfold hardRest
  congr 1
  funext j
  rw [Function.update_of_ne j.2]

/-- The embedded family does not depend on `d i`. -/
theorem hardFamily_update (μ : FinDist (Fin m))
    (π : Fin m → Protocol (Fin n → Bool) (Fin n → Bool) Bool) (c : ℕ) (i : Fin n)
    (d : Fin n → Bool) (b : Bool) :
    hardFamily μ π c i (Function.update d i b) = hardFamily μ π c i d := by
  funext u v
  rw [hardFamily, hardFamily, hardRest_update]

/-- Flipping the pattern bit at `i` permutes the patterns. -/
private theorem hard_sum_flip (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    ∑ d, f (Function.update d i (!d i)) = ∑ d, f d := by
  have hinv : Function.Involutive fun d : Fin n → Bool => Function.update d i (!d i) := by
    intro d
    simp
  exact Equiv.sum_comp (hinv.toPerm _) f

/-- **The per-coordinate bound.** `(1 − 2ε)² / 16 ≤ I(Zᵢ; T | D)`. Each pattern `d` has
probability `2⁻ⁿ`, and given `D = d` the information is that of a bit mixture of the embedded
family (`hard_mutualInfo_cond`). Pairing `d` with the pattern flipped at `i` gives both
mixtures of `AndInfoBound`. -/
theorem hard_coord_bound (hR : TranscriptRectangle) (hA : AndInfoBound) {ε : ℝ}
    (hε : ε ≤ 1 / 2) (μ : FinDist (Fin m))
    (π : Fin m → Protocol (Fin n → Bool) (Fin n → Bool) Bool)
    (hdepth : ∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c)
    (herr : ∀ x y, errProb (disjBits n) μ π x y ≤ ε) (i : Fin n) :
    (1 - 2 * ε) ^ 2 / 16 ≤
      FinDist.condMutualInfo (μ.prod (hardCoord.pi n)) (fun ω => (ω.2 i).2)
        (fun ω => hardT π c ω.1 fun j => (ω.2 j).2) (fun ω j => (ω.2 j).1) := by
  set C := (1 - 2 * ε) ^ 2 / 16 with hC
  set f : (Fin n → Bool) → ℝ := fun d => mutualInfo (FinDist.bitMix
      (hardFamily μ π c i d (hardSel (d i) false).1 (hardSel (d i) false).2)
      (hardFamily μ π c i d (hardSel (d i) true).1 (hardSel (d i) true).2))
      Prod.fst Prod.snd with hf
  have hlaw : ∀ d, ((μ.prod (hardCoord.pi n)).law fun ω j => (ω.2 j).1).prob d = (1 / 2) ^ n :=
    fun d => by rw [← eventMass_fiber]; exact hard_eventMass_fiber μ d
  have hsum : FinDist.condMutualInfo (μ.prod (hardCoord.pi n)) (fun ω => (ω.2 i).2)
      (fun ω => hardT π c ω.1 fun j => (ω.2 j).2) (fun ω j => (ω.2 j).1) =
        ∑ d, (1 / 2) ^ n * f d := by
    rw [condMutualInfo_eq_sum_dite]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [dite_eq_left (by rw [hlaw]; positivity)]
    congr 1
    · exact hlaw d
    · exact hard_mutualInfo_cond μ π c i d _
  have hpair : ∀ d, 2 * C ≤ f d + f (Function.update d i (!d i)) := by
    intro d
    have hA' := hA (hardFamily μ π c i d) ε (hardFamily_factored hR μ π c i d) hε
      ⟨hardErrEvent π c, hardFamily_errEvent_ge μ π herr i d,
        hardFamily_errEvent_le μ π hdepth herr i d⟩
    simp only [hf, hardFamily_update, Function.update_self]
    cases d i <;> simp only [hardSel, Bool.not_false, Bool.not_true] <;> linarith
  have htwo : 2 * ∑ d, f d = ∑ d, (f d + f (Function.update d i (!d i))) := by
    rw [Finset.sum_add_distrib, hard_sum_flip]
    ring
  have hge : ∑ _d : Fin n → Bool, 2 * C ≤ ∑ d, (f d + f (Function.update d i (!d i))) :=
    Finset.sum_le_sum fun d _ => hpair d
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← htwo] at hge
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at hge
  rw [hsum, ← Finset.mul_sum]
  have hpow : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  nlinarith

/-! ### The information-cost bound -/

/-- **The information cost of Disjointness** (BJKS), conditional on `TranscriptRectangle` and
`AndInfoBound`: under the hard distribution, a public-coin protocol of cost `c` with error at
most `ε ≤ 1/2` reveals `I((X, Y); T | D) ≥ n (1 − 2ε)² / 16` bits. -/
theorem disj_infoCost_ge_of (hR : TranscriptRectangle) (hA : AndInfoBound) {n m c : ℕ}
    {ε : ℝ} (hε : ε ≤ 1 / 2) (μ : FinDist (Fin m))
    (π : Fin m → Protocol (Fin n → Bool) (Fin n → Bool) Bool)
    (hdepth : ∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c)
    (herr : ∀ x y, errProb (disjBits n) μ π x y ≤ ε) :
    (n : ℝ) * (1 - 2 * ε) ^ 2 / 16 ≤
      FinDist.condMutualInfo (μ.prod (hardDistInfo n)) (fun ω => (ω.2.2.1, ω.2.2.2))
        (fun ω => fullTranscript π c ω.1 ω.2.2.1 ω.2.2.2) (fun ω => ω.2.1) := by
  -- Move to the coordinates `ω = (r, ((dⱼ, xⱼ, yⱼ))ⱼ)` and to `Z = ((xⱼ, yⱼ))ⱼ`.
  have htrans : FinDist.condMutualInfo (μ.prod (hardDistInfo n))
      (fun ω => (ω.2.2.1, ω.2.2.2)) (fun ω => fullTranscript π c ω.1 ω.2.2.1 ω.2.2.2)
      (fun ω => ω.2.1) =
        FinDist.condMutualInfo (μ.prod (hardCoord.pi n)) (fun ω j => (ω.2 j).2)
          (fun ω => hardT π c ω.1 fun j => (ω.2 j).2) (fun ω j => (ω.2 j).1) := by
    rw [hardDistInfo, FinDist.disjInfo_prod_law, FinDist.disjInfo_condMutualInfo_law]
    exact condMutualInfo_congr_left _ _ _ (fun z => (fun j => (z j).1, fun j => (z j).2))
      (fun p j => (p.1 j, p.2 j)) (fun _ => rfl) (fun _ => rfl)
  rw [htrans]
  have hsup := condMutualInfo_pi_ge_sum μ hardCoord n Prod.fst Prod.snd
    (fun ω => hardT π c ω.1 fun j => (ω.2 j).2)
  calc (n : ℝ) * (1 - 2 * ε) ^ 2 / 16 = ∑ _i : Fin n, (1 - 2 * ε) ^ 2 / 16 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ ∑ i : Fin n, FinDist.condMutualInfo (μ.prod (hardCoord.pi n)) (fun ω => (ω.2 i).2)
          (fun ω => hardT π c ω.1 fun j => (ω.2 j).2) (fun ω j => (ω.2 j).1) :=
        Finset.sum_le_sum fun i _ => hard_coord_bound hR hA hε μ π hdepth herr i
    _ ≤ _ := hsup

/-- **Disjointness by information complexity** (BJKS), conditional on `TranscriptRectangle`,
`InfoLeCommunication` and `AndInfoBound`: a public-coin protocol for `disjointness n` with error
`ε ≤ 1/2` has cost at least `n (1 − 2ε)² / 16`. -/
theorem disjInformationLowerBound_of (hR : TranscriptRectangle) (hI : InfoLeCommunication)
    (hA : AndInfoBound) : DisjInformationLowerBound := by
  intro n ε c hε h
  obtain ⟨m, μ, π, hdepth, herr⟩ := disjBits_hasPublicCoinProtocol_of h
  have h₁ := disj_infoCost_ge_of hR hA hε μ π hdepth fun x y => herr x y (Set.mem_univ _)
  have h₂ := hI m c μ π hdepth (hardDistInfo n)
  linarith

end CommunicationComplexity
