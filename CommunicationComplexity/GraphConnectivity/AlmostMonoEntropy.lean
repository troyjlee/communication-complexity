import CommunicationComplexity.GraphConnectivity.RandomizedInterfaces
import CommunicationComplexity.GraphConnectivity.ShrinkFiber
import CommunicationComplexity.GraphConnectivity.CollisionBound
import CommunicationComplexity.GraphConnectivity.WeightedEntropyBound
import CommunicationComplexity.Probability.ConditioningEntropy

/-!
# Lemma 5.3: entropy of a product distribution close to 1-monochromatic

This file proves the target statement `Lemma53` of `RandomizedInterfaces.lean`, Zhang's
Lemma 5.3 (`docs/nondeterministic.pdf`, printed pages 18–20 = PDF pages 20–22), with constant
`K = 7`. It is Stage 4 of `RANDOMIZED_CONNECTIVITY_PLAN.md`. For `n ≥ 1`, `δ ≥ 0` and
distributions `μ, ν` on `Perm (Fin (n + 1))` with `Δ(μ ⊗ ν) ≤ δ`, with `(A, B) ∼ μ ⊗ ν`,
`Y_u = (A(u), B_{(u, A(u))})` and `u` uniform,
`E_u H[B | Y_u] ≤ log₂ (n+1) − H(μ)/(2(n+1)) + K (E(n+1) + √δ (n+1)³ log₂ (n+1))`.

## Main declarations

* `lemma53_of : Lemma46Weighted → ShrinkFiberBound → Lemma53`, with constant `K₄₆ + 3`, where
  `K₄₆` is the constant of the weighted Lemma 4.6;
* `lemma53_bound`: the bound with the explicit constant `K = 7` (`K₄₆ = 4`);
* `lemma53 : Lemma53`;
* `lemma53_core`: the bound with constant `K₄₆ + 3` from the weighted Lemma 4.6 for a fixed
  constant `K₄₆ ≥ 0` (`AlmostMono.Weighted46Bound`) and equation (5);
* `lemma53_trivialRegime`: the case `2 √δ (n+1)³ ≥ 1`, for every constant `K ≥ 1` and with no
  assumption on `Δ(μ ⊗ ν)`;
* `AlmostMono.goodEvent`: the good event `G = {(a, b) | b ∈ B*, a ∈ A*(b)}`, built from
  `AlmostMono.bStar` (the paper's `B*`), `AlmostMono.bStarNbhd` (`B*(b)`) and
  `AlmostMono.aStar` (`A*(b)`), and `AlmostMono.eventMass_goodEvent_compl_le`:
  `(μ ⊗ ν)(Gᶜ) ≤ √δ + (n+1)³ √δ`.

Generic helpers, in the namespace `AlmostMono`: the union bound `eventMass_biUnion_le`, Fubini
for events of a product `eventMass_prod_eq_sum`, the fiber bound with a pointwise size bound
`condEntropy_le_sum_logb`, and the split on an event with a uniform bound on the bad part
`condEntropy_le_split_of_le`.

## Proof outline

Write `L = log₂ (n+1)`, `E = E(n+1)`, `π = μ ⊗ ν` and `p = √δ + (n+1)³ √δ`.

1. **Bad mass.** Markov's inequality on `b ↦ Δ(μ ⊗ {b})`, whose `ν`-average is `Δ(μ ⊗ ν) ≤ δ`,
   gives `ν(B*ᶜ) ≤ √δ` (for `δ = 0`, every `b` of positive probability has `Δ(μ ⊗ {b}) = 0`).
   For every `b`, the union bound over `B*(b)`, which has at most `(n+1)³` elements by
   equation (5), gives `μ(A*(b)ᶜ) ≤ (n+1)³ √δ`. Hence `π(Gᶜ) ≤ p`.
2. **Trivial regime.** If `π(G) = 0`, then `1 = π(Gᶜ) ≤ p ≤ 2 √δ (n+1)³`. Each conditional
   entropy is at most `L` by equation (5), and the right side is at least `L` because
   `H(μ) ≤ log₂ (n+1)! ≤ (n+1) L` and `K ≥ 1`.
3. **The paper's (6) and (7) in one step.** Otherwise let `ρ = π | G`. Splitting on `G`
   (`condEntropy_le_split`, with equation (5) on `Gᶜ`) gives
   `H[B | Y_u] ≤ 1 + p L + π(G) · H_ρ[B | Y_u]`. The paper discards the bad events in two
   rounds, with the indicator `I` of `B ∈ B*` in (6) and the indicator `J` of `A ∈ A*(B)` in
   (7). Here the single event `G` replaces both `I` and `J` (plan §2, departure 4), and the
   one conditioned distribution `ρ` replaces conditioning on `I = 1` and then on `J = 1`.
4. **Fibers inside the rectangle** (first line of (9)). For `(a, b)` in the support of `ρ`, the
   values of `B` compatible with `Y_u = (a u, b_{(u, a u)})` lie in
   `{b' ∈ B* | b'_{(u, a u)} = b_{(u, a u)}} ⊆ B*(b)`. Lemma 4.5 (`card_shrink_fiber_le`) on
   the 1-rectangle `A*(b) × B*(b)` bounds its size by `|𝒲^{A*(b)}_{(u, b⁻¹(a u))}(b)| + 1`.
   This fiber bound replaces the paper's labels (plan §2, departure 5).
5. **Weighted Lemma 4.6, one `b` at a time** (the rest of (9)). Given `B = b` of positive
   probability, the conditional law of `A` under `ρ`, which plays the role of the paper's
   `Q*_A(b)`, is supported in `A*(b)`, and `b⁻¹ a` is a full cycle for every `a ∈ A*(b)`
   because `b ∈ B*(b)`. The weighted Lemma 4.6 applies to it, and `condEntropy_eq_sum_dite`
   reassembles the entropies of the conditional laws:
   `∑_u H_ρ[B | Y_u] ≤ (n+1)(L + K₄₆ E) − H_ρ[A | B]/2`.
6. **Alice's entropy** (the paper's (8)). `H(μ) = H_π[A | B] ≤ 1 + p log₂ (n+1)! +
   π(G) · H_ρ[A | B]`, by the same split on `G`.
7. **Combine** (`AlmostMono.lemma53_arith`). Using `π(G) ≤ 1` on the positive terms,
   `E_u H[B | Y_u] ≤ L − H(μ)/(2(n+1)) + K₄₆ E + 1 + 1/(2(n+1)) + (3/2) p L`, and
   `(3/2) p L ≤ 3 (n+1)³ √δ L`, `1 + 1/(2(n+1)) ≤ 3 E`. So `K = K₄₆ + 3` suffices.

Every division in this file is by a quantity proved positive, and no logarithm is evaluated at
`0` in a term whose value matters (`AlmostMono.condEntropy_le_sum_logb` compares termwise).
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv Real FinDist

namespace AlmostMono

/-! ### Generic probability facts -/

/-- **Union bound** over a finite family of events. -/
theorem eventMass_biUnion_le {Ω ι : Type*} [Fintype Ω] [DecidableEq ι] (μ : FinDist Ω)
    (s : Finset ι) (t : ι → Set Ω) :
    μ.eventMass (⋃ i ∈ s, t i) ≤ ∑ i ∈ s, μ.eventMass (t i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    linarith [μ.eventMass_union_le (t i) (⋃ j ∈ s, t j)]

/-- **Fubini for events of a product.** `(μ ⊗ ν)(S) = ∑_b ν(b) · μ{a | (a, b) ∈ S}`. -/
theorem eventMass_prod_eq_sum {α β : Type*} [Fintype α] [Fintype β] (μ : FinDist α)
    (ν : FinDist β) (S : Set (α × β)) :
    (μ.prod ν).eventMass S = ∑ b, ν.prob b * μ.eventMass {a | (a, b) ∈ S} := by
  unfold FinDist.eventMass
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : (a, b) ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show a ∈ {a | (a, b) ∈ S} from h),
      prod_prob, mul_comm]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show a ∉ {a | (a, b) ∈ S} from h),
      mul_zero]

/-- **Fiber bound with a supplied fiber and a pointwise size bound.** If every outcome `ω` of
positive probability has `X ω ∈ S (Y ω)` and `|S (Y ω)| ≤ f ω`, then
`H[X | Y] ≤ E log₂ f`. The comparison is termwise: an outcome of probability `0` contributes
`0 · (·) = 0` on both sides, and for the others `1 ≤ |S (Y ω)| ≤ f ω`, so the value of `log₂` at
a nonpositive argument is never used. -/
theorem condEntropy_le_sum_logb {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (κ : FinDist Ω) (X : Ω → α) (Y : Ω → β)
    (S : β → Finset α) (f : Ω → ℝ) (hS : ∀ ω, κ.prob ω ≠ 0 → X ω ∈ S (Y ω))
    (hf : ∀ ω, κ.prob ω ≠ 0 → ((S (Y ω)).card : ℝ) ≤ f ω) :
    condEntropy κ X Y ≤ ∑ ω, κ.prob ω * logb 2 (f ω) := by
  refine (condEntropy_le_of_support κ X Y S hS).trans (Finset.sum_le_sum fun ω _ => ?_)
  by_cases h : κ.prob ω = 0
  · rw [h, zero_mul, zero_mul]
  · have hpos : (0 : ℝ) < (S (Y ω)).card :=
      Nat.cast_pos.2 (Finset.card_pos.2 ⟨X ω, hS ω h⟩)
    exact mul_le_mul_of_nonneg_left (logb_le_logb_of_le one_lt_two hpos (hf ω h)) (κ.nonneg ω)

/-- **Splitting on an event, with a uniform bound on the bad part.** If `H_κ'[X | Y] ≤ M` for
every distribution `κ'`, then for an event `E` of positive mass
`H[X | Y] ≤ 1 + κ(Eᶜ) · M + κ(E) · H_{κ | E}[X | Y]`. When `κ(Eᶜ) = 0` this is
`cond_eq_self_of_compl_eq_zero`; otherwise it is `condEntropy_le_split`. -/
theorem condEntropy_le_split_of_le {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (κ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (E : Set Ω)
    (hE : 0 < κ.eventMass E) {M : ℝ} (hM : ∀ κ' : FinDist Ω, condEntropy κ' X Y ≤ M) :
    condEntropy κ X Y ≤
      1 + κ.eventMass Eᶜ * M + κ.eventMass E * condEntropy (κ.cond E hE) X Y := by
  rcases (κ.eventMass_nonneg Eᶜ).eq_or_lt with h0 | hpos
  · have h1 : κ.eventMass E = 1 := by
      have := κ.eventMass_compl E
      linarith
    rw [cond_eq_self_of_compl_eq_zero κ hE h0.symm, h1, ← h0, zero_mul, one_mul]
    linarith
  · have hsplit := condEntropy_le_split κ X Y E hE hpos
    have hM' := mul_le_mul_of_nonneg_left (hM (κ.cond Eᶜ hpos)) hpos.le
    linarith

/-! ### Elementary bounds -/

/-- `E(n) ≥ 1`. -/
theorem one_le_logLogError (n : ℕ) : 1 ≤ logLogError n := by
  have h1 : 1 ≤ logb 2 ((n : ℝ) + 2) := by
    rw [← logb_self_eq_one one_lt_two]
    exact logb_le_logb_of_le one_lt_two (by norm_num)
      (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  rw [logLogError_eq]
  linarith [logb_nonneg one_lt_two h1]

/-- `log₂ (n + 1)! ≤ (n + 1) log₂ (n + 1)`, since `(n + 1)! ≤ (n + 1)^(n + 1)`. -/
theorem logb_card_perm_le (n : ℕ) :
    logb 2 ((Finset.univ : Finset (Perm (Fin (n + 1)))).card : ℝ) ≤
      ((n : ℝ) + 1) * logb 2 ((n : ℝ) + 1) := by
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hfac : ((n + 1).factorial : ℝ) ≤ ((n : ℝ) + 1) ^ (n + 1) := by
    exact_mod_cast Nat.factorial_le_pow (n + 1)
  have hpos : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos (n + 1)
  calc logb 2 ((n + 1).factorial : ℝ) ≤ logb 2 (((n : ℝ) + 1) ^ (n + 1)) :=
        logb_le_logb_of_le one_lt_two hpos hfac
    _ = ((n : ℝ) + 1) * logb 2 ((n : ℝ) + 1) := by
        rw [logb_pow]
        push_cast
        ring

/-- `H(μ) ≤ (n + 1) log₂ (n + 1)` on `Perm (Fin (n + 1))`. -/
theorem entropy_le_mul_logb {n : ℕ} (μ : FinDist (Perm (Fin (n + 1)))) :
    μ.entropy ≤ ((n : ℝ) + 1) * logb 2 ((n : ℝ) + 1) :=
  (μ.entropy_le_logb_card fun a _ => Finset.mem_univ a).trans (logb_card_perm_le n)

/-- `H[A | B] ≤ (n + 1) log₂ (n + 1)` for every distribution on pairs of permutations. -/
theorem condEntropy_fst_le {n : ℕ} (κ : FinDist (Perm (Fin (n + 1)) × Perm (Fin (n + 1)))) :
    condEntropy κ (fun p => p.1) (fun p => p.2) ≤ ((n : ℝ) + 1) * logb 2 ((n : ℝ) + 1) :=
  (condEntropy_le_logb_card κ _ _ Finset.univ fun _ _ => Finset.mem_univ _).trans
    (logb_card_perm_le n)

/-- **Equation (5) as an entropy bound.** For every distribution on pairs of permutations,
`H[B | A(u), B_{(u, A(u))}] ≤ log₂ (n + 1)`. -/
theorem condEntropy_snd_le_logb (h5 : ShrinkFiberBound) {n : ℕ}
    (κ : FinDist (Perm (Fin (n + 1)) × Perm (Fin (n + 1)))) (u : Fin (n + 1)) :
    condEntropy κ (fun p => p.2) (fun p => (p.1 u, shrink u (p.1 u) p.2)) ≤
      logb 2 ((n : ℝ) + 1) := by
  have h := condEntropy_le_sum_logb κ (fun p => p.2) (fun p => (p.1 u, shrink u (p.1 u) p.2))
    (fun y => Finset.univ.filter fun b' => shrink u y.1 b' = y.2) (fun _ => (n : ℝ) + 1)
    (fun _ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    (fun ω _ => by exact_mod_cast h5 n u (ω.1 u) ω.2)
  rwa [← Finset.sum_mul, κ.sum_eq_one, one_mul] at h

/-! ### The good event -/

/-- `Δ(μ ⊗ {b})`: the `μ`-mass of Alice's permutations that `BConn` rejects together with `b`. -/
noncomputable def rejectSlice {m : ℕ} (μ : FinDist (Perm (Fin m))) (b : Perm (Fin m)) : ℝ :=
  μ.eventMass {a | (BConn m).value a b = false}

open Classical in
/-- The paper's `B*`: the permutations `b` of positive `ν`-probability with
`Δ(μ ⊗ {b}) ≤ √δ`. -/
noncomputable def bStar {m : ℕ} (μ ν : FinDist (Perm (Fin m))) (δ : ℝ) :
    Finset (Perm (Fin m)) :=
  Finset.univ.filter fun b => ν.prob b ≠ 0 ∧ rejectSlice μ b ≤ Real.sqrt δ

theorem mem_bStar {m : ℕ} {μ ν : FinDist (Perm (Fin m))} {δ : ℝ} {b : Perm (Fin m)} :
    b ∈ bStar μ ν δ ↔ ν.prob b ≠ 0 ∧ rejectSlice μ b ≤ Real.sqrt δ := by
  unfold bStar
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ b)

open Classical in
/-- The paper's `B*(b)`: the elements `b'` of `B*` with `b'_{(u,v)} = b_{(u,v)}` for some
`u, v`. -/
noncomputable def bStarNbhd {n : ℕ} (μ ν : FinDist (Perm (Fin (n + 1)))) (δ : ℝ)
    (b : Perm (Fin (n + 1))) : Finset (Perm (Fin (n + 1))) :=
  (bStar μ ν δ).filter fun b' => ∃ u v : Fin (n + 1), shrink u v b' = shrink u v b

open Classical in
/-- The paper's `A*(b)`: the permutations `a` of positive `μ`-probability that `BConn` accepts
together with every `b' ∈ B*(b)`. -/
noncomputable def aStar {n : ℕ} (μ ν : FinDist (Perm (Fin (n + 1)))) (δ : ℝ)
    (b : Perm (Fin (n + 1))) : Finset (Perm (Fin (n + 1))) :=
  Finset.univ.filter fun a =>
    μ.prob a ≠ 0 ∧ ∀ b' ∈ bStarNbhd μ ν δ b, (BConn (n + 1)).value a b' = true

/-- The single good event `G = {(a, b) | b ∈ B*, a ∈ A*(b)}`, which replaces the paper's
indicators `I` and `J`. -/
def goodEvent {n : ℕ} (μ ν : FinDist (Perm (Fin (n + 1)))) (δ : ℝ) :
    Set (Perm (Fin (n + 1)) × Perm (Fin (n + 1))) :=
  {p | p.2 ∈ bStar μ ν δ ∧ p.1 ∈ aStar μ ν δ p.2}

/-- `log₂ (|𝒲^{A*(b)}_{(u, b⁻¹(a u))}(b)| + 1)`, the summand of Lemma 4.6 for the rectangle
`A*(b) × B*(b)`. -/
noncomputable def fiberLog {n : ℕ} (μ ν : FinDist (Perm (Fin (n + 1)))) (δ : ℝ) (u : Fin (n + 1))
    (a b : Perm (Fin (n + 1))) : ℝ :=
  logb 2 ((compatibleSet (aStar μ ν δ b) b u (b⁻¹ (a u))).ncard + 1)

section Good

variable {n : ℕ} (μ ν : FinDist (Perm (Fin (n + 1)))) (δ : ℝ)

variable {μ ν δ} in
theorem mem_bStarNbhd {b b' : Perm (Fin (n + 1))} :
    b' ∈ bStarNbhd μ ν δ b ↔
      b' ∈ bStar μ ν δ ∧ ∃ u v : Fin (n + 1), shrink u v b' = shrink u v b := by
  unfold bStarNbhd
  exact Finset.mem_filter

variable {μ ν δ} in
theorem mem_aStar {a b : Perm (Fin (n + 1))} :
    a ∈ aStar μ ν δ b ↔
      μ.prob a ≠ 0 ∧ ∀ b' ∈ bStarNbhd μ ν δ b, (BConn (n + 1)).value a b' = true := by
  unfold aStar
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ a)

variable {μ ν δ} in
theorem mem_goodEvent {p : Perm (Fin (n + 1)) × Perm (Fin (n + 1))} :
    p ∈ goodEvent μ ν δ ↔ p.2 ∈ bStar μ ν δ ∧ p.1 ∈ aStar μ ν δ p.2 :=
  Iff.rfl

variable {μ ν δ} in
/-- `b ∈ B*(b)` for `b ∈ B*`. -/
theorem self_mem_bStarNbhd {b : Perm (Fin (n + 1))} (hb : b ∈ bStar μ ν δ) :
    b ∈ bStarNbhd μ ν δ b :=
  mem_bStarNbhd.2 ⟨hb, 0, 0, rfl⟩

/-- `A*(b) × B*(b)` is a 1-monochromatic rectangle of `BConn (n + 1)`. -/
theorem isMonoRect_aStar_bStarNbhd (b : Perm (Fin (n + 1))) :
    IsMonoRect (BConn (n + 1)) true (aStar μ ν δ b : Set (Perm (Fin (n + 1))))
      (bStarNbhd μ ν δ b : Set (Perm (Fin (n + 1)))) :=
  fun _ ha b' hb' _ => (mem_aStar.1 (Finset.mem_coe.1 ha)).2 b' (Finset.mem_coe.1 hb')

/-- `|B*(b)| ≤ (n + 1)³`: a union over the `(n + 1)²` pairs `(u, v)` of fibers of size at most
`n + 1` (equation (5)). -/
theorem card_bStarNbhd_le (h5 : ShrinkFiberBound) (b : Perm (Fin (n + 1))) :
    (bStarNbhd μ ν δ b).card ≤ (n + 1) ^ 3 := by
  calc (bStarNbhd μ ν δ b).card
      ≤ ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).biUnion fun uv =>
          Finset.univ.filter fun b' => shrink uv.1 uv.2 b' = shrink uv.1 uv.2 b).card := by
        refine Finset.card_le_card fun b' hb' => ?_
        obtain ⟨-, u, v, h⟩ := mem_bStarNbhd.1 hb'
        exact Finset.mem_biUnion.2
          ⟨(u, v), Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
    _ ≤ ∑ uv : Fin (n + 1) × Fin (n + 1),
          (Finset.univ.filter fun b' => shrink uv.1 uv.2 b' = shrink uv.1 uv.2 b).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _uv : Fin (n + 1) × Fin (n + 1), (n + 1) :=
        Finset.sum_le_sum fun uv _ => h5 n uv.1 uv.2 b
    _ = (n + 1) ^ 3 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
        ring

end Good

/-! ### The bad event has small mass -/

/-- `Δ(μ ⊗ ν) = ∑_b ν(b) Δ(μ ⊗ {b})`. -/
theorem rejectMass_eq_sum {m : ℕ} (μ ν : FinDist (Perm (Fin m))) :
    rejectMass μ ν = ∑ b, ν.prob b * rejectSlice μ b :=
  eventMass_prod_eq_sum μ ν _

/-- **Markov's inequality on the slices.** `ν(B*ᶜ) ≤ √δ`. For `δ = 0`, every `b` of positive
probability has `Δ(μ ⊗ {b}) = 0`. -/
theorem eventMass_bStar_compl_le {m : ℕ} {μ ν : FinDist (Perm (Fin m))} {δ : ℝ} (hδ : 0 ≤ δ)
    (hΔ : rejectMass μ ν ≤ δ) :
    ν.eventMass ((bStar μ ν δ : Set (Perm (Fin m))))ᶜ ≤ Real.sqrt δ := by
  have hsum : ∑ b, ν.prob b * rejectSlice μ b ≤ δ := rejectMass_eq_sum μ ν ▸ hΔ
  have hnn : ∀ b, 0 ≤ rejectSlice μ b := fun b => μ.eventMass_nonneg _
  have hsub : ((bStar μ ν δ : Set (Perm (Fin m))))ᶜ ⊆
      {b | ν.prob b = 0} ∪ {b | Real.sqrt δ < rejectSlice μ b} := by
    intro b hb
    rw [Set.mem_compl_iff, Finset.mem_coe, mem_bStar] at hb
    by_cases h0 : ν.prob b = 0
    · exact Or.inl h0
    · exact Or.inr (lt_of_not_ge fun h => hb ⟨h0, h⟩)
  have hmark : ν.eventMass {b | Real.sqrt δ < rejectSlice μ b} ≤ Real.sqrt δ := by
    rcases hδ.eq_or_lt with h | h
    · subst h
      rw [Real.sqrt_zero]
      refine le_of_eq (ν.eventMass_eq_zero_of_support fun b hb hlt => ?_)
      have hterms : ∀ b ∈ Finset.univ, 0 ≤ ν.prob b * rejectSlice μ b :=
        fun b _ => mul_nonneg (ν.nonneg b) (hnn b)
      have hterm : ν.prob b * rejectSlice μ b = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hterms).1
          (le_antisymm hsum (Finset.sum_nonneg hterms)) b (Finset.mem_univ b)
      rcases mul_eq_zero.1 hterm with h1 | h1
      · exact hb h1
      · rw [Set.mem_ofPred_eq, h1] at hlt
        exact lt_irrefl _ hlt
    · have hs : 0 < Real.sqrt δ := Real.sqrt_pos.2 h
      calc ν.eventMass {b | Real.sqrt δ < rejectSlice μ b}
          ≤ (∑ b, ν.prob b * rejectSlice μ b) / Real.sqrt δ :=
            ν.eventMass_lt_le_div _ hnn hs
        _ ≤ δ / Real.sqrt δ := div_le_div_of_nonneg_right hsum hs.le
        _ = Real.sqrt δ := by rw [div_eq_iff hs.ne', Real.mul_self_sqrt hδ]
  calc ν.eventMass ((bStar μ ν δ : Set (Perm (Fin m))))ᶜ
      ≤ ν.eventMass ({b | ν.prob b = 0} ∪ {b | Real.sqrt δ < rejectSlice μ b}) :=
        ν.eventMass_mono hsub
    _ ≤ ν.eventMass {b | ν.prob b = 0} + ν.eventMass {b | Real.sqrt δ < rejectSlice μ b} :=
        ν.eventMass_union_le _ _
    _ ≤ 0 + Real.sqrt δ :=
        add_le_add (le_of_eq (ν.eventMass_eq_zero_of_support fun _ h hb => h hb)) hmark
    _ = Real.sqrt δ := zero_add _

section Bad

variable {n : ℕ} (μ ν : FinDist (Perm (Fin (n + 1)))) (δ : ℝ)

/-- **Union bound over `B*(b)`.** `μ(A*(b)ᶜ) ≤ |B*(b)| √δ`, since `A*(b)ᶜ` is the null set
`{μ = 0}` together with the sets `{a | (a, b') rejected}` for `b' ∈ B*(b) ⊆ B*`. -/
theorem eventMass_aStar_compl_le (b : Perm (Fin (n + 1))) :
    μ.eventMass ((aStar μ ν δ b : Set (Perm (Fin (n + 1)))))ᶜ ≤
      (bStarNbhd μ ν δ b).card * Real.sqrt δ := by
  have hsub : ((aStar μ ν δ b : Set (Perm (Fin (n + 1)))))ᶜ ⊆
      {a | μ.prob a = 0} ∪
        ⋃ b' ∈ bStarNbhd μ ν δ b, {a | (BConn (n + 1)).value a b' = false} := by
    intro a ha
    rw [Set.mem_compl_iff, Finset.mem_coe, mem_aStar] at ha
    by_cases h0 : μ.prob a = 0
    · exact Or.inl h0
    · right
      push Not at ha
      obtain ⟨b', hb', hv⟩ := ha h0
      exact Set.mem_iUnion₂.2 ⟨b', hb', by simpa using hv⟩
  calc μ.eventMass ((aStar μ ν δ b : Set (Perm (Fin (n + 1)))))ᶜ
      ≤ μ.eventMass ({a | μ.prob a = 0} ∪
          ⋃ b' ∈ bStarNbhd μ ν δ b, {a | (BConn (n + 1)).value a b' = false}) :=
        μ.eventMass_mono hsub
    _ ≤ μ.eventMass {a | μ.prob a = 0} +
          μ.eventMass (⋃ b' ∈ bStarNbhd μ ν δ b, {a | (BConn (n + 1)).value a b' = false}) :=
        μ.eventMass_union_le _ _
    _ ≤ 0 + ∑ b' ∈ bStarNbhd μ ν δ b, rejectSlice μ b' :=
        add_le_add (le_of_eq (μ.eventMass_eq_zero_of_support fun _ h ha => h ha))
          (eventMass_biUnion_le μ _ _)
    _ ≤ 0 + ∑ _b' ∈ bStarNbhd μ ν δ b, Real.sqrt δ := by
        gcongr with b' hb'
        exact (mem_bStar.1 (mem_bStarNbhd.1 hb').1).2
    _ = (bStarNbhd μ ν δ b).card * Real.sqrt δ := by
        rw [zero_add, Finset.sum_const, nsmul_eq_mul]

/-- **The bad event.** `(μ ⊗ ν)(Gᶜ) ≤ √δ + (n + 1)³ √δ`: the first term bounds `b ∉ B*`, the
second bounds `a ∉ A*(b)` for `b ∈ B*`. -/
theorem eventMass_goodEvent_compl_le (h5 : ShrinkFiberBound) (hδ : 0 ≤ δ)
    (hΔ : rejectMass μ ν ≤ δ) :
    (μ.prod ν).eventMass (goodEvent μ ν δ)ᶜ ≤ Real.sqrt δ + ((n : ℝ) + 1) ^ 3 * Real.sqrt δ := by
  have hc : 0 ≤ ((n : ℝ) + 1) ^ 3 * Real.sqrt δ := by positivity
  have hterm : ∀ b, ν.prob b * μ.eventMass {a | (a, b) ∈ (goodEvent μ ν δ)ᶜ} ≤
      ((bStar μ ν δ : Set (Perm (Fin (n + 1)))))ᶜ.indicator ν.prob b +
        ν.prob b * (((n : ℝ) + 1) ^ 3 * Real.sqrt δ) := by
    intro b
    by_cases hb : b ∈ bStar μ ν δ
    · have hset : {a | (a, b) ∈ (goodEvent μ ν δ)ᶜ} =
          ((aStar μ ν δ b : Set (Perm (Fin (n + 1)))))ᶜ := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, mem_goodEvent, Finset.mem_coe]
        exact ⟨fun h ha => h ⟨hb, ha⟩, fun h hab => h hab.2⟩
      rw [hset, Set.indicator_of_notMem (show b ∉ ((bStar μ ν δ : Set (Perm (Fin (n + 1)))))ᶜ from
        fun h => h (Finset.mem_coe.2 hb)), zero_add]
      refine mul_le_mul_of_nonneg_left ((eventMass_aStar_compl_le μ ν δ b).trans ?_) (ν.nonneg b)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_bStarNbhd_le μ ν δ h5 b)
        (Real.sqrt_nonneg δ)
    · rw [Set.indicator_of_mem (show b ∈ ((bStar μ ν δ : Set (Perm (Fin (n + 1)))))ᶜ from
        fun h => hb (Finset.mem_coe.1 h))]
      have h1 := mul_le_mul_of_nonneg_left
        (μ.eventMass_le_one {a | (a, b) ∈ (goodEvent μ ν δ)ᶜ}) (ν.nonneg b)
      have h2 : 0 ≤ ν.prob b * (((n : ℝ) + 1) ^ 3 * Real.sqrt δ) := mul_nonneg (ν.nonneg b) hc
      linarith
  rw [eventMass_prod_eq_sum]
  calc ∑ b, ν.prob b * μ.eventMass {a | (a, b) ∈ (goodEvent μ ν δ)ᶜ}
      ≤ ∑ b, (((bStar μ ν δ : Set (Perm (Fin (n + 1)))))ᶜ.indicator ν.prob b +
          ν.prob b * (((n : ℝ) + 1) ^ 3 * Real.sqrt δ)) :=
        Finset.sum_le_sum fun b _ => hterm b
    _ = ν.eventMass ((bStar μ ν δ : Set (Perm (Fin (n + 1)))))ᶜ +
          ((n : ℝ) + 1) ^ 3 * Real.sqrt δ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ν.sum_eq_one, one_mul]
        rfl
    _ ≤ Real.sqrt δ + ((n : ℝ) + 1) ^ 3 * Real.sqrt δ := by
        linarith [eventMass_bStar_compl_le hδ hΔ (μ := μ) (ν := ν)]

end Bad

/-! ### Inside the rectangle `A*(b) × B*(b)` -/

/-- The body of `Lemma46Weighted` for a fixed constant `K`. -/
def Weighted46Bound (K : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (A : Finset (Perm (Fin n))) (b : Perm (Fin n)),
    (∀ a ∈ A, IsFullCycle (b⁻¹ * a)) → ∀ μ : FinDist (Perm (Fin n)),
      (∀ a, μ.prob a ≠ 0 → a ∈ A) →
        (∑ u : Fin n, ∑ a, μ.prob a *
            Real.logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1)) / n ≤
          Real.logb 2 n - μ.entropy / (2 * n) + K * logLogError n

theorem lemma46Weighted_iff_exists : Lemma46Weighted ↔ ∃ K : ℝ, 0 ≤ K ∧ Weighted46Bound K :=
  Iff.rfl

section Rectangle

variable {n : ℕ} (μ ν : FinDist (Perm (Fin (n + 1)))) (δ : ℝ)

/-- **Fiber inside the rectangle** (Lemma 4.5). For a distribution `ρ` supported in the good
event, `H_ρ[B | A(u), B_{(u, A(u))}] ≤ E_ρ log₂ (|𝒲^{A*(B)}_{(u, B⁻¹(A u))}(B)| + 1)`. Given
`(a, b)` in the support, the possible values of `B` lie in
`{b' ∈ B*(b) | b'_{(u, a u)} = b_{(u, a u)}}`, which `card_shrink_fiber_le` bounds on the
1-rectangle `A*(b) × B*(b)`. -/
theorem condEntropy_snd_le_fiberLog (ρ : FinDist (Perm (Fin (n + 1)) × Perm (Fin (n + 1))))
    (hρ : ∀ ω, ρ.prob ω ≠ 0 → ω ∈ goodEvent μ ν δ) (u : Fin (n + 1)) :
    condEntropy ρ (fun p => p.2) (fun p => (p.1 u, shrink u (p.1 u) p.2)) ≤
      ∑ ω, ρ.prob ω * fiberLog μ ν δ u ω.1 ω.2 := by
  refine condEntropy_le_sum_logb ρ (fun p => p.2) (fun p => (p.1 u, shrink u (p.1 u) p.2))
    (fun y => (bStar μ ν δ).filter fun b' => shrink u y.1 b' = y.2)
    (fun ω => ((compatibleSet (aStar μ ν δ ω.2) ω.2 u (ω.2⁻¹ (ω.1 u))).ncard : ℝ) + 1)
    (fun ω h => Finset.mem_filter.2 ⟨(mem_goodEvent.1 (hρ ω h)).1, rfl⟩) (fun ω h => ?_)
  obtain ⟨hb, ha⟩ := mem_goodEvent.1 (hρ ω h)
  have hsub : ((bStar μ ν δ).filter fun b' => shrink u (ω.1 u) b' = shrink u (ω.1 u) ω.2) ⊆
      (bStarNbhd μ ν δ ω.2).filter fun b' => shrink u (ω.1 u) b' = shrink u (ω.1 u) ω.2 := by
    intro b' hb'
    obtain ⟨hb'B, hsh⟩ := Finset.mem_filter.1 hb'
    exact Finset.mem_filter.2 ⟨mem_bStarNbhd.2 ⟨hb'B, u, ω.1 u, hsh⟩, hsh⟩
  have hcard := (Finset.card_le_card hsub).trans
    (card_shrink_fiber_le (isMonoRect_aStar_bStarNbhd μ ν δ ω.2) ⟨ω.1, ha, rfl⟩
      (self_mem_bStarNbhd hb))
  exact_mod_cast hcard

/-- The law of the pair of coordinates is the distribution itself. -/
theorem law_pair_self {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : FinDist (α × β)) : ρ.law (fun p => (p.1, p.2)) = ρ :=
  ext (funext fun p => by simp [law_prob])

/-- The second marginal of a distribution on pairs. -/
theorem sum_prob_eq_law_snd {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (ρ : FinDist (α × β)) (b : β) : ∑ a, ρ.prob (a, b) = (ρ.law fun p => p.2).prob b := by
  rw [law_prob, Fintype.sum_prod_type_right, Finset.sum_eq_single b]
  · exact Finset.sum_congr rfl fun a _ => (ite_eq_left rfl).symm
  · intro b' _ hb'
    exact Finset.sum_eq_zero fun a _ => ite_eq_right hb'
  · intro h
    exact absurd (Finset.mem_univ b) h

/-- **The weighted Lemma 4.6, one `b` at a time** (the paper's (9)). For a distribution `ρ`
supported in the good event,
`∑_u H_ρ[B | A(u), B_{(u, A(u))}] ≤ (n + 1)(log₂ (n + 1) + K₄₆ E(n + 1)) − H_ρ[A | B] / 2`.
Given `B = b` of positive probability, the conditional law of `A` is supported in `A*(b)`, and
`b⁻¹ a` is a full cycle for every `a ∈ A*(b)` because `b ∈ B*(b)`. The weighted Lemma 4.6
applies to this conditional law, and `condEntropy_eq_sum_dite` reassembles the entropies of the
conditional laws into `H_ρ[A | B]`. -/
theorem sum_condEntropy_snd_le {K₄₆ : ℝ} (h46 : Weighted46Bound K₄₆) (hn : 1 ≤ n)
    (ρ : FinDist (Perm (Fin (n + 1)) × Perm (Fin (n + 1))))
    (hρ : ∀ ω, ρ.prob ω ≠ 0 → ω ∈ goodEvent μ ν δ) :
    ∑ u : Fin (n + 1), condEntropy ρ (fun p => p.2) (fun p => (p.1 u, shrink u (p.1 u) p.2)) ≤
      ((n : ℝ) + 1) * (logb 2 ((n : ℝ) + 1) + K₄₆ * logLogError (n + 1)) -
        condEntropy ρ (fun p => p.1) (fun p => p.2) / 2 := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set C := ((n : ℝ) + 1) * (logb 2 ((n : ℝ) + 1) + K₄₆ * logLogError (n + 1)) with hC
  have hcol := sum_prob_eq_law_snd ρ
  -- A value `b` of probability `0` has a vanishing column.
  have hzero : ∀ b, ¬ 0 < (ρ.law fun p => p.2).prob b → ∀ a, ρ.prob (a, b) = 0 := by
    intro b hb a
    have h0 : ∑ a, ρ.prob (a, b) = 0 := by
      rw [hcol b]
      exact le_antisymm (not_lt.1 hb) ((ρ.law _).nonneg b)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => ρ.nonneg (a, b)).1 h0 a (Finset.mem_univ a)
  -- The bound for one column.
  have hb : ∀ b, ∑ u, ∑ a, ρ.prob (a, b) * fiberLog μ ν δ u a b ≤
      (ρ.law fun p => p.2).prob b * C -
        (if h : 0 < (ρ.law fun p => p.2).prob b then
          (ρ.law fun p => p.2).prob b *
            ((ρ.cond {ω | ω.2 = b} (eventMass_fiber_pos h)).law fun p => p.1).entropy
        else 0) / 2 := by
    intro b
    by_cases h : 0 < (ρ.law fun p => p.2).prob b
    · rw [dite_eq_left h]
      set μb := (ρ.cond {ω | ω.2 = b} (eventMass_fiber_pos h)).law fun p => p.1 with hμb
      -- The column is `P(B = b)` times the conditional law of `A`.
      have hρb : ∀ a, ρ.prob (a, b) = (ρ.law fun p => p.2).prob b * μb.prob a := by
        intro a
        rw [hμb, law_cond_fiber_prob ρ (fun p => p.1) (fun p => p.2), law_pair_self,
          mul_div_cancel₀ _ h.ne']
      have hbB : b ∈ bStar μ ν δ := by
        obtain ⟨a, ha⟩ : ∃ a, ρ.prob (a, b) ≠ 0 := by
          by_contra hne
          push Not at hne
          rw [← hcol b, Finset.sum_eq_zero fun a _ => hne a] at h
          exact lt_irrefl _ h
        exact (mem_goodEvent.1 (hρ _ ha)).1
      have hsupp : ∀ a, μb.prob a ≠ 0 → a ∈ aStar μ ν δ b := by
        intro a ha
        have hne : ρ.prob (a, b) ≠ 0 := by
          rw [hρb a]
          exact mul_ne_zero h.ne' ha
        exact (mem_goodEvent.1 (hρ _ hne)).2
      have hfull : ∀ a ∈ aStar μ ν δ b, IsFullCycle (b⁻¹ * a) := fun a ha =>
        (bconn_value_eq_true_iff a b).1 ((mem_aStar.1 ha).2 b (self_mem_bStarNbhd hbB))
      have key := h46 (n + 1) (by omega) (aStar μ ν δ b) b hfull μb hsupp
      rw [Nat.cast_add_one, div_le_iff₀ hN] at key
      have hcancel : μb.entropy / (2 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) = μb.entropy / 2 := by
        field_simp
      have key' : ∑ u : Fin (n + 1), ∑ a, μb.prob a *
          logb 2 ((compatibleSet (aStar μ ν δ b) b u (b⁻¹ (a u))).ncard + 1) ≤
            C - μb.entropy / 2 := by
        rw [hC]
        linarith
      have hsum : ∑ u, ∑ a, ρ.prob (a, b) * fiberLog μ ν δ u a b =
          (ρ.law fun p => p.2).prob b * ∑ u : Fin (n + 1), ∑ a, μb.prob a *
            logb 2 ((compatibleSet (aStar μ ν δ b) b u (b⁻¹ (a u))).ncard + 1) := by
        simp only [hρb, Finset.mul_sum, mul_assoc, fiberLog]
      rw [hsum]
      calc (ρ.law fun p => p.2).prob b * ∑ u : Fin (n + 1), ∑ a, μb.prob a *
            logb 2 ((compatibleSet (aStar μ ν δ b) b u (b⁻¹ (a u))).ncard + 1)
          ≤ (ρ.law fun p => p.2).prob b * (C - μb.entropy / 2) :=
            mul_le_mul_of_nonneg_left key' h.le
        _ = (ρ.law fun p => p.2).prob b * C - (ρ.law fun p => p.2).prob b * μb.entropy / 2 := by
            ring
    · rw [dite_eq_right h]
      have hq : (ρ.law fun p => p.2).prob b = 0 :=
        le_antisymm (not_lt.1 h) ((ρ.law _).nonneg b)
      rw [hq, zero_mul, zero_div, sub_zero]
      exact le_of_eq (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ => by
        rw [hzero b h a, zero_mul])
  -- Sum over the columns.
  have hre : ∑ u, ∑ ω, ρ.prob ω * fiberLog μ ν δ u ω.1 ω.2 =
      ∑ b, ∑ u, ∑ a, ρ.prob (a, b) * fiberLog μ ν δ u a b := by
    rw [Finset.sum_comm, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  calc ∑ u : Fin (n + 1), condEntropy ρ (fun p => p.2) (fun p => (p.1 u, shrink u (p.1 u) p.2))
      ≤ ∑ u, ∑ ω, ρ.prob ω * fiberLog μ ν δ u ω.1 ω.2 :=
        Finset.sum_le_sum fun u _ => condEntropy_snd_le_fiberLog μ ν δ ρ hρ u
    _ = ∑ b, ∑ u, ∑ a, ρ.prob (a, b) * fiberLog μ ν δ u a b := hre
    _ ≤ ∑ b, ((ρ.law fun p => p.2).prob b * C -
          (if h : 0 < (ρ.law fun p => p.2).prob b then
            (ρ.law fun p => p.2).prob b *
              ((ρ.cond {ω | ω.2 = b} (eventMass_fiber_pos h)).law fun p => p.1).entropy
          else 0) / 2) :=
        Finset.sum_le_sum fun b _ => hb b
    _ = C - condEntropy ρ (fun p => p.1) (fun p => p.2) / 2 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (ρ.law fun p => p.2).sum_eq_one, one_mul,
          ← Finset.sum_div, condEntropy_eq_sum_dite ρ (fun p => p.1) (fun p => p.2)]

end Rectangle

/-! ### Arithmetic of the final assembly -/

/-- The arithmetic of step 7 (combining the paper's (6)–(9)), with every quantity a real
variable: `S = ∑_u H[B | Y_u]`, `R = ∑_u H_ρ[B | Y_u]`, `HA = H_ρ[A | B]`, `H = H(μ)`,
`g = Pr(G)`, `c = Pr(Gᶜ)`, `sq = √δ`, `N = n + 1`, `L = log₂ N`, `E = E(N)`. -/
theorem lemma53_arith {N L E K g c R S HA H sq : ℝ} (hN : 1 ≤ N) (hL : 0 ≤ L) (hE : 1 ≤ E)
    (hK : 0 ≤ K) (hg0 : 0 ≤ g) (hc0 : 0 ≤ c) (hgc : g + c = 1) (hsq : 0 ≤ sq)
    (hc : c ≤ sq + N ^ 3 * sq)
    (h3 : S ≤ N * (1 + c * L) + g * R) (h5 : R ≤ N * (L + K * E) - HA / 2)
    (h6 : H ≤ 1 + c * (N * L) + g * HA) :
    S / N ≤ L - H / (2 * N) + (K + 3) * (E + sq * N ^ 3 * L) := by
  have hN0 : 0 < N := by linarith
  have P1 := mul_le_mul_of_nonneg_left h5 hg0
  have P2 : 0 ≤ (1 - g) * (N * (L + K * E)) :=
    mul_nonneg (by linarith) (mul_nonneg hN0.le (by nlinarith))
  have P3 : N * (c * L) ≤ N * ((sq + N ^ 3 * sq) * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hL) hN0.le
  have P6 : 0 ≤ (E - 1) * N := mul_nonneg (by linarith) hN0.le
  have P7 : 0 ≤ K * (sq * N ^ 3 * L) * N := by positivity
  have hN4 : N ≤ N ^ 4 := le_self_pow₀ hN (by norm_num)
  have P8 : 0 ≤ sq * L * (N ^ 4 - N) := mul_nonneg (mul_nonneg hsq hL) (by linarith)
  have hcancel : H / (2 * N) * N = H / 2 := by
    field_simp
  rw [div_le_iff₀ hN0]
  linarith

end AlmostMono

/-! ### Lemma 5.3 -/

/-- **The trivial regime** `2 √δ (n + 1)³ ≥ 1` of Lemma 5.3, for any constant `K ≥ 1`. Each
conditional entropy is at most `log₂ (n + 1)` by equation (5), and the right side is at least
`log₂ (n + 1) − log₂ (n + 1)/2 + K log₂ (n + 1)/2`, since `H(μ) ≤ log₂ (n + 1)! ≤
(n + 1) log₂ (n + 1)`. No bound on `Δ(μ ⊗ ν)` is needed. -/
theorem lemma53_trivialRegime (h5 : ShrinkFiberBound) {K : ℝ} (hK : 1 ≤ K) {n : ℕ} {δ : ℝ}
    (hbig : 1 ≤ 2 * (Real.sqrt δ * ((n : ℝ) + 1) ^ 3)) (μ ν : FinDist (Perm (Fin (n + 1)))) :
    (∑ u : Fin (n + 1), FinDist.condEntropy (μ.prod ν) (fun p => p.2)
        (fun p => (p.1 u, shrink u (p.1 u) p.2))) / ((n : ℝ) + 1) ≤
      Real.logb 2 ((n : ℝ) + 1) - μ.entropy / (2 * ((n : ℝ) + 1)) +
        K * (logLogError (n + 1) +
          Real.sqrt δ * ((n : ℝ) + 1) ^ 3 * Real.logb 2 ((n : ℝ) + 1)) := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hL : 0 ≤ logb 2 ((n : ℝ) + 1) :=
    logb_nonneg one_lt_two (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hE := AlmostMono.one_le_logLogError (n + 1)
  have hHμ := AlmostMono.entropy_le_mul_logb μ
  have hsum : ∑ u : Fin (n + 1), FinDist.condEntropy (μ.prod ν) (fun p => p.2)
      (fun p => (p.1 u, shrink u (p.1 u) p.2)) ≤ ((n : ℝ) + 1) * logb 2 ((n : ℝ) + 1) := by
    calc ∑ u : Fin (n + 1), FinDist.condEntropy (μ.prod ν) (fun p => p.2)
          (fun p => (p.1 u, shrink u (p.1 u) p.2))
        ≤ ∑ _u : Fin (n + 1), logb 2 ((n : ℝ) + 1) :=
          Finset.sum_le_sum fun u _ => AlmostMono.condEntropy_snd_le_logb h5 _ u
      _ = ((n : ℝ) + 1) * logb 2 ((n : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hlhs : (∑ u : Fin (n + 1), FinDist.condEntropy (μ.prod ν) (fun p => p.2)
      (fun p => (p.1 u, shrink u (p.1 u) p.2))) / ((n : ℝ) + 1) ≤ logb 2 ((n : ℝ) + 1) := by
    rw [div_le_iff₀ hN]
    linarith
  have hμterm : μ.entropy / (2 * ((n : ℝ) + 1)) ≤ logb 2 ((n : ℝ) + 1) / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hprod : logb 2 ((n : ℝ) + 1) / 2 ≤
      K * (Real.sqrt δ * ((n : ℝ) + 1) ^ 3 * logb 2 ((n : ℝ) + 1)) := by
    have h1 : 1 / 2 * logb 2 ((n : ℝ) + 1) ≤
        Real.sqrt δ * ((n : ℝ) + 1) ^ 3 * logb 2 ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hL
    have h2 : Real.sqrt δ * ((n : ℝ) + 1) ^ 3 * logb 2 ((n : ℝ) + 1) ≤
        K * (Real.sqrt δ * ((n : ℝ) + 1) ^ 3 * logb 2 ((n : ℝ) + 1)) :=
      le_mul_of_one_le_left (mul_nonneg (by linarith) hL) hK
    linarith
  have hKE : 0 ≤ K * logLogError (n + 1) := mul_nonneg (by linarith) (by linarith)
  have hsplit : K * (logLogError (n + 1) +
      Real.sqrt δ * ((n : ℝ) + 1) ^ 3 * Real.logb 2 ((n : ℝ) + 1)) =
        K * logLogError (n + 1) +
          K * (Real.sqrt δ * ((n : ℝ) + 1) ^ 3 * Real.logb 2 ((n : ℝ) + 1)) := mul_add _ _ _
  rw [hsplit]
  linarith

/-- **Lemma 5.3 for fixed constants.** If the weighted Lemma 4.6 holds with constant `K₄₆ ≥ 0`
and equation (5) holds, then Lemma 5.3 holds with constant `K₄₆ + 3`, for every `n ≥ 1`,
`δ ≥ 0` and `μ, ν` with `Δ(μ ⊗ ν) ≤ δ`. -/
theorem lemma53_core {K₄₆ : ℝ} (hK : 0 ≤ K₄₆) (h46 : AlmostMono.Weighted46Bound K₄₆)
    (h5 : ShrinkFiberBound) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    {μ ν : FinDist (Perm (Fin (n + 1)))} (hΔ : rejectMass μ ν ≤ δ) :
    (∑ u : Fin (n + 1), FinDist.condEntropy (μ.prod ν) (fun p => p.2)
        (fun p => (p.1 u, shrink u (p.1 u) p.2))) / ((n : ℝ) + 1) ≤
      Real.logb 2 ((n : ℝ) + 1) - μ.entropy / (2 * ((n : ℝ) + 1)) +
        (K₄₆ + 3) * (logLogError (n + 1) +
          Real.sqrt δ * ((n : ℝ) + 1) ^ 3 * Real.logb 2 ((n : ℝ) + 1)) := by
  have hbad := AlmostMono.eventMass_goodEvent_compl_le μ ν δ h5 hδ hΔ
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hN3 : 1 ≤ ((n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have hsq : Real.sqrt δ ≤ ((n : ℝ) + 1) ^ 3 * Real.sqrt δ :=
    le_mul_of_one_le_left (Real.sqrt_nonneg δ) hN3
  set G := AlmostMono.goodEvent μ ν δ with hGdef
  by_cases hG : 0 < (μ.prod ν).eventMass G
  swap
  · -- `Pr(G) = 0` forces `2 √δ (n + 1)³ ≥ 1`.
    have hc : (μ.prod ν).eventMass Gᶜ = 1 := by
      rw [eventMass_compl]
      linarith [(μ.prod ν).eventMass_nonneg G, not_lt.1 hG]
    refine lemma53_trivialRegime h5 (by linarith) ?_ μ ν
    linarith
  have hL : 0 ≤ logb 2 ((n : ℝ) + 1) := logb_nonneg one_lt_two (by linarith)
  have hρG : ∀ ω, ((μ.prod ν).cond G hG).prob ω ≠ 0 → ω ∈ G :=
    fun _ h => (μ.prod ν).mem_of_cond_prob_ne_zero hG h
  -- Step 3 (the paper's (6) and (7)): split on `G`.
  have h3 : ∀ u : Fin (n + 1),
      FinDist.condEntropy (μ.prod ν) (fun p => p.2) (fun p => (p.1 u, shrink u (p.1 u) p.2)) ≤
        1 + (μ.prod ν).eventMass Gᶜ * logb 2 ((n : ℝ) + 1) + (μ.prod ν).eventMass G *
          FinDist.condEntropy ((μ.prod ν).cond G hG) (fun p => p.2)
            (fun p => (p.1 u, shrink u (p.1 u) p.2)) :=
    fun u => AlmostMono.condEntropy_le_split_of_le _ _ _ G hG fun κ =>
      AlmostMono.condEntropy_snd_le_logb h5 κ u
  have h3sum : ∑ u : Fin (n + 1),
      FinDist.condEntropy (μ.prod ν) (fun p => p.2) (fun p => (p.1 u, shrink u (p.1 u) p.2)) ≤
        ((n : ℝ) + 1) * (1 + (μ.prod ν).eventMass Gᶜ * logb 2 ((n : ℝ) + 1)) +
          (μ.prod ν).eventMass G * ∑ u : Fin (n + 1),
            FinDist.condEntropy ((μ.prod ν).cond G hG) (fun p => p.2)
              (fun p => (p.1 u, shrink u (p.1 u) p.2)) := by
    refine (Finset.sum_le_sum fun u _ => h3 u).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring
  -- Steps 4 and 5 (the paper's (9)): inside the rectangles.
  have h45 := AlmostMono.sum_condEntropy_snd_le μ ν δ h46 hn _ hρG
  -- Step 6 (the paper's (8)): Alice's entropy, split on `G` again.
  have h6 : μ.entropy ≤ 1 + (μ.prod ν).eventMass Gᶜ * (((n : ℝ) + 1) * logb 2 ((n : ℝ) + 1)) +
      (μ.prod ν).eventMass G *
        FinDist.condEntropy ((μ.prod ν).cond G hG) (fun p => p.1) (fun p => p.2) := by
    rw [← condEntropy_prod_fst μ ν]
    exact AlmostMono.condEntropy_le_split_of_le _ _ _ G hG fun κ =>
      AlmostMono.condEntropy_fst_le κ
  have hgc : (μ.prod ν).eventMass G + (μ.prod ν).eventMass Gᶜ = 1 := by
    rw [eventMass_compl]
    ring
  -- Step 7: combine.
  exact AlmostMono.lemma53_arith (by linarith) hL (AlmostMono.one_le_logLogError (n + 1)) hK
    ((μ.prod ν).eventMass_nonneg G) ((μ.prod ν).eventMass_nonneg Gᶜ) hgc (Real.sqrt_nonneg δ)
    hbad h3sum h45 h6

/-- **Lemma 5.3 from instance-level hypotheses**, with constant `K₄₆ + 3`, where `K₄₆` is the
constant of the weighted Lemma 4.6. -/
theorem lemma53_of (h46 : Lemma46Weighted) (h5 : ShrinkFiberBound) : Lemma53 := by
  obtain ⟨K, hK, hbound⟩ := h46
  exact ⟨K + 3, by linarith, fun _ hn _ hδ _ _ hΔ => lemma53_core hK hbound h5 hn hδ hΔ⟩

/-- **Lemma 5.3 with the explicit constant `K = 7`**: `K₄₆ = 4` from `lemma46Weighted_bound`,
and equation (5) from `shrinkFiberBound`. -/
theorem lemma53_bound {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    {μ ν : FinDist (Perm (Fin (n + 1)))} (hΔ : rejectMass μ ν ≤ δ) :
    (∑ u : Fin (n + 1), FinDist.condEntropy (μ.prod ν) (fun p => p.2)
        (fun p => (p.1 u, shrink u (p.1 u) p.2))) / ((n : ℝ) + 1) ≤
      Real.logb 2 ((n : ℝ) + 1) - μ.entropy / (2 * ((n : ℝ) + 1)) +
        7 * (logLogError (n + 1) + Real.sqrt δ * ((n : ℝ) + 1) ^ 3 * Real.logb 2 ((n : ℝ) + 1)) := by
  have h := lemma53_core (K₄₆ := 4) (by norm_num)
    (fun _ hn _ _ hA _ hμ => lemma46Weighted_bound hn hA hμ) shrinkFiberBound hn hδ hΔ
  rwa [show (4 : ℝ) + 3 = 7 by norm_num] at h

/-- **Lemma 5.3**, the target statement of `RandomizedInterfaces.lean`. The constant is
`4 + 3 = 7`, since `lemma46Weighted` has `K₄₆ = 4`; `lemma53_bound` states the bound with `7`. -/
theorem lemma53 : Lemma53 :=
  lemma53_of lemma46Weighted shrinkFiberBound

end CommunicationComplexity.GraphConnectivity
