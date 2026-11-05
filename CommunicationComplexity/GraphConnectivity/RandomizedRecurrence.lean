import CommunicationComplexity.GraphConnectivity.AlmostMonoEntropy

/-!
# Lemma 5.2: the entropy recurrence for almost 1-monochromatic product distributions

This file proves the target statement `Lemma52` of `RandomizedInterfaces.lean`, Zhang's
Lemma 5.2 (`docs/nondeterministic.pdf`, printed pages 20–21 = PDF pages 22–23), from Lemma 5.3
with the same constant. It is Stage 5 of `RANDOMIZED_CONNECTIVITY_PLAN.md`. For `n ≥ 1`, `δ ≥ 0`
and distributions `μ, ν` on `Perm (Fin n)` with `Δ(μ ⊗ ν) ≤ δ`,
`H(μ ⊗ ν) ≤ S'_{n,δ} = connRecBound K δ n`.

## Main declarations

* `connRecBound_eq_add_sqrt_mul`: `S'_{n,δ} = S'_{n,0} + √δ · R_n`, where `R_n = connRecSlope K n`
  and `R_n ≥ 0` for `K ≥ 0` (`connRecSlope_nonneg`);
* `connRecBound_mono`: `S'_{n,δ}` is monotone in `δ ≥ 0`;
* `sum_mul_connRecBound_le`: the Jensen step `∑_i w_i S'_{n,δ_i} ≤ S'_{n, ∑_i w_i δ_i}` for
  probability weights `w` and `δ_i ≥ 0`;
* `lemma52_core : ConnRec.Lemma53Bound K → ConnRec.Lemma52Bound K` for `K ≥ 0`: Lemma 5.3 with
  constant `K` gives Lemma 5.2 with constant `K`;
* `lemma52_of_lemma53 : Lemma53 → Lemma52`;
* `lemma52_bound`: the bound with the explicit constant `K = 7`, from `lemma53_bound`;
* `lemma52 : Lemma52`.

Helpers, in the namespace `ConnRec`: `entropy_prod_le_vertex` (the decomposition at a fixed
vertex `u`), `condEntropy_shrinkPair_le` (inductive hypothesis and Jensen), `law_cond_shrink`
(the conditional law of the restricted pair is a product), `eventMass_mul_rejectMass_le`
(restriction preserves acceptance), `rejectMass_comm` and `entropy_prod_comm` (swapping the
factors), `entropy_prod_le_of_lemma53` (averaging over `u`), and `recurrence_arith` and
`le_connRecBound_succ` (the final arithmetic). The generic facts `prod_cond_fst`, `law_prod_map`,
`law_congr_of_support` and `sum_eventMass_fiber_inter` are about finite distributions.

## Proof outline

Induction on `n ≥ 1`. In the base case `n = 1`, `Perm (Fin 1)` has one element, so both sides
are `0`. For the step from `n` to `n + 1`, write `π = μ ⊗ ν` on pairs of permutations of
`Fin (n + 1)`, `L = log₂ (n + 1)`, and fix a vertex `u`. Put `V = A(u)`, `A' = A_{(u,V)}` and
`B' = B_{(u,V)}`, computed by `shrink u V`, which also performs the renaming of footnote 14.

1. **Change of variables.** `H(π) = H(B, (A', B'), V)`, because `V` and `A'` determine `A`
   (`shrink_injOn`). The paper uses `(A(u), A_{(u,A(u))}, B_{(u,A(u))}, β_{(u,A(u))}(B))`;
   keeping `B` itself makes the label `β` unnecessary.
2. **Chain rule and coarsening.**
   `H(π) = H(V) + H[(A', B') | V] + H[B | (A', B'), V] ≤ L + H[(A', B') | V] + H[B | V, B']`,
   and `H[B | V, B']` is the summand of Lemma 5.3.
3. **Conditional laws.** `H[(A', B') | V] = ∑_v P(V = v) H(μ_v ⊗ ν_v)`, the sum running over
   the values `v` of positive probability, with `μ_v = (μ | A(u) = v).law (shrink u v)` and
   `ν_v = ν.law (shrink u v)`. The conditional law is a product because `V` depends only on `A`
   (the paper: `A_{(u,v)}` and `B_{(u,v)}` remain independent conditioned on `A(u) = v`).
4. **Inductive hypothesis**, with `δ_v = Δ(μ_v ⊗ ν_v)`: `H(μ_v ⊗ ν_v) ≤ S'_{n,δ_v}`.
5. **Restriction preserves acceptance.** If `a u = v` and `BConn` accepts `(a, b)`, it accepts
   `(a_{(u,v)}, b_{(u,v)})` (`shrink_inv_mul_shrink`, `IsFullCycle.spliceOut`). Hence
   `P(V = v) δ_v ≤ π{V = v, rejected}`, and summing over `v` gives the paper's
   `E_v δ_{(u,v)} ≤ Δ(π) ≤ δ`.
6. **Jensen and monotonicity.** `E_v S'_{n,δ_v} ≤ S'_{n,E_v δ_v} ≤ S'_{n,δ}`.
7. **Lemma 5.3.** Steps 1–6 give `H(π) ≤ L + S'_{n,δ} + H[B | A(u), B_{(u,A(u))}]` for every
   `u`. Averaging over `u` and applying Lemma 5.3 gives
   `H(π) ≤ 2L + S'_{n,δ} − H(μ)/(2(n+1)) + K (E(n+1) + √δ (n+1)³ L)`.
8. **Rearranging.** If `H(μ) ≥ H(ν)`, then `H(μ) ≥ H(π)/2`, so
   `(1 + 1/(4(n+1))) H(π) ≤ S'_{n,δ} + 2L + K (E(n+1) + √δ (n+1)³ L)`, which says
   `H(π) ≤ S'_{n+1,δ}` by the definition of `connRecBound`. Otherwise swap the factors:
   `Δ(ν ⊗ μ) = Δ(μ ⊗ ν)`, because `b⁻¹ a` is a full cycle iff `a⁻¹ b = (b⁻¹ a)⁻¹` is, and
   `H(ν ⊗ μ) = H(μ ⊗ ν)`.

**No maximum** (plan §2, departure 2). The paper fixes a product distribution `Q` attaining
`S_{n,δ}`, the largest entropy with `Pr_Q(bConn = 0) ≤ δ`, and assumes `H(A) ≥ S_{n,δ}/2`
without loss of generality. Here the induction is on the statement that every `μ ⊗ ν` with
`Δ(μ ⊗ ν) ≤ δ` has entropy at most `S'_{n,δ}`, for all `δ ≥ 0` at once, so no maximum is
formed. The assumption on `H(A)` becomes `H(μ) ≥ H(ν)`, arranged by swapping the factors, and the
inductive hypothesis is applied directly to each `μ_v ⊗ ν_v` with its own `δ_v`.

**Footnote 15** (plan §2, departure 3). The Jensen step needs `S'_{n,δ}` to be concave and
nondecreasing in `δ`. Induction on the definition gives `S'_{n,δ} = S'_{n,0} + √δ · R_n` with
`R_n ≥ 0` for `K ≥ 0`. So concavity is Jensen's inequality for `√`
(`sum_mul_sqrt_le_sqrt_sum_mul`), and monotonicity is that of `√` on `[0, ∞)`.

Every division in this file is by a quantity proved positive, conditioning is only on events of
positive mass, and `√` is compared or averaged only at nonnegative arguments.
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv Real FinDist

/-! ### The shape of `S'_{n,δ}` (footnote 15) -/

/-- The coefficient `R_n` of `√δ` in `S'_{n,δ}`: `R_0 = R_1 = 0` and, for `n ≥ 2`,
`(1 + 1/(4n)) R_n = R_{n-1} + K n³ log₂ n`. -/
noncomputable def connRecSlope (K : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    (connRecSlope K (n + 1) + K * (((n : ℝ) + 2) ^ 3 * Real.logb 2 ((n : ℝ) + 2))) /
      (1 + 1 / (4 * ((n : ℝ) + 2)))

/-- The defining equation of `R_{n+2}`. -/
theorem connRecSlope_add_two (K : ℝ) (n : ℕ) :
    connRecSlope K (n + 2) =
      (connRecSlope K (n + 1) + K * (((n : ℝ) + 2) ^ 3 * Real.logb 2 ((n : ℝ) + 2))) /
        (1 + 1 / (4 * ((n : ℝ) + 2))) :=
  rfl

/-- `R_n ≥ 0` for `K ≥ 0`. -/
theorem connRecSlope_nonneg {K : ℝ} (hK : 0 ≤ K) : ∀ n : ℕ, 0 ≤ connRecSlope K n
  | 0 => le_rfl
  | 1 => le_rfl
  | n + 2 => by
    rw [connRecSlope_add_two]
    have hL : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
      Real.logb_nonneg one_lt_two (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have := connRecSlope_nonneg hK (n + 1)
    positivity

/-- **`S'` is affine in `√δ`.** `S'_{n,δ} = S'_{n,0} + √δ · R_n`. The identity is structural:
it holds for every real `δ` and does not depend on the value of `√δ`. -/
theorem connRecBound_eq_add_sqrt_mul (K δ : ℝ) :
    ∀ n : ℕ, connRecBound K δ n = connRecBound K 0 n + Real.sqrt δ * connRecSlope K n
  | 0 => by rw [connRecBound_zero, connRecBound_zero, connRecSlope, mul_zero, add_zero]
  | 1 => by rw [connRecBound_one, connRecBound_one, connRecSlope, mul_zero, add_zero]
  | n + 2 => by
    rw [connRecBound_add_two, connRecBound_add_two, connRecSlope_add_two,
      connRecBound_eq_add_sqrt_mul K δ (n + 1), Real.sqrt_zero]
    ring

/-- `S'_{n,δ}` is monotone in `δ ≥ 0` for `K ≥ 0`. -/
theorem connRecBound_mono {K : ℝ} (hK : 0 ≤ K) {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδδ' : δ ≤ δ') (n : ℕ) :
    connRecBound K δ n ≤ connRecBound K δ' n := by
  rw [connRecBound_eq_add_sqrt_mul K δ, connRecBound_eq_add_sqrt_mul K δ']
  have hsq : Real.sqrt δ ≤ Real.sqrt δ' := (Real.sqrt_le_sqrt_iff (hδ.trans hδδ')).2 hδδ'
  have := mul_le_mul_of_nonneg_right hsq (connRecSlope_nonneg hK n)
  linarith

/-- The Jensen step (footnote 15): `S'` is affine in `√δ` with a nonnegative coefficient. For
probability weights `w` on `s` and `δ_i ≥ 0`, `∑_i w_i S'_{n,δ_i} ≤ S'_{n, ∑_i w_i δ_i}`. -/
theorem sum_mul_connRecBound_le {K : ℝ} (hK : 0 ≤ K) {ι : Type*} (s : Finset ι) (w δ : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hδ : ∀ i ∈ s, 0 ≤ δ i) (n : ℕ) :
    ∑ i ∈ s, w i * connRecBound K (δ i) n ≤ connRecBound K (∑ i ∈ s, w i * δ i) n := by
  have hJ := sum_mul_sqrt_le_sqrt_sum_mul s w δ hw hsum hδ
  have hR := connRecSlope_nonneg hK n
  have h1 : ∀ i ∈ s, w i * connRecBound K (δ i) n =
      w i * connRecBound K 0 n + w i * Real.sqrt (δ i) * connRecSlope K n := fun i _ => by
    rw [connRecBound_eq_add_sqrt_mul K (δ i) n]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum,
    one_mul, connRecBound_eq_add_sqrt_mul K (∑ i ∈ s, w i * δ i) n]
  have := mul_le_mul_of_nonneg_right hJ hR
  linarith

/-! ### Generic facts about product distributions -/

namespace ConnRec

section Generic

variable {Ω α β γ γ' : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype γ']

/-- Random variables that agree on the support have the same law. -/
theorem law_congr_of_support [DecidableEq γ] (κ : FinDist Ω) {X X' : Ω → γ}
    (h : ∀ ω, κ.prob ω ≠ 0 → X ω = X' ω) : κ.law X = κ.law X' := by
  refine ext (funext fun c => ?_)
  rw [law_prob, law_prob]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : κ.prob ω = 0
  · simp [hω]
  · rw [h ω hω]

/-- `(μ ⊗ ν){A ∈ E} = μ(E)`. -/
theorem eventMass_prod_fst (μ : FinDist α) (ν : FinDist β) (E : Set α) :
    (μ.prod ν).eventMass {p | p.1 ∈ E} = μ.eventMass E := by
  rw [AlmostMono.eventMass_prod_eq_sum]
  change ∑ b, ν.prob b * μ.eventMass E = μ.eventMass E
  rw [← Finset.sum_mul, ν.sum_eq_one, one_mul]

/-- **Independence.** Conditioning `μ ⊗ ν` on an event of the first coordinate gives
`(μ | E) ⊗ ν`. -/
theorem prod_cond_fst (μ : FinDist α) (ν : FinDist β) {E : Set α} (hE : 0 < μ.eventMass E)
    (hπ : 0 < (μ.prod ν).eventMass {p | p.1 ∈ E}) :
    (μ.prod ν).cond {p | p.1 ∈ E} hπ = (μ.cond E hE).prod ν := by
  refine ext (funext fun p => ?_)
  rw [cond_prob, prod_prob, cond_prob, eventMass_prod_fst]
  by_cases hp : p.1 ∈ E
  · rw [Set.indicator_of_mem (show p ∈ {p : α × β | p.1 ∈ E} from hp), Set.indicator_of_mem hp,
      prod_prob]
    ring
  · rw [Set.indicator_of_notMem (show p ∉ {p : α × β | p.1 ∈ E} from hp),
      Set.indicator_of_notMem hp, zero_div, zero_mul]

/-- The law of `(f A, g B)` under `μ ⊗ ν` is `law f ⊗ law g`. -/
theorem law_prod_map [DecidableEq γ] [DecidableEq γ'] (μ : FinDist α) (ν : FinDist β)
    (f : α → γ) (g : β → γ') :
    (μ.prod ν).law (fun p => (f p.1, g p.2)) = (μ.law f).prod (ν.law g) := by
  refine ext (funext fun q => ?_)
  rw [law_prob, prod_prob, law_prob, law_prob, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [prod_prob]
  by_cases h1 : f a = q.1 <;> by_cases h2 : g b = q.2 <;> simp [h1, h2, Prod.ext_iff]

/-- The events `{Y = y} ∩ S` partition `S`. -/
theorem sum_eventMass_fiber_inter (κ : FinDist Ω) (Y : Ω → γ) (S : Set Ω) :
    ∑ y, κ.eventMass ({ω | Y ω = y} ∩ S) = κ.eventMass S := by
  unfold FinDist.eventMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (Y ω)]
  · by_cases hS : ω ∈ S
    · rw [Set.indicator_of_mem (show ω ∈ {ω' | Y ω' = Y ω} ∩ S from ⟨rfl, hS⟩),
        Set.indicator_of_mem hS]
    · rw [Set.indicator_of_notMem (fun h => hS h.2), Set.indicator_of_notMem hS]
  · intro y _ hy
    exact Set.indicator_of_notMem (fun h => hy h.1.symm) _
  · intro h
    exact absurd (Finset.mem_univ _) h

end Generic

/-! ### Restriction, rejection and swapping -/

section Perm

variable {n : ℕ}

/-- `BConn` is symmetric: `b⁻¹ a` is a full cycle iff `a⁻¹ b = (b⁻¹ a)⁻¹` is. -/
theorem bconn_value_comm {m : ℕ} (a b : Perm (Fin m)) :
    (BConn m).value b a = (BConn m).value a b := by
  rw [Bool.eq_iff_iff, bconn_value_eq_true_iff, bconn_value_eq_true_iff,
    show a⁻¹ * b = (b⁻¹ * a)⁻¹ by group, isFullCycle_inv_iff]

/-- `Δ(ν ⊗ μ) = Δ(μ ⊗ ν)`. -/
theorem rejectMass_comm {m : ℕ} (μ ν : FinDist (Perm (Fin m))) :
    rejectMass ν μ = rejectMass μ ν := by
  unfold rejectMass FinDist.eventMass
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
  have hc := bconn_value_comm p.2 p.1
  by_cases hp : (BConn m).value p.1 p.2 = false
  · rw [Set.indicator_of_mem (show p ∈ {p : Perm (Fin m) × Perm (Fin m) |
        (BConn m).value p.1 p.2 = false} from hp),
      Set.indicator_of_mem (show (Equiv.prodComm _ _) p ∈ {p : Perm (Fin m) × Perm (Fin m) |
        (BConn m).value p.1 p.2 = false} from (hc.symm.trans hp : (BConn m).value p.2 p.1 = false)),
      prod_prob, prod_prob,
      Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mul_comm]
  · rw [Set.indicator_of_notMem (show p ∉ {p : Perm (Fin m) × Perm (Fin m) |
        (BConn m).value p.1 p.2 = false} from hp),
      Set.indicator_of_notMem (show (Equiv.prodComm _ _) p ∉ {p : Perm (Fin m) × Perm (Fin m) |
        (BConn m).value p.1 p.2 = false} from fun h' => hp (hc.trans h'))]

/-- `H(ν ⊗ μ) = H(μ ⊗ ν)`. -/
theorem entropy_prod_comm {m : ℕ} (μ ν : FinDist (Perm (Fin m))) :
    (ν.prod μ).entropy = (μ.prod ν).entropy := by
  rw [entropy_prod, entropy_prod, add_comm]

/-- **Restriction preserves acceptance.** If `a u = v` and `BConn (n + 1)` accepts `(a, b)`, then
`BConn n` accepts `(a_{(u,v)}, b_{(u,v)})`. This is the argument of `isMonoRect_shrink`. -/
theorem bconn_shrink_eq_true {u v : Fin (n + 1)} {a b : Perm (Fin (n + 1))} (hau : a u = v)
    (h : (BConn (n + 1)).value a b = true) :
    (BConn n).value (shrink u v a) (shrink u v b) = true := by
  rw [bconn_value_eq_true_iff] at h ⊢
  rw [shrink_inv_mul_shrink b hau]
  exact (h.spliceOut u).permCongr _

/-- Hence, given `a u = v`, a rejected shrunk pair comes from a rejected pair. -/
theorem bconn_eq_false_of_shrink {u v : Fin (n + 1)} {a b : Perm (Fin (n + 1))} (hau : a u = v)
    (h : (BConn n).value (shrink u v a) (shrink u v b) = false) :
    (BConn (n + 1)).value a b = false := by
  cases hab : (BConn (n + 1)).value a b
  · rfl
  · rw [bconn_shrink_eq_true hau hab] at h
    exact absurd h (by decide)

/-- `P(A(u) = v)` under `μ ⊗ ν` is `μ{a | a u = v}`. -/
theorem law_prod_apply_prob (μ ν : FinDist (Perm (Fin (n + 1)))) (u v : Fin (n + 1)) :
    ((μ.prod ν).law fun p => p.1 u).prob v = μ.eventMass {a | a u = v} := by
  rw [← eventMass_fiber]
  exact eventMass_prod_fst μ ν {a | a u = v}

/-- `μ_v`: the law of the restriction `A_{(u,v)}` given `A(u) = v`. -/
noncomputable def condShrink (μ : FinDist (Perm (Fin (n + 1)))) (u v : Fin (n + 1))
    (h : 0 < μ.eventMass {a | a u = v}) : FinDist (Perm (Fin n)) :=
  (μ.cond {a | a u = v} h).law (shrink u v)

/-- **The conditional law is a product.** Given `A(u) = v`, the pair
`(A_{(u,A(u))}, B_{(u,A(u))})` has law `μ_v ⊗ ν_v`, where `ν_v` is the law of `B_{(u,v)}`. On
the event, `shrink u (A u) = shrink u v`; and `A(u)` depends only on `A`, so the conditioned
product is `(μ | A(u) = v) ⊗ ν`. -/
theorem law_cond_shrink (μ ν : FinDist (Perm (Fin (n + 1)))) (u v : Fin (n + 1))
    (hv : 0 < (μ.prod ν).eventMass {p | p.1 u = v}) (h : 0 < μ.eventMass {a | a u = v}) :
    ((μ.prod ν).cond {p | p.1 u = v} hv).law
        (fun p => (shrink u (p.1 u) p.1, shrink u (p.1 u) p.2)) =
      (condShrink μ u v h).prod (ν.law (shrink u v)) := by
  rw [law_congr_of_support _ (X' := fun p => (shrink u v p.1, shrink u v p.2)) fun p hp => by
    rw [show p.1 u = v from mem_of_cond_prob_ne_zero _ hv hp]]
  rw [show (μ.prod ν).cond {p | p.1 u = v} hv = (μ.cond {a | a u = v} h).prod ν from
    prod_cond_fst μ ν h hv]
  exact law_prod_map _ _ _ _

/-- **The paper's `E_v δ_{(u,v)} ≤ δ`, one value at a time.**
`P(A(u) = v) · Δ(μ_v ⊗ ν_v) ≤ (μ ⊗ ν){A(u) = v, rejected}`, because restriction preserves
acceptance. -/
theorem eventMass_mul_rejectMass_le (μ ν : FinDist (Perm (Fin (n + 1)))) (u v : Fin (n + 1))
    (h : 0 < μ.eventMass {a | a u = v}) :
    μ.eventMass {a | a u = v} * rejectMass (condShrink μ u v h) (ν.law (shrink u v)) ≤
      (μ.prod ν).eventMass
        ({p | p.1 u = v} ∩ {p | (BConn (n + 1)).value p.1 p.2 = false}) := by
  have hv : 0 < (μ.prod ν).eventMass {p | p.1 ∈ {a | a u = v}} := by
    rwa [eventMass_prod_fst]
  rw [rejectMass, condShrink, ← law_prod_map, ← prod_cond_fst μ ν h hv, eventMass_law,
    ← eventMass_prod_fst μ ν {a | a u = v}, mul_comm, eventMass_cond_mul]
  exact eventMass_mono _ fun p hp => ⟨hp.2, bconn_eq_false_of_shrink hp.2 hp.1⟩

end Perm

/-! ### The decomposition at a fixed vertex -/

section Vertex

variable {n : ℕ}

/-- **Inductive hypothesis and Jensen.** If every product distribution on `Perm (Fin n)` with
`Δ ≤ δ'` has entropy at most `S'_{n,δ'}`, then under `μ ⊗ ν` on `Perm (Fin (n + 1))`, with
`Δ(μ ⊗ ν) ≤ δ`, `H[(A_{(u,A(u))}, B_{(u,A(u))}) | A(u)] ≤ S'_{n,δ}`. -/
theorem condEntropy_shrinkPair_le {K : ℝ} (hK : 0 ≤ K)
    (ih : ∀ δ' : ℝ, 0 ≤ δ' → ∀ μ' ν' : FinDist (Perm (Fin n)), rejectMass μ' ν' ≤ δ' →
      (μ'.prod ν').entropy ≤ connRecBound K δ' n)
    {δ : ℝ} (μ ν : FinDist (Perm (Fin (n + 1)))) (hΔ : rejectMass μ ν ≤ δ) (u : Fin (n + 1)) :
    condEntropy (μ.prod ν) (fun p => (shrink u (p.1 u) p.1, shrink u (p.1 u) p.2))
      (fun p => p.1 u) ≤ connRecBound K δ n := by
  set P : Fin (n + 1) → ℝ := fun v => ((μ.prod ν).law fun p => p.1 u).prob v
  set T := Finset.univ.filter fun v => 0 < P v
  have hpos : ∀ y : {v // v ∈ T}, 0 < μ.eventMass {a | a u = y.1} := fun y => by
    rw [← law_prod_apply_prob μ ν u y.1]
    exact (Finset.mem_filter.1 y.2).2
  -- `r_v = Δ(μ_v ⊗ ν_v)`.
  set r : {v // v ∈ T} → ℝ := fun y =>
    rejectMass (condShrink μ u y.1 (hpos y)) (ν.law (shrink u y.1))
  have hr0 : ∀ y ∈ T.attach, 0 ≤ r y := fun y _ => eventMass_nonneg _ _
  -- The weights `P(A(u) = v)` over the values of positive probability sum to one.
  have hsum : ∑ y ∈ T.attach, P y.1 = 1 := by
    have h := sum_attach_filter_pos_mul P (fun _ => (1 : ℝ)) fun v => FinDist.nonneg _ v
    simp only [mul_one] at h
    rw [h]
    exact FinDist.sum_eq_one _
  -- `∑_v P(A(u) = v) r_v ≤ Δ(μ ⊗ ν) ≤ δ`.
  have hrsum : ∑ y ∈ T.attach, P y.1 * r y ≤ δ := by
    calc ∑ y ∈ T.attach, P y.1 * r y
        ≤ ∑ y ∈ T.attach, (μ.prod ν).eventMass
            ({p | p.1 u = y.1} ∩ {p | (BConn (n + 1)).value p.1 p.2 = false}) :=
          Finset.sum_le_sum fun y _ => by
            show ((μ.prod ν).law fun p => p.1 u).prob y.1 * r y ≤ _
            rw [law_prod_apply_prob]
            exact eventMass_mul_rejectMass_le μ ν u y.1 (hpos y)
      _ = ∑ v ∈ T, (μ.prod ν).eventMass
            ({p | p.1 u = v} ∩ {p | (BConn (n + 1)).value p.1 p.2 = false}) :=
          Finset.sum_attach T fun v => (μ.prod ν).eventMass
            ({p | p.1 u = v} ∩ {p | (BConn (n + 1)).value p.1 p.2 = false})
      _ ≤ ∑ v, (μ.prod ν).eventMass
            ({p | p.1 u = v} ∩ {p | (BConn (n + 1)).value p.1 p.2 = false}) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun v _ _ => eventMass_nonneg _ _
      _ = rejectMass μ ν := sum_eventMass_fiber_inter (μ.prod ν) (fun p => p.1 u) _
      _ ≤ δ := hΔ
  rw [condEntropy_eq_sum_cond]
  calc ∑ y ∈ T.attach, P y.1 * (((μ.prod ν).cond {ω | ω.1 u = y.1}
          (eventMass_fiber_pos (Finset.mem_filter.1 y.2).2)).law
            (fun p => (shrink u (p.1 u) p.1, shrink u (p.1 u) p.2))).entropy
      ≤ ∑ y ∈ T.attach, P y.1 * connRecBound K (r y) n := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (FinDist.nonneg _ _)
        rw [law_cond_shrink μ ν u y.1 _ (hpos y)]
        exact ih _ (eventMass_nonneg _ _) _ _ le_rfl
    _ ≤ connRecBound K (∑ y ∈ T.attach, P y.1 * r y) n :=
        sum_mul_connRecBound_le hK T.attach (fun y => P y.1) r
          (fun y _ => FinDist.nonneg _ _) hsum hr0 n
    _ ≤ connRecBound K δ n :=
        connRecBound_mono hK (Finset.sum_nonneg fun y hy => mul_nonneg (FinDist.nonneg _ _)
          (hr0 y hy)) hrsum n

/-- **The decomposition at a fixed vertex `u`** (the displayed chain in the proof of Lemma 5.2).
Under the hypothesis of `condEntropy_shrinkPair_le`,
`H(μ ⊗ ν) ≤ log₂ (n + 1) + S'_{n,δ} + H[B | A(u), B_{(u,A(u))}]`. -/
theorem entropy_prod_le_vertex {K : ℝ} (hK : 0 ≤ K)
    (ih : ∀ δ' : ℝ, 0 ≤ δ' → ∀ μ' ν' : FinDist (Perm (Fin n)), rejectMass μ' ν' ≤ δ' →
      (μ'.prod ν').entropy ≤ connRecBound K δ' n)
    {δ : ℝ} (μ ν : FinDist (Perm (Fin (n + 1)))) (hΔ : rejectMass μ ν ≤ δ) (u : Fin (n + 1)) :
    (μ.prod ν).entropy ≤ Real.logb 2 ((n : ℝ) + 1) + connRecBound K δ n +
      condEntropy (μ.prod ν) (fun p => p.2) (fun p => (p.1 u, shrink u (p.1 u) p.2)) := by
  -- `(A, B)` is equivalent to `(B, ((A_{(u,A(u))}, B_{(u,A(u))}), A(u)))`: the value `A(u)` and
  -- the restriction determine `A` (`shrink_injOn`).
  have hinj : Function.Injective fun p : Perm (Fin (n + 1)) × Perm (Fin (n + 1)) =>
      (p.2, ((shrink u (p.1 u) p.1, shrink u (p.1 u) p.2), p.1 u)) := by
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨h2, ⟨h1, -⟩, hu⟩ := hpq
    refine Prod.ext ?_ h2
    rw [hu] at h1
    exact shrink_injOn u (q.1 u) hu rfl h1
  have h0 : (μ.prod ν).entropy = ((μ.prod ν).law fun p =>
      (p.2, ((shrink u (p.1 u) p.1, shrink u (p.1 u) p.2), p.1 u))).entropy := by
    have h := entropy_law_comp_of_injective (μ.prod ν) id hinj
    rw [law_id] at h
    exact h.symm
  -- Chain rule: `H(A, B) = H((A', B'), A(u)) + H[B | (A', B'), A(u)]`.
  have h1 : ((μ.prod ν).law fun p =>
      (p.2, ((shrink u (p.1 u) p.1, shrink u (p.1 u) p.2), p.1 u))).entropy =
      ((μ.prod ν).law fun p => ((shrink u (p.1 u) p.1, shrink u (p.1 u) p.2), p.1 u)).entropy +
        condEntropy (μ.prod ν) (fun p => p.2)
          (fun p => ((shrink u (p.1 u) p.1, shrink u (p.1 u) p.2), p.1 u)) :=
    chain_rule (μ.prod ν) (fun p => p.2)
      (fun p => ((shrink u (p.1 u) p.1, shrink u (p.1 u) p.2), p.1 u))
  -- Chain rule: `H((A', B'), A(u)) = H(A(u)) + H[(A', B') | A(u)]`.
  have h2 : ((μ.prod ν).law fun p =>
      ((shrink u (p.1 u) p.1, shrink u (p.1 u) p.2), p.1 u)).entropy =
      ((μ.prod ν).law fun p => p.1 u).entropy +
        condEntropy (μ.prod ν) (fun p => (shrink u (p.1 u) p.1, shrink u (p.1 u) p.2))
          (fun p => p.1 u) :=
    chain_rule (μ.prod ν) (fun p => (shrink u (p.1 u) p.1, shrink u (p.1 u) p.2)) (fun p => p.1 u)
  -- Coarsening: forget `A'` in the conditioning.
  have h3 : condEntropy (μ.prod ν) (fun p => p.2)
      (fun p => ((shrink u (p.1 u) p.1, shrink u (p.1 u) p.2), p.1 u)) ≤
      condEntropy (μ.prod ν) (fun p => p.2) (fun p => (p.1 u, shrink u (p.1 u) p.2)) :=
    condEntropy_le_condEntropy_comp (μ.prod ν) (fun p => p.2)
      (fun p => ((shrink u (p.1 u) p.1, shrink u (p.1 u) p.2), p.1 u)) fun q => (q.2, q.1.2)
  -- `H(A(u)) ≤ log₂ (n + 1)`.
  have h4 : ((μ.prod ν).law fun p => p.1 u).entropy ≤ Real.logb 2 ((n : ℝ) + 1) := by
    have h := ((μ.prod ν).law fun p => p.1 u).entropy_le_logb_card (s := Finset.univ)
      fun _ _ => Finset.mem_univ _
    rwa [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
  have h5 := condEntropy_shrinkPair_le hK ih μ ν hΔ u
  linarith

end Vertex

/-! ### Lemma 5.3 for a fixed constant, and the arithmetic of the recurrence -/

/-- The body of `Lemma53` for a fixed constant `K`. -/
def Lemma53Bound (K : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 ≤ δ →
    ∀ μ ν : FinDist (Perm (Fin (n + 1))), rejectMass μ ν ≤ δ →
      (∑ u : Fin (n + 1), FinDist.condEntropy (μ.prod ν) (fun p => p.2)
          (fun p => (p.1 u, shrink u (p.1 u) p.2))) / ((n : ℝ) + 1) ≤
        Real.logb 2 ((n : ℝ) + 1) - μ.entropy / (2 * ((n : ℝ) + 1)) +
          K * (logLogError (n + 1) +
            Real.sqrt δ * ((n : ℝ) + 1) ^ 3 * Real.logb 2 ((n : ℝ) + 1))

/-- The body of `Lemma52` for a fixed constant `K`. -/
def Lemma52Bound (K : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 ≤ δ →
    ∀ μ ν : FinDist (Perm (Fin n)), rejectMass μ ν ≤ δ →
      (μ.prod ν).entropy ≤ connRecBound K δ n

/-- `Lemma53` is `Lemma53Bound K` for some `K ≥ 0`, by definition. -/
theorem lemma53_iff_exists : Lemma53 ↔ ∃ K : ℝ, 0 ≤ K ∧ Lemma53Bound K :=
  Iff.rfl

/-- `Lemma52` is `Lemma52Bound K` for some `K ≥ 0`, by definition. -/
theorem lemma52_iff_exists : Lemma52 ↔ ∃ K : ℝ, 0 ≤ K ∧ Lemma52Bound K :=
  Iff.rfl

/-- **Averaging over `u` and inserting Lemma 5.3.** Under the hypothesis of
`condEntropy_shrinkPair_le` at level `n ≥ 1`, and Lemma 5.3 with constant `K`,
`H(μ ⊗ ν) ≤ 2 log₂ (n+1) + S'_{n,δ} − H(μ)/(2(n+1)) + K (E(n+1) + √δ (n+1)³ log₂ (n+1))`. -/
theorem entropy_prod_le_of_lemma53 {K : ℝ} (hK : 0 ≤ K) (h53 : Lemma53Bound K) {n : ℕ}
    (hn : 1 ≤ n)
    (ih : ∀ δ' : ℝ, 0 ≤ δ' → ∀ μ' ν' : FinDist (Perm (Fin n)), rejectMass μ' ν' ≤ δ' →
      (μ'.prod ν').entropy ≤ connRecBound K δ' n)
    {δ : ℝ} (hδ : 0 ≤ δ) (μ ν : FinDist (Perm (Fin (n + 1)))) (hΔ : rejectMass μ ν ≤ δ) :
    (μ.prod ν).entropy ≤ 2 * Real.logb 2 ((n : ℝ) + 1) + connRecBound K δ n -
      μ.entropy / (2 * ((n : ℝ) + 1)) +
        K * (logLogError (n + 1) +
          Real.sqrt δ * ((n : ℝ) + 1) ^ 3 * Real.logb 2 ((n : ℝ) + 1)) := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h53' := (div_le_iff₀ hN).1 (h53 n hn δ hδ μ ν hΔ)
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset (Fin (n + 1)))) =>
    entropy_prod_le_vertex hK ih μ ν hΔ u
  rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hsum
  push_cast at hsum
  have hmul : ((n : ℝ) + 1) * (μ.prod ν).entropy ≤ ((n : ℝ) + 1) *
      (2 * Real.logb 2 ((n : ℝ) + 1) + connRecBound K δ n - μ.entropy / (2 * ((n : ℝ) + 1)) +
        K * (logLogError (n + 1) +
          Real.sqrt δ * ((n : ℝ) + 1) ^ 3 * Real.logb 2 ((n : ℝ) + 1))) := by
    linarith
  exact le_of_mul_le_mul_left hmul hN

/-- **Rearranging** (the last display of the proof of Lemma 5.2). If `H ≤ 2 H_A` and
`H ≤ 2L + S − H_A/(2N) + T`, then `(1 + 1/(4N)) H ≤ S + 2L + T`. -/
theorem recurrence_arith {N H HA S L T : ℝ} (hN : 0 < N) (hhalf : H ≤ 2 * HA)
    (h : H ≤ 2 * L + S - HA / (2 * N) + T) :
    (1 + 1 / (4 * N)) * H ≤ S + 2 * L + T := by
  have h1 : H / (4 * N) ≤ HA / (2 * N) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : (1 + 1 / (4 * N)) * H = H + H / (4 * N) := by
    ring
  rw [h2]
  linarith

/-- **Solving the recurrence for one step.** For `n ≥ 1`, if
`(1 + 1/(4(n+1))) x ≤ S'_{n,δ} + 2 log₂ (n+1) + K (E(n+1) + √δ (n+1)³ log₂ (n+1))`, then
`x ≤ S'_{n+1,δ}` (`connRecBound_add_two` at index `n + 1 = m + 2`). -/
theorem le_connRecBound_succ {K δ x : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (h : (1 + 1 / (4 * ((n : ℝ) + 1))) * x ≤ connRecBound K δ n + 2 * Real.logb 2 ((n : ℝ) + 1) +
      K * (logLogError (n + 1) + Real.sqrt δ * ((n : ℝ) + 1) ^ 3 * Real.logb 2 ((n : ℝ) + 1))) :
    x ≤ connRecBound K δ (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hc : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by
    push_cast
    ring
  rw [hc] at h
  rw [connRecBound_add_two, le_div_iff₀ (by positivity), mul_comm]
  exact h

end ConnRec

open ConnRec

/-! ### Lemma 5.2 -/

/-- **Lemma 5.2 for a fixed constant.** If Lemma 5.3 holds with constant `K ≥ 0`, then for every
`n ≥ 1`, `δ ≥ 0` and distributions `μ, ν` on `Perm (Fin n)` with `Δ(μ ⊗ ν) ≤ δ`,
`H(μ ⊗ ν) ≤ S'_{n,δ} = connRecBound K δ n`. -/
theorem lemma52_core {K : ℝ} (hK : 0 ≤ K) (h53 : Lemma53Bound K) : Lemma52Bound K := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    -- `Perm (Fin 1)` has one element, so every distribution on its square has entropy `0`.
    intro δ _ μ ν _
    have h := (μ.prod ν).entropy_le_logb_card (s := Finset.univ) fun _ _ => Finset.mem_univ _
    rwa [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
      Nat.factorial_one, Nat.mul_one, Nat.cast_one, Real.logb_one, ← connRecBound_one K δ] at h
  | succ n hn ih =>
    intro δ hδ μ ν hΔ
    -- The step for a pair whose first factor has the larger entropy.
    have hstep : ∀ μ' ν' : FinDist (Perm (Fin (n + 1))), rejectMass μ' ν' ≤ δ →
        ν'.entropy ≤ μ'.entropy → (μ'.prod ν').entropy ≤ connRecBound K δ (n + 1) := by
      intro μ' ν' hΔ' hle
      refine le_connRecBound_succ hn (recurrence_arith (by positivity) ?_
        (entropy_prod_le_of_lemma53 hK h53 hn ih hδ μ' ν' hΔ'))
      rw [entropy_prod]
      linarith
    -- Swap the factors if necessary (plan §2, departure 2).
    rcases le_total ν.entropy μ.entropy with hle | hle
    · exact hstep μ ν hΔ hle
    · rw [← entropy_prod_comm]
      exact hstep ν μ (by rwa [rejectMass_comm]) hle

/-- **Lemma 5.2 from Lemma 5.3**, with the same constant. -/
theorem lemma52_of_lemma53 (h : Lemma53) : Lemma52 := by
  obtain ⟨K, hK, h53⟩ := h
  exact ⟨K, hK, lemma52_core hK h53⟩

/-- **Lemma 5.2 with the explicit constant `K = 7`**, from `lemma53_bound`. -/
theorem lemma52_bound {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    {μ ν : FinDist (Perm (Fin n))} (hΔ : rejectMass μ ν ≤ δ) :
    (μ.prod ν).entropy ≤ connRecBound 7 δ n :=
  lemma52_core (by norm_num) (fun _ hn _ hδ _ _ hΔ => lemma53_bound hn hδ hΔ) n hn δ hδ μ ν hΔ

/-- **Lemma 5.2**, the target statement of `RandomizedInterfaces.lean`. The constant is that of
`lemma53`, `4 + 3 = 7`; `lemma52_bound` states the bound with `7`. -/
theorem lemma52 : Lemma52 :=
  lemma52_of_lemma53 lemma53

end CommunicationComplexity.GraphConnectivity
