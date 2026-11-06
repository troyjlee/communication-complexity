import CommunicationComplexity.Probability.FiberConditioning
import CommunicationComplexity.Probability.MutualInformation

/-!
# Entropy on the fibers of a history

Generic tools for Section 7.2 of `docs/nondeterministic.pdf` (Stage 4 of
`BOUNDED_ROUNDS_PLAN.md`), stated for any finite uniform probability space and any history
`H : Ω → ι`. The values of a history (transcripts, lists of virtual messages) need not form a
finite type, so conditional entropies are taken given the fiber of the history instead.

* `fiberSet H ω`: the fiber `{H = H ω}` as a finset of outcomes. As a random variable it is
  equivalent to `H` (`fiberSet_eq_iff`) and takes values in a finite type.
* `sum_entropy_condAt_eq_condEntropy`: averaging over `ω` the entropy of the law of `V` given
  `H = H ω` (`condAt H ω`) gives `H(V | H)`.
* `condEntropy_le_of_refines` (conditioning on a determined history increases entropy),
  `condEntropy_eq_zero_of_comp`, and the chain rule over coordinates `condEntropy_pi_eq_sum`
  (from `condMutualInfo_pi_eq_sum`).
* **Refining by a level set** (`law_condAt_levelSet_prob`): the law of `V` given `(B, g ∘ V)` is
  the law of `V` given `B`, restricted to a level set of `g` and renormalized. So if the law given
  `B` is within a factor `2` on each level set of `g`, so is the refined law
  (`prob_le_two_mul_of_levelSet`).
* `le_two_mul_of_floor_neg_logb_eq`: two probabilities with the same `⌊−log₂ ·⌋₊` are within a
  factor `2`. `prob_le_two_rpow_one_sub_entropy`: if all positive probabilities of a law are
  within a factor `2` of each other, every probability is at most `2^{1 − H}`. Together they give
  Equation (15) of the paper.

Conditioning is only on fibers that contain the given outcome, hence of positive mass, and every
logarithm is of a positive number. No statement relies on `x / 0 = 0` or `log 0 = 0`.
-/

namespace CommunicationComplexity

namespace FinDist

open Finset Real

/-! ### The fiber of a history as a finset -/

section FiberSet

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]

/-- **The fiber `{H = H ω}` of a history, as a finset of outcomes.** As a random variable it is
equivalent to `H` (`fiberSet_eq_iff`) and takes values in the finite type `Finset Ω`, so it can be
the conditioning variable of `condEntropy` when `H` takes values in an infinite type. -/
def fiberSet (H : Ω → ι) (ω : Ω) : Finset Ω :=
  univ.filter fun ω' => H ω' = H ω

theorem mem_fiberSet {H : Ω → ι} {ω ω' : Ω} : ω' ∈ fiberSet H ω ↔ H ω' = H ω := by
  simp [fiberSet]

/-- Two outcomes have the same fiber iff they have the same history. -/
theorem fiberSet_eq_iff {H : Ω → ι} {ω ω' : Ω} :
    fiberSet H ω = fiberSet H ω' ↔ H ω = H ω' := by
  constructor
  · intro h
    have hmem : ω ∈ fiberSet H ω' := h ▸ mem_fiberSet.2 rfl
    exact mem_fiberSet.1 hmem
  · intro h
    ext x
    simp only [mem_fiberSet, h]

end FiberSet

/-! ### Conditional entropy as an average over fibers -/

section Average

variable {Ω ι α : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι] [Fintype α]
  [DecidableEq α]

/-- **Conditional entropy as an average over the fibers of a history.** Averaging over the
outcome `ω` the entropy of the law of `V` given `H = H ω` gives `H(V | H)`, with the history `H`
replaced by the equivalent `fiberSet H`. -/
theorem sum_entropy_condAt_eq_condEntropy (H : Ω → ι) (V : Ω → α) :
    ∑ ω, (unif Ω).prob ω * ((condAt H ω).law V).entropy =
      condEntropy (unif Ω) V (fiberSet H) := by
  set μ := unif Ω
  set Y := fiberSet H
  set g : Finset Ω → ℝ := fun y => if h : 0 < (μ.law Y).prob y then
    ((μ.cond {ω | Y ω = y} (eventMass_fiber_pos h)).law V).entropy else 0 with hgdef
  have hg : ∀ ω, g (Y ω) = ((condAt H ω).law V).entropy := by
    intro ω
    have hpos : 0 < (μ.law Y).prob (Y ω) :=
      lt_of_lt_of_le (by rw [unif_prob]; positivity) (prob_le_law_prob_self μ Y ω)
    have hset : {ω' | Y ω' = Y ω} = {ω' | H ω' = H ω} := Set.ext fun ω' => fiberSet_eq_iff
    simp only [hgdef]
    rw [dite_eq_left hpos, condAt_eq]
    exact congrArg (fun ν : FinDist Ω => (ν.law V).entropy) (cond_congr_set μ hset _ _)
  calc ∑ ω, μ.prob ω * ((condAt H ω).law V).entropy = ∑ ω, μ.prob ω * g (Y ω) := by
        simp only [hg]
    _ = ∑ y, (μ.law Y).prob y * g y := (sum_law_mul μ Y g).symm
    _ = condEntropy μ V Y := by
        rw [condEntropy_eq_sum_dite]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h : 0 < (μ.law Y).prob y
        · simp only [hgdef]
          rw [dite_eq_left h, dite_eq_left h]
        · simp only [hgdef]
          rw [dite_eq_right h, dite_eq_right h, mul_zero]

end Average

/-! ### Coarsening and the chain rule over coordinates -/

section ChainRule

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
  [DecidableEq β] [DecidableEq γ]

/-- **Conditioning on a determined history.** If `Y` determines `Z`, then
`H(V | Y) ≤ H(V | Z)`. -/
theorem condEntropy_le_of_refines [Nonempty Ω] (μ : FinDist Ω) (V : Ω → α) {Y : Ω → β}
    {Z : Ω → γ} (h : ∀ ω ω', Y ω = Y ω' → Z ω = Z ω') :
    condEntropy μ V Y ≤ condEntropy μ V Z := by
  classical
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  set g : β → γ := fun y => if hy : ∃ ω, Y ω = y then Z hy.choose else Z ω₀ with hgdef
  have hZ : Z = g ∘ Y := funext fun ω => by
    have hy : ∃ ω', Y ω' = Y ω := ⟨ω, rfl⟩
    simp only [Function.comp_apply, hgdef]
    rw [dite_eq_left hy]
    exact h _ _ hy.choose_spec.symm
  rw [hZ]
  exact condEntropy_le_condEntropy_comp μ V Y g

/-- A function of the conditioning variable has conditional entropy `0`. -/
theorem condEntropy_eq_zero_of_comp (μ : FinDist Ω) {X : Ω → α} {Y : Ω → β} (F : β → α)
    (h : ∀ ω, X ω = F (Y ω)) : condEntropy μ X Y = 0 := by
  have e : X = F ∘ Y := funext h
  refine le_antisymm ?_ (condEntropy_nonneg μ X Y)
  rw [e]
  exact (condEntropy_comp_le μ Y Y F).trans_eq (condEntropy_self μ Y)

/-- **Chain rule over coordinates.** For a tuple `X = (X₀, …, X_{m−1})`,
`H(X | D) = ∑ᵢ H(Xᵢ | (X_{<i}, D))`, where `X_{<i}` is `X` restricted to the coordinates
`j < i`. This is `condMutualInfo_pi_eq_sum` with `T = X`. -/
theorem condEntropy_pi_eq_sum (μ : FinDist Ω) {m : ℕ} (X : Ω → Fin m → α) (D : Ω → γ) :
    condEntropy μ X D = ∑ i : Fin m, condEntropy μ (fun ω => X ω i)
      (fun ω => ((fun j : {j : Fin m // j.val < i.val} => X ω j.1), D ω)) := by
  have h := condMutualInfo_pi_eq_sum μ X X D
  rw [condMutualInfo_eq, condEntropy_eq_zero_of_comp μ (Y := fun ω => (X ω, D ω)) Prod.fst
    (fun _ => rfl), sub_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [condMutualInfo_comm, condMutualInfo_eq, condEntropy_eq_zero_of_comp μ
    (Y := fun ω => (X ω, ((fun j : {j : Fin m // j.val < i.val} => X ω j.1), D ω)))
    (fun p => p.1 i) (fun _ => rfl), sub_zero]

end ChainRule

/-! ### Refining by a level set -/

section LevelSet

variable {Ω ι ι' κ α : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [DecidableEq ι]
  [DecidableEq ι'] [DecidableEq κ] [Fintype α] [DecidableEq α]

/-- **Refining by a level set.** Suppose that the fiber of the history `H` through `ω₀` is the
fiber of `(B, g ∘ V)`. Then the law of `V` given `H` is the law of `V` given `B`, restricted to
the level set `{g = g (V ω₀)}` and renormalized by the ratio of the fiber sizes. -/
theorem law_condAt_levelSet_prob (B : Ω → ι) (H : Ω → ι') (V : Ω → α) (g : α → κ) (ω₀ : Ω)
    (hH : ∀ ω, H ω = H ω₀ ↔ B ω = B ω₀ ∧ g (V ω) = g (V ω₀)) (v : α) :
    ((condAt H ω₀).law V).prob v =
      if g v = g (V ω₀) then ((condAt B ω₀).law V).prob v *
        (((univ.filter fun ω => B ω = B ω₀).card : ℝ) /
          (univ.filter fun ω => H ω = H ω₀).card) else 0 := by
  rw [law_condAt_prob_eq_card, law_condAt_prob_eq_card]
  have hFH : (0 : ℝ) < (univ.filter fun ω => H ω = H ω₀).card := by
    exact_mod_cast Finset.card_pos.2 ⟨ω₀, by simp⟩
  have hFB : (0 : ℝ) < (univ.filter fun ω => B ω = B ω₀).card := by
    exact_mod_cast Finset.card_pos.2 ⟨ω₀, by simp⟩
  split_ifs with hv
  · have hset : (univ.filter fun ω => H ω = H ω₀ ∧ V ω = v) =
        univ.filter fun ω => B ω = B ω₀ ∧ V ω = v := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, hH]
      constructor
      · rintro ⟨⟨hB, -⟩, hV⟩
        exact ⟨hB, hV⟩
      · rintro ⟨hB, hV⟩
        refine ⟨⟨hB, ?_⟩, hV⟩
        rw [hV]
        exact hv
    rw [hset]
    field_simp
  · have hset : (univ.filter fun ω => H ω = H ω₀ ∧ V ω = v) = ∅ := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, hH, Finset.notMem_empty, iff_false]
      rintro ⟨⟨-, hg⟩, hV⟩
      rw [hV] at hg
      exact hv hg
    rw [hset, card_empty, Nat.cast_zero, zero_div]

/-- **A refinement by a level set keeps the factor `2`.** With `H` as in
`law_condAt_levelSet_prob`, if any two positive probabilities of the law of `V` given `B` on a
common level set of `g` are within a factor `2`, then all positive probabilities of the law of
`V` given `H` are within a factor `2` of each other. -/
theorem prob_le_two_mul_of_levelSet (B : Ω → ι) (H : Ω → ι') (V : Ω → α) (g : α → κ) (ω₀ : Ω)
    (hH : ∀ ω, H ω = H ω₀ ↔ B ω = B ω₀ ∧ g (V ω) = g (V ω₀))
    (h2 : ∀ u p, g u = g p → 0 < ((condAt B ω₀).law V).prob u →
      0 < ((condAt B ω₀).law V).prob p →
        ((condAt B ω₀).law V).prob p ≤ 2 * ((condAt B ω₀).law V).prob u)
    (u p : α) (hu : 0 < ((condAt H ω₀).law V).prob u) :
    ((condAt H ω₀).law V).prob p ≤ 2 * ((condAt H ω₀).law V).prob u := by
  set Q'' := (condAt B ω₀).law V
  set ρ : ℝ := ((univ.filter fun ω => B ω = B ω₀).card : ℝ) /
    (univ.filter fun ω => H ω = H ω₀).card with hρ
  have hρpos : 0 < ρ := by
    have hFH : (0 : ℝ) < (univ.filter fun ω => H ω = H ω₀).card := by
      exact_mod_cast Finset.card_pos.2 ⟨ω₀, by simp⟩
    have hFB : (0 : ℝ) < (univ.filter fun ω => B ω = B ω₀).card := by
      exact_mod_cast Finset.card_pos.2 ⟨ω₀, by simp⟩
    positivity
  have hQ := law_condAt_levelSet_prob B H V g ω₀ hH
  rw [hQ u] at hu
  rw [hQ u, hQ p]
  by_cases hgu : g u = g (V ω₀)
  · rw [ite_eq_left hgu] at hu ⊢
    have hu'' : 0 < Q''.prob u := pos_of_mul_pos_left hu hρpos.le
    by_cases hgp : g p = g (V ω₀)
    · rw [ite_eq_left hgp]
      rcases (Q''.nonneg p).lt_or_eq with hp | hp
      · have := h2 u p (hgu.trans hgp.symm) hu'' hp
        nlinarith
      · rw [← hp, zero_mul]
        positivity
    · rw [ite_eq_right hgp]
      positivity
  · rw [ite_eq_right hgu] at hu
    exact absurd hu (lt_irrefl 0)

end LevelSet

/-! ### Equation (15): min-entropy and Shannon entropy within one bit -/

section FactorTwo

/-- **Probabilities on the same scale are within a factor `2`.** If `0 < x ≤ 1`, `0 < y` and
`⌊−log₂ x⌋₊ = ⌊−log₂ y⌋₊`, then `x ≤ 2y`: with `k` the common value,
`log₂ x ≤ −k < log₂ y + 1`. -/
theorem le_two_mul_of_floor_neg_logb_eq {x y : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y)
    (h : ⌊-logb 2 x⌋₊ = ⌊-logb 2 y⌋₊) : x ≤ 2 * y := by
  have hx0 : 0 ≤ -logb 2 x := neg_nonneg.2 (logb_nonpos one_lt_two hx.le hx1)
  have h1 : (⌊-logb 2 x⌋₊ : ℝ) ≤ -logb 2 x := Nat.floor_le hx0
  have h2 : -logb 2 y < ⌊-logb 2 y⌋₊ + 1 := Nat.lt_floor_add_one _
  rw [← h] at h2
  have h2y : logb 2 (2 * y) = 1 + logb 2 y := by
    rw [logb_mul two_ne_zero hy.ne', logb_self_eq_one one_lt_two]
  have hlt : logb 2 x < logb 2 (2 * y) := by linarith
  exact ((logb_lt_logb_iff one_lt_two hx (by positivity)).1 hlt).le

variable {α : Type*} [Fintype α]

/-- **A law whose probabilities are within a factor `2` has max probability at most
`2^{1 − H}`** (Section 7.2, Equation (15): `D∞ ≤ D₁ + 1`). If `Q p ≤ 2 Q u` whenever `Q u > 0`,
then for `Q p > 0` every supported `u` has `−log₂ Q u ≤ 1 − log₂ Q p`, so
`H(Q) ≤ 1 − log₂ Q p`. -/
theorem prob_le_two_rpow_one_sub_entropy (Q : FinDist α)
    (h : ∀ u p, 0 < Q.prob u → Q.prob p ≤ 2 * Q.prob u) (p : α) :
    Q.prob p ≤ (2 : ℝ) ^ (1 - Q.entropy) := by
  rcases (Q.nonneg p).lt_or_eq with hp | hp
  · have hterm : ∀ u, Q.prob u * -logb 2 (Q.prob u) ≤ Q.prob u * (1 - logb 2 (Q.prob p)) := by
      intro u
      rcases (Q.nonneg u).lt_or_eq with hu | hu
      · refine mul_le_mul_of_nonneg_left ?_ hu.le
        have h2 : logb 2 (Q.prob p) ≤ logb 2 (2 * Q.prob u) :=
          logb_le_logb_of_le one_lt_two hp (h u p hu)
        rw [logb_mul two_ne_zero hu.ne', logb_self_eq_one one_lt_two] at h2
        linarith
      · rw [← hu, zero_mul, zero_mul]
    have hH : Q.entropy ≤ 1 - logb 2 (Q.prob p) := by
      rw [entropy_eq_sum]
      calc ∑ u, Q.prob u * -logb 2 (Q.prob u) ≤ ∑ u, Q.prob u * (1 - logb 2 (Q.prob p)) :=
            Finset.sum_le_sum fun u _ => hterm u
        _ = 1 - logb 2 (Q.prob p) := by rw [← Finset.sum_mul, Q.sum_eq_one, one_mul]
    calc Q.prob p = (2 : ℝ) ^ logb 2 (Q.prob p) := (rpow_logb two_pos (by norm_num) hp).symm
      _ ≤ (2 : ℝ) ^ (1 - Q.entropy) := rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  · rw [← hp]
    positivity

end FactorTwo

end FinDist

end CommunicationComplexity
