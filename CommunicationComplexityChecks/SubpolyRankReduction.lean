import CommunicationComplexity

/-!
# Checks for the reduction of Luo's Theorem 1.1

These test `CommunicationComplexity/Bounds/SubpolyRank/Reduction.lean`:

* the hypotheses of the protocol lemma `hasProtocol_logDepth` can be met with no assumption: the
  linear rate `ρ(s) = (s + 2) ln 2` works, by `CubeRootRank.hasWeightedMonoRect_of_rank`, so every
  `f` has a protocol of depth `logDepth ρ r` for its sign rank `r`;
* `MainBound` implies the cube-root bound `detComplexity ≤ r^{1/3} ln⁷(2r)` in the `0/1` rank for
  all large ranks (`mainBound_boolRank` and `subRate_le_rate`), as the plan's target notes say;
* points in `ℝ⁰` and the zero points of `ℝ¹` carry the same fits, so the requirement `1 ≤ n₀` in
  `CommonRowRepr` loses nothing.
-/

namespace CommunicationComplexityChecks.SubpolyRankReduction

open Matrix CommunicationComplexity CommunicationComplexity.SubpolyRank

/-! ### The protocol lemma applies unconditionally to a linear rate -/

/-- The linear rate `ρ(s) = (s + 2) ln 2`. -/
noncomputable def linRate (s : ℕ) : ℝ := ((s : ℝ) + 2) * Real.log 2

/-- Every `f` on nonempty types has, under every product law, a monochromatic rectangle of mass
at least `2^{-(r+2)} = exp(-ρ(r))`, `r` its sign rank: the `0/1` rank is at most `r + 1`. -/
theorem linRate_rect.{u, v} (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] [Nonempty X]
    [Nonempty Y] (f : X → Y → Bool) (μ : FinDist X) (ν : FinDist Y) :
    CubeRootRank.HasWeightedMonoRect f μ ν (Real.exp (-linRate (signMatrix f).rank)) := by
  refine (CubeRootRank.hasWeightedMonoRect_of_rank f μ ν).mono ?_
  have hb : (boolMatrix ℝ f).rank + 1 ≤ (signMatrix f).rank + 2 := by
    have := rank_boolMatrix_le_rank_signMatrix_add_one f
    omega
  have hexp :
      Real.exp (-linRate (signMatrix f).rank) = (1 / 2 : ℝ) ^ ((signMatrix f).rank + 2) := by
    rw [linRate, show -((((signMatrix f).rank : ℝ) + 2) * Real.log 2) =
      (((signMatrix f).rank + 2 : ℕ) : ℝ) * (-Real.log 2) by push_cast; ring, Real.exp_nat_mul,
      Real.exp_neg, Real.exp_log two_pos, one_div]
  rw [hexp]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hb

/-- **The protocol lemma is not vacuous.** With the linear rate, `hasProtocol_logDepth` gives
every `f` a protocol of depth `logDepth linRate r = ⌈150 ((r + 3) ln 2 + ln(r + 2)) ln(r + 2)⌉`,
`r` its sign rank, with no hypothesis. -/
theorem hasProtocol_linRate.{u, v} {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) :
    HasProtocol (Problem.total f) (logDepth linRate (signMatrix f).rank) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine hasProtocol_logDepth (fun k => by unfold linRate; positivity) (fun m n _ hmn => ?_)
    linRate_rect f
  have : (m : ℝ) ≤ n := by exact_mod_cast hmn
  unfold linRate
  nlinarith

/-! ### Theorem 1.1 implies the cube-root bound for large ranks -/

/-- `MainBound` gives, for all large `0/1` ranks `r`, deterministic complexity at most
`CubeRootRank.rate r = r^{1/3} ln⁷(2r)`. -/
theorem detComplexity_le_rate_of_mainBound.{u, v} (h : SubpolyRank.MainBound.{u, v}) :
    ∃ r₀ : ℕ, ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      (f : X → Y → Bool), r₀ ≤ (boolMatrix ℝ f).rank →
        (detComplexity (Problem.total f) : ℝ) ≤ CubeRootRank.rate (boolMatrix ℝ f).rank := by
  obtain ⟨C, -, H⟩ := mainBound_boolRank h
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.1 (subRate_le_rate C)
  exact ⟨r₀, fun X Y _ _ _ _ f hr => (H X Y f).1.trans (hr₀ _ hr)⟩

/-! ### Dimension one loses nothing -/

/-- Points in `ℝ⁰` and the zero points of `ℝ¹` carry the same fits: both Gram matrices are the
all-ones matrix. So the requirement `1 ≤ n₀` in `CommonRowRepr` loses nothing (and `ln 1 = 0`). -/
theorem hasExpFit_fin_zero_iff {X : Type*} [Fintype X] (p : X → EuclideanSpace ℝ (Fin 0))
    (a : ℝ) (x : X) (c : X → ℝ) (M : ℝ) :
    HasExpFit a p x c M ↔ HasExpFit a (fun _ => (0 : EuclideanSpace ℝ (Fin 1))) x c M := by
  have H : expGram a p x = expGram a (fun _ => (0 : EuclideanSpace ℝ (Fin 1))) x := by
    ext i j
    simp [expGram_apply, Subsingleton.elim (p i) (p x), Subsingleton.elim (p j) (p x)]
  rw [hasExpFit_iff, hasExpFit_iff, H]

end CommunicationComplexityChecks.SubpolyRankReduction
