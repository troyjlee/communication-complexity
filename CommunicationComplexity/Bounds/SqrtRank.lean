import CommunicationComplexity.Bounds.LowRankRectangles

/-!
# The square-root-rank bound (conditional form)

This is Stage 7 of `LOVETT_RANK_PLAN.md` (§2 and the cost analysis of §7), stated conditionally on
the pinned hand-off statements of `Bounds/SqrtRankInterfaces.lean`: the rectangle bound (7)
(`LargeMonoRectBound`) and the protocol theorem (`NisanWigdersonBound`). Both are instantiated at
`Type`, since the target is about `Fin m → Fin n → Bool`.

## The depth function

Let `q` be a rectangle exponent with `q(k) ≤ C₁ √(k+1) log₂(k+2)`, and write
`S(k) = √(k+1) log₂(k+2)`. The phase cost `2 q(k) + 2 ⌈log₂(k+1)⌉ + 16` is at most
`(2 C₁ + 20) S(k)`. Put `C = 12 (2 C₁ + 20)` and `D(k) = ⌈C S(k)⌉`. For `k ≥ 2`,
`√(⌊3k/4⌋ + 1) ≤ (11/12) √(k+1)` (squaring, this is `⌊3k/4⌋ + 1 ≤ (121/144)(k+1)`, which holds as
`13 k ≥ 23`), and `log₂(⌊3k/4⌋ + 2) ≤ log₂(k+2)`. Hence
`C S(⌊3k/4⌋) + (C/12) S(k) ≤ C S(k)`, and taking ceilings gives the recurrence of
`NisanWigdersonBound`. This replaces the geometric series of §7 by a closed form: the depth
`D(r) ≤ C S(r) + 1 ≤ (C + 1) S(r)` is the bound itself. Rank `0` needs no special case, since
`S(0) = 1`. Monotonicity of `q` is not needed for this step.

## Main results

* `sqrtRankDepth_recurrence`: `sqrtRankDepth (24 C₁ + 240)` satisfies the recurrence of
  `NisanWigdersonBound` whenever `q(k) ≤ C₁ S(k)`;
* `exists_hasProtocol_of_rectExponent`: the protocol theorem and a rectangle exponent with
  `q(k) ≤ C₁ S(k)` give protocols of depth at most `(24 C₁ + 241) S(r)`;
* `sqrtRankBound_of`: (7) + the protocol theorem ⇒ `SqrtRankBound`;
* `exists_hasProtocol_le_of_ingredients`, `sqrtRankBound_of_ingredients`: (3) + (4) + cleanup +
  the protocol theorem ⇒ depth at most `2881 S(r)`, where `2881 = 24 · 110 + 241` comes from the
  exponent `lowRankRectExponent` of Stage 5;
* `sqrtRankBoundUnshifted_of`: `SqrtRankBound ⇒ SqrtRankBoundUnshifted`, with constant `4 C`;
* `SqrtRankBound.detComplexity_le`: the same bound for `detComplexity`;
* `SqrtRankBound.exists_hasProtocol_fintype`: arbitrary finite input types, via `Fintype.equivFin`;
* `SqrtRankBound.exists_hasProtocol_boolMatrix`: the bound in terms of the rank of the `0/1`
  matrix `boolMatrix ℝ f`, with constant `4 C`.
-/

namespace CommunicationComplexity.SqrtRank

open Matrix

universe u v

/-! ### The depth function and its recurrence -/

/-- The depth function `D(k) = ⌈C √(k+1) log₂(k+2)⌉`. -/
noncomputable def sqrtRankDepth (C : ℝ) (k : ℕ) : ℕ :=
  ⌈C * Real.sqrt ((k : ℝ) + 1) * Real.logb 2 ((k : ℝ) + 2)⌉₊

/-- `√(⌊3k/4⌋ + 1) ≤ (11/12) √(k+1)` for `k ≥ 2`. -/
theorem sqrtRank_sqrt_three_quarters_le {k : ℕ} (hk : 2 ≤ k) :
    Real.sqrt (((3 * k / 4 : ℕ) : ℝ) + 1) ≤ 11 / 12 * Real.sqrt ((k : ℝ) + 1) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hj : ((4 * (3 * k / 4) : ℕ) : ℝ) ≤ ((3 * k : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_le (3 * k) 4
  push_cast at hj
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith

/-- **The recurrence step.** For `k ≥ 2` and `C ≥ 0`, a phase cost `t ≤ (C/12) S(k)` fits:
`D(⌊3k/4⌋) + t ≤ D(k)`. -/
theorem sqrtRankDepth_step {C : ℝ} (hC : 0 ≤ C) {k : ℕ} (hk : 2 ≤ k) {t : ℕ}
    (ht : (t : ℝ) ≤ C / 12 * Real.sqrt ((k : ℝ) + 1) * Real.logb 2 ((k : ℝ) + 2)) :
    sqrtRankDepth C (3 * k / 4) + t ≤ sqrtRankDepth C k := by
  unfold sqrtRankDepth
  have hlog0 : 0 ≤ Real.logb 2 (((3 * k / 4 : ℕ) : ℝ) + 2) :=
    (zero_le_one.trans (lowRank_one_le_logb_two_add_two _))
  rw [← Nat.ceil_add_natCast (by positivity)]
  apply Nat.ceil_mono
  have hsq := sqrtRank_sqrt_three_quarters_le hk
  have hlog : Real.logb 2 (((3 * k / 4 : ℕ) : ℝ) + 2) ≤ Real.logb 2 ((k : ℝ) + 2) := by
    refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
    have : ((3 * k / 4 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.div_le_of_le_mul (by omega)
    linarith
  have h1 : C * Real.sqrt (((3 * k / 4 : ℕ) : ℝ) + 1) * Real.logb 2 (((3 * k / 4 : ℕ) : ℝ) + 2) ≤
      C * (11 / 12 * Real.sqrt ((k : ℝ) + 1)) * Real.logb 2 ((k : ℝ) + 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hsq hC) hlog hlog0 (by positivity)
  linarith

/-- `D(1) ≥ 2` once `C ≥ 2`. -/
theorem two_le_sqrtRankDepth_one {C : ℝ} (hC : 2 ≤ C) : 2 ≤ sqrtRankDepth C 1 := by
  unfold sqrtRankDepth
  have hs := lowRank_one_le_sqrt_add_one 1
  have hL := lowRank_one_le_logb_two_add_two 1
  have h1 : 1 < C * Real.sqrt (((1 : ℕ) : ℝ) + 1) * Real.logb 2 (((1 : ℕ) : ℝ) + 2) := by
    have : 1 ≤ Real.sqrt (((1 : ℕ) : ℝ) + 1) * Real.logb 2 (((1 : ℕ) : ℝ) + 2) :=
      one_le_mul_of_one_le_of_one_le hs hL
    nlinarith
  exact Nat.lt_ceil.2 (by exact_mod_cast h1)

/-- `D(r) ≤ (C + 1) S(r)` for `C ≥ 0`. -/
theorem sqrtRankDepth_le {C : ℝ} (hC : 0 ≤ C) (r : ℕ) :
    (sqrtRankDepth C r : ℝ) ≤ (C + 1) * Real.sqrt ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 2) := by
  unfold sqrtRankDepth
  have hS : 1 ≤ Real.sqrt ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 2) :=
    one_le_mul_of_one_le_of_one_le (lowRank_one_le_sqrt_add_one r)
      (lowRank_one_le_logb_two_add_two r)
  have h := Nat.ceil_lt_add_one (R := ℝ)
    (a := C * Real.sqrt ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 2))
    (mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _))
      (zero_le_one.trans (lowRank_one_le_logb_two_add_two r)))
  nlinarith

/-- **The phase cost.** If `q(k) ≤ C₁ S(k)`, then
`2 q(k) + 2 ⌈log₂(k+1)⌉ + 16 ≤ (2 C₁ + 20) S(k)`. -/
theorem sqrtRank_phaseCost_le {q : ℕ → ℕ} {C₁ : ℝ}
    (hq : ∀ r : ℕ, (q r : ℝ) ≤ C₁ * Real.sqrt ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 2))
    (k : ℕ) :
    ((2 * q k + 2 * Nat.clog 2 (k + 1) + 16 : ℕ) : ℝ) ≤
      (2 * C₁ + 20) * Real.sqrt ((k : ℝ) + 1) * Real.logb 2 ((k : ℝ) + 2) := by
  set s := Real.sqrt ((k : ℝ) + 1)
  set L := Real.logb 2 ((k : ℝ) + 2)
  have hs : 1 ≤ s := lowRank_one_le_sqrt_add_one k
  have hL : 1 ≤ L := lowRank_one_le_logb_two_add_two k
  have hc : (Nat.clog 2 (k + 1) : ℝ) ≤ L + 1 := by
    have h1 := lowRank_natClog_two_le_logb_add_one (n := k + 1) (by omega)
    have h2 : Real.logb 2 (((k + 1 : ℕ) : ℝ)) ≤ L := by
      refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
      push_cast
      linarith
    linarith
  have hsL : L ≤ s * L := le_mul_of_one_le_left (by linarith) hs
  have h1 : 1 ≤ s * L := one_le_mul_of_one_le_of_one_le hs hL
  have hqk := hq k
  push_cast
  nlinarith

/-- A bound `q(r) ≤ C₁ √(r+1) log₂(r+2)` forces `C₁ ≥ 0` (take `r = 0`). -/
theorem sqrtRank_nonneg_of_exponent_bound {q : ℕ → ℕ} {C₁ : ℝ}
    (hq : ∀ r : ℕ, (q r : ℝ) ≤ C₁ * Real.sqrt ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 2)) :
    0 ≤ C₁ := by
  have h := hq 0
  simp only [Nat.cast_zero, zero_add, Real.sqrt_one, mul_one] at h
  rw [Real.logb_self_eq_one one_lt_two, mul_one] at h
  exact (Nat.cast_nonneg _).trans h

/-- **The depth function satisfies the recurrence.** If `q(k) ≤ C₁ √(k+1) log₂(k+2)` for all
`k`, then `D = sqrtRankDepth (24 C₁ + 240)` satisfies the hypotheses `2 ≤ D 1` and
`D ⌊3k/4⌋ + 2 q(k) + 2 ⌈log₂(k+1)⌉ + 16 ≤ D k` (for `k ≥ 2`) of `NisanWigdersonBound`. -/
theorem sqrtRankDepth_recurrence {q : ℕ → ℕ} {C₁ : ℝ}
    (hqC : ∀ r : ℕ, (q r : ℝ) ≤ C₁ * Real.sqrt ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 2)) :
    2 ≤ sqrtRankDepth (24 * C₁ + 240) 1 ∧
      ∀ k : ℕ, 2 ≤ k →
        sqrtRankDepth (24 * C₁ + 240) (3 * k / 4) + 2 * q k + 2 * Nat.clog 2 (k + 1) + 16 ≤
          sqrtRankDepth (24 * C₁ + 240) k := by
  have hC₁ : 0 ≤ C₁ := sqrtRank_nonneg_of_exponent_bound hqC
  refine ⟨two_le_sqrtRankDepth_one (by linarith), fun k hk => ?_⟩
  have h := sqrtRankDepth_step (C := 24 * C₁ + 240) (by linarith) hk
    (t := 2 * q k + 2 * Nat.clog 2 (k + 1) + 16)
    (by
      have hC12 : (24 * C₁ + 240) / 12 = 2 * C₁ + 20 := by ring
      rw [hC12]
      exact sqrtRank_phaseCost_le hqC k)
  omega

/-! ### (7) + the protocol theorem ⇒ the final target -/

/-- **Protocols from a rectangle exponent.** Given the protocol theorem and a rectangle exponent
`q` with `q(k) ≤ C₁ √(k+1) log₂(k+2)`, every total function on finite types (in `Type`) whose
sign matrix has rank `r` has a protocol of depth at most `(24 C₁ + 241) √(r+1) log₂(r+2)`. The
depth function is `sqrtRankDepth (24 C₁ + 240)`. -/
theorem exists_hasProtocol_of_rectExponent (hnw : NisanWigdersonBound.{0, 0}) {q : ℕ → ℕ}
    {C₁ : ℝ}
    (hqC : ∀ r : ℕ, (q r : ℝ) ≤ C₁ * Real.sqrt ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 2))
    (hq : IsMonoRectExponent.{0, 0} q) (X Y : Type) [Fintype X] [Fintype Y]
    (f : X → Y → Bool) :
    ∃ c : ℕ, HasProtocol (Problem.total f) c ∧
      (c : ℝ) ≤ (24 * C₁ + 241) * Real.sqrt (((signMatrix f).rank : ℝ) + 1) *
        Real.logb 2 (((signMatrix f).rank : ℝ) + 2) := by
  obtain ⟨hD1, hrec⟩ := sqrtRankDepth_recurrence hqC
  refine ⟨sqrtRankDepth (24 * C₁ + 240) (signMatrix f).rank,
    hnw q _ hq hD1 hrec X Y f _ le_rfl, ?_⟩
  have h := sqrtRankDepth_le (C := 24 * C₁ + 240)
    (by linarith [sqrtRank_nonneg_of_exponent_bound hqC]) (signMatrix f).rank
  rwa [show 24 * C₁ + 240 + 1 = 24 * C₁ + 241 by ring] at h

/-- **The square-root-rank bound from (7) and the protocol theorem** (plan §2). With `(7)`
giving `q` and `C₁`, the constant is `24 C₁ + 241`. -/
theorem sqrtRankBound_of (hlarge : LargeMonoRectBound.{0, 0})
    (hnw : NisanWigdersonBound.{0, 0}) : SqrtRankBound := by
  obtain ⟨q, -, ⟨C₁, hqC⟩, hq⟩ := hlarge
  refine ⟨24 * C₁ + 241, by linarith [sqrtRank_nonneg_of_exponent_bound hqC], fun m n f => ?_⟩
  exact exists_hasProtocol_of_rectExponent hnw hqC hq (Fin m) (Fin n) f

/-- **The explicit constant from all the ingredients.** Given (3), (4), the cleanup theorem
and the protocol theorem, each for all finite types in `Type`, every total function on finite
types whose sign matrix has rank `r` has a protocol of depth at most
`2881 √(r+1) log₂(r+2)`. Here `2881 = 24 · 110 + 241`, from the exponent `lowRankRectExponent`
with `C₁ = 110`. -/
theorem exists_hasProtocol_le_of_ingredients
    (hamp : ∀ (X : Type) (Y : Type) [Fintype X] [Fintype Y], AmplificationBound X Y)
    (hdisc : ∀ (X : Type) (Y : Type) [Fintype X] [Fintype Y], RankDiscrepancyBound X Y)
    (hclean : ∀ (X : Type) (Y : Type) [Fintype X] [Fintype Y], CleanupBound X Y)
    (hnw : NisanWigdersonBound.{0, 0}) (X Y : Type) [Fintype X] [Fintype Y]
    (f : X → Y → Bool) :
    ∃ c : ℕ, HasProtocol (Problem.total f) c ∧
      (c : ℝ) ≤ 2881 * Real.sqrt (((signMatrix f).rank : ℝ) + 1) *
        Real.logb 2 (((signMatrix f).rank : ℝ) + 2) := by
  have hq : IsMonoRectExponent.{0, 0} lowRankRectExponent :=
    isMonoRectExponent_lowRankRectExponent fun X Y _ _ =>
      explicitMonoRectBound_of X Y (hamp X Y) (hdisc X Y) fun A B => hclean A B
  have h := exists_hasProtocol_of_rectExponent hnw lowRankRectExponent_le hq X Y f
  rwa [show (24 * 110 + 241 : ℝ) = 2881 by norm_num] at h

/-- **The square-root-rank bound from all its ingredients**, with the constant `2881`. -/
theorem sqrtRankBound_of_ingredients
    (hamp : ∀ (X : Type) (Y : Type) [Fintype X] [Fintype Y], AmplificationBound X Y)
    (hdisc : ∀ (X : Type) (Y : Type) [Fintype X] [Fintype Y], RankDiscrepancyBound X Y)
    (hclean : ∀ (X : Type) (Y : Type) [Fintype X] [Fintype Y], CleanupBound X Y)
    (hnw : NisanWigdersonBound.{0, 0}) : SqrtRankBound :=
  ⟨2881, by norm_num, fun m n f =>
    exists_hasProtocol_le_of_ingredients hamp hdisc hclean hnw (Fin m) (Fin n) f⟩

/-! ### Corollaries of the final target -/

/-- `√(r+1) log₂(r+2) ≤ 4 √r log₂ r` for `r ≥ 2`. -/
theorem sqrtRank_unshifted_le {r : ℝ} (hr : 2 ≤ r) :
    Real.sqrt (r + 1) * Real.logb 2 (r + 2) ≤ 4 * (Real.sqrt r * Real.logb 2 r) := by
  have hs : Real.sqrt (r + 1) ≤ 2 * Real.sqrt r := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  have hL : Real.logb 2 (r + 2) ≤ 2 * Real.logb 2 r := by
    have : Real.logb 2 (r + 2) ≤ Real.logb 2 (r ^ 2) :=
      Real.logb_le_logb_of_le one_lt_two (by linarith) (by nlinarith)
    rwa [Real.logb_pow, Nat.cast_ofNat] at this
  have hL0 : 0 ≤ Real.logb 2 (r + 2) := Real.logb_nonneg one_lt_two (by linarith)
  calc Real.sqrt (r + 1) * Real.logb 2 (r + 2)
      ≤ (2 * Real.sqrt r) * (2 * Real.logb 2 r) :=
        mul_le_mul hs hL hL0 (by positivity)
    _ = 4 * (Real.sqrt r * Real.logb 2 r) := by ring

/-- **The unshifted bound** (plan §2): `C' √r log₂ r` for `r ≥ 2`, with `C' = 4 C`. -/
theorem sqrtRankBoundUnshifted_of (h : SqrtRankBound) : SqrtRankBoundUnshifted := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨4 * C, by positivity, fun m n f hr => ?_⟩
  obtain ⟨c, hc, hle⟩ := hbound m n f
  refine ⟨c, hc, ?_⟩
  have hr' : (2 : ℝ) ≤ ((signMatrix f).rank : ℝ) := by exact_mod_cast hr
  have := sqrtRank_unshifted_le hr'
  calc (c : ℝ) ≤ C * Real.sqrt (((signMatrix f).rank : ℝ) + 1) *
        Real.logb 2 (((signMatrix f).rank : ℝ) + 2) := hle
    _ = C * (Real.sqrt (((signMatrix f).rank : ℝ) + 1) *
        Real.logb 2 (((signMatrix f).rank : ℝ) + 2)) := by ring
    _ ≤ C * (4 * (Real.sqrt ((signMatrix f).rank : ℝ) * Real.logb 2 ((signMatrix f).rank : ℝ))) :=
        mul_le_mul_of_nonneg_left this hC.le
    _ = 4 * C * Real.sqrt ((signMatrix f).rank : ℝ) * Real.logb 2 ((signMatrix f).rank : ℝ) := by
        ring

/-- **The `detComplexity` form** of the square-root-rank bound. -/
theorem SqrtRankBound.detComplexity_le (h : SqrtRankBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
      (detComplexity (Problem.total f) : ℝ) ≤
        C * Real.sqrt (((signMatrix f).rank : ℝ) + 1) *
          Real.logb 2 (((signMatrix f).rank : ℝ) + 2) := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨C, hC, fun m n f => ?_⟩
  obtain ⟨c, hc, hle⟩ := hbound m n f
  exact (Nat.cast_le.2 (CommunicationComplexity.detComplexity_le hc)).trans hle

/-- **Arbitrary finite input types.** Relabeling the inputs by `Fintype.equivFin` preserves the
rank of the sign matrix and the protocol depth. -/
theorem SqrtRankBound.exists_hasProtocol_fintype (h : SqrtRankBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      ∃ c : ℕ, HasProtocol (Problem.total f) c ∧
        (c : ℝ) ≤ C * Real.sqrt (((signMatrix f).rank : ℝ) + 1) *
          Real.logb 2 (((signMatrix f).rank : ℝ) + 2) := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨C, hC, fun X Y _ _ f => ?_⟩
  let eX := Fintype.equivFin X
  let eY := Fintype.equivFin Y
  let f' : Fin (Fintype.card X) → Fin (Fintype.card Y) → Bool := fun i j =>
    f (eX.symm i) (eY.symm j)
  have hrank : (signMatrix f').rank = (signMatrix f).rank :=
    rank_signMatrix_comap_equiv f eX.symm eY.symm
  obtain ⟨c, hc, hle⟩ := hbound _ _ f'
  let red : (Problem.total f).Reduction (Problem.total f') :=
    { mapA := eX
      mapB := eY
      valid := fun _ _ _ => Set.mem_univ _
      value_eq := fun x y _ => by simp [f'] }
  refine ⟨c, hc.of_reduction red, ?_⟩
  rw [hrank] at hle
  exact hle

/-- **The `0/1` rank form.** In terms of the rank `r₀` of the `0/1` matrix `boolMatrix ℝ f`,
depth at most `4 C √(r₀+1) log₂(r₀+2)`. The sign-matrix rank is at most `r₀ + 1`
(`rank_signMatrix_le_rank_boolMatrix_add_one`). -/
theorem SqrtRankBound.exists_hasProtocol_boolMatrix (h : SqrtRankBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
      ∃ c : ℕ, HasProtocol (Problem.total f) c ∧
        (c : ℝ) ≤ C * Real.sqrt (((boolMatrix ℝ f).rank : ℝ) + 1) *
          Real.logb 2 (((boolMatrix ℝ f).rank : ℝ) + 2) := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨4 * C, by positivity, fun m n f => ?_⟩
  obtain ⟨c, hc, hle⟩ := hbound m n f
  refine ⟨c, hc, ?_⟩
  set r : ℝ := ((signMatrix f).rank : ℝ)
  set r₀ : ℝ := ((boolMatrix ℝ f).rank : ℝ)
  have hrr : r ≤ r₀ + 1 := by
    simp only [r, r₀]
    exact_mod_cast rank_signMatrix_le_rank_boolMatrix_add_one f
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hr₀ : 0 ≤ r₀ := Nat.cast_nonneg _
  have hs : Real.sqrt (r + 1) ≤ 2 * Real.sqrt (r₀ + 1) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  have hL : Real.logb 2 (r + 2) ≤ 2 * Real.logb 2 (r₀ + 2) := by
    have : Real.logb 2 (r + 2) ≤ Real.logb 2 ((r₀ + 2) ^ 2) :=
      Real.logb_le_logb_of_le one_lt_two (by linarith) (by nlinarith)
    rwa [Real.logb_pow, Nat.cast_ofNat] at this
  have hL0 : 0 ≤ Real.logb 2 (r + 2) := Real.logb_nonneg one_lt_two (by linarith)
  have hprod : Real.sqrt (r + 1) * Real.logb 2 (r + 2) ≤
      4 * (Real.sqrt (r₀ + 1) * Real.logb 2 (r₀ + 2)) := by
    calc Real.sqrt (r + 1) * Real.logb 2 (r + 2)
        ≤ (2 * Real.sqrt (r₀ + 1)) * (2 * Real.logb 2 (r₀ + 2)) :=
          mul_le_mul hs hL hL0 (by positivity)
      _ = 4 * (Real.sqrt (r₀ + 1) * Real.logb 2 (r₀ + 2)) := by ring
  calc (c : ℝ) ≤ C * Real.sqrt (r + 1) * Real.logb 2 (r + 2) := hle
    _ = C * (Real.sqrt (r + 1) * Real.logb 2 (r + 2)) := by ring
    _ ≤ C * (4 * (Real.sqrt (r₀ + 1) * Real.logb 2 (r₀ + 2))) :=
        mul_le_mul_of_nonneg_left hprod hC.le
    _ = 4 * C * Real.sqrt (r₀ + 1) * Real.logb 2 (r₀ + 2) := by ring

end CommunicationComplexity.SqrtRank
