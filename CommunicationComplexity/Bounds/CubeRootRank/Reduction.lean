import CommunicationComplexity.Bounds.CubeRootRank.Interfaces
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# From weighted rectangles to protocols

The first milestone of `docs/plans/CUBE_ROOT_RANK_PLAN.md`: the main bound `MainBound` follows
from the rectangle lemma, in either of the two forms pinned in
`Bounds/CubeRootRank/Interfaces.lean`,

`PreparedRectBound → WeightedRectBound → MainBound`.

The implications take the hypotheses as explicit arguments; nothing is assumed. The hypothesis
`PreparedRectBound` is proved in `Bounds/CubeRootRank/ProductRectangle.lean`
(`preparedRectBound`), which also proves `MainBound` (`mainBound`).

## Steps

* **Preparation** (`hasWeightedMonoRect_of_prepared`, `weightedRectBound_of_preparedRectBound`).
  Restrict to the positive supports of the marginals and merge equal rows and equal columns
  there, adding their weights. The prepared function has no larger `0/1` rank, distinct rows and
  columns, and marginals of full support. A rectangle of it pulls back to a rectangle of the
  same mass, monochromatic at every point. The rank can drop, which is why the hypotheses bound
  the rank by `n` and state the mass in terms of `n`.
* **Small ranks** (`hasWeightedMonoRect_of_rank`). Rank `r` gives a rectangle of mass at least
  `2 ^ (-(r + 1))` under every product distribution, from a heaviest class of equal rows.
* **All ranks** (`exists_forall_hasWeightedMonoRect`). For `n < n₀` the previous bound is
  absorbed into the constant: `C' = C + n₀ / rate 1`.
* **Rectangle exponent** (`isMonoRectExponent_rectExponent`). Under uniform marginals,
  `q(s) = ⌈C · rate (s + 1) / ln 2⌉` is a rectangle exponent in the sense of
  `SqrtRank.IsMonoRectExponent`, using `0/1` rank `≤` sign rank `+ 1`.
* **Recurrence** (`depth_recurrence`). `D(s) = ⌈B · rate (s + 1)⌉` with `B = 18 (4C + 25)`
  satisfies the recurrence of `SqrtRank.NisanWigdersonBound`, because
  `rate (⌊3k/4⌋ + 1) ≤ (17/18) rate (k + 1)` (`rate_le_of_six_mul_le`).
* **Conclusion** (`mainBound_of_forall_hasWeightedMonoRect`). `SqrtRank.nisanWigdersonBound` at
  sign rank `≤ r + 1` gives depth `D(r + 1) ≤ (B + 1) · 4374 · rate r`
  (`rate_add_two_le`). The seventh power of the logarithm is preserved.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix SqrtRank

universe u v

/-! ### Estimates for the rate -/

/-- If `a ≤ c ^ 3` then `a^{1/3} ≤ c`. -/
theorem rpow_third_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ≤ c ^ 3) :
    a ^ (1 / 3 : ℝ) ≤ c := by
  have h1 : a ^ (1 / 3 : ℝ) ≤ (c ^ 3) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow ha h (by norm_num)
  have h2 : (c ^ 3) ^ (1 / 3 : ℝ) = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
    norm_num
  rwa [h2] at h1

theorem log_two_mul_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ Real.log (2 * (n : ℝ)) := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.log_nonneg (by linarith)

theorem rate_nonneg (n : ℕ) : 0 ≤ rate n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rate]
  · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (pow_nonneg (log_two_mul_nonneg hn) 7)

/-- The rate is monotone on `n ≥ 1`. -/
theorem rate_le_rate {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : rate m ≤ rate n := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  unfold rate
  refine mul_le_mul (Real.rpow_le_rpow (by linarith) hmn' (by norm_num)) ?_
    (pow_nonneg (log_two_mul_nonneg hm) 7) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact pow_le_pow_left₀ (log_two_mul_nonneg hm)
    (Real.log_le_log (by linarith) (by linarith)) 7

/-- `rate 1 = (ln 2)^7`. -/
theorem rate_one : rate 1 = Real.log 2 ^ 7 := by
  simp [rate]

theorem rate_one_pos : 0 < rate 1 := by
  rw [rate_one]
  exact pow_pos (Real.log_pos one_lt_two) 7

/-- `ln (2n) ≤ rate n` for `n ≥ 2`; in particular `1 ≤ rate n`. -/
theorem one_le_log_and_log_le_rate {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ Real.log (2 * (n : ℝ)) ∧ Real.log (2 * (n : ℝ)) ≤ rate n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ Real.log (2 * (n : ℝ)) := by
    have h4 : Real.log 4 ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  refine ⟨hL, ?_⟩
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have h2 : Real.log (2 * (n : ℝ)) ≤ Real.log (2 * (n : ℝ)) ^ 7 :=
    le_self_pow₀ hL (by norm_num)
  unfold rate
  nlinarith [mul_le_mul h1 h2 (by linarith) (by linarith : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ))]

theorem one_le_rate {n : ℕ} (hn : 2 ≤ n) : 1 ≤ rate n :=
  (one_le_log_and_log_le_rate hn).1.trans (one_le_log_and_log_le_rate hn).2

/-- **Contraction.** If `6a ≤ 5b` then `rate a ≤ (17/18) rate b`, since
`(5/6)^{1/3} ≤ 17/18`. -/
theorem rate_le_of_six_mul_le {a b : ℕ} (ha : 1 ≤ a) (hab : 6 * a ≤ 5 * b) :
    rate a ≤ 17 / 18 * rate b := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hab' : 6 * (a : ℝ) ≤ 5 * b := by exact_mod_cast hab
  have hb' : (1 : ℝ) ≤ b := by linarith
  have hb : 1 ≤ b := by exact_mod_cast hb'
  have hroot : (a : ℝ) ^ (1 / 3 : ℝ) ≤ 17 / 18 * (b : ℝ) ^ (1 / 3 : ℝ) := by
    refine rpow_third_le (by linarith) (by positivity) ?_
    rw [mul_pow, ← Real.rpow_natCast ((b : ℝ) ^ (1 / 3 : ℝ)), ← Real.rpow_mul (by linarith)]
    norm_num
    nlinarith
  have hlog : Real.log (2 * (a : ℝ)) ^ 7 ≤ Real.log (2 * (b : ℝ)) ^ 7 :=
    pow_le_pow_left₀ (log_two_mul_nonneg ha) (Real.log_le_log (by linarith) (by linarith)) 7
  unfold rate
  calc (a : ℝ) ^ (1 / 3 : ℝ) * Real.log (2 * (a : ℝ)) ^ 7
      ≤ (17 / 18 * (b : ℝ) ^ (1 / 3 : ℝ)) * Real.log (2 * (b : ℝ)) ^ 7 :=
        mul_le_mul hroot hlog (pow_nonneg (log_two_mul_nonneg ha) 7) (by positivity)
    _ = _ := by ring

/-- `rate (r + 2) ≤ 4374 · rate r` for `r ≥ 1`: `r + 2 ≤ 3r`, `3^{1/3} ≤ 2` and
`ln (6r) ≤ 3 ln (2r)`. -/
theorem rate_add_two_le {r : ℕ} (hr : 1 ≤ r) : rate (r + 2) ≤ 4374 * rate r := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hL0 := log_two_mul_nonneg hr
  have hroot : ((r + 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (r : ℝ) ^ (1 / 3 : ℝ) := by
    refine rpow_third_le (by positivity) (by positivity) ?_
    rw [mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ (1 / 3 : ℝ)), ← Real.rpow_mul (by linarith)]
    push_cast
    norm_num
    linarith
  have hlog : Real.log (2 * ((r + 2 : ℕ) : ℝ)) ≤ 3 * Real.log (2 * (r : ℝ)) := by
    have h1 : Real.log (2 * ((r + 2 : ℕ) : ℝ)) ≤ Real.log (4 * (2 * (r : ℝ))) := by
      refine Real.log_le_log (by positivity) ?_
      push_cast
      linarith
    have h2 : Real.log (4 * (2 * (r : ℝ))) = Real.log 4 + Real.log (2 * (r : ℝ)) :=
      Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h4 : Real.log 2 ≤ Real.log (2 * (r : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlog7 : Real.log (2 * ((r + 2 : ℕ) : ℝ)) ^ 7 ≤ (3 * Real.log (2 * (r : ℝ))) ^ 7 :=
    pow_le_pow_left₀ (log_two_mul_nonneg (by omega)) hlog 7
  unfold rate
  calc ((r + 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * Real.log (2 * ((r + 2 : ℕ) : ℝ)) ^ 7
      ≤ (2 * (r : ℝ) ^ (1 / 3 : ℝ)) * (3 * Real.log (2 * (r : ℝ))) ^ 7 :=
        mul_le_mul hroot hlog7 (pow_nonneg (log_two_mul_nonneg (by omega)) 7) (by positivity)
    _ = _ := by ring

/-! ### Weighted rectangles: elementary facts -/

section Weighted

variable {X : Type*} {Y : Type*} [Fintype X] [Fintype Y]

theorem HasWeightedMonoRect.mono {f : X → Y → Bool} {μ : FinDist X} {ν : FinDist Y} {m m' : ℝ}
    (h : HasWeightedMonoRect f μ ν m) (hm : m' ≤ m) : HasWeightedMonoRect f μ ν m' := by
  obtain ⟨A, B, b, hmono, hmass⟩ := h
  exact ⟨A, B, b, hmono, hm.trans hmass⟩

/-- Some outcome has positive probability. -/
theorem exists_prob_pos {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) : ∃ ω, 0 < μ.prob ω := by
  by_contra h
  push Not at h
  have h0 : ∑ ω, μ.prob ω = 0 :=
    Finset.sum_eq_zero fun ω _ => le_antisymm (h ω) (μ.nonneg ω)
  rw [μ.sum_eq_one] at h0
  exact one_ne_zero h0

/-- Some outcome has probability at least `1 / |Ω|`. -/
theorem exists_inv_card_le_prob {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) :
    ∃ ω, 1 / (Fintype.card Ω : ℝ) ≤ μ.prob ω := by
  by_contra h
  push Not at h
  obtain ⟨ω₀, -⟩ := exists_prob_pos μ
  have hne : (Finset.univ : Finset Ω).Nonempty := ⟨ω₀, Finset.mem_univ _⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne fun ω _ => h ω
  have hc : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨ω₀⟩
  rw [μ.sum_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one_div_cancel hc.ne'] at hlt
  exact lt_irrefl _ hlt

theorem eventMass_singleton {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (ω : Ω) :
    μ.eventMass {ω} = μ.prob ω := by
  classical
  have := μ.eventMass_coe_finset {ω}
  simpa using this

/-! ### Small ranks: a heaviest row class -/

/-- **Rectangles from the rank alone.** A function whose `0/1` matrix has rank `r` has, under
every product distribution, a monochromatic rectangle of mass at least `2 ^ (-(r + 1))`. At most
`r` columns determine each row, so there are at most `2 ^ r` distinct rows; take a heaviest class
of equal rows, and the majority value of their common row under the column marginal. -/
theorem hasWeightedMonoRect_of_rank (f : X → Y → Bool) (μ : FinDist X) (ν : FinDist Y) :
    HasWeightedMonoRect f μ ν ((1 / 2 : ℝ) ^ ((boolMatrix ℝ f).rank + 1)) := by
  classical
  obtain ⟨S, hS, hdet⟩ := exists_finset_card_le_rank_cols_determine_rows (boolMatrix ℝ f)
  have hrow : ∀ x x', (∀ y ∈ S, f x y = f x' y) → f x = f x' := by
    intro x x' h
    have hM := hdet x x' fun y hy => by simp [boolMatrix, h y hy]
    funext y
    have hy := congrFun hM y
    simp only [boolMatrix, Matrix.of_apply] at hy
    cases hx : f x y <;> cases hx' : f x' y <;> simp_all
  let k : X → (S → Bool) := fun x s => f x s
  obtain ⟨p, hp⟩ := exists_inv_card_le_prob (μ.law k)
  set A : Set X := k ⁻¹' {p} with hAdef
  have hA : 1 / (Fintype.card (S → Bool) : ℝ) ≤ μ.eventMass A := by
    rw [hAdef, ← FinDist.eventMass_law, eventMass_singleton]
    exact hp
  have hAeq : ∀ x ∈ A, ∀ x' ∈ A, f x = f x' := fun x hx x' hx' =>
    hrow x x' fun y hy => congrFun ((show k x = p from hx).trans (show k x' = p from hx').symm)
      ⟨y, hy⟩
  let B : Bool → Set Y := fun b => {y | ∀ x ∈ A, f x y = b}
  have hcover : B true ∪ B false = Set.univ := by
    ext y
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hy : ∀ x ∈ A, f x y = true
    · exact Or.inl hy
    · push Not at hy
      obtain ⟨x₀, hx₀, hf⟩ := hy
      refine Or.inr fun x hx => ?_
      rw [hAeq x hx x₀ hx₀]
      simpa using hf
  have hsum : 1 ≤ ν.eventMass (B true) + ν.eventMass (B false) := by
    have := ν.eventMass_union_le (B true) (B false)
    rwa [hcover, ν.eventMass_univ] at this
  obtain ⟨b, hb⟩ : ∃ b, 1 / 2 ≤ ν.eventMass (B b) := by
    by_contra h
    push Not at h
    linarith [h true, h false]
  refine ⟨A, B b, b, fun x hx y hy _ => hy x hx, ?_⟩
  have hcard : (Fintype.card (S → Bool) : ℝ) ≤ 2 ^ (boolMatrix ℝ f).rank := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hS
  have hcpos : (0 : ℝ) < Fintype.card (S → Bool) := by
    exact_mod_cast Fintype.card_pos
  calc (1 / 2 : ℝ) ^ ((boolMatrix ℝ f).rank + 1)
      = 1 / 2 ^ (boolMatrix ℝ f).rank * (1 / 2) := by rw [pow_succ, _root_.one_div_pow]
    _ ≤ 1 / (Fintype.card (S → Bool) : ℝ) * (1 / 2) := by gcongr
    _ ≤ μ.eventMass A * ν.eventMass (B b) :=
        mul_le_mul hA hb (by norm_num) (μ.eventMass_nonneg A)

end Weighted

/-! ### Preparation: positive supports and distinct rows and columns -/

/-- **Preparation.** To find a monochromatic rectangle of mass `m` for `f` under `μ ⊗ ν`, it
suffices to find one for every function of no larger rank that has pairwise distinct rows and
columns, under every pair of marginals of full support.

The prepared function lives on the quotients of the positive supports of `μ` and `ν` by equality
of rows and of columns on those supports. Its marginals are the laws of the quotient maps. A
rectangle of the prepared function is pulled back to the points of the supports whose classes lie
in it; this keeps the mass, and the rectangle stays monochromatic at every point. -/
theorem hasWeightedMonoRect_of_prepared {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (μ : FinDist X) (ν : FinDist Y) (m : ℝ)
    (H : ∀ (X' : Type u) (Y' : Type v) [Fintype X'] [Fintype Y'] (f' : X' → Y' → Bool),
      (boolMatrix ℝ f').rank ≤ (boolMatrix ℝ f).rank →
        Function.Injective f' → Function.Injective (fun y x => f' x y) →
          ∀ (μ' : FinDist X') (ν' : FinDist Y'),
            (∀ x, 0 < μ'.prob x) → (∀ y, 0 < ν'.prob y) → HasWeightedMonoRect f' μ' ν' m) :
    HasWeightedMonoRect f μ ν m := by
  classical
  let g : {x // 0 < μ.prob x} → {y // 0 < ν.prob y} → Bool := fun x y => f x.1 y.1
  let sX : Setoid {x // 0 < μ.prob x} := Setoid.ker g
  let sY : Setoid {y // 0 < ν.prob y} := Setoid.ker fun y x => g x y
  let _ : Fintype (Quotient sX) := Fintype.ofFinite _
  let _ : Fintype (Quotient sY) := Fintype.ofFinite _
  let f' : Quotient sX → Quotient sY → Bool := fun a b => g a.out b.out
  have hf' : ∀ x y, f' (Quotient.mk sX x) (Quotient.mk sY y) = g x y := by
    intro x y
    have hx : g (Quotient.mk sX x).out = g x :=
      @Quotient.exact _ sX _ _ (Quotient.out_eq (Quotient.mk sX x))
    have hy : (fun x' => g x' (Quotient.mk sY y).out) = fun x' => g x' y :=
      @Quotient.exact _ sY _ _ (Quotient.out_eq (Quotient.mk sY y))
    show g _ _ = g x y
    rw [hx]
    exact congrFun hy x
  obtain ⟨x₀, hx₀⟩ := exists_prob_pos μ
  obtain ⟨y₀, hy₀⟩ := exists_prob_pos ν
  let φ : X → Quotient sX := fun x =>
    if h : 0 < μ.prob x then Quotient.mk sX ⟨x, h⟩ else Quotient.mk sX ⟨x₀, hx₀⟩
  let ψ : Y → Quotient sY := fun y =>
    if h : 0 < ν.prob y then Quotient.mk sY ⟨y, h⟩ else Quotient.mk sY ⟨y₀, hy₀⟩
  have hrank : (boolMatrix ℝ f').rank ≤ (boolMatrix ℝ f).rank := by
    have : boolMatrix ℝ f' =
        (boolMatrix ℝ f).submatrix (fun a => a.out.1) (fun b => b.out.1) := rfl
    rw [this]
    exact rank_submatrix_le _ _ _
  have hinj : Function.Injective f' := by
    intro a b hab
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨x', rfl⟩ := Quotient.exists_rep b
    refine Quotient.sound (show g x = g x' from ?_)
    funext y
    have := congrFun hab (Quotient.mk sY y)
    rwa [hf', hf'] at this
  have hinj' : Function.Injective fun y x => f' x y := by
    intro a b hab
    obtain ⟨y, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y', rfl⟩ := Quotient.exists_rep b
    refine Quotient.sound (show (fun x => g x y) = fun x => g x y' from ?_)
    funext x
    have := congrFun hab (Quotient.mk sX x)
    simp only at this
    rwa [hf', hf'] at this
  have hμ : ∀ a, 0 < (μ.law φ).prob a := by
    intro a
    obtain ⟨⟨x, hx⟩, rfl⟩ := Quotient.exists_rep a
    have h := μ.prob_le_law_prob_self φ x
    have hφ : φ x = Quotient.mk sX ⟨x, hx⟩ := by simp [φ, hx]
    rw [hφ] at h
    exact hx.trans_le h
  have hν : ∀ a, 0 < (ν.law ψ).prob a := by
    intro a
    obtain ⟨⟨y, hy⟩, rfl⟩ := Quotient.exists_rep a
    have h := ν.prob_le_law_prob_self ψ y
    have hψ : ψ y = Quotient.mk sY ⟨y, hy⟩ := by simp [ψ, hy]
    rw [hψ] at h
    exact hy.trans_le h
  obtain ⟨A', B', b, hmono, hmass⟩ :=
    H (Quotient sX) (Quotient sY) f' hrank hinj hinj' (μ.law φ) (ν.law ψ) hμ hν
  refine ⟨φ ⁻¹' A' ∩ {x | 0 < μ.prob x}, ψ ⁻¹' B' ∩ {y | 0 < ν.prob y}, b, ?_, ?_⟩
  · rintro x ⟨hxA, (hx : 0 < μ.prob x)⟩ y ⟨hyB, (hy : 0 < ν.prob y)⟩ -
    have hφ : φ x = Quotient.mk sX ⟨x, hx⟩ := by simp [φ, hx]
    have hψ : ψ y = Quotient.mk sY ⟨y, hy⟩ := by simp [ψ, hy]
    have := hmono (φ x) hxA (ψ y) hyB trivial
    rw [hφ, hψ] at this
    exact (hf' ⟨x, hx⟩ ⟨y, hy⟩).symm.trans this
  · have hA := μ.eventMass_inter_of_support (S := φ ⁻¹' A') (T := {x | 0 < μ.prob x})
      fun ω h => lt_of_le_of_ne (μ.nonneg ω) (Ne.symm h)
    have hB := ν.eventMass_inter_of_support (S := ψ ⁻¹' B') (T := {y | 0 < ν.prob y})
      fun ω h => lt_of_le_of_ne (ν.nonneg ω) (Ne.symm h)
    rw [hA, hB, ← FinDist.eventMass_law, ← FinDist.eventMass_law]
    exact hmass

/-- **The prepared form of the rectangle lemma implies the general form**, with the same
constant and threshold. -/
theorem weightedRectBound_of_preparedRectBound (h : PreparedRectBound.{u, v}) :
    WeightedRectBound.{u, v} := by
  obtain ⟨C, n₀, hC, H⟩ := h
  refine ⟨C, n₀, hC, fun X Y _ _ f n hn hrank μ ν => ?_⟩
  exact hasWeightedMonoRect_of_prepared f μ ν _ fun X' Y' _ _ f' hr' hi hi' μ' ν' hμ' hν' =>
    H X' Y' f' n hn (hr'.trans hrank) hi hi' μ' ν' hμ' hν'

/-! ### All ranks -/

/-- **One constant for all rank bounds `n ≥ 1`.** The rectangle lemma for `n ≥ n₀` with constant
`C`, together with the bound `2 ^ (-(n + 1))` for `n < n₀`, gives mass `exp(-C' · rate n)` for
every `n ≥ 1`, with `C' = C + n₀ / rate 1`. -/
theorem exists_forall_hasWeightedMonoRect (h : WeightedRectBound.{u, v}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool) (n : ℕ),
        1 ≤ n → (boolMatrix ℝ f).rank ≤ n →
          ∀ (μ : FinDist X) (ν : FinDist Y),
            HasWeightedMonoRect f μ ν (Real.exp (-(C * rate n))) := by
  obtain ⟨C, n₀, hC, H⟩ := h
  have hρ := rate_one_pos
  have hadd : 0 ≤ (n₀ : ℝ) / rate 1 := by positivity
  refine ⟨C + n₀ / rate 1, by linarith, fun X Y _ _ f n hn hrank μ ν => ?_⟩
  have hrn := rate_nonneg n
  rcases le_or_gt n₀ n with hle | hlt
  · refine (H X Y f n hle hrank μ ν).mono (Real.exp_le_exp.2 ?_)
    nlinarith [mul_nonneg hadd hrn]
  · refine (hasWeightedMonoRect_of_rank f μ ν).mono ?_
    have h1 : (n₀ : ℝ) ≤ (C + n₀ / rate 1) * rate n := by
      have h2 : (n₀ : ℝ) / rate 1 * rate 1 ≤ (n₀ : ℝ) / rate 1 * rate n :=
        mul_le_mul_of_nonneg_left (rate_le_rate le_rfl hn) hadd
      rw [div_mul_cancel₀ _ hρ.ne'] at h2
      nlinarith [mul_nonneg hC.le hrn]
    have hexp : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
    calc Real.exp (-((C + n₀ / rate 1) * rate n))
        ≤ Real.exp (-(n₀ : ℝ)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (-1) ^ n₀ := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 / 2 : ℝ) ^ n₀ := pow_le_pow_left₀ (Real.exp_pos _).le hexp n₀
      _ ≤ (1 / 2 : ℝ) ^ ((boolMatrix ℝ f).rank + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-! ### The rectangle exponent -/

/-- The rectangle exponent `q(s) = ⌈C · rate (s + 1) / ln 2⌉` for sign-matrix rank at most
`s`. -/
noncomputable def rectExponent (C : ℝ) (s : ℕ) : ℕ :=
  ⌈C * rate (s + 1) / Real.log 2⌉₊

/-- **The exponent expected by the protocol theorem.** If every function of `0/1` rank at most
`n ≥ 1` has a rectangle of mass `exp(-C · rate n)` under every product distribution, then
`rectExponent C` is a rectangle exponent: sign-matrix rank at most `s` gives `0/1` rank at most
`s + 1`, and the uniform marginals turn mass into relative area. -/
theorem isMonoRectExponent_rectExponent {C : ℝ} (hC : 0 < C)
    (H : ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool) (n : ℕ),
      1 ≤ n → (boolMatrix ℝ f).rank ≤ n →
        ∀ (μ : FinDist X) (ν : FinDist Y),
          HasWeightedMonoRect f μ ν (Real.exp (-(C * rate n)))) :
    IsMonoRectExponent.{u, v} (rectExponent C) := by
  intro X Y _ _ f s hs hrank
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨∅, ∅, true, IsMonoRect.empty_left _ _ _, by simp⟩
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨∅, ∅, true, IsMonoRect.empty_left _ _ _, by simp⟩
  classical
  obtain ⟨A, B, b, hmono, hmass⟩ := H X Y f (s + 1) (by omega)
    ((rank_boolMatrix_le_rank_signMatrix_add_one f).trans (by omega))
    (FinDist.uniform Finset.univ Finset.univ_nonempty)
    (FinDist.uniform Finset.univ Finset.univ_nonempty)
  rw [lowRank_eventMass_uniform_univ, lowRank_eventMass_uniform_univ] at hmass
  refine ⟨A, B, b, hmono, ?_⟩
  have ht0 : 0 ≤ C * rate (s + 1) := mul_nonneg hC.le (rate_nonneg _)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2 : Real.exp (C * rate (s + 1)) ≤ (2 : ℝ) ^ rectExponent C s := by
    have hq : C * rate (s + 1) / Real.log 2 ≤ (rectExponent C s : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hlog] at hq
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
    exact Real.exp_le_exp.2 (by linarith)
  have hx : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hy : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have h3 : Real.exp (-(C * rate (s + 1))) * ((Fintype.card X : ℝ) * Fintype.card Y) ≤
      (A.ncard : ℝ) * B.ncard := by
    rwa [div_mul_div_comm, le_div_iff₀ (by positivity)] at hmass
  have key : (Fintype.card X : ℝ) * Fintype.card Y ≤
      (2 : ℝ) ^ rectExponent C s * ((A.ncard : ℝ) * B.ncard) :=
    calc (Fintype.card X : ℝ) * Fintype.card Y
        = Real.exp (C * rate (s + 1)) *
            (Real.exp (-(C * rate (s + 1))) * ((Fintype.card X : ℝ) * Fintype.card Y)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ (2 : ℝ) ^ rectExponent C s * ((A.ncard : ℝ) * B.ncard) :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
  exact_mod_cast key

/-! ### The depth function and its recurrence -/

/-- The depth function `D(s) = ⌈B · rate (s + 1)⌉` for sign-matrix rank at most `s`. -/
noncomputable def depth (B : ℝ) (s : ℕ) : ℕ :=
  ⌈B * rate (s + 1)⌉₊

/-- **The phase recurrence** of `SqrtRank.NisanWigdersonBound` for `q = rectExponent C` and
`D = depth (18 (4C + 25))`. With `R = rate (k + 1) ≥ 1`: the contraction gives
`D(⌊3k/4⌋) ≤ (17/18) B R + 1`, and the phase costs at most `(4C + 4) R + 20`. -/
theorem depth_recurrence {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 2 ≤ k) :
    depth (18 * (4 * C + 25)) (3 * k / 4) + 2 * rectExponent C k + 2 * Nat.clog 2 (k + 1) + 16 ≤
      depth (18 * (4 * C + 25)) k := by
  have hR1 : 1 ≤ rate (k + 1) := one_le_rate (by omega)
  have hR' : rate (3 * k / 4 + 1) ≤ 17 / 18 * rate (k + 1) :=
    rate_le_of_six_mul_le (by omega) (by omega)
  have hR'0 := rate_nonneg (3 * k / 4 + 1)
  have hlog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hB : (0 : ℝ) ≤ 18 * (4 * C + 25) := by linarith
  have hceil : (depth (18 * (4 * C + 25)) (3 * k / 4) : ℝ) ≤
      18 * (4 * C + 25) * rate (3 * k / 4 + 1) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hB hR'0)).le
  have hCR : 0 < C * rate (k + 1) := mul_pos hC (by linarith)
  have hq : (rectExponent C k : ℝ) ≤ 2 * (C * rate (k + 1)) + 1 := by
    have h1 : (rectExponent C k : ℝ) < C * rate (k + 1) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : C * rate (k + 1) / Real.log 2 ≤ 2 * (C * rate (k + 1)) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hclog : (Nat.clog 2 (k + 1) : ℝ) ≤ 2 * rate (k + 1) + 1 := by
    have h1 := lowRank_natClog_two_le_logb_add_one (n := k + 1) (by omega)
    have hl := one_le_log_and_log_le_rate (n := k + 1) (by omega)
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h3 : Real.logb 2 ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.log (2 * ((k + 1 : ℕ) : ℝ)) := by
      unfold Real.logb
      rw [div_le_iff₀ (by linarith)]
      have h4 : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (2 * ((k + 1 : ℕ) : ℝ)) :=
        Real.log_le_log hk1 (by linarith)
      nlinarith
    linarith
  have hBR' : 18 * (4 * C + 25) * rate (3 * k / 4 + 1) ≤
      18 * (4 * C + 25) * (17 / 18 * rate (k + 1)) := mul_le_mul_of_nonneg_left hR' hB
  have key : ((depth (18 * (4 * C + 25)) (3 * k / 4) + 2 * rectExponent C k +
      2 * Nat.clog 2 (k + 1) + 16 : ℕ) : ℝ) ≤ 18 * (4 * C + 25) * rate (k + 1) := by
    push_cast
    nlinarith
  exact_mod_cast key.trans (Nat.le_ceil _)

theorem two_le_depth_one {C : ℝ} (hC : 0 < C) : 2 ≤ depth (18 * (4 * C + 25)) 1 := by
  have hR1 : 1 ≤ rate (1 + 1) := one_le_rate (by omega)
  refine Nat.lt_ceil.2 ?_
  push_cast
  nlinarith

/-! ### The main bound, conditionally -/

/-- **The protocol, with its explicit depth.** Given rectangles at all rank bounds with constant
`C`, a function whose `0/1` matrix has rank `r` has a protocol of depth
`depth (18 (4C + 25)) (r + 1) = ⌈18 (4C + 25) · rate (r + 2)⌉`: its sign matrix has rank at most
`r + 1`, and `SqrtRank.nisanWigdersonBound` applies with `q = rectExponent C`. -/
theorem hasProtocol_depth_of_forall_hasWeightedMonoRect {C : ℝ} (hC : 0 < C)
    (H : ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool) (n : ℕ),
      1 ≤ n → (boolMatrix ℝ f).rank ≤ n →
        ∀ (μ : FinDist X) (ν : FinDist Y),
          HasWeightedMonoRect f μ ν (Real.exp (-(C * rate n))))
    {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    HasProtocol (Problem.total f) (depth (18 * (4 * C + 25)) ((boolMatrix ℝ f).rank + 1)) :=
  nisanWigdersonBound.{u, v} (rectExponent C) (depth (18 * (4 * C + 25)))
    (isMonoRectExponent_rectExponent hC H) (two_le_depth_one hC)
    (fun _ hk => depth_recurrence hC hk) X Y f ((boolMatrix ℝ f).rank + 1)
    (rank_signMatrix_le_rank_boolMatrix_add_one f)

/-- **The main bound from rectangles at all ranks.** The rectangle conclusion is the hypothesis
at `n = r`. The protocol comes from `SqrtRank.nisanWigdersonBound` at sign-matrix rank at most
`r + 1`, of depth `⌈B · rate (r + 2)⌉ ≤ (B + 1) · 4374 · rate r` with `B = 18 (4C + 25)`. -/
theorem mainBound_of_forall_hasWeightedMonoRect {C : ℝ} (hC : 0 < C)
    (H : ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool) (n : ℕ),
      1 ≤ n → (boolMatrix ℝ f).rank ≤ n →
        ∀ (μ : FinDist X) (ν : FinDist Y),
          HasWeightedMonoRect f μ ν (Real.exp (-(C * rate n)))) :
    MainBound.{u, v} := by
  refine ⟨max C ((18 * (4 * C + 25) + 1) * 4374), lt_max_of_lt_left hC, ?_⟩
  intro X Y _ _ _ _ f r hr
  have hrate : 0 ≤ rate r := rate_nonneg r
  constructor
  · have hproto := hasProtocol_depth_of_forall_hasWeightedMonoRect hC H f
    have h1 : (detComplexity (Problem.total f) : ℝ) ≤ depth (18 * (4 * C + 25)) (r + 1) := by
      exact_mod_cast detComplexity_le hproto
    have hB : (0 : ℝ) ≤ 18 * (4 * C + 25) := by linarith
    have h2 : (depth (18 * (4 * C + 25)) (r + 1) : ℝ) ≤
        18 * (4 * C + 25) * rate (r + 2) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hB (rate_nonneg _))).le
    have h3 := rate_add_two_le hr
    have h4 : 1 ≤ rate (r + 2) := one_le_rate (by omega)
    have h5 : (18 * (4 * C + 25) + 1) * rate (r + 2) ≤
        (18 * (4 * C + 25) + 1) * (4374 * rate r) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h6 : (18 * (4 * C + 25) + 1) * 4374 * rate r ≤
        max C ((18 * (4 * C + 25) + 1) * 4374) * rate r :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hrate
    nlinarith
  · intro μ ν
    refine (H X Y f r hr le_rfl μ ν).mono (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_right
      (le_max_left C ((18 * (4 * C + 25) + 1) * 4374)) hrate
    linarith

/-- **The first milestone.** The rectangle lemma (`WeightedRectBound`) implies the main bound:
the same rectangle guarantee at every rank `r ≥ 1`, and deterministic protocols of depth
`O(rate r)`. -/
theorem mainBound_of_weightedRectBound (h : WeightedRectBound.{u, v}) : MainBound.{u, v} := by
  obtain ⟨C, hC, H⟩ := exists_forall_hasWeightedMonoRect h
  exact mainBound_of_forall_hasWeightedMonoRect hC H

/-- The main bound from the prepared form of the rectangle lemma. -/
theorem mainBound_of_preparedRectBound (h : PreparedRectBound.{u, v}) : MainBound.{u, v} :=
  mainBound_of_weightedRectBound (weightedRectBound_of_preparedRectBound h)

end CommunicationComplexity.CubeRootRank
