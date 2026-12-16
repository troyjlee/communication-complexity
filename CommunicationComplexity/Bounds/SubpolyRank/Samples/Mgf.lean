import CommunicationComplexity.Bounds.SubpolyRank.Samples.Pins

/-!
# §5.1: exponential tails for independent labels, (5.2)

Luo's (5.2) (§5.1 of *A Subpolynomial Bound for the Log-Rank Problem*, Hexagon 2612.02635v1,
lines 908–917): on a law regular at `K` (inequality (5.1), `Regular`), a test `0 ⪯ M ⪯ I` on
the tensor square with independent mean `E_{i,j}[g] ≤ 1/K`, `g(i, j) = (v_i ⊗ v_j)^T M (v_i ⊗ v_j)`,
has

* `tail_of_regular`: `Pr_{i,j}{K g(i, j) > 10 + 6s} ≤ 2 e^{-s}` for `s ≥ 0`;
* `mgfOfRegular : MgfOfRegular`: `E_{i,j}[e^{K g(i, j)/64}] ≤ 2`.

Both `j ↦ g(i, j)` and `i ↦ E_j g(i, j)` are quadratic forms `x ↦ x^T N x` with `0 ⪯ N ⪯ I`
(`exists_isContr_right`, `exists_isContr_avg`), because `‖v_j‖ ≤ 1`; (5.1) is applied to their upper level sets
(`mass_le_of_regular`): first the set where `K E_j g(i, j) > 4 + 2s` has mass at most `e^{-s}`,
then for every other `i` the set of `j` with `K g(i, j) > 10 + 6s`.

## Differences from the paper

The paper bounds the exponential moment by the integral `e^{10/64}(1 + 12/58)`. Here the tail
bound is used only at the integers `s = n` (`exp_div_le_bucket` writes `e^{x/64}` as a sum of
increments over unit buckets), which gives the constant
`e^{10/64}(1 + 2(e^{6/64} - 1)/(1 - e^{-58/64}))` (about `1.55`); `bucket_const_le_two` checks
that it is at most `2`. No integral is needed.
-/

namespace CommunicationComplexity.SubpolyRank.Samples

open Matrix Real

/-! ### Quadratic forms of contractions -/

section Quad

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem quad_nonneg_of_isContr {M : Matrix κ κ ℝ} (hM : IsContr M) (x : κ → ℝ) :
    0 ≤ quad M x := by
  have := hM.1.dotProduct_mulVec_nonneg x
  rwa [star_trivial] at this

theorem quad_le_of_isContr {M : Matrix κ κ ℝ} (hM : IsContr M) (x : κ → ℝ) :
    quad M x ≤ x ⬝ᵥ x := by
  have := hM.2.dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at this
  rw [quad_def]
  linarith

/-- A symmetric matrix with `0 ≤ x^T N x ≤ x^T x` satisfies `0 ⪯ N ⪯ I`. -/
theorem isContr_of_quad {N : Matrix κ κ ℝ} (hN : N.IsHermitian) (h0 : ∀ x, 0 ≤ quad N x)
    (h1 : ∀ x, quad N x ≤ x ⬝ᵥ x) : IsContr N := by
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg hN fun x => ?_,
    PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_⟩
  · rw [star_trivial]
    exact h0 x
  · rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hN.eq]
  · rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub]
    have := h1 x
    rw [quad_def] at this
    linarith

omit [DecidableEq κ] in
/-- `‖u ⊗ x‖² = ‖u‖² ‖x‖²`. -/
theorem tv_dotProduct (u x : κ → ℝ) : tv u x ⬝ᵥ tv u x = (u ⬝ᵥ u) * (x ⬝ᵥ x) := by
  rw [dotProduct, Fintype.sum_prod_type, dotProduct, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [tv_apply]
  ring

omit [DecidableEq κ] in
/-- `x ↦ x^T (B^T N B) x` is `x ↦ (Bx)^T N (Bx)`. -/
theorem quad_conj {n : Type*} [Fintype n] (N : Matrix n n ℝ) (B : Matrix n κ ℝ) (x : κ → ℝ) :
    quad (Bᴴ * N * B) x = quad N (B *ᵥ x) := by
  rw [quad_def, quad_def, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    conjTranspose_eq_transpose_of_trivial, vecMul_transpose]

/-- If `0 ⪯ N ⪯ I` and `B` does not increase lengths, then `0 ⪯ B^T N B ⪯ I`. -/
theorem isContr_conj {n : Type*} [Fintype n] [DecidableEq n] {N : Matrix n n ℝ}
    (hN : IsContr N) {B : Matrix n κ ℝ} (hB : ∀ x, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ x ⬝ᵥ x) :
    IsContr (Bᴴ * N * B) := by
  refine isContr_of_quad (isHermitian_conjTranspose_mul_mul B hN.1.1) (fun x => ?_) (fun x => ?_)
  · rw [quad_conj]
    exact quad_nonneg_of_isContr hN _
  · rw [quad_conj]
    exact (quad_le_of_isContr hN _).trans (hB x)

omit [DecidableEq κ] in
/-- `x ↦ u ⊗ x`, as a matrix. -/
theorem exists_mulVec_tv_right (u : κ → ℝ) :
    ∃ B : Matrix (κ × κ) κ ℝ, ∀ x, B *ᵥ x = tv u x := by
  classical
  refine ⟨Matrix.of fun aq q' => u aq.1 * if aq.2 = q' then 1 else 0, fun x => ?_⟩
  funext aq
  simp only [mulVec, dotProduct, of_apply, tv_apply, mul_assoc, ← Finset.mul_sum, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [DecidableEq κ] in
/-- `x ↦ x ⊗ u`, as a matrix. -/
theorem exists_mulVec_tv_left (u : κ → ℝ) :
    ∃ B : Matrix (κ × κ) κ ℝ, ∀ x, B *ᵥ x = tv x u := by
  classical
  refine ⟨Matrix.of fun aq a' => u aq.2 * if aq.1 = a' then 1 else 0, fun x => ?_⟩
  funext aq
  simp only [mulVec, dotProduct, of_apply, tv_apply, mul_assoc, ← Finset.mul_sum, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- **Partial tests.** For `0 ⪯ M ⪯ I` on the tensor square and `‖u‖ ≤ 1`, the form
`x ↦ (u ⊗ x)^T M (u ⊗ x)` is `x ↦ x^T N x` for some `0 ⪯ N ⪯ I`. -/
theorem exists_isContr_right {M : Matrix (κ × κ) (κ × κ) ℝ} (hM : IsContr M) {u : κ → ℝ}
    (hu : u ⬝ᵥ u ≤ 1) : ∃ N : Matrix κ κ ℝ, IsContr N ∧ ∀ x, quad N x = quad M (tv u x) := by
  obtain ⟨B, hB⟩ := exists_mulVec_tv_right u
  refine ⟨Bᴴ * M * B, isContr_conj hM fun x => ?_, fun x => by rw [quad_conj, hB]⟩
  rw [hB, tv_dotProduct]
  calc (u ⬝ᵥ u) * (x ⬝ᵥ x) ≤ 1 * (x ⬝ᵥ x) :=
        mul_le_mul_of_nonneg_right hu (dotProduct_self_star_nonneg x)
    _ = x ⬝ᵥ x := one_mul _

/-- **Averaged tests.** For `0 ⪯ M ⪯ I` on the tensor square and a list `v` in the unit ball,
the form `x ↦ E_y[(x ⊗ v_y)^T M (x ⊗ v_y)]` is `x ↦ x^T N x` for some `0 ⪯ N ⪯ I`. -/
theorem exists_isContr_avg {Y : Type*} [Fintype Y] {M : Matrix (κ × κ) (κ × κ) ℝ}
    (hM : IsContr M) (p : FinDist Y) {v : Y → κ → ℝ} (hv : ∀ y, v y ⬝ᵥ v y ≤ 1) :
    ∃ N : Matrix κ κ ℝ, IsContr N ∧
      ∀ x, quad N x = ∑ y, p.prob y * quad M (tv x (v y)) := by
  choose B hB using fun y => exists_mulVec_tv_left (v y)
  have hq : ∀ x, quad (∑ y, p.prob y • ((B y)ᴴ * M * B y)) x =
      ∑ y, p.prob y * quad M (tv x (v y)) := by
    intro x
    rw [quad_def, sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_mulVec, dotProduct_smul, ← quad_def, quad_conj, hB, smul_eq_mul]
  refine ⟨∑ y, p.prob y • ((B y)ᴴ * M * B y), isContr_of_quad ?_ (fun x => ?_) (fun x => ?_), hq⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [transpose_smul, ← conjTranspose_eq_transpose_of_trivial,
      (isHermitian_conjTranspose_mul_mul (B y) hM.1.1).eq]
  · rw [hq]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (p.nonneg y) (quad_nonneg_of_isContr hM _)
  · rw [hq]
    calc ∑ y, p.prob y * quad M (tv x (v y)) ≤ ∑ y, p.prob y * (x ⬝ᵥ x) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (p.nonneg y)
          calc quad M (tv x (v y)) ≤ tv x (v y) ⬝ᵥ tv x (v y) := quad_le_of_isContr hM _
            _ = (x ⬝ᵥ x) * (v y ⬝ᵥ v y) := tv_dotProduct x (v y)
            _ ≤ (x ⬝ᵥ x) * 1 :=
                mul_le_mul_of_nonneg_left (hv y) (dotProduct_self_star_nonneg x)
            _ = x ⬝ᵥ x := mul_one _
      _ = x ⬝ᵥ x := by rw [← Finset.sum_mul, p.sum_eq_one, one_mul]

end Quad

/-! ### Level sets under (5.1) -/

section Tail

variable {Y κ : Type*} [Fintype Y] [Fintype κ] [DecidableEq κ]

/-- The conditional mean of `f` on an event where `f > θ` is at least `θ`. -/
theorem le_sum_cond_of_lt (p : FinDist Y) {B : Set Y} (hB : 0 < p.eventMass B) {f : Y → ℝ}
    {θ : ℝ} (hf : ∀ y ∈ B, θ < f y) : θ ≤ ∑ y, (p.cond B hB).prob y * f y := by
  calc θ = ∑ y, (p.cond B hB).prob y * θ := by
        rw [← Finset.sum_mul, (p.cond B hB).sum_eq_one, one_mul]
    _ ≤ ∑ y, (p.cond B hB).prob y * f y := by
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hy : y ∈ B
        · exact mul_le_mul_of_nonneg_left (hf y hy).le ((p.cond B hB).nonneg y)
        · rw [FinDist.cond_prob_of_notMem p hB hy, zero_mul, zero_mul]

/-- **Upper level sets under (5.1).** If `2 E[v^T N v] + 2 (1 + s)/K ≤ θ`, the set where
`v^T N v > θ` has mass at most `e^{-s}`. -/
theorem mass_le_of_regular {p : FinDist Y} {v : Y → κ → ℝ} {K : ℝ} (hreg : Regular p v K)
    (hK : 0 < K) {N : Matrix κ κ ℝ} (hN : IsContr N) {s θ : ℝ}
    (hθ : 2 * ∑ y, p.prob y * quad N (v y) + 2 * (1 + s) / K ≤ θ) :
    p.eventMass {y | θ < quad N (v y)} ≤ Real.exp (-s) := by
  by_contra hcon
  push Not at hcon
  have hB : 0 < p.eventMass {y | θ < quad N (v y)} := lt_trans (Real.exp_pos _) hcon
  have hlog : -s < Real.log (p.eventMass {y | θ < quad N (v y)}) :=
    (Real.lt_log_iff_exp_lt hB).2 hcon
  have h1 := hreg _ hB N hN
  have h2 := le_sum_cond_of_lt p hB (f := fun y => quad N (v y)) (θ := θ) fun y hy => hy
  have h3 : 2 * (1 - Real.log (p.eventMass {y | θ < quad N (v y)})) / K < 2 * (1 + s) / K :=
    div_lt_div_of_pos_right (by linarith) hK
  linarith

/-- **The tail bound of (5.2).** For a law regular at `K > 0`, a list in the unit ball and a test
`0 ⪯ M ⪯ I` with independent mean at most `1/K`: `Pr_{i,j}{10 + 6s < K g(i, j)} ≤ 2 e^{-s}`
(trivial for `s < 0`; the paper takes `s ≥ 0`). -/
theorem tail_of_regular {p : FinDist Y} {v : Y → κ → ℝ} (hv : ∀ y, v y ⬝ᵥ v y ≤ 1) {K : ℝ}
    (hK : 0 < K) (hreg : Regular p v K) {M : Matrix (κ × κ) (κ × κ) ℝ} (hM : IsContr M)
    (hmean : ∑ y, ∑ y', p.prob y * p.prob y' * quad M (tv (v y) (v y')) ≤ K⁻¹) (s : ℝ) :
    ∑ y, ∑ y', p.prob y * p.prob y' *
        (if 10 + 6 * s < K * quad M (tv (v y) (v y')) then 1 else 0) ≤ 2 * Real.exp (-s) := by
  classical
  obtain ⟨Nbar, hNbar, hqbar⟩ := exists_isContr_avg hM p hv
  have hmean' : ∑ y, p.prob y * quad Nbar (v y) ≤ K⁻¹ := by
    simp only [hqbar, Finset.mul_sum]
    simpa only [mul_assoc] using hmean
  -- the first level set
  have hBmass : p.eventMass {y | (4 + 2 * s) / K < quad Nbar (v y)} ≤ Real.exp (-s) := by
    refine mass_le_of_regular hreg hK hNbar ?_
    have e : (4 + 2 * s) / K = 2 * K⁻¹ + 2 * (1 + s) / K := by
      field_simp
      ring
    rw [e]
    linarith
  -- the second level sets
  have hrow : ∀ y, quad Nbar (v y) ≤ (4 + 2 * s) / K →
      ∑ y', p.prob y' * (if 10 + 6 * s < K * quad M (tv (v y) (v y')) then 1 else 0) ≤
        Real.exp (-s) := by
    intro y hy
    obtain ⟨N, hN, hqN⟩ := exists_isContr_right hM (hv y)
    have hmass := mass_le_of_regular (s := s) (θ := (10 + 6 * s) / K) hreg hK hN (by
      have e1 : ∑ y', p.prob y' * quad N (v y') = quad Nbar (v y) := by
        rw [hqbar]
        simp only [hqN]
      rw [e1]
      have e : (10 + 6 * s) / K = 2 * ((4 + 2 * s) / K) + 2 * (1 + s) / K := by
        field_simp
        ring
      rw [e]
      linarith)
    refine le_trans (le_of_eq ?_) hmass
    rw [FinDist.eventMass_eq_sum_ite]
    refine Finset.sum_congr rfl fun y' _ => ?_
    simp only [Set.mem_ofPred_eq, hqN, div_lt_iff₀' hK]
    split_ifs <;> ring
  have hbound : ∀ y, ∑ y', p.prob y' *
      (if 10 + 6 * s < K * quad M (tv (v y) (v y')) then 1 else 0) ≤
      (if (4 + 2 * s) / K < quad Nbar (v y) then 1 else 0) + Real.exp (-s) := by
    intro y
    by_cases hy : (4 + 2 * s) / K < quad Nbar (v y)
    · rw [ite_eq_left hy]
      have : ∑ y', p.prob y' * (if 10 + 6 * s < K * quad M (tv (v y) (v y')) then 1 else 0) ≤
          ∑ y', p.prob y' := Finset.sum_le_sum fun y' _ => by
        split_ifs
        · rw [mul_one]
        · rw [mul_zero]
          exact p.nonneg y'
      rw [p.sum_eq_one] at this
      linarith [Real.exp_pos (-s)]
    · rw [ite_eq_right hy, zero_add]
      exact hrow y (not_lt.1 hy)
  calc ∑ y, ∑ y', p.prob y * p.prob y' *
        (if 10 + 6 * s < K * quad M (tv (v y) (v y')) then 1 else 0)
      = ∑ y, p.prob y * ∑ y', p.prob y' *
          (if 10 + 6 * s < K * quad M (tv (v y) (v y')) then 1 else 0) := by
        simp only [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ y, p.prob y *
          ((if (4 + 2 * s) / K < quad Nbar (v y) then 1 else 0) + Real.exp (-s)) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hbound y) (p.nonneg y)
    _ = p.eventMass {y | (4 + 2 * s) / K < quad Nbar (v y)} + Real.exp (-s) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_eq_one, one_mul]
        rw [FinDist.eventMass_eq_sum_ite]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Set.mem_ofPred_eq]
        split_ifs <;> ring
    _ ≤ 2 * Real.exp (-s) := by linarith

end Tail

/-! ### From tails to the exponential moment -/

/-- The increment `e^{6(n+1)/64} - e^{6n/64}` of `e^{x/64}` over the `n`-th bucket. -/
noncomputable def bucketInc (n : ℕ) : ℝ := Real.exp (6 * ((n : ℝ) + 1) / 64) - Real.exp (6 * n / 64)

theorem bucketInc_nonneg (n : ℕ) : 0 ≤ bucketInc n :=
  sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))

theorem bucketInc_mul_exp (n : ℕ) :
    bucketInc n * Real.exp (-(n : ℝ)) = (Real.exp (6 / 64) - 1) * Real.exp (-(58 / 64)) ^ n := by
  rw [bucketInc, ← Real.exp_nat_mul]
  have e1 : Real.exp (6 * ((n : ℝ) + 1) / 64) = Real.exp (6 / 64) * Real.exp (6 * n / 64) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (6 * (n : ℝ) / 64) * Real.exp (-(n : ℝ)) =
      Real.exp ((n : ℝ) * (-(58 / 64))) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, ← e2]
  ring

/-- `e^{x/64} ≤ e^{10/64} (1 + ∑_{n < N} (e^{6(n+1)/64} - e^{6n/64}) [x > 10 + 6n])` for
`x ≤ 10 + 6N`. -/
theorem exp_div_le_bucket (x : ℝ) :
    ∀ N : ℕ, x ≤ 10 + 6 * N →
      Real.exp (x / 64) ≤ Real.exp (10 / 64) * (1 + ∑ n ∈ Finset.range N,
        bucketInc n * (if 10 + 6 * (n : ℝ) < x then 1 else 0)) := by
  intro N
  induction N with
  | zero =>
    intro hx
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, mul_one]
    exact Real.exp_le_exp.2 (by push_cast at hx; linarith)
  | succ N ih =>
    intro hx
    rw [Finset.sum_range_succ]
    by_cases hxN : x ≤ 10 + 6 * N
    · have h0 : ¬ (10 + 6 * (N : ℝ) < x) := not_lt.2 hxN
      rw [ite_eq_right h0, mul_zero, add_zero]
      exact ih hxN
    · push Not at hxN
      have hall : ∀ n ∈ Finset.range N, (10 + 6 * (n : ℝ) < x) := by
        intro n hn
        have : (n : ℝ) < N := by exact_mod_cast Finset.mem_range.1 hn
        linarith
      rw [Finset.sum_congr rfl fun n hn => by rw [ite_eq_left (hall n hn), mul_one],
        ite_eq_left hxN, mul_one]
      have htel : ∑ n ∈ Finset.range N, bucketInc n = Real.exp (6 * N / 64) - 1 := by
        have := Finset.sum_range_sub (fun n : ℕ => Real.exp (6 * n / 64)) N
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, zero_div,
          Real.exp_zero] at this
        exact this
      rw [htel]
      have : Real.exp (10 / 64) * (1 + (Real.exp (6 * N / 64) - 1 + bucketInc N)) =
          Real.exp ((10 + 6 * (N + 1)) / 64) := by
        rw [bucketInc, show (10 + 6 * ((N : ℝ) + 1)) / 64 = 10 / 64 + 6 * (N + 1) / 64 by ring,
          Real.exp_add]
        ring
      rw [this]
      refine Real.exp_le_exp.2 ?_
      push_cast at hx
      linarith

/-- `e^{10/64} (1 + 2 (e^{6/64} - 1) / (1 - e^{-58/64})) ≤ 2`. -/
theorem bucket_const_le_two :
    Real.exp (10 / 64) * (1 + 2 * (Real.exp (6 / 64) - 1) / (1 - Real.exp (-(58 / 64)))) ≤ 2 := by
  have hA : Real.exp (10 / 64) ≤ 32 / 27 := by
    have h := Real.add_one_le_exp (-(10 / 64 : ℝ))
    have hpos := Real.exp_pos (10 / 64 : ℝ)
    have e : Real.exp (10 / 64) * Real.exp (-(10 / 64)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  have hB : Real.exp (6 / 64) ≤ 32 / 29 := by
    have h := Real.add_one_le_exp (-(6 / 64 : ℝ))
    have hpos := Real.exp_pos (6 / 64 : ℝ)
    have e : Real.exp (6 / 64) * Real.exp (-(6 / 64)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  have hB1 : 1 ≤ Real.exp (6 / 64) := Real.one_le_exp (by norm_num)
  have hr : Real.exp (-(58 / 64)) ≤ 32 / 61 := by
    have h := Real.add_one_le_exp (58 / 64 : ℝ)
    have hpos := Real.exp_pos (-(58 / 64) : ℝ)
    have e : Real.exp (58 / 64) * Real.exp (-(58 / 64)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  have hden : (29 : ℝ) / 61 ≤ 1 - Real.exp (-(58 / 64)) := by linarith
  have ht : 2 * (Real.exp (6 / 64) - 1) / (1 - Real.exp (-(58 / 64))) ≤ 366 / 841 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hA0 := Real.exp_pos (10 / 64 : ℝ)
  have ht0 : 0 ≤ 2 * (Real.exp (6 / 64) - 1) / (1 - Real.exp (-(58 / 64))) :=
    div_nonneg (by linarith) (by linarith)
  nlinarith

/-- **From integer tails to the exponential moment.** For weights `w ≥ 0` summing to one and
`X ≤ 10 + 6N`, if `∑ w [X > 10 + 6n] ≤ 2 e^{-n}` for every `n`, then `∑ w e^{X/64} ≤ 2`. -/
theorem sum_exp_le_two {I : Type*} [Fintype I] {w X : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) {N : ℕ} (hXN : ∀ i, X i ≤ 10 + 6 * N)
    (htail : ∀ n : ℕ, ∑ i, w i * (if 10 + 6 * (n : ℝ) < X i then 1 else 0) ≤
      2 * Real.exp (-(n : ℝ))) :
    ∑ i, w i * Real.exp (X i / 64) ≤ 2 := by
  set r := Real.exp (-(58 / 64)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hgeom : ∑ n ∈ Finset.range N, r ^ n ≤ 1 / (1 - r) := by
    have e : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
      rw [← neg_sub (1 : ℝ) (r ^ N), ← neg_sub (1 : ℝ) r, neg_div_neg_eq]
    rw [geom_sum_eq hr1.ne N, e]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 N]) (by linarith)
  have hE0 := Real.exp_pos (10 / 64 : ℝ)
  have hc6 : 0 ≤ Real.exp (6 / 64) - 1 := sub_nonneg.2 (Real.one_le_exp (by norm_num))
  calc ∑ i, w i * Real.exp (X i / 64)
      ≤ ∑ i, w i * (Real.exp (10 / 64) * (1 + ∑ n ∈ Finset.range N, bucketInc n * (if 10 + 6 * (n : ℝ) < X i then 1 else 0))) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (exp_div_le_bucket (X i) N (hXN i)) (hw i)
    _ = Real.exp (10 / 64) * (1 + ∑ n ∈ Finset.range N, bucketInc n * ∑ i, w i * (if 10 + 6 * (n : ℝ) < X i then 1 else 0)) := by
        have e : ∀ i, w i * (Real.exp (10 / 64) * (1 + ∑ n ∈ Finset.range N,
            bucketInc n * (if 10 + 6 * (n : ℝ) < X i then 1 else 0))) =
            Real.exp (10 / 64) * w i + Real.exp (10 / 64) * ∑ n ∈ Finset.range N,
              bucketInc n * (w i * (if 10 + 6 * (n : ℝ) < X i then 1 else 0)) := by
          intro i
          have h : w i * ∑ n ∈ Finset.range N,
              bucketInc n * (if 10 + 6 * (n : ℝ) < X i then 1 else 0) = ∑ n ∈ Finset.range N,
                bucketInc n * (w i * (if 10 + 6 * (n : ℝ) < X i then 1 else 0)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => by ring
          linear_combination Real.exp (10 / 64) * h
        rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, ← Finset.mul_sum, hw1,
          ← Finset.mul_sum, Finset.sum_comm, mul_add, mul_one]
        congr 2
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
    _ ≤ Real.exp (10 / 64) * (1 + ∑ n ∈ Finset.range N, bucketInc n * (2 * Real.exp (-(n : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun n _ =>
          mul_le_mul_of_nonneg_left (htail n) (bucketInc_nonneg n))) hE0.le
    _ = Real.exp (10 / 64) * (1 + 2 * (Real.exp (6 / 64) - 1) * ∑ n ∈ Finset.range N, r ^ n) := by
        congr 2
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_left_comm, bucketInc_mul_exp n]
        ring
    _ ≤ Real.exp (10 / 64) * (1 + 2 * (Real.exp (6 / 64) - 1) / (1 - r)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hE0.le
        calc 2 * (Real.exp (6 / 64) - 1) * ∑ n ∈ Finset.range N, r ^ n
            ≤ 2 * (Real.exp (6 / 64) - 1) * (1 / (1 - r)) :=
              mul_le_mul_of_nonneg_left hgeom (by linarith)
          _ = 2 * (Real.exp (6 / 64) - 1) / (1 - r) := by ring
    _ ≤ 2 := bucket_const_le_two

/-- **(5.2).** On a law regular at `K > 0` (inequality (5.1)), for a list in the unit ball and a
test `0 ⪯ M ⪯ I` with independent mean at most `1/K`, `E_{i,j}[e^{K g(i, j)/64}] ≤ 2`. -/
theorem mgfBound_of_regular {Y κ : Type*} [Fintype Y] [Fintype κ] [DecidableEq κ]
    {p : FinDist Y} {v : Y → κ → ℝ} (hv : ∀ y, v y ⬝ᵥ v y ≤ 1) {K : ℝ} (hK : 0 < K)
    (hreg : Regular p v K) : MgfBound p v K := by
  intro M hM hmean
  -- `K g ≤ K ≤ 10 + 6 ⌈K⌉₊`
  have hX : ∀ q : Y × Y, K * quad M (tv (v q.1) (v q.2)) ≤ 10 + 6 * (⌈K⌉₊ : ℕ) := by
    intro q
    have h1 : quad M (tv (v q.1) (v q.2)) ≤ 1 := by
      calc quad M (tv (v q.1) (v q.2)) ≤ tv (v q.1) (v q.2) ⬝ᵥ tv (v q.1) (v q.2) :=
            quad_le_of_isContr hM _
        _ = (v q.1 ⬝ᵥ v q.1) * (v q.2 ⬝ᵥ v q.2) := tv_dotProduct _ _
        _ ≤ 1 * 1 := mul_le_mul (hv _) (hv _) (dotProduct_self_star_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h2 : K * quad M (tv (v q.1) (v q.2)) ≤ K := by
      calc K * quad M (tv (v q.1) (v q.2)) ≤ K * 1 := mul_le_mul_of_nonneg_left h1 hK.le
        _ = K := mul_one K
    have h3 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
    linarith
  have h := sum_exp_le_two (I := Y × Y) (w := fun q => p.prob q.1 * p.prob q.2)
    (X := fun q => K * quad M (tv (v q.1) (v q.2))) (N := ⌈K⌉₊)
    (fun q => mul_nonneg (p.nonneg _) (p.nonneg _))
    (by rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum, p.sum_eq_one, mul_one])
    hX (fun n => by
      rw [Fintype.sum_prod_type]
      exact tail_of_regular hv hK hreg hM hmean n)
  rw [Fintype.sum_prod_type] at h
  exact h

/-- **(5.2)**, as pinned. -/
theorem mgfOfRegular : MgfOfRegular :=
  fun _ _ _ _ _ _ _ hv _ hK hreg => mgfBound_of_regular hv hK hreg

end CommunicationComplexity.SubpolyRank.Samples
