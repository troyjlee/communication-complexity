import CommunicationComplexity.Bounds.SubpolyRank.Samples.LowRankWindow
import CommunicationComplexity.Bounds.SubpolyRank.Samples.Klein

/-!
# §5.2: the spectral windows of `C_u`

The first half of §5.2 of the paper after the two restrictions ("Finding a low-rank
projection", lines 934–946): diagonalize `C_u = E_ν[u u^T]`, split its positive spectrum into the
dyadic classes `(2^{-n-1}, 2^{-n}]` (`cls`, `cls_spec`), drop the classes `n ≥ m` (mean squared
norm `≤ rank C_u · 2^{-m} ≤ ε`), and pick by pigeonhole two classes `J₁`, `J₂` with
`E_ν quad M (a ⊗ b) ≥ 3δ` for `a = u|_{J₁}`, `b = u|_{J₂}` (`exists_mem_ge`). The window then
meets the hypotheses of `core_of_window` with `α = 2^{-n₁}`, `β = 2^{-n₂}`
(`C_u ⊗ C_u ⪰ (α β / 4) (E₁ ⊗ E₂)`, line 949).

Decisions recorded here: the number of classes `m` and the omitted mass `ε` are parameters
(`core_of_spread`); the pigeonhole uses `q(∑_{r ∈ s} x_r) ≤ |s| ∑ q(x_r)` and
`q(x + e) ≤ 2 q(x) + 2 q(e)` in place of the paper's root-mean-square triangle inequality, so it
needs `6 δ m⁴ + 8 ε ≤ E quad M (u ⊗ u)` (the paper's constants differ; both are absorbed by the
final threshold on `k`).
-/

namespace CommunicationComplexity.SubpolyRank.Samples.LowRank

open Matrix CubeRootRank
open scoped Kronecker

/-! ### Coordinate windows -/

section Window

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The restriction `ℝ^ι → ℝ^J` to the coordinates in a finset `J`, as a matrix. -/
def rst (J : Finset ι) : Matrix J ι ℝ := Matrix.of fun q c => if q.1 = c then 1 else 0

theorem rst_mulVec (J : Finset ι) (x : ι → ℝ) (q : J) : (rst J *ᵥ x) q = x q.1 := by
  simp [rst, mulVec, dotProduct, ite_mul]

omit [Fintype ι] in
theorem rst_transpose_mulVec (J : Finset ι) (z : J → ℝ) (c : ι) :
    ((rst J)ᵀ *ᵥ z) c = if h : c ∈ J then z ⟨c, h⟩ else 0 := by
  simp only [rst, mulVec, dotProduct, transpose_apply, of_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨c, h⟩]
    · simp
    · intro q _ hq
      have : q.1 ≠ c := fun hqc => hq (Subtype.ext hqc)
      simp [this]
    · simp
  · refine Finset.sum_eq_zero fun q _ => ?_
    have : q.1 ≠ c := fun hqc => h (hqc ▸ q.2)
    simp [this]

theorem rst_mul_transpose (J : Finset ι) : rst J * (rst J)ᵀ = 1 := by
  ext q q'
  simp only [mul_apply, rst, transpose_apply, of_apply, one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ q'.1]
  by_cases hq : q = q'
  · subst hq
    simp
  · have : (q : ι) ≠ q' := fun h => hq (Subtype.ext h)
    simp [hq, this]

theorem short_rst (J : Finset ι) : Short (rst J) := fun x => by
  have e : (rst J *ᵥ x) ⬝ᵥ (rst J *ᵥ x) = ∑ c ∈ J, x c * x c := by
    rw [dotProduct, ← Finset.sum_coe_sort J]
    exact Finset.sum_congr rfl fun q _ => by rw [rst_mulVec]
  rw [e, dotProduct]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
    fun c _ _ => mul_self_nonneg (x c)

theorem short_rst_transpose (J : Finset ι) : Short (rst J)ᵀ :=
  short_of_transpose_mul_self (by rw [transpose_transpose, rst_mul_transpose])

/-- `x` with the coordinates outside `J` set to zero. -/
noncomputable def rv (J : Finset ι) (x : ι → ℝ) : ι → ℝ := (rst J)ᵀ *ᵥ (rst J *ᵥ x)

theorem rv_apply (J : Finset ι) (x : ι → ℝ) (c : ι) : rv J x c = if c ∈ J then x c else 0 := by
  rw [rv, rst_transpose_mulVec]
  split_ifs with h
  · rw [rst_mulVec]
  · rfl

theorem rv_dotProduct_le (J : Finset ι) (x : ι → ℝ) : rv J x ⬝ᵥ rv J x ≤ x ⬝ᵥ x :=
  (short_rst_transpose J _).trans (short_rst J x)

end Window

/-! ### Dyadic classes -/

/-- The dyadic class `n` of `t ∈ (0, 1]`: `2^{-n-1} < t ≤ 2^{-n}`. -/
noncomputable def cls (t : ℝ) : ℕ := Nat.log 2 ⌊t⁻¹⌋₊

theorem cls_spec {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    ((2 : ℝ) ^ cls t)⁻¹ / 2 < t ∧ t ≤ ((2 : ℝ) ^ cls t)⁻¹ := by
  have hinv : 1 ≤ t⁻¹ := one_le_inv₀ h0 |>.2 h1
  set n := ⌊t⁻¹⌋₊ with hn
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast hinv)
  have h2 : 2 ^ cls t ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h3 : n < 2 ^ (cls t + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h4 : (n : ℝ) ≤ t⁻¹ := Nat.floor_le (by positivity)
  have h5 : t⁻¹ < n + 1 := Nat.lt_floor_add_one _
  have h6 : (n : ℝ) + 1 ≤ 2 ^ (cls t + 1) := by exact_mod_cast h3
  constructor
  · have h7 : t⁻¹ < 2 ^ (cls t + 1) := lt_of_lt_of_le h5 h6
    have h8 : ((2 : ℝ) ^ (cls t + 1))⁻¹ < t := by
      rw [inv_lt_comm₀ (by positivity) h0]
      exact h7
    rw [pow_succ, mul_inv, ← div_eq_mul_inv] at h8
    exact h8
  · have h7 : (2 : ℝ) ^ cls t ≤ t⁻¹ := le_trans (by exact_mod_cast h2) h4
    rw [le_inv_comm₀ h0 (by positivity)]
    exact h7

/-! ### Independent responses through the second moment -/

section Moment

variable {Y ι : Type*} [Fintype Y] [Fintype ι]

omit [Fintype ι] in
/-- The second moment of `w_y ⊗ w_{y'}` under `ν ⊗ ν` is `C ⊗ C`, `C = E_ν[w w^T]`. -/
theorem moment_tv_pairs (ν : FinDist Y) (w : Y → ι → ℝ) :
    moment (fun q : Y × Y => ν.prob q.1 * ν.prob q.2) (fun q => tv (w q.1) (w q.2)) =
      moment ν.prob w ⊗ₖ moment ν.prob w := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  simp only [moment_def, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    kronecker_apply, tv_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring

/-- `E_{ν,ν}[(w_y ⊗ w_{y'})^T N (w_y ⊗ w_{y'})] = tr(N (C ⊗ C))`. -/
theorem sum_sum_quad_tv (ν : FinDist Y) (w : Y → ι → ℝ) (N : Matrix (ι × ι) (ι × ι) ℝ) :
    ∑ y, ∑ y', ν.prob y * ν.prob y' * quad N (tv (w y) (w y')) =
      (N * (moment ν.prob w ⊗ₖ moment ν.prob w)).trace := by
  rw [← moment_tv_pairs, trace_mul_moment, Fintype.sum_prod_type]
  rfl

end Moment

/-! ### The pigeonhole over pairs of classes -/

/-- **Pigeonhole.** If `x_y = ∑_{r ∈ s} z_{r,y} + e_y` for a positive semidefinite form `q`, some
`r ∈ s` has `E q(x) - 2 E q(e) ≤ 2 |s|² E q(z_r)`. -/
theorem exists_mem_ge {Y I κ : Type*} [Fintype Y] [Fintype κ] {M : Matrix κ κ ℝ}
    (hM : M.PosSemidef) (ν : FinDist Y) (s : Finset I) (hs : s.Nonempty)
    (x e : Y → κ → ℝ) (z : I → Y → κ → ℝ) (hx : ∀ y, x y = ∑ r ∈ s, z r y + e y) :
    ∃ r ∈ s, ∑ y, ν.prob y * quad M (x y) - 2 * ∑ y, ν.prob y * quad M (e y) ≤
      2 * (s.card : ℝ) ^ 2 * ∑ y, ν.prob y * quad M (z r y) := by
  obtain ⟨r, hr, hmax⟩ := s.exists_max_image (fun r => ∑ y, ν.prob y * quad M (z r y)) hs
  refine ⟨r, hr, ?_⟩
  have h1 : ∀ y, quad M (x y) ≤
      2 * (s.card * ∑ r ∈ s, quad M (z r y)) + 2 * quad M (e y) := fun y => by
    rw [hx]
    exact (quad_add_le hM _ _).trans (add_le_add (mul_le_mul_of_nonneg_left
      (quad_sum_le hM s _) two_pos.le) le_rfl)
  have h2 : ∑ y, ν.prob y * quad M (x y) ≤
      2 * s.card * ∑ r ∈ s, ∑ y, ν.prob y * quad M (z r y) +
        2 * ∑ y, ν.prob y * quad M (e y) := by
    calc ∑ y, ν.prob y * quad M (x y)
        ≤ ∑ y, ν.prob y * (2 * (s.card * ∑ r ∈ s, quad M (z r y)) + 2 * quad M (e y)) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h1 y) (ν.nonneg y)
      _ = 2 * s.card * ∑ r ∈ s, ∑ y, ν.prob y * quad M (z r y) +
            2 * ∑ y, ν.prob y * quad M (e y) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => by ring
          · exact Finset.sum_congr rfl fun y _ => by ring
  have h3 : ∑ r ∈ s, ∑ y, ν.prob y * quad M (z r y) ≤
      s.card * ∑ y, ν.prob y * quad M (z r y) := by
    have := Finset.sum_le_card_nsmul s (fun r => ∑ y, ν.prob y * quad M (z r y)) _ hmax
    rwa [nsmul_eq_mul] at this
  have h4 : 0 ≤ (s.card : ℝ) := Nat.cast_nonneg _
  nlinarith

section Spread

variable {Y : Type} [Fintype Y] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem rst_transpose_mul_rst (J : Finset ι) :
    (rst J)ᵀ * rst J = diagonal fun c => if c ∈ J then (1 : ℝ) else 0 := by
  ext c c'
  simp only [mul_apply, transpose_apply, rst, of_apply, mul_ite, mul_one, mul_zero, diagonal_apply]
  rw [Finset.sum_coe_sort J (fun i => if i = c' then (if i = c then (1 : ℝ) else 0) else 0),
    Finset.sum_ite_eq' J c']
  by_cases h : c = c'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- On a window `J` of the eigenbasis whose eigenvalues are at most `A`,
`E_ν (x · w|_J)² ≤ A ‖x‖²`. -/
theorem window_bound (ν : FinDist Y) {w : Y → ι → ℝ} {lam : ι → ℝ}
    (hmom : moment ν.prob w = diagonal lam) (J : Finset ι) {A : ℝ}
    (hJ : ∀ c ∈ J, lam c ≤ A) (hA : 0 ≤ A) (x : J → ℝ) :
    ∑ y, ν.prob y * (x ⬝ᵥ rst J *ᵥ w y) ^ 2 ≤ A * (x ⬝ᵥ x) := by
  set x' := (rst J)ᵀ *ᵥ x with hx'
  have e1 : ∀ y, x ⬝ᵥ rst J *ᵥ w y = x' ⬝ᵥ w y := fun y => by
    rw [dotProduct_mulVec, hx', ← mulVec_transpose]
  have e2 : ∑ y, ν.prob y * (x ⬝ᵥ rst J *ᵥ w y) ^ 2 = ∑ c, lam c * x' c ^ 2 := by
    simp only [e1]
    rw [← dotProduct_moment_mulVec, hmom]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun c _ => by ring
  have e3 : x' ⬝ᵥ x' ≤ x ⬝ᵥ x := short_rst_transpose J x
  rw [e2]
  calc ∑ c, lam c * x' c ^ 2 ≤ ∑ c, A * x' c ^ 2 := Finset.sum_le_sum fun c _ => by
        by_cases hc : c ∈ J
        · exact mul_le_mul_of_nonneg_right (hJ c hc) (sq_nonneg _)
        · have : x' c = 0 := by rw [hx', rst_transpose_mulVec]; simp [hc]
          simp [this]
    _ = A * (x' ⬝ᵥ x') := by rw [← Finset.mul_sum, dotProduct]; simp only [sq]
    _ ≤ A * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left e3 hA

theorem quad_tv_le {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂]
    {M : Matrix (κ₁ × κ₂) (κ₁ × κ₂) ℝ} (hM : IsContr M) (x : κ₁ → ℝ) (y : κ₂ → ℝ) :
    quad M (tv x y) ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  calc quad M (tv x y) ≤ tv x y ⬝ᵥ tv x y := quad_le_of_isContr hM _
    _ = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
        rw [dotProduct, Fintype.sum_prod_type, dotProduct, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by simp only [tv_apply]; ring

/-- **§5.2 in the eigenbasis of `C_u`** (lines 934–946): the dyadic classes and the pigeonhole.
The list `w` has diagonal second moment `diag(λ)` under `ν`. -/
theorem core_of_diag (ν : FinDist Y) (w : Y → ι → ℝ)
    (hw : ∀ y, w y ⬝ᵥ w y ≤ 1) (lam : ι → ℝ) (hmom : moment ν.prob w = diagonal lam)
    {κ N γ η ε : ℝ} {m : ℕ} (hκ : 0 < κ) (hm : 0 < m)
    (hcard : (Fintype.card {c // lam c ≠ 0} : ℝ) ≤ N)
    (hε : (Fintype.card {c // lam c ≠ 0} : ℝ) * ((2 : ℝ) ^ m)⁻¹ ≤ ε)
    (hη : 4 * κ * η ≤ dl κ) (hγ : 6 * dl κ * (m : ℝ) ^ 4 + 8 * ε ≤ γ)
    (hmgf : MgfBound ν (fun y => tv (w y) (w y)) κ) (M : Matrix (ι × ι) (ι × ι) ℝ)
    (hM : IsContr M) (hdiag : γ ≤ ∑ y, ν.prob y * quad M (tv (w y) (w y)))
    (hind : ∑ y, ∑ y', ν.prob y * ν.prob y' * quad M (tv (w y) (w y')) ≤ η) :
    Nonempty (Core κ N) := by
  classical
  have hlam : ∀ c, lam c = ∑ y, ν.prob y * w y c ^ 2 := fun c => by
    rw [← diagonal_apply_eq lam c, ← hmom]
    simp [moment_def, Matrix.sum_apply, vecMulVec_apply, sq]
  have hlam0 : ∀ c, 0 ≤ lam c := fun c => by
    rw [hlam]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (ν.nonneg y) (sq_nonneg _)
  have hlam1 : ∀ c, lam c ≤ 1 := fun c => by
    rw [hlam]
    calc ∑ y, ν.prob y * w y c ^ 2 ≤ ∑ y, ν.prob y * 1 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by
            calc w y c ^ 2 = w y c * w y c := sq _
              _ ≤ w y ⬝ᵥ w y := Finset.single_le_sum (fun c _ => mul_self_nonneg (w y c))
                  (Finset.mem_univ c)
              _ ≤ 1 := hw y) (ν.nonneg y)
      _ = 1 := by rw [← Finset.sum_mul, ν.sum_eq_one, one_mul]
  -- the dyadic classes, the kept coordinates and the omitted ones
  set J : ℕ → Finset ι := fun n => Finset.univ.filter fun c => 0 < lam c ∧ cls (lam c) = n
    with hJdef
  set K : Finset ι := Finset.univ.filter fun c => 0 < lam c ∧ cls (lam c) < m with hKdef
  set R : Finset ι := Finset.univ.filter fun c => ¬ (0 < lam c ∧ cls (lam c) < m) with hRdef
  have hKJ : ∀ x : ι → ℝ, rv K x = ∑ n ∈ Finset.range m, rv (J n) x := fun x => by
    funext c
    rw [Finset.sum_apply]
    simp only [rv_apply, hKdef, hJdef, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hc : 0 < lam c ∧ cls (lam c) < m
    · rw [Finset.sum_eq_single (cls (lam c))]
      · simp [hc.1, hc.2]
      · intro n _ hn
        simp [Ne.symm hn]
      · intro h
        exact absurd (Finset.mem_range.2 hc.2) h
    · rw [Finset.sum_eq_zero]
      · simp [hc]
      · intro n hn
        have : ¬ (0 < lam c ∧ cls (lam c) = n) := fun h =>
          hc ⟨h.1, h.2 ▸ Finset.mem_range.1 hn⟩
        simp [this]
  have hKR : ∀ x : ι → ℝ, x = rv K x + rv R x := fun x => by
    funext c
    simp only [Pi.add_apply, rv_apply, hKdef, hRdef, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases hc : 0 < lam c ∧ cls (lam c) < m <;> simp [hc]
  have hRsmall : ∀ c ∈ R, lam c ≤ ((2 : ℝ) ^ m)⁻¹ := fun c hc => by
    simp only [hRdef, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hc
    rcases (hlam0 c).lt_or_eq with h | h
    · have h1 := (cls_spec h (hlam1 c)).2
      exact h1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (hc h)))
    · rw [← h]; positivity
  have hR : ∑ y, ν.prob y * (rv R (w y) ⬝ᵥ rv R (w y)) ≤ ε := by
    have e1 : ∑ y, ν.prob y * (rv R (w y) ⬝ᵥ rv R (w y)) = ∑ c, if c ∈ R then lam c else 0 := by
      simp only [dotProduct, rv_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : c ∈ R
      · simp only [h, ite_true, hlam]
        exact Finset.sum_congr rfl fun y _ => by ring
      · simp [h]
    rw [e1]
    calc ∑ c, (if c ∈ R then lam c else 0) ≤
          ∑ c, (if lam c ≠ 0 then ((2 : ℝ) ^ m)⁻¹ else 0) := Finset.sum_le_sum fun c _ => by
          by_cases h0 : lam c = 0
          · simp [h0]
          · simp only [ne_eq, h0, not_false_eq_true, ite_true]
            split_ifs with hc
            · exact hRsmall c hc
            · positivity
      _ = (Fintype.card {c // lam c ≠ 0} : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            Fintype.card_subtype]
      _ ≤ ε := hε
  -- the pigeonhole over the pairs of classes
  set e : Y → ι × ι → ℝ := fun y => tv (rv R (w y)) (w y) + tv (rv K (w y)) (rv R (w y))
    with hedef
  set z : ℕ × ℕ → Y → ι × ι → ℝ := fun r y => tv (rv (J r.1) (w y)) (rv (J r.2) (w y))
    with hzdef
  have hx : ∀ y, tv (w y) (w y) = ∑ r ∈ Finset.range m ×ˢ Finset.range m, z r y + e y := by
    intro y
    have hsum : ∑ r ∈ Finset.range m ×ˢ Finset.range m, z r y =
        tv (rv K (w y)) (rv K (w y)) := by
      rw [Finset.sum_product, hKJ, tv_sum_left]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [tv_sum_right]
    rw [hsum, hedef]
    have h := hKR (w y)
    calc tv (w y) (w y) = tv (rv K (w y) + rv R (w y)) (w y) := by rw [← h]
      _ = tv (rv K (w y)) (rv K (w y) + rv R (w y)) + tv (rv R (w y)) (w y) := by
          rw [tv_add_left, ← h]
      _ = tv (rv K (w y)) (rv K (w y)) +
            (tv (rv R (w y)) (w y) + tv (rv K (w y)) (rv R (w y))) := by
          rw [tv_add_right]; abel
  have he : ∑ y, ν.prob y * quad M (e y) ≤ 4 * ε := by
    have h1 : ∀ y, quad M (e y) ≤ 4 * (rv R (w y) ⬝ᵥ rv R (w y)) := fun y => by
      have hw1 := hw y
      have hK1 := (rv_dotProduct_le K (w y)).trans hw1
      have hr0 : 0 ≤ rv R (w y) ⬝ᵥ rv R (w y) := dotProduct_self_star_nonneg _
      have a1 := quad_tv_le hM (rv R (w y)) (w y)
      have a2 := quad_tv_le hM (rv K (w y)) (rv R (w y))
      have a3 := quad_add_le hM.1 (tv (rv R (w y)) (w y)) (tv (rv K (w y)) (rv R (w y)))
      have b1 : (rv R (w y) ⬝ᵥ rv R (w y)) * (w y ⬝ᵥ w y) ≤ rv R (w y) ⬝ᵥ rv R (w y) :=
        mul_le_of_le_one_right hr0 hw1
      have b2 : (rv K (w y) ⬝ᵥ rv K (w y)) * (rv R (w y) ⬝ᵥ rv R (w y)) ≤
          rv R (w y) ⬝ᵥ rv R (w y) := mul_le_of_le_one_left hr0 hK1
      simp only [hedef]
      linarith
    calc ∑ y, ν.prob y * quad M (e y) ≤ ∑ y, ν.prob y * (4 * (rv R (w y) ⬝ᵥ rv R (w y))) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h1 y) (ν.nonneg y)
      _ = 4 * ∑ y, ν.prob y * (rv R (w y) ⬝ᵥ rv R (w y)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ 4 * ε := by linarith
  have hne : (Finset.range m ×ˢ Finset.range m).Nonempty :=
    ⟨(0, 0), Finset.mem_product.2 ⟨Finset.mem_range.2 hm, Finset.mem_range.2 hm⟩⟩
  obtain ⟨⟨n1, n2⟩, -, hge⟩ := exists_mem_ge hM.1 ν (Finset.range m ×ˢ Finset.range m) hne
    (fun y => tv (w y) (w y)) e z hx
  have hcardS : ((Finset.range m ×ˢ Finset.range m).card : ℝ) = (m : ℝ) ^ 2 := by
    rw [Finset.card_product, Finset.card_range]; push_cast; ring
  rw [hcardS] at hge
  have hm4 : 0 < (m : ℝ) ^ 4 := by positivity
  have h3δ : 3 * dl κ ≤ ∑ y, ν.prob y * quad M (z (n1, n2) y) := by
    have h1 : 6 * dl κ * (m : ℝ) ^ 4 ≤ 2 * ((m : ℝ) ^ 2) ^ 2 *
        ∑ y, ν.prob y * quad M (z (n1, n2) y) := by linarith
    have h2 : 6 * dl κ * (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 4 *
        (2 * ∑ y, ν.prob y * quad M (z (n1, n2) y)) := by nlinarith
    have h3 := le_of_mul_le_mul_left (by linarith : (m : ℝ) ^ 4 * (3 * dl κ) ≤
      (m : ℝ) ^ 4 * ∑ y, ν.prob y * quad M (z (n1, n2) y)) hm4
    exact h3
  -- the window of the pair `(n1, n2)`
  set J1 := J n1 with hJ1def
  set J2 := J n2 with hJ2def
  set A : ℝ := ((2 : ℝ) ^ n1)⁻¹ with hAdef
  set B : ℝ := ((2 : ℝ) ^ n2)⁻¹ with hBdef
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have hJn : ∀ n, ∀ c ∈ J n, ((2 : ℝ) ^ n)⁻¹ / 2 < lam c ∧ lam c ≤ ((2 : ℝ) ^ n)⁻¹ :=
    fun n c hc => by
      simp only [hJdef, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have := cls_spec hc.1 (hlam1 c)
      rwa [hc.2] at this
  set a : Y → J1 → ℝ := fun y => rst J1 *ᵥ w y with hadef
  set b : Y → J2 → ℝ := fun y => rst J2 *ᵥ w y with hbdef
  have ha : ∀ y, a y ⬝ᵥ a y ≤ 1 := fun y => (short_rst J1 (w y)).trans (hw y)
  have hb : ∀ y, b y ⬝ᵥ b y ≤ 1 := fun y => (short_rst J2 (w y)).trans (hw y)
  have hA : ∀ x : J1 → ℝ, ∑ y, ν.prob y * (x ⬝ᵥ a y) ^ 2 ≤ A * (x ⬝ᵥ x) :=
    window_bound ν hmom J1 (fun c hc => (hJn n1 c hc).2) hA0.le
  have hB : ∀ x : J2 → ℝ, ∑ y, ν.prob y * (x ⬝ᵥ b y) ^ 2 ≤ B * (x ⬝ᵥ x) :=
    window_bound ν hmom J2 (fun c hc => (hJn n2 c hc).2) hB0.le
  have hmgf' : MgfBound ν (fun y => tv (a y) (b y)) κ := by
    have := mgfBound_comp hmgf ((short_rst J1).kron (short_rst J2))
    simpa only [kron_mulVec_tv] using this
  have hJcard : ∀ n, ((J n).card : ℝ) ≤ N := fun n => by
    refine le_trans ?_ hcard
    rw [Fintype.card_subtype]
    exact_mod_cast Finset.card_le_card fun c hc => by
      simp only [hJdef, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp [hc.1.ne']
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hcard
  have hcardαβ : (Fintype.card J1 * Fintype.card J2 : ℝ) ≤ N ^ 2 := by
    rw [Fintype.card_coe, Fintype.card_coe, sq]
    exact mul_le_mul (hJcard n1) (hJcard n2) (Nat.cast_nonneg _) hN0
  set X := rst J1 ⊗ₖ rst J2 with hXdef
  have hXt : Xᵀ = (rst J1)ᵀ ⊗ₖ (rst J2)ᵀ := (kroneckerMap_transpose _ _ _).symm
  have hshort : Short Xᵀ := by
    rw [hXt]; exact (short_rst_transpose J1).kron (short_rst_transpose J2)
  have hM' : IsContr ((Xᵀ)ᴴ * M * Xᵀ) := isContr_conj hM hshort
  have hq' : ∀ y, quad ((Xᵀ)ᴴ * M * Xᵀ) (tv (a y) (b y)) = quad M (z (n1, n2) y) := fun y => by
    rw [quad_conj, hXt, kron_mulVec_tv]
    rfl
  have htr : A * B * ((Xᵀ)ᴴ * M * Xᵀ).trace ≤ 4 * η := by
    have hXX : Xᵀ * X = diagonal fun p : ι × ι =>
        (if p.1 ∈ J1 then (1 : ℝ) else 0) * (if p.2 ∈ J2 then 1 else 0) := by
      rw [hXt, hXdef, ← mul_kronecker_mul, rst_transpose_mul_rst, rst_transpose_mul_rst,
        diagonal_kronecker_diagonal]
    have e1 : ((Xᵀ)ᴴ * M * Xᵀ).trace = ∑ p, M p p *
        ((if p.1 ∈ J1 then (1 : ℝ) else 0) * (if p.2 ∈ J2 then 1 else 0)) := by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, Matrix.trace_mul_comm, hXX, trace_mul_diagonal]
    have e2 : ∑ y, ∑ y', ν.prob y * ν.prob y' * quad M (tv (w y) (w y')) =
        ∑ p, M p p * (lam p.1 * lam p.2) := by
      rw [sum_sum_quad_tv, hmom, diagonal_kronecker_diagonal, trace_mul_diagonal]
    have hle : ∀ p : ι × ι, A * B * (M p p * ((if p.1 ∈ J1 then (1 : ℝ) else 0) *
        (if p.2 ∈ J2 then 1 else 0))) ≤ 4 * (M p p * (lam p.1 * lam p.2)) := by
      intro p
      have hMp : 0 ≤ M p p := hM.1.diag_nonneg
      have hl : 0 ≤ lam p.1 * lam p.2 := mul_nonneg (hlam0 _) (hlam0 _)
      by_cases h1 : p.1 ∈ J1
      · by_cases h2 : p.2 ∈ J2
        · simp only [h1, h2, ite_true, mul_one]
          have c1 := (hJn n1 p.1 h1).1
          have c2 := (hJn n2 p.2 h2).1
          have c3 : A / 2 * (B / 2) ≤ lam p.1 * lam p.2 :=
            mul_le_mul c1.le c2.le (by positivity) (hlam0 _)
          nlinarith
        · simp only [h2, ite_false, mul_zero]
          positivity
      · simp only [h1, ite_false, zero_mul, mul_zero]
        positivity
    calc A * B * ((Xᵀ)ᴴ * M * Xᵀ).trace
        = ∑ p, A * B * (M p p * ((if p.1 ∈ J1 then (1 : ℝ) else 0) *
            (if p.2 ∈ J2 then 1 else 0))) := by rw [e1, Finset.mul_sum]
      _ ≤ ∑ p : ι × ι, 4 * (M p p * (lam p.1 * lam p.2)) := Finset.sum_le_sum fun p _ => hle p
      _ = 4 * ∑ y, ∑ y', ν.prob y * ν.prob y' * quad M (tv (w y) (w y')) := by
          rw [e2, Finset.mul_sum]
      _ ≤ 4 * η := by linarith
  have hwin : κ * A * B * ((Xᵀ)ᴴ * M * Xᵀ).trace + 2 * dl κ ≤
      ∑ y, ν.prob y * quad ((Xᵀ)ᴴ * M * Xᵀ) (tv (a y) (b y)) := by
    simp only [hq']
    have e : κ * A * B * ((Xᵀ)ᴴ * M * Xᵀ).trace = κ * (A * B * ((Xᵀ)ᴴ * M * Xᵀ).trace) := by
      ring
    have h4 : κ * (A * B * ((Xᵀ)ᴴ * M * Xᵀ).trace) ≤ κ * (4 * η) :=
      mul_le_mul_of_nonneg_left htr hκ.le
    linarith
  exact core_of_window ν a b ha hb hκ hA0 hB0 hA hB hmgf' hcardαβ _ hM' hwin

/-- **§5.2 after the two restrictions** (lines 934–946): diagonalize `C_u = E_ν[u u^T]` and pass
to the eigenbasis, then `core_of_diag`. -/
theorem core_of_spread (ν : FinDist Y) (u : Y → ι → ℝ)
    (hu : ∀ y, u y ⬝ᵥ u y ≤ 1) {κ N γ η ε : ℝ} {m : ℕ} (hκ : 0 < κ) (hm : 0 < m)
    (hN : (Module.finrank ℝ (Submodule.span ℝ (Set.range u)) : ℝ) ≤ N)
    (hε : (Module.finrank ℝ (Submodule.span ℝ (Set.range u)) : ℝ) * ((2 : ℝ) ^ m)⁻¹ ≤ ε)
    (hη : 4 * κ * η ≤ dl κ) (hγ : 6 * dl κ * (m : ℝ) ^ 4 + 8 * ε ≤ γ)
    (hmgf : MgfBound ν (fun y => tv (u y) (u y)) κ) (M : Matrix (ι × ι) (ι × ι) ℝ)
    (hM : IsContr M) (hdiag : γ ≤ ∑ y, ν.prob y * quad M (tv (u y) (u y)))
    (hind : ∑ y, ∑ y', ν.prob y * ν.prob y' * quad M (tv (u y) (u y')) ≤ η) :
    Nonempty (Core κ N) := by
  classical
  have hC : (moment ν.prob u).IsHermitian := isHermitian_moment _ _
  obtain ⟨U, hU1, hU2, hCU⟩ := exists_orthogonal_diag hC
  set lam := hC.eigenvalues with hlamdef
  set w : Y → ι → ℝ := fun y => Uᵀ *ᵥ u y with hwdef
  have hmom : moment ν.prob w = diagonal lam := by
    have h := mul_moment_mul_transpose Uᵀ ν.prob u
    rw [transpose_transpose] at h
    rw [hwdef, ← h, hCU]
    calc Uᵀ * (U * diagonal lam * Uᵀ) * U = (Uᵀ * U) * diagonal lam * (Uᵀ * U) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal lam := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  have hUs : Short U := short_of_transpose_mul_self hU1
  have hUts : Short Uᵀ := short_of_transpose_mul_self (by rw [transpose_transpose, hU2])
  have hw : ∀ y, w y ⬝ᵥ w y ≤ 1 := fun y => (hUts (u y)).trans (hu y)
  have hcard : (Fintype.card {c // lam c ≠ 0} : ℝ) ≤
      (Module.finrank ℝ (Submodule.span ℝ (Set.range u)) : ℝ) := by
    rw [hlamdef, ← hC.rank_eq_card_non_zero_eigs]
    exact_mod_cast rank_moment_le _ _
  have hUw : ∀ y, U *ᵥ w y = u y := fun y => by
    rw [hwdef, mulVec_mulVec, hU2, one_mulVec]
  have hq : ∀ y y', quad ((U ⊗ₖ U)ᴴ * M * (U ⊗ₖ U)) (tv (w y) (w y')) =
      quad M (tv (u y) (u y')) := fun y y' => by
    rw [quad_conj, kron_mulVec_tv, hUw, hUw]
  have hmgfw : MgfBound ν (fun y => tv (w y) (w y)) κ := by
    have := mgfBound_comp hmgf (hUts.kron hUts)
    simpa only [kron_mulVec_tv] using this
  refine core_of_diag ν w hw lam hmom hκ hm (hcard.trans hN) ?_ hη hγ hmgfw _
    (isContr_conj hM (hUs.kron hUs)) (by simp only [hq]; exact hdiag)
    (by simp only [hq]; exact hind)
  exact le_trans (mul_le_mul_of_nonneg_right hcard (by positivity)) hε

end Spread

end CommunicationComplexity.SubpolyRank.Samples.LowRank
