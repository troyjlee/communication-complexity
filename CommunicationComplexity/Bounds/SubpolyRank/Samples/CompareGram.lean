import CommunicationComplexity.Bounds.SubpolyRank.Samples.CompareLinear

/-!
# §5.5 (comparing the two experiments): the mixed powers `R_s`

Facts about `R_s = E_{i∼π} ((1 - ε) z_i z_iᵀ + ε I/n)^{⊗s}` (`mixPow`, §5.4 of Luo's
*A Subpolynomial Bound for the Log-Rank Problem*, Hexagon 2612.02635v1, line 1023) used in §5.5.

* A Gram decomposition: the mixed state `M = (1 - ε) z zᵀ + ε I/n` is `∑_o g_o g_oᵀ` over
  `o ∈ Option W`, with `g_none = √(1-ε) z` and `g_w = √(ε/n) e_w` (`gv`, `gv_sum`). Hence
  `R_s = ∑_{i, K} π_i G_K G_Kᵀ` with `G_K = ⊗_r g_{K r}` (`mixPow_eq_gram`).
* Two lower bounds: `(ε/n)^s ‖y‖² ≤ ⟨y, R_s y⟩` (`quad_mixPow_ge_floor`) and the paper's
  "unmixed term" (line 1096), `(1 - ε)^s E_π ⟨z_i^{⊗s}, y⟩² ≤ ⟨y, R_s y⟩`
  (`quad_mixPow_ge_unmixed`).
* The spectral theorem in coordinates for a real symmetric matrix (`spectral_entry`), the trace
  `tr R_s = E_π ((1-ε)‖z_i‖² + ε)^s` (`trace_mixPow`), and hence, for unit `z_i` on the labels
  of positive mass, every eigenvalue of `R_s` lies in `[(ε/n)^s, 1]` (`eigen_mixPow_bounds`),
  so that `X_s = -log R_s` has spectrum in `[0, s L₀]`, `L₀ = ln(n/ε)`, and the mean
  `m_s = ⟨v, X_s v⟩` at a unit `v = y^{⊗s}` lies in `[0, s L₀]` (`tmean_bounds`, paper line 1026).
* `tcoef`, `tx`, `tmean`: the coefficients, spectral values and mean of the pin `TailBound`.
-/

namespace CommunicationComplexity.SubpolyRank.Samples.Compare

open Matrix

theorem dot_mulVec_eq_sum {I : Type*} [Fintype I] (A : Matrix I I ℝ) (v : I → ℝ) :
    v ⬝ᵥ A *ᵥ v = ∑ x, ∑ y, A x y * (v x * v y) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-- The real orthogonal matrix of eigenvectors of a symmetric matrix. -/
noncomputable abbrev evec (hA : A.IsHermitian) : Matrix n n ℝ := (hA.eigenvectorUnitary : _)

theorem evec_mul_transpose (hA : A.IsHermitian) : evec hA * (evec hA)ᵀ = 1 := by
  have h := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

theorem transpose_mul_evec (hA : A.IsHermitian) : (evec hA)ᵀ * evec hA = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

theorem mulVec_evec (hA : A.IsHermitian) (k : n) :
    A *ᵥ (fun x => evec hA x k) = hA.eigenvalues k • fun x => evec hA x k := by
  have h := hA.mulVec_eigenvectorBasis k
  ext x
  have hx := congrFun h x
  simpa only [evec, IsHermitian.eigenvectorUnitary_apply, mulVec, dotProduct, Pi.smul_apply]
    using hx

/-- **The spectral theorem in coordinates**: `A_{xy} = ∑_k λ_k E_{xk} E_{yk}`. -/
theorem spectral_entry (hA : A.IsHermitian) (x y : n) :
    A x y = ∑ k, hA.eigenvalues k * (evec hA x k * evec hA y k) := by
  have hAE : A * evec hA = evec hA * diagonal hA.eigenvalues := by
    ext a k
    have h := congrFun (mulVec_evec hA k) a
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [mul_apply, h, mul_diagonal, mul_comm]
  have hA' : A = evec hA * diagonal hA.eigenvalues * (evec hA)ᵀ := by
    rw [← hAE, Matrix.mul_assoc, evec_mul_transpose, Matrix.mul_one]
  conv_lhs => rw [hA']
  rw [mul_apply]
  simp only [mul_diagonal, transpose_apply]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `A = E diag(λ) Eᵀ`, as a quadratic form. -/
theorem quad_spectral (hA : A.IsHermitian) (y : n → ℝ) :
    y ⬝ᵥ A *ᵥ y = ∑ k, hA.eigenvalues k * ((evec hA)ᵀ *ᵥ y) k ^ 2 := by
  rw [dot_mulVec_eq_sum, quad_of_kernel A hA.eigenvalues (fun k x => evec hA x k)
    (spectral_entry hA) y]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2

/-- The eigenvalue is the quadratic form at its unit eigenvector. -/
theorem eigenvalue_eq_quad (hA : A.IsHermitian) (k : n) :
    hA.eigenvalues k = (fun x => evec hA x k) ⬝ᵥ A *ᵥ (fun x => evec hA x k) := by
  rw [mulVec_evec, dotProduct_smul, smul_eq_mul]
  have h1 : (fun x => evec hA x k) ⬝ᵥ (fun x => evec hA x k) = 1 := by
    have := congrFun (congrFun (transpose_mul_evec hA) k) k
    simpa only [mul_apply, transpose_apply, one_apply_eq, dotProduct] using this
  rw [h1, mul_one]

/-- The trace is the sum of the eigenvalues. -/
theorem trace_eq_sum_eig (hA : A.IsHermitian) : ∑ x, A x x = ∑ k, hA.eigenvalues k := by
  simp only [spectral_entry hA]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  have := congrFun (congrFun (transpose_mul_evec hA) k) k
  simp only [mul_apply, transpose_apply, one_apply_eq] at this
  rw [this, mul_one]

end Spectral

section Gram

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Gram vectors of the mixed state `(1 - ε) z zᵀ + (ε/n) I`, `n = |W|`: `g_none = √(1-ε) z` and
`g_w = √(ε/n) e_w`. -/
noncomputable def gv (ε : ℝ) (z : W → ℝ) : Option W → W → ℝ
  | none => fun a => Real.sqrt (1 - ε) * z a
  | some w => fun a => if a = w then Real.sqrt (ε / Fintype.card W) else 0

theorem gv_none (ε : ℝ) (z : W → ℝ) (a : W) : gv ε z none a = Real.sqrt (1 - ε) * z a := rfl

theorem gv_some (ε : ℝ) (z : W → ℝ) (w a : W) :
    gv ε z (some w) a = if a = w then Real.sqrt (ε / Fintype.card W) else 0 := rfl

/-- `∑_o g_o g_oᵀ = (1 - ε) z zᵀ + (ε/n) I`. -/
theorem gv_sum {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (z : W → ℝ) (a b : W) :
    ∑ o, gv ε z o a * gv ε z o b =
      (1 - ε) * z a * z b + if a = b then ε / Fintype.card W else 0 := by
  rw [Fintype.sum_option, gv_none, gv_none]
  have hn : 0 ≤ ε / Fintype.card W := by positivity
  congr 1
  · rw [show Real.sqrt (1 - ε) * z a * (Real.sqrt (1 - ε) * z b) =
      (Real.sqrt (1 - ε) * Real.sqrt (1 - ε)) * z a * z b by ring,
      Real.mul_self_sqrt (by linarith)]
  · have h : ∀ w, gv ε z (some w) a * gv ε z (some w) b =
        if a = w then (if b = w then ε / Fintype.card W else 0) else 0 := fun w => by
      rw [gv_some, gv_some]
      split_ifs
      · exact Real.mul_self_sqrt hn
      all_goals simp
    simp only [h]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

/-- `G_K = ⊗_r g_{K r}`. -/
noncomputable def gt (ε : ℝ) (z : W → ℝ) {s : ℕ} (K : Fin s → Option W) : (Fin s → W) → ℝ :=
  fun κ => ∏ r, gv ε z (K r) (κ r)

theorem gt_apply (ε : ℝ) (z : W → ℝ) {s : ℕ} (K : Fin s → Option W) (κ : Fin s → W) :
    gt ε z K κ = ∏ r, gv ε z (K r) (κ r) := rfl

variable {Z : Type*} [Fintype Z]

/-- **Gram decomposition of `R_s`**: `R_s = ∑_{i, K} π_i G_K G_Kᵀ`. -/
theorem mixPow_eq_gram (π : FinDist Z) (z : Z → W → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (s : ℕ) (κ κ' : Fin s → W) :
    mixPow π z ε s κ κ' = ∑ p : Z × (Fin s → Option W),
      π.prob p.1 * (gt ε (z p.1) p.2 κ * gt ε (z p.1) p.2 κ') := by
  rw [mixPow_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← gv_sum hε0 hε1, Fintype.prod_sum, Finset.mul_sum, gt_apply,
    ← Finset.prod_mul_distrib]

theorem quad_mixPow (π : FinDist Z) (z : Z → W → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (s : ℕ) (y : (Fin s → W) → ℝ) :
    y ⬝ᵥ mixPow π z ε s *ᵥ y =
      ∑ p : Z × (Fin s → Option W), π.prob p.1 * (gt ε (z p.1) p.2 ⬝ᵥ y) ^ 2 := by
  rw [dot_mulVec_eq_sum]
  exact quad_of_kernel _ (fun p : Z × (Fin s → Option W) => π.prob p.1)
    (fun p : Z × (Fin s → Option W) => gt ε (z p.1) p.2)
    (mixPow_eq_gram π z hε0 hε1 s) y

/-- `G_{some ∘ K'} = (ε/n)^{s/2} e_{K'}`. -/
theorem gt_some (ε : ℝ) (z : W → ℝ) {s : ℕ} (K' : Fin s → W) (κ : Fin s → W) :
    gt ε z (fun r => some (K' r)) κ =
      if κ = K' then Real.sqrt (ε / Fintype.card W) ^ s else 0 := by
  rw [gt_apply]
  simp only [gv_some]
  split_ifs with h
  · subst h
    rw [Finset.prod_congr rfl (fun r _ => ite_eq_left rfl), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · obtain ⟨r, hr⟩ : ∃ r, κ r ≠ K' r := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right_iff.mpr fun h' => absurd h' hr)

omit [DecidableEq W] in
/-- Restricting a nonnegative sum over `Fin s → Option W` to the `some`-valued functions. -/
theorem sum_some_le {s : ℕ} (F : (Fin s → Option W) → ℝ) (hF : ∀ K, 0 ≤ F K) :
    ∑ K' : Fin s → W, F (fun r => some (K' r)) ≤ ∑ K, F K := by
  let e : (Fin s → W) ↪ (Fin s → Option W) :=
    ⟨fun K' r => some (K' r), fun a b h => funext fun r => Option.some_injective _
      (congrFun h r)⟩
  have : ∑ K' : Fin s → W, F (fun r => some (K' r)) = ∑ K ∈ Finset.univ.map e, F K := by
    rw [Finset.sum_map]
    rfl
  rw [this]
  exact Finset.sum_le_univ_sum_of_nonneg hF

/-- **The floor of `R_s`**: `(ε/n)^s ‖y‖² ≤ ⟨y, R_s y⟩`. -/
theorem quad_mixPow_ge_floor (π : FinDist Z) (z : Z → W → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (s : ℕ) (y : (Fin s → W) → ℝ) :
    (ε / Fintype.card W) ^ s * (y ⬝ᵥ y) ≤ y ⬝ᵥ mixPow π z ε s *ᵥ y := by
  rw [quad_mixPow π z hε0 hε1, Fintype.sum_prod_type]
  have hn : 0 ≤ ε / Fintype.card W := by positivity
  have hi : ∀ i, π.prob i * ((ε / Fintype.card W) ^ s * (y ⬝ᵥ y)) ≤
      ∑ K : Fin s → Option W, π.prob i * (gt ε (z i) K ⬝ᵥ y) ^ 2 := fun i => by
    refine le_trans ?_ (sum_some_le (fun K => π.prob i * (gt ε (z i) K ⬝ᵥ y) ^ 2)
      fun K => mul_nonneg (π.nonneg i) (sq_nonneg _))
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (π.nonneg i)
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K' _ => ?_
    have h : gt ε (z i) (fun r => some (K' r)) ⬝ᵥ y = Real.sqrt (ε / Fintype.card W) ^ s * y K' := by
      simp only [dotProduct, gt_some, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
    rw [h, mul_pow, ← pow_mul, mul_comm s 2, pow_mul, Real.sq_sqrt hn, sq]
  calc (ε / Fintype.card W) ^ s * (y ⬝ᵥ y)
      = ∑ i, π.prob i * ((ε / Fintype.card W) ^ s * (y ⬝ᵥ y)) := by
        rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hi i

/-- `G_{none} = (1 - ε)^{s/2} z^{⊗s}`. -/
theorem gt_none (ε : ℝ) (z : W → ℝ) {s : ℕ} (κ : Fin s → W) :
    gt ε z (fun _ => none) κ = Real.sqrt (1 - ε) ^ s * tpowv s z κ := by
  simp only [gt_apply, gv_none, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, tpowv_apply]

/-- **The unmixed term** (line 1096): `(1 - ε)^s E_π ⟨z_i^{⊗s}, y⟩² ≤ ⟨y, R_s y⟩`. -/
theorem quad_mixPow_ge_unmixed (π : FinDist Z) (z : Z → W → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (s : ℕ) (y : (Fin s → W) → ℝ) :
    (1 - ε) ^ s * ∑ i, π.prob i * (tpowv s (z i) ⬝ᵥ y) ^ 2 ≤ y ⬝ᵥ mixPow π z ε s *ᵥ y := by
  rw [quad_mixPow π z hε0 hε1, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun K =>
    π.prob i * (gt ε (z i) K ⬝ᵥ y) ^ 2) (fun K _ => mul_nonneg (π.nonneg i) (sq_nonneg _))
    (Finset.mem_univ (fun _ => none)))
  have h : gt ε (z i) (fun _ : Fin s => none) ⬝ᵥ y =
      Real.sqrt (1 - ε) ^ s * (tpowv s (z i) ⬝ᵥ y) := by
    simp only [dotProduct, gt_none, Finset.mul_sum, mul_assoc]
  rw [h, mul_pow, ← pow_mul, mul_comm s 2, pow_mul, Real.sq_sqrt (by linarith)]
  ring

omit [DecidableEq W] in
/-- `∑_κ ∏_r d(κ r) = (∑_w d w)^s`. -/
theorem sum_prod_eq_pow (s : ℕ) (d : W → ℝ) :
    ∑ κ : Fin s → W, ∏ r, d (κ r) = (∑ w, d w) ^ s := by
  rw [← Fintype.prod_sum (fun (_ : Fin s) w => d w)]
  simp

omit [DecidableEq W] in
/-- `‖y^{⊗s}‖² = ‖y‖^{2s}`. -/
theorem dot_tpowv (s : ℕ) (y : W → ℝ) : tpowv s y ⬝ᵥ tpowv s y = (y ⬝ᵥ y) ^ s := by
  simp only [dotProduct, tpowv_apply, ← Finset.prod_mul_distrib]
  exact sum_prod_eq_pow s fun w => y w * y w

/-- `tr R_s = E_π ((1 - ε)‖z_i‖² + ε)^s`. -/
theorem trace_mixPow [Nonempty W] (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ) (s : ℕ) :
    ∑ κ, mixPow π z ε s κ κ = ∑ i, π.prob i * ((1 - ε) * (z i ⬝ᵥ z i) + ε) ^ s := by
  simp only [mixPow_apply, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,
    sum_prod_eq_pow s (fun w => (1 - ε) * z i w * z i w + ε / Fintype.card W)]
  congr 2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero), dotProduct, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by ring

/-- **The spectrum of `R_s`**: for `0 < ε < 1` and unit `z_i` on the labels of positive mass,
every eigenvalue of `R_s` lies in `[(ε/n)^s, 1]`. -/
theorem eigen_mixPow_bounds [Nonempty W] (π : FinDist Z) (z : Z → W → ℝ)
    (hz : ∀ i, 0 < π.prob i → z i ⬝ᵥ z i = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (s : ℕ)
    (k : Fin s → W) :
    (ε / Fintype.card W) ^ s ≤ (isHermitian_mixPow π z ε s).eigenvalues k ∧
      (isHermitian_mixPow π z ε s).eigenvalues k ≤ 1 := by
  set h := isHermitian_mixPow π z ε s
  have hlow : ∀ k, (ε / Fintype.card W) ^ s ≤ h.eigenvalues k := fun k => by
    rw [eigenvalue_eq_quad h k]
    have h1 := quad_mixPow_ge_floor π z hε0 hε1 s (fun x => evec h x k)
    have h2 : (fun x => evec h x k) ⬝ᵥ (fun x => evec h x k) = 1 := by
      have := congrFun (congrFun (transpose_mul_evec h) k) k
      simpa only [mul_apply, transpose_apply, one_apply_eq, dotProduct] using this
    rwa [h2, mul_one] at h1
  refine ⟨hlow k, ?_⟩
  have hsum : ∑ k, h.eigenvalues k = 1 := by
    rw [← trace_eq_sum_eig h, trace_mixPow]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans π.sum_eq_one
    rcases (π.nonneg i).lt_or_eq with hi | hi
    · rw [hz i hi]
      simp
    · rw [← hi, zero_mul]
  rw [← hsum]
  exact Finset.single_le_sum (fun k _ => le_trans (by positivity) (hlow k)) (Finset.mem_univ k)

/-- The coefficients `c = Eᵀ y^{⊗s}` of the pin `TailBound`. -/
noncomputable def tcoef (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ) (s : ℕ) (y : W → ℝ) :
    (Fin s → W) → ℝ :=
  (evec (isHermitian_mixPow π z ε s))ᵀ *ᵥ tpowv s y

/-- The spectral values `x_k = -ln r_k` of `X_s = -log R_s`. -/
noncomputable def tx (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ) (s : ℕ) (k : Fin s → W) : ℝ :=
  -Real.log ((isHermitian_mixPow π z ε s).eigenvalues k)

/-- The mean `m_s = ⟨v, X_s v⟩ = ∑_k c_k² x_k` at `v = y^{⊗s}`. -/
noncomputable def tmean (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ) (s : ℕ) (y : W → ℝ) : ℝ :=
  ∑ k, tcoef π z ε s y k ^ 2 * tx π z ε s k

theorem sum_tcoef_sq (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ) (s : ℕ) {y : W → ℝ}
    (hy : y ⬝ᵥ y = 1) : ∑ k, tcoef π z ε s y k ^ 2 = 1 := by
  have h := dot_transpose_mulVec (evec_mul_transpose (isHermitian_mixPow π z ε s))
    (tpowv s y)
  rw [dot_tpowv, hy, one_pow] at h
  rw [← h, dotProduct]
  exact Finset.sum_congr rfl fun k _ => sq _

/-- The spectral values of `X_s` lie in `[0, s L₀]`, `L₀ = ln(n/ε)`. -/
theorem tx_bounds [Nonempty W] (π : FinDist Z) (z : Z → W → ℝ)
    (hz : ∀ i, 0 < π.prob i → z i ⬝ᵥ z i = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (s : ℕ)
    (k : Fin s → W) :
    0 ≤ tx π z ε s k ∧ tx π z ε s k ≤ s * Real.log (Fintype.card W / ε) := by
  obtain ⟨hlo, hhi⟩ := eigen_mixPow_bounds π z hz hε0.le hε1 s k
  have hn : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < (isHermitian_mixPow π z ε s).eigenvalues k :=
    lt_of_lt_of_le (by positivity) hlo
  refine ⟨neg_nonneg.mpr (Real.log_nonpos hpos.le hhi), ?_⟩
  rw [tx, neg_le]
  calc -(s * Real.log (Fintype.card W / ε)) = Real.log ((ε / Fintype.card W) ^ s) := by
        rw [Real.log_pow, Real.log_div hε0.ne' hn.ne', Real.log_div hn.ne' hε0.ne']
        ring
    _ ≤ _ := Real.log_le_log (by positivity) hlo

/-- **The mean of `X_s`** (line 1026): `m_s ∈ [0, s L₀]` at `v = y^{⊗s}`, `y` a unit vector. -/
theorem tmean_bounds [Nonempty W] (π : FinDist Z) (z : Z → W → ℝ)
    (hz : ∀ i, 0 < π.prob i → z i ⬝ᵥ z i = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (s : ℕ)
    {y : W → ℝ} (hy : y ⬝ᵥ y = 1) :
    0 ≤ tmean π z ε s y ∧ tmean π z ε s y ≤ s * Real.log (Fintype.card W / ε) := by
  have hb := tx_bounds π z hz hε0 hε1 s
  refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hb k).1, ?_⟩
  calc tmean π z ε s y ≤ ∑ k, tcoef π z ε s y k ^ 2 * (s * Real.log (Fintype.card W / ε)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb k).2 (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, sum_tcoef_sq π z ε s hy, one_mul]

end Gram

end CommunicationComplexity.SubpolyRank.Samples.Compare
