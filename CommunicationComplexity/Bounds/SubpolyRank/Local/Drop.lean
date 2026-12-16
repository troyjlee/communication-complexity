import CommunicationComplexity.Bounds.SubpolyRank.Local.Level
import CommunicationComplexity.Bounds.SubpolyRank.Local.Steps

/-!
# The drop of the potential (6.6) (l.1274–1285)

`dropStep : DropStep`, that is `LevelBound → PotDrop`: the estimate at one level gives the drop
of the potential `F_i(D) = ∑_{j<l} 2^{-j} tr(J_{i,a_j}^* J_{i,a_j} D⁻¹)` of Luo's §6.3 when the
anchor `x` is drawn from the coupling (*A Subpolynomial Bound for the Log-Rank Problem*, Hexagon
2612.02635v1, l.1274–1285; the referee's findings 6.6c, 6.6f, 6.6g and 6.6h).

## Setting

`a_j = scale t l j = 2tl/(l + j)`, so `a_0 = 2t` and `a_l = t`. For `D ⪰ 1` take any `U` with
`U U^T = D⁻¹` (`pot_exists_mul_transpose_eq_inv`; the paper has `U = D^{-1/2}`) and put
`B_{ij} = bmat a_j z S U i = U^T J_{i,a_j}^* J_{i,a_j} U` and `f_j = E_p tr B_{ij}`, so that
`f = E_p F_i(D) = ∑_{j<l} 2^{-j} f_j`. `π = coupling p (t l) z` is the coupling at Luo's scale
`1/L = 2tl` (`scale_coupling`: `a_j a_{j+1}/(a_j - a_{j+1}) = 2tl` for every `j`). The new state
is `D'_x = D + Λ J_{x,t}^* J_{x,t}`.

## Proof

* `inv_update_eq`: `D'^{-1}_x = U Y_x⁻¹ U^T` with `Y_x = 1 + Λ B_{xl}`
  (`pot_mul_inv_mul_transpose_eq`), so with `Θ_x = 1 - Y_x⁻¹ ⪰ 0`,
  `F_i(D'_x) = F_i(D) - ∑_{j<l} 2^{-j} tr(B_{ij} Θ_x)` (`trace_qmat_mul_eq`), and since the first
  marginal of `π` is `p`, `E_π F_i(D'_x) = f - Δ` with
  `Δ = ∑_{j<l} 2^{-j} E_π tr(B_{ij} Θ_x) ≥ 0`. This is the first claim.
* `half_specProj_le_theta`: `Θ_x ⪰ P_{xj}/2` for the spectral projection `P_{xj}` of `B_{xj}` at
  `1/Λ`, because `B_{xj} ⪯ B_{xl}` (`interp_mul_gram_antitone`, `a_j > t` for `j < l`).
* `LevelBound` at `a_j > a_{j+1}` gives `(f_j - r/Λ)_+³ ≤ f_j f_{j+1} · 2 τ_j` with
  `τ_j = E_π tr(B_{ij} Θ_x)`.
* `∑_{j<l} 2^{-j} f_{j+1} = 2(f - f_0 + 2^{-l} f_l) ≤ 3f` when `2 · 2^{-l} f_l ≤ f`, and
  `∑_{j<l} 2^{-j} (f_j - r/Λ)_+ ≥ f - 2r/Λ ≥ f/2` when `4r/Λ ≤ f`.
* Hölder with three exponents `3` (`holder3`, proved from the three-term AM–GM inequality)
  gives `(f/2)³ ≤ f · 3f · 2Δ`, so `Δ ≥ f/48` and `E_π F_i(D'_x) ≤ (47/48) f`.

## Differences from the paper

The paper's `n^{40}` is any `Λ > 0`, its `n^{-39}` is `r/Λ`, and its conditions `f ≥ n^{-16}/2`
and `f_l ≤ 2n` are replaced by the two hypotheses `4r/Λ ≤ f` and `2 · 2^{-l} f_l ≤ f` of
`PotDrop`, which are what the computation uses. The points are any distinct points of a Euclidean
space and `S` any matrix.
-/

namespace CommunicationComplexity.SubpolyRank.Local.Drop

open Matrix CubeRootRank
open scoped InnerProductSpace MatrixOrder

/-! ### Hölder's inequality with three exponents `3` -/

section Holder

/-- The three-term AM–GM inequality in cubed form: `27 ABC ≤ (A + B + C)³`. -/
theorem amgm3_cube {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    27 * (A * B * C) ≤ (A + B + C) ^ 3 := by
  nlinarith [mul_nonneg hA (sq_nonneg (B - C)), mul_nonneg hB (sq_nonneg (C - A)),
    mul_nonneg hC (sq_nonneg (A - B)),
    mul_nonneg (add_nonneg (add_nonneg hA hB) hC) (sq_nonneg (A - B)),
    mul_nonneg (add_nonneg (add_nonneg hA hB) hC) (sq_nonneg (B - C)),
    mul_nonneg (add_nonneg (add_nonneg hA hB) hC) (sq_nonneg (C - A))]

/-- `m³ ≤ ABC` gives `3m ≤ A + B + C` for nonnegative `A`, `B`, `C`. -/
theorem three_mul_le_of_cube_le {m A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : m ^ 3 ≤ A * B * C) : 3 * m ≤ A + B + C := by
  have h1 := amgm3_cube hA hB hC
  have h2 : (3 * m) ^ 3 ≤ (A + B + C) ^ 3 := by nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h2

theorem sum_eq_zero_of_cube_le {J : Type*} {s : Finset J} {u x w : J → ℝ}
    (hu : ∀ j ∈ s, 0 ≤ u j) (h : ∀ j ∈ s, u j ^ 3 ≤ x j * w j) (hx : ∀ j ∈ s, x j = 0) :
    ∑ j ∈ s, u j = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  have h3 : u j ^ 3 = 0 :=
    le_antisymm (by simpa [hx j hj] using h j hj) (pow_nonneg (hu j hj) 3)
  exact (pow_eq_zero_iff (by norm_num)).1 h3

/-- The real cube root of `X⁻¹` for `X > 0`. -/
theorem cube_root_spec {X : ℝ} (hX : 0 < X) :
    0 < X⁻¹ ^ ((1 : ℝ) / 3) ∧ (X⁻¹ ^ ((1 : ℝ) / 3)) ^ 3 = X⁻¹ := by
  refine ⟨Real.rpow_pos_of_pos (inv_pos.2 hX) _, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 hX.le)]
  norm_num

/-- **Hölder's inequality with three exponents `3`**: if `u_j³ ≤ x_j y_j z_j` for nonnegative
numbers, then `(∑ u)³ ≤ (∑ x)(∑ y)(∑ z)`. The proof: AM–GM for `α³x_j`, `β³y_j`, `γ³z_j` with
`α³ = 1/∑ x`, `β³ = 1/∑ y`, `γ³ = 1/∑ z` (and the sum of `u` vanishes if one of the sums does). -/
theorem holder3 {J : Type*} (s : Finset J) {u x y z : J → ℝ} (hu : ∀ j ∈ s, 0 ≤ u j)
    (hx : ∀ j ∈ s, 0 ≤ x j) (hy : ∀ j ∈ s, 0 ≤ y j) (hz : ∀ j ∈ s, 0 ≤ z j)
    (h : ∀ j ∈ s, u j ^ 3 ≤ x j * y j * z j) :
    (∑ j ∈ s, u j) ^ 3 ≤ (∑ j ∈ s, x j) * (∑ j ∈ s, y j) * (∑ j ∈ s, z j) := by
  set X := ∑ j ∈ s, x j with hXd
  set Y := ∑ j ∈ s, y j with hYd
  set Z := ∑ j ∈ s, z j with hZd
  have hX0 : 0 ≤ X := Finset.sum_nonneg hx
  have hY0 : 0 ≤ Y := Finset.sum_nonneg hy
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg hz
  have hzero : ∑ j ∈ s, u j = 0 → (∑ j ∈ s, u j) ^ 3 ≤ X * Y * Z := fun h0 => by
    rw [h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  rcases hX0.eq_or_lt with hX | hX
  · exact hzero (sum_eq_zero_of_cube_le hu (w := fun j => y j * z j)
      (fun j hj => by rw [← mul_assoc]; exact h j hj)
      ((Finset.sum_eq_zero_iff_of_nonneg hx).1 hX.symm))
  rcases hY0.eq_or_lt with hY | hY
  · exact hzero (sum_eq_zero_of_cube_le hu (w := fun j => x j * z j)
      (fun j hj => by have := h j hj; linarith [show x j * y j * z j = y j * (x j * z j) by ring])
      ((Finset.sum_eq_zero_iff_of_nonneg hy).1 hY.symm))
  rcases hZ0.eq_or_lt with hZ | hZ
  · exact hzero (sum_eq_zero_of_cube_le hu (w := fun j => x j * y j)
      (fun j hj => by have := h j hj; linarith [show x j * y j * z j = z j * (x j * y j) by ring])
      ((Finset.sum_eq_zero_iff_of_nonneg hz).1 hZ.symm))
  obtain ⟨hα, hα3⟩ := cube_root_spec hX
  obtain ⟨hβ, hβ3⟩ := cube_root_spec hY
  obtain ⟨hγ, hγ3⟩ := cube_root_spec hZ
  set α := X⁻¹ ^ ((1 : ℝ) / 3)
  set β := Y⁻¹ ^ ((1 : ℝ) / 3)
  set γ := Z⁻¹ ^ ((1 : ℝ) / 3)
  have hterm : ∀ j ∈ s, 3 * (α * β * γ * u j) ≤ α ^ 3 * x j + β ^ 3 * y j + γ ^ 3 * z j := by
    intro j hj
    refine three_mul_le_of_cube_le (by have := hx j hj; positivity)
      (by have := hy j hj; positivity) (by have := hz j hj; positivity) ?_
    have h1 := mul_le_mul_of_nonneg_left (h j hj)
      (by positivity : (0 : ℝ) ≤ α ^ 3 * β ^ 3 * γ ^ 3)
    calc (α * β * γ * u j) ^ 3 = α ^ 3 * β ^ 3 * γ ^ 3 * u j ^ 3 := by ring
      _ ≤ α ^ 3 * β ^ 3 * γ ^ 3 * (x j * y j * z j) := h1
      _ = α ^ 3 * x j * (β ^ 3 * y j) * (γ ^ 3 * z j) := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hα3, hβ3, hγ3,
    inv_mul_cancel₀ hX.ne', inv_mul_cancel₀ hY.ne', inv_mul_cancel₀ hZ.ne'] at hsum
  set U := ∑ j ∈ s, u j
  have hU0 : 0 ≤ U := Finset.sum_nonneg hu
  have h1 : α * β * γ * U ≤ 1 := by linarith
  have h2 : (α * β * γ * U) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) h1
  have e : (α * β * γ * U) ^ 3 = X⁻¹ * Y⁻¹ * Z⁻¹ * U ^ 3 := by
    rw [mul_pow, mul_pow, mul_pow, hα3, hβ3, hγ3]
  rw [e] at h2
  have e2 : U ^ 3 = X * Y * Z * (X⁻¹ * Y⁻¹ * Z⁻¹ * U ^ 3) := by
    field_simp
  rw [e2]
  calc X * Y * Z * (X⁻¹ * Y⁻¹ * Z⁻¹ * U ^ 3) ≤ X * Y * Z * 1 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = X * Y * Z := mul_one _

end Holder

/-! ### The scales `a_j = 2tl/(l + j)` -/

section Scales

theorem scale_pos {t : ℝ} (ht : 0 < t) {l : ℕ} (hl : 1 ≤ l) (j : ℕ) : 0 < scale t l j := by
  have hL : (1 : ℝ) ≤ l := by exact_mod_cast hl
  rw [scale]
  positivity

/-- The coupling scale of (6.6) does not depend on the level (the referee's 6.6c):
`a_j a_{j+1}/(a_j - a_{j+1})/2 = tl`, Luo's `1/L = 2tl` at the library's half scale. -/
theorem scale_coupling {t : ℝ} (ht : 0 < t) {l : ℕ} (hl : 1 ≤ l) (j : ℕ) :
    scale t l j * scale t l (j + 1) / (scale t l j - scale t l (j + 1)) / 2 = t * l := by
  have hL : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hJ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [scale, scale]
  push_cast
  have h1 : (l : ℝ) + j ≠ 0 := by positivity
  have h2 : (l : ℝ) + (j + 1) ≠ 0 := by positivity
  have hsub : 2 * t * l / (l + j) - 2 * t * l / (l + (j + 1)) =
      2 * t * l / ((l + j) * (l + (j + 1))) := by
    field_simp
    ring
  rw [hsub]
  have : (2 : ℝ) * t * l ≠ 0 := by positivity
  field_simp

theorem scale_self (t : ℝ) {l : ℕ} (hl : 1 ≤ l) : scale t l l = t := by
  have hL : (1 : ℝ) ≤ l := by exact_mod_cast hl
  rw [scale]
  have : (l : ℝ) + l ≠ 0 := by positivity
  field_simp
  ring

theorem lt_scale {t : ℝ} (ht : 0 < t) {l j : ℕ} (hj : j < l) : t < scale t l j := by
  have hjl : (j : ℝ) < l := by exact_mod_cast hj
  have hJ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [scale, lt_div_iff₀ (by linarith)]
  nlinarith

theorem scale_succ_lt {t : ℝ} (ht : 0 < t) {l : ℕ} (hl : 1 ≤ l) (j : ℕ) :
    scale t l (j + 1) < scale t l j := by
  have hL : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hJ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [scale, scale]
  push_cast
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)

/-- `∑_{j<l} 2^{-j} ≤ 2`. -/
theorem sum_half_pow_le (l : ℕ) : ∑ j ∈ Finset.range l, (1 / 2 : ℝ) ^ j ≤ 2 := by
  rw [geom_sum_eq (by norm_num)]
  have : (0 : ℝ) ≤ (1 / 2) ^ l := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

end Scales

/-! ### The update of `D` -/

section Update

variable {P : Type} [Fintype P] [DecidableEq P] {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
  [DecidableEq κ]

omit [DecidableEq κ] in
/-- `B_x = U^T J_{x,a}^* J_{x,a} U`. -/
theorem bmat_eq (a : ℝ) (z : P → EuclideanSpace ℝ ι) (S : Matrix P κ ℝ) (U : Matrix κ κ ℝ)
    (x : P) : bmat a z S U x = Uᵀ * qmat a z S x * U := by
  rw [bmat, qmat, transpose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq κ] in
/-- `tr(J^*J U Y U^T) = tr(B Y)`. -/
theorem trace_qmat_mul_eq (a : ℝ) (z : P → EuclideanSpace ℝ ι) (S : Matrix P κ ℝ)
    (U Y : Matrix κ κ ℝ) (i : P) :
    (qmat a z S i * (U * Y * Uᵀ)).trace = (bmat a z S U i * Y).trace := by
  have e : qmat a z S i * (U * Y * Uᵀ) = qmat a z S i * U * Y * Uᵀ := by
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, bmat_eq]
  simp only [Matrix.mul_assoc]

/-- **The new state** (l.1276): `(D + Λ J_{x,t}^* J_{x,t})⁻¹ = U (1 + Λ B_{xl})⁻¹ U^T` when
`U U^T = D⁻¹`, with `B_{xl} = bmat t z S U x`. -/
theorem inv_update_eq {D U : Matrix κ κ ℝ} (hD : D.PosDef) (hU : U * Uᵀ = D⁻¹) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (t : ℝ) (z : P → EuclideanSpace ℝ ι) (S : Matrix P κ ℝ) (x : P) :
    (D + Λ • qmat t z S x)⁻¹ = U * (1 + Λ • bmat t z S U x)⁻¹ * Uᵀ := by
  rw [bmat_eq, pot_mul_inv_mul_transpose_eq hD hU (qmat_posSemidef t z S x) hΛ]

/-- **`Θ ⪰ P/2`** (l.1274–1275): for `0 ⪯ B_j ⪯ B_l` and `Λ > 0`, the spectral projection `P` of
`B_j` for the eigenvalues at least `1/Λ` satisfies `P/2 ⪯ 1 - (1 + Λ B_l)⁻¹`. -/
theorem half_specProj_le_theta {Bj Bl : Matrix κ κ ℝ} (hBj : Bj.PosSemidef) (hle : Bj ≤ Bl)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    (1 / 2 : ℝ) • specProj Bj Λ⁻¹ ≤ 1 - (1 + Λ • Bl)⁻¹ := by
  set Q := specProj Bj Λ⁻¹ with hQ_def
  have hQt : Qᵀ = Q := specProj_transpose hBj _
  have hQQ : Q * Q = Q := specProj_mul_self hBj _
  have hQ : Q.PosSemidef := proj_posSemidef hQt hQQ
  have h1 : Λ⁻¹ • Q ≤ Bj := smul_specProj_le hBj _
  have h2 : Q ≤ Λ • Bl := by
    calc Q = Λ • (Λ⁻¹ • Q) := by rw [smul_smul, mul_inv_cancel₀ hΛ.ne', one_smul]
      _ ≤ Λ • Bj := pot_smul_le_smul h1 hΛ.le
      _ ≤ Λ • Bl := pot_smul_le_smul hle hΛ.le
  have h3 : 1 + Q ≤ 1 + Λ • Bl := by
    rw [Matrix.le_iff, add_sub_add_left_eq_sub]
    exact Matrix.le_iff.1 h2
  have h4 := pot_inv_le_inv (PosDef.one.add_posSemidef hQ) h3
  rw [pot_inv_one_add_proj hQQ, Matrix.le_iff] at h4
  rw [Matrix.le_iff]
  have e : 1 - (1 + Λ • Bl)⁻¹ - (1 / 2 : ℝ) • Q = 1 - (1 / 2 : ℝ) • Q - (1 + Λ • Bl)⁻¹ := by
    abel
  rwa [e]

end Update

/-! ### The drop -/

section Main

variable {P : Type} [Fintype P] [DecidableEq P] {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
  [DecidableEq κ]

/-- **The drop of the potential** (l.1274–1285), from the estimate at one level. -/
theorem pot_drop (hLB : LevelBound) {z : P → EuclideanSpace ℝ ι} (hz : Function.Injective z)
    (S : Matrix P κ ℝ) {t Λ : ℝ} {l : ℕ} {D : Matrix κ κ ℝ} {p : P → ℝ} (ht : 0 < t)
    (hl : 1 ≤ l) (hΛ : 0 < Λ) (hD : 1 ≤ D) (hp : IsLaw p) :
    (∑ i, ∑ x, coupling p (t * l) z i x * pot t l z S (D + Λ • qmat t z S x) i ≤
        ∑ i, p i * pot t l z S D i) ∧
      (4 * Fintype.card κ / Λ ≤ ∑ i, p i * pot t l z S D i →
        2 * (1 / 2 : ℝ) ^ l * ∑ i, p i * (qmat t z S i * D⁻¹).trace ≤
          ∑ i, p i * pot t l z S D i →
        ∑ i, ∑ x, coupling p (t * l) z i x * pot t l z S (D + Λ • qmat t z S x) i ≤
          47 / 48 * ∑ i, p i * pot t l z S D i) := by
  have hDpd := posDef_of_one_le hD
  obtain ⟨U, hU⟩ := pot_exists_mul_transpose_eq_inv hDpd
  have htl : 0 ≤ t * l := by positivity
  set π := coupling p (t * l) z with hπ
  have hπ0 : ∀ i x, 0 ≤ π i x := fun i x => coupling_nonneg _ _ _ _ _
  have hπr : ∀ i, ∑ x, π i x = p i := fun i => sum_coupling_right hp.1 htl z i
  set w : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j with hw
  have hw0 : ∀ j, 0 ≤ w j := fun j => by positivity
  set B : ℕ → P → Matrix κ κ ℝ := fun j i => bmat (scale t l j) z S U i with hB
  have hBpsd : ∀ j i, (B j i).PosSemidef := fun j i => Level.bmat_posSemidef _ z S U i
  set Y : P → Matrix κ κ ℝ := fun x => 1 + Λ • bmat t z S U x with hY
  set Θ : P → Matrix κ κ ℝ := fun x => 1 - (Y x)⁻¹ with hΘ
  set fj : ℕ → ℝ := fun j => ∑ i, p i * (B j i).trace with hfj
  set τ : ℕ → ℝ := fun j => ∑ i, ∑ x, π i x * (B j i * Θ x).trace with hτ
  set f := ∑ i, p i * pot t l z S D i with hf
  set Δ := ∑ j ∈ Finset.range l, w j * τ j with hΔ
  set E := ∑ i, ∑ x, π i x * pot t l z S (D + Λ • qmat t z S x) i with hE
  -- the potential at `D`
  have htrD : ∀ a i, (qmat a z S i * D⁻¹).trace = (bmat a z S U i).trace := fun a i => by
    have := trace_qmat_mul_eq a z S U 1 i
    rwa [Matrix.mul_one, Matrix.mul_one, hU] at this
  have hpotD : ∀ i, pot t l z S D i = ∑ j ∈ Finset.range l, w j * (B j i).trace := fun i => by
    rw [pot]
    exact Finset.sum_congr rfl fun j _ => by rw [htrD]
  have hfsum : f = ∑ j ∈ Finset.range l, w j * fj j := by
    rw [hf]
    simp only [hpotD, Finset.mul_sum, hfj]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  -- the potential at `D'_x`
  have hYge : ∀ x, 1 ≤ Y x := fun x => by
    rw [hY, Matrix.le_iff, add_sub_cancel_left]
    exact (Level.bmat_posSemidef t z S U x).smul hΛ.le
  have hΘpsd : ∀ x, (Θ x).PosSemidef := fun x => Matrix.le_iff.1 (inv_le_one_of_one_le (hYge x))
  have hpotD' : ∀ i x, pot t l z S (D + Λ • qmat t z S x) i =
      pot t l z S D i - ∑ j ∈ Finset.range l, w j * (B j i * Θ x).trace := fun i x => by
    rw [pot, hpotD, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inv_update_eq hDpd hU hΛ.le, trace_qmat_mul_eq, hΘ]
    simp only [hB, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
    ring
  have hE1 : ∑ i, ∑ x, π i x * pot t l z S D i = f :=
    Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hπr]
  have hE2 : ∑ i, ∑ x, π i x * (∑ j ∈ Finset.range l, w j * (B j i * Θ x).trace) = Δ := by
    calc ∑ i, ∑ x, π i x * (∑ j ∈ Finset.range l, w j * (B j i * Θ x).trace)
        = ∑ i, ∑ j ∈ Finset.range l, ∑ x, w j * (π i x * (B j i * Θ x).trace) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
      _ = Δ := by
          rw [Finset.sum_comm, hΔ]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [hτ, Finset.mul_sum]
  have hEΔ : E = f - Δ := by
    rw [hE]
    simp only [hpotD', mul_sub, Finset.sum_sub_distrib]
    rw [hE1, hE2]
  have hτ0 : ∀ j, 0 ≤ τ j := fun j => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ =>
    mul_nonneg (hπ0 i x) (trace_mul_nonneg_of_posSemidef (hBpsd j i) (hΘpsd x))
  have hΔ0 : 0 ≤ Δ := Finset.sum_nonneg fun j _ => mul_nonneg (hw0 j) (hτ0 j)
  refine ⟨by rw [hEΔ]; linarith, fun h4 hfl => ?_⟩
  rw [hEΔ]
  -- facts at each level
  have hfj0 : ∀ j, 0 ≤ fj j := fun j => Finset.sum_nonneg fun i _ =>
    mul_nonneg (hp.1 i) (hBpsd j i).trace_nonneg
  have hf0 : 0 ≤ f := by
    rw [hfsum]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hw0 j) (hfj0 j)
  have hlevel : ∀ j ∈ Finset.range l,
      max (fj j - Fintype.card κ / Λ) 0 ^ 3 ≤ fj j * fj (j + 1) * (2 * τ j) := by
    intro j hj
    have hjl : j < l := Finset.mem_range.1 hj
    have hLj := hLB z hz S U p hp (scale t l j) (scale t l (j + 1)) Λ (scale_pos ht hl _)
      (scale_succ_lt ht hl j) hΛ
    rw [scale_coupling ht hl j, ← hπ] at hLj
    refine hLj.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hfj0 j) (hfj0 (j + 1))))
    rw [hτ, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hle : B j x ≤ bmat t z S U x :=
      interp_mul_gram_antitone (a := scale t l j / 2) (b := t / 2) (by linarith)
        (by linarith [lt_scale ht hjl]) hz S U x
    have hth : (1 / 2 : ℝ) • specProj (B j x) Λ⁻¹ ≤ Θ x :=
      half_specProj_le_theta (hBpsd j x) hle hΛ
    have htr := trace_mul_nonneg_of_posSemidef (hBpsd j i) (Matrix.le_iff.1 hth)
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at htr
    have := hπ0 i x
    nlinarith
  -- Hölder
  have hH := holder3 (Finset.range l) (u := fun j => w j * max (fj j - Fintype.card κ / Λ) 0)
    (x := fun j => w j * fj j) (y := fun j => w j * fj (j + 1)) (z := fun j => w j * (2 * τ j))
    (fun j _ => mul_nonneg (hw0 j) (le_max_right _ _)) (fun j _ => mul_nonneg (hw0 j) (hfj0 j))
    (fun j _ => mul_nonneg (hw0 j) (hfj0 (j + 1)))
    (fun j _ => mul_nonneg (hw0 j) (mul_nonneg (by norm_num) (hτ0 j)))
    (fun j hj => by
      have h1 := mul_le_mul_of_nonneg_left (hlevel j hj) (pow_nonneg (hw0 j) 3)
      calc (w j * max (fj j - Fintype.card κ / Λ) 0) ^ 3
          = w j ^ 3 * max (fj j - Fintype.card κ / Λ) 0 ^ 3 := by ring
        _ ≤ w j ^ 3 * (fj j * fj (j + 1) * (2 * τ j)) := h1
        _ = w j * fj j * (w j * fj (j + 1)) * (w j * (2 * τ j)) := by ring)
  -- the three sums
  have hsx : ∑ j ∈ Finset.range l, w j * fj j = f := hfsum.symm
  have hsz : ∑ j ∈ Finset.range l, w j * (2 * τ j) = 2 * Δ := by
    rw [hΔ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hfl' : fj l = ∑ i, p i * (qmat t z S i * D⁻¹).trace := by
    rw [hfj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [htrD]
    simp only [hB, scale_self t hl]
  have hsy : ∑ j ∈ Finset.range l, w j * fj (j + 1) ≤ 3 * f := by
    have h1 : ∑ k ∈ Finset.range (l + 1), w k * fj k =
        ∑ k ∈ Finset.range l, w (k + 1) * fj (k + 1) + w 0 * fj 0 :=
      Finset.sum_range_succ' _ l
    have h2 : ∑ k ∈ Finset.range (l + 1), w k * fj k =
        ∑ k ∈ Finset.range l, w k * fj k + w l * fj l :=
      Finset.sum_range_succ _ l
    have hshift : ∑ j ∈ Finset.range l, w j * fj (j + 1) =
        2 * ∑ j ∈ Finset.range l, w (j + 1) * fj (j + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [hw, pow_succ]; ring
    have hw0' : w 0 = 1 := by simp [hw]
    have hwl : w l = (1 / 2 : ℝ) ^ l := rfl
    rw [hshift]
    rw [h2, hw0', one_mul] at h1
    rw [← hfl', ← hwl] at hfl
    have := hfj0 0
    linarith
  have hsu : f / 2 ≤ ∑ j ∈ Finset.range l, w j * max (fj j - Fintype.card κ / Λ) 0 := by
    have h1 : ∑ j ∈ Finset.range l, w j * (fj j - Fintype.card κ / Λ) ≤
        ∑ j ∈ Finset.range l, w j * max (fj j - Fintype.card κ / Λ) 0 :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hw0 j)
    have h2 : ∑ j ∈ Finset.range l, w j * (fj j - Fintype.card κ / Λ) =
        f - Fintype.card κ / Λ * ∑ j ∈ Finset.range l, w j := by
      rw [hfsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h3 : ∑ j ∈ Finset.range l, w j ≤ 2 := sum_half_pow_le l
    have h5 : 0 ≤ (Fintype.card κ : ℝ) / Λ := by positivity
    have h6 : 4 * (Fintype.card κ : ℝ) / Λ = 4 * ((Fintype.card κ : ℝ) / Λ) := by ring
    rw [h6] at h4
    nlinarith
  rw [hsx, hsz] at hH
  -- conclusion
  have hcube : (f / 2) ^ 3 ≤ f * (3 * f) * (2 * Δ) := by
    calc (f / 2) ^ 3 ≤ (∑ j ∈ Finset.range l, w j * max (fj j - Fintype.card κ / Λ) 0) ^ 3 :=
          pow_le_pow_left₀ (by linarith) hsu 3
      _ ≤ f * (∑ j ∈ Finset.range l, w j * fj (j + 1)) * (2 * Δ) := hH
      _ ≤ f * (3 * f) * (2 * Δ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsy hf0) (by linarith)
  have hdrop : f ≤ 48 * Δ := by
    rcases hf0.eq_or_lt with h0 | h0
    · rw [← h0]
      linarith
    · by_contra hc
      push Not at hc
      have : f ^ 2 * (48 * Δ) < f ^ 2 * f := mul_lt_mul_of_pos_left hc (by positivity)
      nlinarith
  linarith

end Main

end CommunicationComplexity.SubpolyRank.Local.Drop

namespace CommunicationComplexity.SubpolyRank.Local

/-- **The drop of the potential** (l.1274–1285): `LevelBound → PotDrop`. -/
theorem dropStep : DropStep := by
  intro hLB P _ _ ι _ κ _ _ z hz S t Λ l D p ht hl hΛ hD hp
  exact Drop.pot_drop hLB hz S ht hl hΛ hD hp

end CommunicationComplexity.SubpolyRank.Local
