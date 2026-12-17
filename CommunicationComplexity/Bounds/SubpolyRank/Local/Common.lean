import CommunicationComplexity.Bounds.SubpolyRank.Local.Basic

/-!
# Shared inequalities for §6

Two facts used by several files of `Local/`.

* `holder3`: Hölder's inequality with three exponents `3`, in cubed form: `u_j³ ≤ x_j y_j z_j`
  for nonnegative numbers gives `(∑ u)³ ≤ (∑ x)(∑ y)(∑ z)`, proved from the three-term AM–GM
  inequality (`amgm3_cube`). It is used for the drop of the potential (`Local/Drop.lean`), and with
  two equal factors for the trace inequality (`Local/TraceIneq.lean`, `Trace.sum_cube_le`).
* `sum_coupling_eq_one`, `coupling_markov_le`: the coupling of a law has total mass one, and
  Markov's inequality for the coupling (Luo, l.1191–1192), for column types in any universe. They
  are used for the one-step guarantee (`Local/Steps.lean`, `elig_step`) and the cluster bound
  (`Local/Cluster.lean`).
-/

namespace CommunicationComplexity.SubpolyRank.Local

open CubeRootRank
open scoped InnerProductSpace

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

/-! ### Markov's inequality for the coupling -/

section Markov

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The coupling of a law has total mass one. -/
theorem sum_coupling_eq_one {p : Y → ℝ} (hp : IsLaw p) {c : ℝ} (hc : 0 ≤ c) (wp : Y → E) :
    ∑ i, ∑ x, coupling p c wp i x = 1 := by
  rw [← hp.2]
  exact Finset.sum_congr rfl fun i _ => sum_coupling_right hp.1 hc wp i

/-- **Markov's inequality for the coupling** (l.1191–1192), for column types in any universe. -/
theorem coupling_markov_le {p : Y → ℝ} (hp : IsLaw p) {c : ℝ} (hc : 0 ≤ c) (wp : Y → E)
    (φ : Y → Y → ℝ) (hφ : ∀ i x, 0 ≤ φ i x) {H : ℝ} (hH : 0 < H)
    (hE : ∑ i, ∑ x, coupling p c wp i x * φ i x ≤ 99 / 100 * H) :
    1 / 100 ≤ ∑ r ∈ Finset.univ.filter (fun r : Y × Y => φ r.1 r.2 ≤ H),
      coupling p c wp r.1 r.2 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hpt : ∀ i x, coupling p c wp i x ≤
      (if φ i x ≤ H then coupling p c wp i x else 0) + coupling p c wp i x * φ i x / H := by
    intro i x
    have h0 := coupling_nonneg p c wp i x
    split_ifs with h
    · have : 0 ≤ coupling p c wp i x * φ i x / H := by
        have := hφ i x
        positivity
      linarith
    · push Not at h
      rw [zero_add, le_div_iff₀ hH]
      exact mul_le_mul_of_nonneg_left h.le h0
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt i x
  simp only [Finset.sum_add_distrib] at hsum
  rw [sum_coupling_eq_one hp hc wp] at hsum
  have h2 : ∑ i, ∑ x, coupling p c wp i x * φ i x / H ≤ 99 / 100 := by
    simp only [← Finset.sum_div]
    rw [div_le_iff₀ hH]
    linarith
  linarith

end Markov

end CommunicationComplexity.SubpolyRank.Local
