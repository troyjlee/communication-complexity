import CommunicationComplexity.Bounds.CubeRootRank.PreparedCoordinates

/-!
# The number of singular coordinates is the real rank

Song–Zhang's Definition "Singular coordinates and coefficient lists" (Definition 3.3) expands a
`±1` matrix `S` of real rank `r` as `S(x, y) = u_x^T Σ v_y` with `r` coordinates. The structure
`SingularCoords S μ ν r` has the expansion as a field, but not the number of coordinates. This
file proves that the number is forced:

* `SingularCoords.rank_le`: `rank S ≤ r`, since `S = U Σ W^T` factors through `ℝ^r`;
* `SingularCoords.eq_rank`: `r = rank S`, with `SingularCoords.le_rank`
  (`PreparedCoordinates.lean`);
* `exists_singularCoords_rank`: singular coordinates with exactly `rank S` coordinates exist for
  every sign matrix and positive probability laws on its rows and columns.

The main theorem does not use these: it needs only `r ≤ rank S`.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The real rank of the sign matrix is at most the number of singular coordinates: the
expansion `S = U Σ W^T` factors through `ℝ^r`. -/
theorem SingularCoords.rank_le {S : X → Y → ℤ} {μ : X → ℝ} {ν : Y → ℝ} {r : ℕ}
    (sc : SingularCoords S μ ν r) :
    (Matrix.of fun x y => (S x y : ℝ)).rank ≤ r := by
  classical
  set U : Matrix X (Fin r) ℝ := Matrix.of sc.u
  set W : Matrix Y (Fin r) ℝ := Matrix.of sc.v
  have hM : (Matrix.of fun x y => (S x y : ℝ)) = U * diagonal sc.σ * Wᵀ := by
    ext x y
    rw [Matrix.mul_apply]
    simp [U, W, Matrix.mul_diagonal, sc.expansion]
  rw [hM]
  calc (U * diagonal sc.σ * Wᵀ).rank ≤ (U * diagonal sc.σ).rank := rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin r) := rank_le_card_width _
    _ = r := Fintype.card_fin r

/-- **The number of singular coordinates is the real rank** of the sign matrix (Definition 3.3:
"let `S` have real rank `r`"). -/
theorem SingularCoords.eq_rank {S : X → Y → ℤ} {μ : X → ℝ} {ν : Y → ℝ} {r : ℕ}
    (sc : SingularCoords S μ ν r) :
    r = (Matrix.of fun x y => (S x y : ℝ)).rank :=
  le_antisymm sc.le_rank sc.rank_le

/-- **Existence of singular coordinates with `rank S` coordinates** (Definition 3.3): a sign
matrix with positive probability laws on its rows and columns has singular coordinates whose
number is its real rank. -/
theorem exists_singularCoords_rank {S : X → Y → ℤ} (hS : ∀ x y, S x y = 1 ∨ S x y = -1)
    {μ : X → ℝ} {ν : Y → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) (hμ0 : ∀ x, 0 < μ x)
    (hν0 : ∀ y, 0 < ν y) :
    Nonempty (SingularCoords S μ ν (Matrix.of fun x y => (S x y : ℝ)).rank) := by
  obtain ⟨r, -, ⟨sc⟩⟩ := exists_singularCoords hS hμ hν hμ0 hν0
  rw [← sc.eq_rank]
  exact ⟨sc⟩

end CommunicationComplexity.CubeRootRank
