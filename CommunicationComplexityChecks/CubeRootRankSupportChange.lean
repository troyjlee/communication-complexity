import CommunicationComplexity

/-!
# Sanity checks for the change of support in the preparation lemma

These examples test `CommunicationComplexity.Bounds.CubeRootRank.SupportChange`:

* a point mass is a probability law, and its second moment is the rank-one matrix of its atom;
* the first-variation bound is attained in dimension one: for the single vector `1` the
  maximizing moment is `1` and `v^T A⁻¹ v = 1 = d`;
* the determinant comparison is attained when no column is given and `A = 1`, `d = 1`;
* the potential of the `1 × 1` identity is `6 ℓ`;
* the statements are not vacuous: every nonempty finite family of integer vectors and every
  nonempty subfamily have lattice coordinates and determinant maximizers, so the comparison of
  potentials applies to them.
-/

namespace CommunicationComplexityChecks.CubeRootRankSupportChange

open Matrix CommunicationComplexity.CubeRootRank

example : IsLaw (Pi.single (0 : Fin 3) (1 : ℝ)) := isLaw_single 0

example (v : Fin 3 → Fin 2 → ℝ) : moment (Pi.single 1 1) v = vecMulVec (v 1) (v 1) :=
  moment_single 1 v

/-- In dimension one with the single vector `1`, the only law has moment `1`. -/
example : IsDetMax (fun _ : Unit => fun _ : Unit => (1 : ℝ)) 1 := by
  refine ⟨fun _ => 1, ⟨fun _ => zero_le_one, by simp⟩, ?_, fun σ hσ => ?_⟩
  · ext a b
    simp [moment_def, vecMulVec_apply]
  · have h1 : σ () = 1 := by simpa using hσ.2
    simp [moment_def, vecMulVec_apply, h1]

/-- The first-variation bound is attained there: `v^T A⁻¹ v = 1 = d`. -/
example : (fun _ : Unit => (1 : ℝ)) ⬝ᵥ (1 : Matrix Unit Unit ℝ)⁻¹ *ᵥ (fun _ : Unit => (1 : ℝ)) =
    Fintype.card Unit := by
  simp [dotProduct]

example {A : Matrix Unit Unit ℝ} (h : IsDetMax (fun _ : Unit => fun _ : Unit => (1 : ℝ)) A) :
    (fun _ : Unit => (1 : ℝ)) ⬝ᵥ A⁻¹ *ᵥ (fun _ : Unit => (1 : ℝ)) ≤ Fintype.card Unit := by
  refine h.dotProduct_inv_mulVec_le ?_ ()
  rw [eq_top_iff]
  intro x _
  have : x = x () • (fun _ : Unit => (1 : ℝ)) := by ext; simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)

/-- The determinant comparison with no column, `A = 1` and `d = 1` reads `1 ≤ 1`. -/
example : (1 : ℝ) ≤ ((castMat (0 : Matrix Unit Empty ℤ))ᵀ * (1 : Matrix Unit Unit ℝ)⁻¹ *
    castMat 0).det * (Fintype.card Unit : ℝ) ^ (Fintype.card Unit - Fintype.card Empty) *
    (1 : Matrix Unit Unit ℝ).det := by
  simp

example (ℓ : ℝ) : phi ℓ (1 : Matrix Unit Unit ℝ) = 6 * ℓ := by
  simp [phi_def]

/-- End to end: for a nonempty family `u` of integer vectors and a nonempty subfamily `u ∘ f`
there are lattice coordinates, determinant maximizers and a transition matrix for which the
comparison of potentials holds. -/
example {ι ι' m : Type} [Fintype ι] [Nonempty ι] [Fintype ι'] [Nonempty ι'] [Finite m]
    (u : ι → m → ℤ) (f : ι' → ι) (ℓ : ℝ) :
    ∃ (d w : ℕ) (L : LatticeCoords u (Fin d)) (L' : LatticeCoords (u ∘ f) (Fin w))
      (A : Matrix (Fin d) (Fin d) ℝ) (A' : Matrix (Fin w) (Fin w) ℝ) (T : Matrix (Fin d) (Fin w) ℤ),
      IsDetMax (fun i => castVec (L.coord i)) A ∧ IsDetMax (fun j => castVec (L'.coord j)) A' ∧
      L.basis * T = L'.basis ∧
      6 * ((d : ℝ) - w) * ℓ + w * Real.log ((d : ℝ) / w) -
          Real.log (((castMat T)ᵀ * A⁻¹ * castMat T).det * A'.det) ≤ phi ℓ A - phi ℓ A' := by
  obtain ⟨d, ⟨L⟩⟩ := exists_latticeCoords u
  obtain ⟨w, ⟨L'⟩⟩ := exists_latticeCoords (u ∘ f)
  obtain ⟨A, hA⟩ := exists_isDetMax fun i => castVec (L.coord i)
  obtain ⟨A', hA'⟩ := exists_isDetMax fun j => castVec (L'.coord j)
  obtain ⟨T, h1, -, -, h4⟩ := L.phi_sub_phi_ge ℓ f L' hA hA'
  exact ⟨d, w, L, L', A, A', T, hA, hA', h1, by simpa using h4⟩

end CommunicationComplexityChecks.CubeRootRankSupportChange
