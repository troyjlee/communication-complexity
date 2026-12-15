import CommunicationComplexity

/-!
# Sanity checks for the paper's forms of Definitions 3.3 and 3.8 and Lemma 2.1

These examples test `SingularRank.lean`, `InformationIdentities.lean` and `GaussianFock.lean` in
`CommunicationComplexity.Bounds.CubeRootRank`:

* the `1 × 1` sign matrix `[1]` has rank one, so every system of singular coordinates for it has
  exactly one coordinate, and one exists;
* a perfectly correlated bit has `H(Y) = log 2`, `H(Y | Z) = 0`, so `I(Y; Z) = log 2`;
* the Gaussian feature map exists, and its values are unit vectors;
* the defining property of `J_{i,a}` can be met, and `J_{i,a}` reproduces the anchor's own
  value: `⟨ξ_a(z_i), J_{i,a} v⟩ = s_i^* v`.
-/

namespace CommunicationComplexityChecks.CubeRootRankPaperForms

open Matrix CommunicationComplexity CommunicationComplexity.CubeRootRank
open scoped InnerProductSpace

/-! ### Definition 3.3 -/

/-- The `1 × 1` matrix `[1]` has real rank one. -/
theorem rank_one_by_one : (Matrix.of fun (_ _ : Unit) => ((1 : ℤ) : ℝ)).rank = 1 := by
  have h : (Matrix.of fun (_ _ : Unit) => ((1 : ℤ) : ℝ)) = 1 := by
    ext i j
    simp [Subsingleton.elim i j]
  rw [h, Matrix.rank_one, Fintype.card_unit]

/-- Every system of singular coordinates of `[1]` has one coordinate. -/
example {r : ℕ} (sc : SingularCoords (fun (_ _ : Unit) => (1 : ℤ)) (fun _ => 1) (fun _ => 1) r) :
    r = 1 := by
  rw [sc.eq_rank, rank_one_by_one]

/-- Singular coordinates of `[1]` with exactly `rank = 1` coordinate exist. -/
example : Nonempty (SingularCoords (fun (_ _ : Unit) => (1 : ℤ)) (fun _ => 1) (fun _ => 1) 1) := by
  have h := exists_singularCoords_rank (S := fun (_ _ : Unit) => (1 : ℤ)) (fun _ _ => Or.inl rfl)
    (μ := fun _ => 1) (ν := fun _ => 1) ⟨fun _ => zero_le_one, by simp⟩
    ⟨fun _ => zero_le_one, by simp⟩ (fun _ => one_pos) (fun _ => one_pos)
  rwa [rank_one_by_one] at h

/-! ### Lemma 2.1(d) -/

/-- The joint law of a fair bit `Y` and its copy `Z = Y`. -/
noncomputable def copyLaw (y z : Bool) : ℝ := if y = z then 1 / 2 else 0

/-- For a perfectly correlated bit, `I(Y; Z) = H(Y) − H(Y | Z) = log 2 − 0`. -/
example : mutualInfo copyLaw = Real.log 2 := by
  rw [mutualInfo_eq_entropy_sub copyLaw fun y z => by unfold copyLaw; split_ifs <;> norm_num]
  simp only [copyLaw, Fintype.sum_bool]
  norm_num
  rw [one_div, Real.log_inv]
  ring

/-! ### Definition 3.8 and Lemma 3.9(a) -/

/-- The Gaussian feature map exists, and its values are unit vectors: `g_a(z, z) = 1`. -/
example {a : ℝ} (ha : 0 < a) :
    ∃ ξ : EuclideanSpace ℝ (Fin 1) → Fock (Fin 1), IsGaussFeat a ξ ∧ ∀ z, ‖ξ z‖ = 1 := by
  obtain ⟨ξ, hξ⟩ := exists_isGaussFeat (ι := Fin 1) ha
  refine ⟨ξ, hξ, fun z => ?_⟩
  have h := hξ.inner_eq ha z z
  rw [real_inner_self_eq_norm_sq, gaussKernel_self] at h
  have h0 : 0 ≤ ‖ξ z‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖ξ z‖ - 1)]

/-- Two distinct points of the line. -/
noncomputable def twoPts (k : Fin 2) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => (k : ℝ))

theorem twoPts_injective : Function.Injective twoPts := by
  intro k l h
  have := congrFun (congrArg WithLp.ofLp h) 0
  simp only [twoPts] at this
  exact Fin.ext (by exact_mod_cast this)

/-- The defining property of `J_{i,a}` can be met (here with two points and any `S`), and the
interpolant reproduces the value at the anchor: `⟨ξ_a(z_i), J v⟩ = g_a(z_i, z_i) s_i^* v = s_i^* v`. -/
example {a : ℝ} (ha : 0 < a) (S : Matrix (Fin 2) (Fin 1) ℝ) (i : Fin 2) :
    ∃ (ξ : EuclideanSpace ℝ (Fin 1) → Fock (Fin 1)) (J : (Fin 1 → ℝ) → Fock (Fin 1)),
      IsGaussFeat a ξ ∧ IsMinNormInterp a ξ twoPts S i J ∧
        ∀ v, ⟪ξ (twoPts i), J v⟫_ℝ = S i ⬝ᵥ v := by
  obtain ⟨ξ, hξ⟩ := exists_isGaussFeat (ι := Fin 1) ha
  have hJ := isMinNormInterp_interpH ha hξ twoPts_injective S i
  refine ⟨ξ, interpH a ξ twoPts S i, hξ, hJ, fun v => ?_⟩
  rw [(hJ v).2.1 i, gaussKernel_self, one_mul]

end CommunicationComplexityChecks.CubeRootRankPaperForms
