import CommunicationComplexity.QMA.Verifier

/-!
# Acceptance probabilities for arbitrary quantum witnesses

The effect's eigenvalue criterion is equivalent to completeness and
soundness tested on all unit vectors of the witness space.
-/

namespace CommunicationComplexity.QMA
open Finset Matrix
noncomputable section

variable {X Y : Type*} {H : Type} [Fintype H] {a c : ℕ}

/-- Apply the accepting map to a superposition of witness basis states. -/
def accept (A : Proof a → H → ℂ) (z : Proof a → ℂ) : ℝ :=
  energy ((Matrix.of fun j i => A i j) *ᵥ z)

/-- Born probabilities for unit witnesses, including the upper bound of one. -/
def Verifies (A : X → Y → Proof a → H → ℂ) (f : X → Y → Bool) : Prop :=
  ∀ x y,
    (∀ z, energy z = 1 → accept (A x y) z ≤ 1) ∧
    (f x y = true → ∃ z, energy z = 1 ∧ 2/3 ≤ accept (A x y) z) ∧
    (f x y = false → ∀ z, energy z = 1 → accept (A x y) z ≤ 1/3)

private theorem energy_eq (v : H → ℂ) : (energy v : ℂ) = star v ⬝ᵥ v := by
  simp only [energy, Complex.ofReal_sum, Complex.ofReal_pow, dotProduct, Pi.star_apply,
    Complex.star_def, Complex.conj_mul']

namespace Verifier
variable (V : Verifier X Y H a c)

private theorem spectral (x : X) (y : Y) (z : Proof a → ℂ) :
    let U := (V.hermitian x y).eigenvectorUnitary
    let w := (star U.val) *ᵥ z
    energy w = energy z ∧
    accept (V.amplitude x y) z = ∑ i, (V.hermitian x y).eigenvalues i * ‖w i‖^2 := by
  intro U w
  constructor
  · apply Complex.ofReal_injective
    rw [energy_eq, energy_eq]
    unfold w
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose, star_star]
    have hu : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
    rw [hu, one_mulVec]
  · let M := Matrix.of fun j i => V.amplitude x y i j
    have hm : Mᴴ * M = V.effect x y := by
      ext i j
      simp only [mul_apply, M, conjTranspose_apply, of_apply, effect, dotProduct, Pi.star_apply]
    apply Complex.ofReal_injective
    change (energy (M *ᵥ z) : ℂ) = _
    rw [energy_eq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hm]
    conv => lhs; rw [(V.hermitian x y).spectral_theorem, Unitary.conjStarAlgAut_apply,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    have hw : star w = star z ᵥ* U.val := by
      unfold w
      rw [star_mulVec, ← star_eq_conjTranspose, star_star]
    rw [← hw, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, mulVec_diagonal, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_mul, Complex.ofReal_pow]
    change star (w i) * (_ * w i) = _
    rw [mul_left_comm, Complex.star_def, Complex.conj_mul']

private theorem attained (x : X) (y : Y) (i : Proof a) :
    ∃ z, energy z = 1 ∧ accept (V.amplitude x y) z = (V.hermitian x y).eigenvalues i := by
  let U := (V.hermitian x y).eigenvectorUnitary
  let z := U.val *ᵥ Pi.single i 1
  have hw : star U.val *ᵥ z = Pi.single i 1 := by
    unfold z
    rw [mulVec_mulVec, Unitary.coe_star_mul_self, one_mulVec]
  obtain ⟨he, hs⟩ := V.spectral x y z
  rw [hw] at he hs
  refine ⟨z, he.symm.trans ?_, hs.trans ?_⟩ <;> simp [energy, Pi.single_apply, apply_ite, ite_pow]

private theorem dominated (x : X) (y : Y) (z : Proof a → ℂ) (hz : energy z = 1) :
    ∃ i, accept (V.amplitude x y) z ≤ (V.hermitian x y).eigenvalues i := by
  let : Nonempty (Proof a) := ⟨⟨0, pow_pos (by decide) _⟩⟩
  obtain ⟨i, _, hm⟩ := exists_max_image univ (V.hermitian x y).eigenvalues univ_nonempty
  obtain ⟨he, hs⟩ := V.spectral x y z
  refine ⟨i, hs.trans_le ((sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_right (hm j hj) (sq_nonneg _)).trans_eq ?_)⟩
  rw [← Finset.mul_sum, ← energy, he, hz, mul_one]

theorem correct_iff {f : X → Y → Bool} : V.Correct f ↔ Verifies V.amplitude f := by
  constructor
  · intro h x y
    obtain ⟨hb, hy, hn⟩ := h x y
    refine ⟨fun z hz => ?_, fun hf => ?_, fun hf z hz => ?_⟩
    · obtain ⟨i, hi⟩ := V.dominated x y z hz
      exact hi.trans (hb i).2
    · obtain ⟨i, hi⟩ := hy hf
      obtain ⟨z, hz, he⟩ := V.attained x y i
      exact ⟨z, hz, hi.trans_eq he.symm⟩
    · obtain ⟨i, hi⟩ := V.dominated x y z hz
      exact hi.trans (hn hf i)
  · intro h x y
    obtain ⟨hb, hy, hn⟩ := h x y
    refine ⟨fun i => ?_, fun hf => ?_, fun hf i => ?_⟩
    · obtain ⟨z, hz, he⟩ := V.attained x y i
      exact ⟨(energy_nonneg _).trans_eq he, he.symm.trans_le (hb z hz)⟩
    · obtain ⟨z, hz, hx⟩ := hy hf
      obtain ⟨i, hi⟩ := V.dominated x y z hz
      exact ⟨i, hx.trans hi⟩
    · obtain ⟨z, hz, he⟩ := V.attained x y i
      exact he.symm.trans_le (hn hf z hz)

end Verifier
end
end CommunicationComplexity.QMA
