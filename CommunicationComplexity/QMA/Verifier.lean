import CommunicationComplexity.QMA.Factor
import CommunicationComplexity.Basic

/-!
# QMA communication in expanded form

The witness has a computational basis of size 2^a. With a fixed
communication schedule, expand each transmitted qubit in its two
basis states. A branch consists of a local contraction on each side.
The accepting amplitude is a sum over the 2^c branches. The proof
recipient's contraction also takes a witness basis index.

We allow a common finite ambient space for the prior state and the
local operators. The two local actions commute, including adjoints.
This allows entangled priors, and permits arbitrary contractions even
when they do not arise from a sequence of messages. The lower bound
uses only this expanded form and the spectral conditions on the effect.
-/

namespace CommunicationComplexity
namespace QMA

open Matrix Finset
noncomputable section

abbrev Proof (a : ℕ) := Fin (2 ^ a)
abbrev Path (c : ℕ) := Fin (2 ^ c)

variable {X Y : Type*} {H : Type} [Fintype H] {a c : ℕ}

/-- Both an operator and its adjoint are norm nonincreasing. -/
def Contraction {J : Type} [Fintype J] (A : Matrix J H ℂ) : Prop :=
  (∀ v, energy (A *ᵥ v) ≤ energy v) ∧ (∀ v, energy (Aᴴ *ᵥ v) ≤ energy v)

/-- The proof is received by Alice. Each branch may include the final
acceptance projection. The initial shared state is independent of the proof. -/
structure Verifier (X Y : Type*) (H : Type) [Fintype H] (a c : ℕ) where
  prior : H → ℂ
  unit : energy prior = 1
  left : X → Proof a → Path c → Matrix H H ℂ
  right : Y → Path c → Matrix H H ℂ
  left_bound : ∀ x i s, Contraction (left x i s)
  right_bound : ∀ y s, Contraction (right y s)
  local_actions : ∀ x y i s t,
    Commute (right y t) (left x i s) ∧ Commute (right y t) (left x i s)ᴴ

namespace Verifier
variable (V : Verifier X Y H a c)

def amplitude (x : X) (y : Y) (i : Proof a) : H → ℂ :=
  ∑ s, V.left x i s *ᵥ (V.right y s *ᵥ V.prior)

/-- The effect on the witness space is the Gram matrix of the accepting amplitudes. -/
def effect (x : X) (y : Y) : Matrix (Proof a) (Proof a) ℂ :=
  Matrix.of fun i j => star (V.amplitude x y i) ⬝ᵥ V.amplitude x y j

theorem hermitian (x : X) (y : Y) : (V.effect x y).IsHermitian := by
  ext i j
  exact (Matrix.star_dotProduct _ _).symm

/-- Optimal witness acceptance is the greatest eigenvalue. -/
def Correct (f : X → Y → Bool) : Prop :=
  ∀ x y, let vals := (V.hermitian x y).eigenvalues
         (∀ i, 0 ≤ vals i ∧ vals i ≤ 1) ∧
         (f x y = true → ∃ i, 2 / 3 ≤ vals i) ∧
         (f x y = false → ∀ i, vals i ≤ 1 / 3)

private theorem branch (x : X) (y : Y) (i j : Proof a) (s t : Path c) :
    star (V.left x i s *ᵥ (V.right y s *ᵥ V.prior)) ⬝ᵥ
        (V.left x j t *ᵥ (V.right y t *ᵥ V.prior)) =
      star ((V.left x j t)ᴴ *ᵥ (V.left x i s *ᵥ V.prior)) ⬝ᵥ
        ((V.right y s)ᴴ *ᵥ (V.right y t *ᵥ V.prior)) := by
  have he : (V.right y s)ᴴ * ((V.left x i s)ᴴ * V.left x j t) =
      (V.left x i s)ᴴ * V.left x j t * (V.right y s)ᴴ := by
    have h := (V.local_actions x y j t s).2.mul_right (V.local_actions x y i s s).1
    have hh := congrArg Matrix.conjTranspose h.eq
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using hh.symm
  simp only [star_mulVec, conjTranspose_mul, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (V.right y s)ᴴ, he, Matrix.mul_assoc]

theorem entry (i j : Proof a) : Factors (fun x y => V.effect x y i j) (2 ^ (2 * c)) := by
  let L := fun (p : Path c × Path c) x =>
    star ((V.left x j p.2)ᴴ *ᵥ (V.left x i p.1 *ᵥ V.prior))
  let R := fun (p : Path c × Path c) y =>
    (V.right y p.1)ᴴ *ᵥ (V.right y p.2 *ᵥ V.prior)
  have hb (p : Path c × Path c) : Factors (fun x y => L p x ⬝ᵥ R p y) 1 := by
    refine ⟨H, inferInstance, L p, R p, fun x => ?_, fun y => ?_, fun _ _ => rfl⟩
    · have h := ((V.left_bound x j p.2).2 _).trans ((V.left_bound x i p.1).1 V.prior)
      simpa only [L, energy, Pi.star_apply, norm_star] using h.trans_eq V.unit
    · exact ((V.right_bound y p.1).2 _).trans (((V.right_bound y p.2).1 V.prior).trans_eq V.unit)
  have h := Factors.sum hb
  have he : (fun x y => V.effect x y i j) =
      fun x y => ∑ p : Path c × Path c, L p x ⬝ᵥ R p y := by
    funext x y
    simp only [effect, Matrix.of_apply, amplitude, star_sum, sum_dotProduct,
      dotProduct_sum, V.branch, Fintype.sum_prod_type, L, R]
    exact Finset.sum_comm
  rw [he]
  exact h.mono (by simp [Path, two_mul, pow_add])

/-- Unnormalized trace. Summing over the internal proof indices costs
an additional a bits per power, sufficient for combined cost bounds. -/
theorem trace_factors (k : ℕ) :
    Factors (fun x y => (V.effect x y ^ k).trace) (2 ^ (a + (a + 2 * c) * k)) := by
  refine (Factors.trace_power V.entry k).mono ?_
  simp only [Proof, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, pow_add, pow_mul, le_refl]

theorem trace_eq (x : X) (y : Y) (k : ℕ) :
    (V.effect x y ^ k).trace = ↑(∑ i, (V.hermitian x y).eigenvalues i ^ k) := by
  have h := V.hermitian x y
  conv => lhs; rw [h.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp

end Verifier
end
end QMA

/-- A fixed-schedule expanded QMA verifier. Either party may receive Merlin's state. -/
def HasQMAProtocol {X Y : Type*} (f : X → Y → Bool) (a c : ℕ) : Prop :=
  (∃ (H : Type) (_ : Fintype H) (V : QMA.Verifier X Y H a c), V.Correct f) ∨
  (∃ (H : Type) (_ : Fintype H) (V : QMA.Verifier Y X H a c), V.Correct (flip f))

end CommunicationComplexity
