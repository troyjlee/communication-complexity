import CommunicationComplexity.QMA.Acceptance
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Local operations on finite quantum registers

A matrix contracting a message register on input or output can be split
into blocks indexed by the message basis. Each block is a contraction.
Local operations lift to commuting contractions on the joint space.
-/

namespace CommunicationComplexity.QMA
open Matrix Finset
open scoped Kronecker
noncomputable section

variable {A B C I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype I]

theorem Contraction.adjoint {U : Matrix B A ℂ} (h : Contraction U) : Contraction Uᴴ :=
  ⟨h.2, by rw [conjTranspose_conjTranspose]; exact h.1⟩

theorem Contraction.comp {U : Matrix C B ℂ} {V : Matrix B A ℂ}
    (hu : Contraction U) (hv : Contraction V) : Contraction (U * V) := by
  constructor
  · intro v
    rw [← mulVec_mulVec]
    exact (hu.1 _).trans (hv.1 v)
  · intro v
    rw [conjTranspose_mul, ← mulVec_mulVec]
    exact (hv.2 _).trans (hu.2 v)

/-- Fix the basis state of an outgoing register. -/
def sendBlock (U : Matrix (I × B) A ℂ) (i : I) : Matrix B A ℂ :=
  Matrix.of fun b a => U (i,b) a

/-- Fix the basis state of an incoming register. -/
def recvBlock (U : Matrix B (I × A) ℂ) (i : I) : Matrix B A ℂ :=
  (sendBlock Uᴴ i)ᴴ

omit [Fintype A] [Fintype B] [Fintype I] in
theorem recvBlock_apply (U : Matrix B (I × A) ℂ) (i : I) (b : B) (a : A) :
    recvBlock U i b a = U b (i,a) := by simp [recvBlock, sendBlock]

theorem Contraction.send {U : Matrix (I × B) A ℂ} (hu : Contraction U) (i : I) :
    Contraction (sendBlock U i) := by
  classical
  constructor
  · intro v
    refine le_trans ?_ (hu.1 v)
    rw [energy, energy, Fintype.sum_prod_type]
    exact single_le_sum (f := fun j => ∑ b, ‖(U *ᵥ v) (j,b)‖ ^ 2)
      (fun j _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  · intro v
    let w (p : I × B) := if p.1 = i then v p.2 else 0
    have he : (sendBlock U i)ᴴ *ᵥ v = Uᴴ *ᵥ w := by
      funext a
      simp [mulVec, dotProduct, Fintype.sum_prod_type, w, sendBlock, mul_ite]
    rw [he]
    refine (hu.2 w).trans_eq ?_
    simp [energy, Fintype.sum_prod_type, w, apply_ite, ite_pow]

theorem Contraction.recv {U : Matrix B (I × A) ℂ} (hu : Contraction U) (i : I) :
    Contraction (recvBlock U i) := (hu.adjoint.send i).adjoint

private theorem left_energy [DecidableEq B] {U : Matrix A A ℂ} (h : ∀ v, energy (U *ᵥ v) ≤ energy v)
    (v : A × B → ℂ) :
    energy ((U ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ v) ≤ energy v := by
  have he (a : A) (b : B) :
      ((U ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ v) (a,b) = (U *ᵥ fun i => v (i,b)) a := by
    simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [energy, Fintype.sum_prod_type, he]
  rw [sum_comm, sum_comm (f := fun a b => ‖v (a,b)‖ ^ 2)]
  exact sum_le_sum fun b _ => h (fun i => v (i,b))

private theorem right_energy [DecidableEq A] {V : Matrix B B ℂ} (h : ∀ v, energy (V *ᵥ v) ≤ energy v)
    (v : A × B → ℂ) :
    energy (((1 : Matrix A A ℂ) ⊗ₖ V) *ᵥ v) ≤ energy v := by
  have he (a : A) (b : B) :
      (((1 : Matrix A A ℂ) ⊗ₖ V) *ᵥ v) (a,b) = (V *ᵥ fun i => v (a,i)) b := by
    simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [energy, Fintype.sum_prod_type, he]
  exact sum_le_sum fun a _ => h (fun i => v (a,i))

theorem Contraction.left [DecidableEq B] {U : Matrix A A ℂ} (h : Contraction U) :
    Contraction (U ⊗ₖ (1 : Matrix B B ℂ)) := by
  refine ⟨left_energy h.1, ?_⟩
  rw [conjTranspose_kronecker, conjTranspose_one]
  exact left_energy h.2

theorem Contraction.right [DecidableEq A] {V : Matrix B B ℂ} (h : Contraction V) :
    Contraction ((1 : Matrix A A ℂ) ⊗ₖ V) := by
  refine ⟨right_energy h.1, ?_⟩
  rw [conjTranspose_kronecker, conjTranspose_one]
  exact right_energy h.2

theorem local_commute [DecidableEq A] [DecidableEq B] (U : Matrix A A ℂ) (V : Matrix B B ℂ) :
    Commute ((1 : Matrix A A ℂ) ⊗ₖ V) (U ⊗ₖ (1 : Matrix B B ℂ)) := by
  change _ * _ = _ * _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_one]

end
end CommunicationComplexity.QMA
