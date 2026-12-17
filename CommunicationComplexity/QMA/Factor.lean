import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.GCongr

/-!
# Complex factorizations for QMA

Use a bilinear factorization, putting any conjugation in the first vector.
Each squared norm is bounded by the same real number. This directly gives
a witness for an upper bound on the factorization norm.
-/

namespace CommunicationComplexity.QMA

open Finset Matrix

variable {X Y : Type*} {J : Type} [Fintype J] {b c : ℝ}

/-- Squared Euclidean norm in a finite computational basis. -/
noncomputable def energy (v : J → ℂ) : ℝ := ∑ j, ‖v j‖ ^ 2

theorem energy_nonneg (v : J → ℂ) : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _

/-- A finite complex factorization of a communication matrix. -/
def Factors (F : X → Y → ℂ) (b : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (u : X → I → ℂ) (v : Y → I → ℂ),
    (∀ x, energy (u x) ≤ b) ∧ (∀ y, energy (v y) ≤ b) ∧
    ∀ x y, F x y = ∑ i, u x i * v y i

variable {F G : X → Y → ℂ}

theorem Factors.mono (h : Factors F b) (hbc : b ≤ c) : Factors F c := by
  obtain ⟨I, t, u, v, hu, hv, e⟩ := h
  exact ⟨I, t, u, v, fun x => (hu x).trans hbc, fun y => (hv y).trans hbc, e⟩

theorem Factors.sum {f : J → X → Y → ℂ} (h : ∀ j, Factors (f j) b) :
    Factors (fun x y => ∑ j, f j x y) (Fintype.card J * b) := by
  choose I t u v hu hv e using h
  let : ∀ j, Fintype (I j) := t
  refine ⟨Σ j, I j, inferInstance, fun x p => u p.1 x p.2, fun y p => v p.1 y p.2,
    fun x => ?_, fun y => ?_, fun x y => ?_⟩
  · rw [energy, Fintype.sum_sigma]
    exact (sum_le_sum (s := univ) fun j _ => hu j x).trans_eq (by simp)
  · rw [energy, Fintype.sum_sigma]
    exact (sum_le_sum (s := univ) fun j _ => hv j y).trans_eq (by simp)
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl fun j _ => e j x y

private theorem energy_tensor {I : Type} [Fintype I] (u : J → ℂ) (v : I → ℂ)
    (hu : energy u ≤ b) (hv : energy v ≤ c) :
    energy (fun p : J × I => u p.1 * v p.2) ≤ b * c := by
  refine le_trans (b := energy u * energy v) ?_
    (mul_le_mul hu hv (energy_nonneg _) ((energy_nonneg _).trans hu))
  simp only [energy, Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum, ← sum_mul]
  exact le_rfl

theorem Factors.mul (h : Factors F b) (h' : Factors G c) :
    Factors (fun x y => F x y * G x y) (b * c) := by
  obtain ⟨I, ti, u, v, hu, hv, he⟩ := h
  obtain ⟨K, tk, u', v', hu', hv', he'⟩ := h'
  refine ⟨I × K, inferInstance, fun x p => u x p.1 * u' x p.2,
    fun y p => v y p.1 * v' y p.2, fun x => energy_tensor _ _ (hu x) (hu' x),
    fun y => energy_tensor _ _ (hv y) (hv' y), fun x y => ?_⟩
  dsimp only
  rw [he, he', sum_mul, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Factors.const {z : ℂ} (h : ‖z‖ ≤ 1) : Factors (fun _ : X => fun _ : Y => z) 1 := by
  refine ⟨Unit, inferInstance, fun _ _ => z, fun _ _ => 1, fun _ => ?_, fun _ => ?_, fun _ _ => ?_⟩
  · simpa [energy] using pow_le_one₀ (norm_nonneg z) h (n := 2)
  · simp [energy]
  · simp

/-- Multiplying matrix entries and summing over intermediate witness indices
costs at most one factor of the witness dimension per multiplication. -/
theorem Factors.power [DecidableEq J] {E : X → Y → Matrix J J ℂ}
    (he : ∀ i j, Factors (fun x y => E x y i j) b) (k : ℕ) (i j : J) :
    Factors (fun x y => (E x y ^ k) i j) ((Fintype.card J * b) ^ k) := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero]
    exact Factors.const (by rw [Matrix.one_apply]; split <;> simp)
  | succ k ih =>
    have h := Factors.sum (fun l => (ih l).mul (he l j))
    simp only [pow_succ, Matrix.mul_apply]
    exact h.mono (by apply le_of_eq; ring)

theorem Factors.trace_power [DecidableEq J] {E : X → Y → Matrix J J ℂ}
    (he : ∀ i j, Factors (fun x y => E x y i j) b) (k : ℕ) :
    Factors (fun x y => (E x y ^ k).trace) (Fintype.card J * (Fintype.card J * b) ^ k) :=
  Factors.sum (fun i => Factors.power he k i i)

end CommunicationComplexity.QMA
