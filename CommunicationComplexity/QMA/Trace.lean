import CommunicationComplexity.QMA.Verifier

/-!
# A scalar gap from a quantum proof

Multiplying the trace by 3^k makes the single-copy thresholds integral.
The yes threshold is 2^k and the no threshold is the proof dimension.
-/

namespace CommunicationComplexity.QMA
open Finset
noncomputable section

variable {X Y : Type*} {a c k : ℕ} {f : X → Y → Bool}

/-- Values of the scaled trace on a single input. -/
def TraceGap (a k : ℕ) (v : Bool) (p : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 2 ^ a * 3 ^ k ∧ (v = true → 2 ^ k ≤ p) ∧ (v = false → p ≤ 2 ^ a)

theorem trace_gap {H : Type} [Fintype H] (V : Verifier X Y H a c)
    (hc : V.Correct f) (k : ℕ) (x : X) (y : Y) :
    TraceGap a k (f x y) (∑ i, (3 * (V.hermitian x y).eigenvalues i) ^ k) := by
  let v := (V.hermitian x y).eigenvalues
  obtain ⟨hv, hy, hn⟩ := hc x y
  have hp (i) : 0 ≤ 3 * v i := mul_nonneg (by norm_num) (hv i).1
  have hu (i) : 3 * v i ≤ 3 := by linarith only [(hv i).2]
  refine ⟨sum_nonneg fun i _ => pow_nonneg (hp i) _, ?_, fun h => ?_, fun h => ?_⟩
  · exact (sum_le_sum (s := univ) fun i _ => pow_le_pow_left₀ (hp i) (hu i) k).trans_eq
      (by simp [Proof])
  · obtain ⟨i, hi⟩ := hy h
    exact (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (show 2 ≤ 3 * v i by linarith only [hi]) k).trans
        (single_le_sum (fun j _ => pow_nonneg (hp j) k) (mem_univ i))
  · exact (sum_le_sum (s := univ) fun i _ =>
      pow_le_one₀ (hp i) (show 3 * v i ≤ 1 by linarith only [hn h i]) (n := k)).trans_eq
        (by simp [Proof])

private theorem one_side {H : Type} [Fintype H] (V : Verifier X Y H a c)
    (hc : V.Correct f) (k : ℕ) (hk : 0 < k) :
    ∃ A : X → Y → ℝ, (∀ x y, TraceGap a k (f x y) (A x y)) ∧
      Factors (fun x y => (A x y : ℂ)) (2 ^ (6 * k * (a + c + 1))) := by
  refine ⟨_, trace_gap V hc k, ?_⟩
  obtain ⟨I, t, u, v, hu, hv, he⟩ := V.trace_factors k
  have hle : (3 : ℝ) ^ k * 3 ^ k * 2 ^ (a + (a + 2 * c) * k) ≤
      2 ^ (6 * k * (a + c + 1)) := by
    rw [← mul_pow]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
      (by norm_num : (3 : ℝ) * 3 ≤ 2 ^ 4) k) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  refine ⟨I, t, fun x i => (3 : ℂ) ^ k * u x i, v, fun x => ?_, fun y => ?_, fun x y => ?_⟩
  · simp only [energy, norm_mul, norm_pow, Complex.norm_ofNat, mul_pow, ← Finset.mul_sum]
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (hu x) (by positivity)).trans hle
  · exact (hv y).trans (pow_le_pow_right₀ (by norm_num) (by nlinarith))
  · have h := (V.trace_eq x y k).symm.trans (he x y)
    simp only [mul_pow, ← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, mul_assoc, h]

/-- Merlin may send the proof to either side. -/
theorem trace_matrix (h : HasQMAProtocol f a c) (k : ℕ) (hk : 0 < k) :
    ∃ A : X → Y → ℝ, (∀ x y, TraceGap a k (f x y) (A x y)) ∧
      Factors (fun x y => (A x y : ℂ)) (2 ^ (6 * k * (a + c + 1))) := by
  rcases h with ⟨H, t, V, hv⟩ | ⟨H, t, V, hv⟩
  · exact one_side V hv k hk
  obtain ⟨A, ha, I, ti, u, v, hu, hv', he⟩ := one_side V hv k hk
  exact ⟨flip A, fun x y => ha y x, I, ti, v, u, hv', hu, fun x y =>
    (he y x).trans (sum_congr rfl fun _ _ => mul_comm _ _)⟩

end
end CommunicationComplexity.QMA
