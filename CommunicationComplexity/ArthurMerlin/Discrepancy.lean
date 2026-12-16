import CommunicationComplexity.ArthurMerlin.Basic
import CommunicationComplexity.Bounds.Discrepancy

/-!
# Merlin–Arthur lower bounds from discrepancy

Amplify the verifier with its proof fixed. Sum its signed acceptance probabilities
over proofs. A good proof suffices on a yes input, and on a no input every proof
has small acceptance probability. The discrepancy bound is used on the original
input distribution throughout, including for proofs that work on few yes inputs.
-/

namespace CommunicationComplexity

variable {X Y : Type*} {P : Problem X Y} {ε γ : ℝ} {a c : ℕ}

/-- The error of even a bad proof is at most one. -/
theorem PublicCoinVerifier.error_le_one (V : PublicCoinVerifier X Y c) (P : Problem X Y)
    (x : X) (y : Y) : V.error P x y ≤ 1 := by
  unfold error errProb
  refine le_trans (b := ∑ r, V.coins.prob r) ?_ V.coins.sum_eq_one.le
  refine Finset.sum_le_sum fun r _ => ?_
  unfold wrong
  split_ifs <;> simp [V.coins.nonneg]

private theorem sum_scores_ge {W : Type*} [Fintype W] {e : W → ℝ} {b : Bool}
    (hε : 0 ≤ ε) (he : ∀ w, e w ≤ 1)
    (hyes : b = true → ∃ w, e w ≤ ε) (hno : b = false → ∀ w, e w ≤ ε) :
    1 + sgn b ≤ ∑ w, (1 - 2 * e w + (2 * ε + sgn b)) := by
  cases b with
  | false =>
    simp only [sgn, Bool.false_eq_true, ite_false, add_neg_cancel]
    exact Finset.sum_nonneg fun w _ => by linarith [hno rfl w]
  | true =>
    obtain ⟨w, hw⟩ := hyes rfl
    simp only [sgn, ite_true]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i => 1 - 2 * e i + (2 * ε + 1)) (fun i _ => ?_) (Finset.mem_univ w))
    · linarith
    · linarith [he i]

variable [Fintype X] [Fintype Y] {ν : FinDist (X × Y)}

/-- Average the deterministic correlation bound over the public coins, with no
correctness hypothesis and no promise restriction on the input distribution. -/
theorem PublicCoinVerifier.correlation_le (V : PublicCoinVerifier X Y c)
    (hγ : DiscBound P ν γ) :
    ∑ p, ν.prob p * (1 - 2 * V.error P p.1 p.2) ≤ 2 ^ c * γ := by
  have hswap : ∑ r, V.coins.prob r * distErr P ν (V.protocol r) =
      ∑ p, ν.prob p * V.error P p.1 p.2 := by
    simp only [distErr, error, errProb, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  calc
    _ = ∑ r, V.coins.prob r * (1 - 2 * distErr P ν (V.protocol r)) := by
      simp only [mul_sub, mul_one, mul_left_comm _ (2 : ℝ), Finset.sum_sub_distrib,
        ← Finset.mul_sum, ν.sum_eq_one, V.coins.sum_eq_one, hswap]
    _ ≤ ∑ r, V.coins.prob r * (2 ^ c * γ) := by
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hr : V.coins.prob r = 0
      · simp [hr]
      refine mul_le_mul_of_nonneg_left ?_ (V.coins.nonneg r)
      rw [← corr_univ]
      exact (le_abs_self _).trans ((abs_corr_le hγ _ _ _).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (V.depth_le r hr))
          hγ.nonneg))
    _ = _ := by rw [← Finset.sum_mul, V.coins.sum_eq_one, one_mul]

/-- Discrepancy versus the error of an MA protocol, before amplification. -/
theorem HasMAProtocol.discrepancy_error (h : HasMAProtocol P ε a c) (hε : 0 ≤ ε)
    (hν : ∀ p, ν.prob p ≠ 0 → p ∈ P.domain) (hγ : DiscBound P ν γ) :
    1 ≤ 2 ^ a * (2 * (2 ^ c * γ) + 2 * ε) := by
  obtain ⟨V, hyes, hno⟩ := h
  let B := ∑ p, ν.prob p * sgn (P.value p.1 p.2)
  have hB : B ≤ γ := by
    unfold B
    rw [Fintype.sum_prod_type]
    exact (le_abs_self _).trans (hγ _ _)
  have const_add (q : ℝ) :
      ∑ p, ν.prob p * (q + sgn (P.value p.1 p.2)) = q + B := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ν.sum_eq_one, one_mul, B]
  let score := fun (w : Fin a → Bool) (p : X × Y) =>
    1 - 2 * (V w).error P p.1 p.2 + (2 * ε + sgn (P.value p.1 p.2))
  have bound : 1 + B ≤ 2 ^ a * (2 ^ c * γ + (2 * ε + B)) := by
    calc
      1 + B = ∑ p, ν.prob p * (1 + sgn (P.value p.1 p.2)) := (const_add 1).symm
      _ ≤ ∑ p, ν.prob p * ∑ w, score w p := by
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases hz : ν.prob p = 0
        · simp [hz]
        exact mul_le_mul_of_nonneg_left
          (sum_scores_ge hε (fun w => (V w).error_le_one P p.1 p.2)
            (hyes _ _ (hν p hz)) (hno _ _ (hν p hz))) (ν.nonneg p)
      _ = ∑ w, ∑ p, ν.prob p * score w p := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ ∑ _w : Fin a → Bool, (2 ^ c * γ + (2 * ε + B)) := by
        refine Finset.sum_le_sum fun w _ => ?_
        simp only [score, mul_add, Finset.sum_add_distrib]
        have hconst := const_add (2 * ε)
        simp only [mul_add, Finset.sum_add_distrib] at hconst
        exact add_le_add ((V w).correlation_le hγ) hconst.le
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have ha : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  have hc : γ ≤ 2 ^ c * γ := le_mul_of_one_le_left hγ.nonneg (one_le_pow₀ (by norm_num))
  have hb := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ha)
  have hmul := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 ^ a)
  linarith [hγ.nonneg]

private theorem amplified_error (a : ℕ) :
    2 ^ a * (2 * (2 * (1 / 3 : ℝ) * (4 * (1 / 3) * (1 - 1 / 3)) ^ (6 * (a + 1)))) ≤
      2 / 3 := by
  rw [pow_mul]
  have hbase : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 6 ≤ 1 / 2 := by norm_num
  have hpow := pow_le_pow_left₀ (by positivity) hbase (a + 1)
  calc
    _ ≤ 2 ^ a * (2 * (2 * (1 / 3 : ℝ) * (1 / 2) ^ (a + 1))) := by gcongr
    _ = 2 / 3 := by
      rw [pow_succ, div_pow, one_pow]
      field_simp

/-- An MA protocol with error at most one third needs
`13 (a+1) (c+1) ≥ log₂(1/γ)` in exponential form. -/
theorem HasMAProtocol.discrepancy (h : HasMAProtocol P (1 / 3) a c)
    (hν : ∀ p, ν.prob p ≠ 0 → p ∈ P.domain) (hγ : DiscBound P ν γ) :
    1 ≤ 2 ^ (13 * (a + 1) * (c + 1)) * γ := by
  let C := (2 * (6 * (a + 1)) + 1) * c
  have hb := (h.amplify (by norm_num) (by norm_num) (6 * (a + 1))).discrepancy_error
    (by positivity) hν hγ
  have hsmall : 1 / 3 ≤ (2 : ℝ) ^ a * (2 * (2 ^ C * γ)) := by
    unfold C
    linarith only [hb, amplified_error a]
  have hexp : a + C + 3 ≤ 13 * (a + 1) * (c + 1) := by unfold C; nlinarith
  calc
    1 ≤ 2 ^ (a + C + 3) * γ := by
      rw [pow_add, pow_add]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hexp) hγ.nonneg

/-- If discrepancy is at most `2⁻ᵈ`, every MA protocol pays a product of costs
linear in `d`. The units are bits for both the proof and the verification. -/
theorem HasMAProtocol.cost_of_discrepancy {d : ℕ} (h : HasMAProtocol P (1 / 3) a c)
    (hν : ∀ p, ν.prob p ≠ 0 → p ∈ P.domain) (hγ : DiscBound P ν ((2 ^ d : ℝ)⁻¹)) :
    d ≤ 13 * (a + 1) * (c + 1) := by
  have hb := h.discrepancy hν hγ
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul] at hb
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hb

/-- Square-root lower bound for total MA cost, with no logarithms or rounding. -/
theorem HasMAProtocol.total_cost_of_discrepancy {d : ℕ} (h : HasMAProtocol P (1 / 3) a c)
    (hν : ∀ p, ν.prob p ≠ 0 → p ∈ P.domain) (hγ : DiscBound P ν ((2 ^ d : ℝ)⁻¹)) :
    4 * d ≤ 13 * (a + c + 2) ^ 2 := by
  have hb := h.cost_of_discrepancy hν hγ
  have hsq : 2 * a * c ≤ a ^ 2 + c ^ 2 := by
    exact_mod_cast (show 2 * (a : ℤ) * c ≤ (a : ℤ) ^ 2 + (c : ℤ) ^ 2 by
      nlinarith [sq_nonneg ((a : ℤ) - c)])
  nlinarith

end CommunicationComplexity
