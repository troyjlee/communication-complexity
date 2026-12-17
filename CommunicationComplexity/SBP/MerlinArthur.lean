import CommunicationComplexity.SBP.Simulation
import CommunicationComplexity.ArthurMerlin.Basic
import CommunicationComplexity.Probability.Uniform

/-!
# From MA verification to SBP on two independent copies

Amplify with the proof held fixed, then guess a uniform proof. The
verifier's coins may depend on the proof, so the joint seed type is a
dependent sum. Independent draws for the two copies multiply their
acceptance probabilities.
-/

namespace CommunicationComplexity

open Finset SBP

variable {X Y : Type*} {a b c : ℕ} {f : X → Y → Bool}

/-- An arbitrary finite public seed type can be relabelled by a finite ordinal. -/
theorem HasSBPProtocol.of_seeds {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (π : Ω → Protocol X Y Bool) (ht : ∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c)
    (hg : ∀ x y, gap ((2 ^ b : ℝ)⁻¹) (f x y) (mean μ fun r => bit ((π r).run x y))) :
    HasSBPProtocol (Problem.total f) (b + c) := by
  let e := Fintype.equivFin Ω
  refine ⟨b, c, _, le_rfl, le_rfl, _, μ.law e, fun i => π (e.symm i),
    fun i hi => ?_, fun x y _ => ?_⟩
  · obtain ⟨r, rfl, hr⟩ := μ.exists_of_law_prob_ne_zero e hi
    simpa using ht r hr
  · unfold mean
    rw [FinDist.sum_law_mul]
    simpa only [Equiv.symm_apply_apply, mean, Problem.total_value] using hg x y

namespace SBP
noncomputable section

private abbrev Seed (V : Bits (Fin a) → PublicCoinVerifier X Y c) :=
  Σ w, Fin (V w).n

private def guess (V : Bits (Fin a) → PublicCoinVerifier X Y c) : FinDist (Seed V) where
  prob r := (FinDist.unif (Bits (Fin a))).prob r.1 * (V r.1).coins.prob r.2
  nonneg r := mul_nonneg (FinDist.nonneg _ _) (FinDist.nonneg _ _)
  sum_eq_one := by
    rw [Fintype.sum_sigma]
    rw [← (FinDist.unif (Bits (Fin a))).sum_eq_one]
    refine sum_congr rfl fun w _ => ?_
    dsimp only
    rw [← Finset.mul_sum, (V w).coins.sum_eq_one, mul_one]

private def trial (V : Bits (Fin a) → PublicCoinVerifier X Y c) (s : Seed V) :=
  (V s.1).protocol s.2

private def accept (V : PublicCoinVerifier X Y c) (x : X) (y : Y) :=
  mean V.coins fun r => bit ((V.protocol r).run x y)

private theorem accept_bounds (V : PublicCoinVerifier X Y c) (x : X) (y : Y) :
    0 ≤ accept V x y ∧ accept V x y ≤ 1 := by
  constructor
  · unfold accept mean
    refine sum_nonneg fun r _ => mul_nonneg (V.coins.nonneg r) ?_
    simp [bit]
    split <;> norm_num
  · rw [← mean_const V.coins 1]
    exact mean_mono fun _ _ => by unfold bit; split <;> norm_num

private theorem accept_error (V : PublicCoinVerifier X Y c) (x : X) (y : Y) (g : X → Y → Bool) :
    V.error (Problem.total g) x y =
      if g x y then 1 - accept V x y else accept V x y := by
  unfold PublicCoinVerifier.error errProb accept mean
  cases h : g x y with
  | false =>
    refine sum_congr rfl fun r _ => ?_
    cases he : (V.protocol r).run x y <;> simp [wrong, h, bit, he]
  | true =>
    rw [ite_eq_left rfl, ← V.coins.sum_eq_one, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    cases he : (V.protocol r).run x y <;> simp [wrong, h, bit, he]

private theorem guess_mean (V : Bits (Fin a) → PublicCoinVerifier X Y c) (x : X) (y : Y) :
    mean (guess V) (fun s => bit ((trial V s).run x y)) =
      mean (FinDist.unif (Bits (Fin a))) (fun w => accept (V w) x y) := by
  unfold mean
  rw [Fintype.sum_sigma]
  simp only [guess, trial, accept, mean, Finset.mul_sum, mul_assoc]

private theorem amplified_error (a : ℕ) :
    2 * (1 / 3 : ℝ) * (4 * (1 / 3) * (1 - 1 / 3)) ^ (6 * (2 * a + 3)) ≤
      (2 ^ (2 * a + 3) : ℝ)⁻¹ := by
  rw [pow_mul, ← inv_pow]
  have hb : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 6 ≤ 2⁻¹ := by norm_num
  exact le_trans (mul_le_of_le_one_left (by positivity) (by norm_num))
    (pow_le_pow_left₀ (by positivity) hb _)

private theorem guessed {ε : ℝ} (h : HasMAProtocol (Problem.total f) ε a c)
    (he : ε ≤ (2 ^ (2 * a + 3) : ℝ)⁻¹) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : FinDist Ω) (π : Ω → Protocol X Y Bool),
      (∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c) ∧
      ∀ x y, (f x y = true → (2 ^ (a + 1) : ℝ)⁻¹ ≤ mean μ fun r => bit ((π r).run x y)) ∧
        (f x y = false → (mean μ fun r => bit ((π r).run x y)) ≤ (2 ^ (2 * a + 3) : ℝ)⁻¹) := by
  obtain ⟨V, hy, hn⟩ := h
  refine ⟨Seed V, inferInstance, guess V, trial V, fun r hr => ?_, fun x y => ?_⟩
  · exact (V r.1).depth_le _ (right_ne_zero_of_mul hr)
  rw [guess_mean]
  constructor
  · intro hv
    obtain ⟨w, hw⟩ := hy _ _ trivial hv
    rw [accept_error, hv, ite_eq_left rfl] at hw
    have hsmall : (2 ^ (2 * a + 3) : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (by simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (show 1 ≤ 2 * a + 3 by omega)))
    have ha : 1 / 2 ≤ accept (V w) x y := by linarith
    unfold mean
    refine le_trans ?_ (single_le_sum
      (f := fun i => (FinDist.unif (Bits (Fin a))).prob i * accept (V i) x y)
      (fun i _ => mul_nonneg (FinDist.nonneg _ _) (accept_bounds (V i) x y).1) (mem_univ w))
    rw [FinDist.unif_prob]
    simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_succ, mul_inv, ← one_div (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  · intro hv
    rw [← mean_const (FinDist.unif (Bits (Fin a))) ((2 ^ (2 * a + 3) : ℝ)⁻¹)]
    apply mean_mono
    intro w _
    have hw := hn _ _ trivial hv w
    simp only [accept_error, hv, Bool.false_eq_true, ite_false] at hw
    exact hw.trans he

private def twice (π τ : Protocol X Y Bool) : Protocol (X × X) (Y × Y) Bool :=
  (π.comap Prod.fst Prod.fst).bind fun o =>
    (τ.comap Prod.snd Prod.snd).map fun p => o && p

private theorem twice_mean {Ω : Type} [Fintype Ω] (μ : FinDist Ω)
    (π : Ω → Protocol X Y Bool) (x : X × X) (y : Y × Y) :
    mean (μ.prod μ) (fun s => bit ((twice (π s.1) (π s.2)).run x y)) =
      (mean μ fun s => bit ((π s).run x.1 y.1)) * (mean μ fun t => bit ((π t).run x.2 y.2)) := by
  have hand (u v : Bool) : bit (u && v) = bit u * bit v := by cases u <;> cases v <;> simp [bit]
  simp only [mean, Fintype.sum_prod_type, twice, FinDist.prod_prob, Protocol.run_bind,
    Protocol.run_map, Protocol.run_comap, hand]
  rw [sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun t _ => by ring

private theorem copies_gap {u v : Bool} {p r : ℝ}
    (hp : 0 ≤ p ∧ p ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1)
    (hu : (u = true → (2 ^ (a + 1) : ℝ)⁻¹ ≤ p) ∧
      (u = false → p ≤ (2 ^ (2 * a + 3) : ℝ)⁻¹))
    (hv : (v = true → (2 ^ (a + 1) : ℝ)⁻¹ ≤ r) ∧
      (v = false → r ≤ (2 ^ (2 * a + 3) : ℝ)⁻¹)) :
    gap ((2 ^ (2 * a + 2) : ℝ)⁻¹) (u && v) (p * r) := by
  have he : (2 ^ (2 * a + 3) : ℝ)⁻¹ = (2 ^ (2 * a + 2) : ℝ)⁻¹ / 2 := by
    rw [pow_succ (2 : ℝ) (2 * a + 2), mul_inv, div_eq_mul_inv]
  unfold gap
  split
  next h =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true _ _ |>.mp h
    rw [show 2 * a + 2 = (a + 1) + (a + 1) by omega, pow_add, mul_inv]
    exact mul_le_mul (hu.1 h₁) (hv.1 h₂) (by positivity) hp.1
  next h =>
    rw [← he]
    cases u
    · exact (mul_le_of_le_one_right hp.1 hr.2).trans (hu.2 rfl)
    · exact (mul_le_of_le_one_left hr.1 hp.2).trans (hv.2 (by simpa using h))

end
end SBP

/-- **MA to two-copy SBP.** A lower bound for SBP on the intersection
therefore constrains the product of proof length and verification cost. -/
theorem HasMAProtocol.sbp_copies (h : HasMAProtocol (Problem.total f) (1 / 3) a c) :
    HasSBPProtocol (Problem.total (copies f)) (74 * (a + 1) * (c + 1)) := by
  let C := (2 * (6 * (2 * a + 3)) + 1) * c
  obtain ⟨Ω, inst, μ, π, ht, hg⟩ :=
    guessed (h.amplify (by norm_num) (by norm_num) (6 * (2 * a + 3))) (amplified_error a)
  have hb : (2 * a + 2) + (C + C) ≤ 74 * (a + 1) * (c + 1) := by unfold C; nlinarith
  refine HasSBPProtocol.mono (HasSBPProtocol.of_seeds (μ.prod μ)
    (fun s => twice (π s.1) (π s.2)) (c := C + C) (b := 2 * a + 2) ?_ ?_) hb
  · intro s hs
    rw [FinDist.prod_prob] at hs
    have hl : (π s.1).depth ≤ C := ht _ (left_ne_zero_of_mul hs)
    have hr : (π s.2).depth ≤ C := ht _ (right_ne_zero_of_mul hs)
    refine (Protocol.depth_bind_le _ _ (d := C) fun _ => ?_).trans ?_
    · simpa using hr
    · simpa using Nat.add_le_add_right hl C
  intro x y
  rw [twice_mean]
  have acc (u v) : 0 ≤ mean μ (fun r => bit ((π r).run u v)) ∧
      mean μ (fun r => bit ((π r).run u v)) ≤ 1 := by
    constructor
    · rw [← mean_const μ 0]
      exact mean_mono fun _ _ => by unfold bit; split <;> norm_num
    · rw [← mean_const μ 1]
      exact mean_mono fun _ _ => by unfold bit; split <;> norm_num
  exact copies_gap (acc _ _) (acc _ _) (hg x.1 y.1) (hg x.2 y.2)

end CommunicationComplexity
