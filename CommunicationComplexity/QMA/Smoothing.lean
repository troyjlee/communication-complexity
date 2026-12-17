import CommunicationComplexity.QMA.Truncation
import CommunicationComplexity.Probability.Independent

/-!
# Bernoulli smoothing of promised weight bounds

Exponential moments absorb the possible growth in the gap between the two
promised ranges. No sign condition is needed there.
-/

namespace CommunicationComplexity.QMA
open Finset SBP SBP.Counting Polynomial
noncomputable section

variable {m ℓ a k d : ℕ} {p : ℝ} {g : Word (ℓ ^ 2) → ℝ}

private theorem moment (m : ℕ) (hp : p ∈ Set.Icc (0 : ℝ) 1) {v : ℝ} (hv : 0 ≤ v) :
    bias (fun u : Word m => v ^ weight u) p hp ≤ Real.exp (m * ((v-1)*p)) := by
  rw [Real.exp_nat_mul]
  have he (u : Word m) : v ^ weight u = ∏ i, (if u i then v else 1) := by
    simp [weight, prod_ite]
  simp only [bias, mean, he]
  rw [FinDist.sum_pi_mul_prod (coin p hp) m (fun b => if b then v else 1),
    Fintype.sum_bool]
  simp only [coin, ite_true, Bool.false_eq_true, ite_false, mul_one]
  apply pow_le_pow_left₀ (add_nonneg (mul_nonneg hp.1 hv) (sub_nonneg.mpr hp.2))
  linarith [Real.add_one_le_exp ((v - 1) * p)]

private theorem envelope {f e : Word m → ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {A B D : ℝ} (he : bias e p hp ≤ D)
    (hf : ∀ u, A - e u ≤ f u ∧ f u ≤ B + e u) :
    A - D ≤ bias f p hp ∧ bias f p hp ≤ B + D := by
  let μ := (coin p hp).pi m
  have h₁ : mean μ (fun _ => A) ≤ mean μ (fun u => f u + e u) :=
    mean_mono fun u _ => sub_le_iff_le_add.mp (hf u).1
  have h₂ : mean μ f ≤ mean μ (fun u => B + e u) :=
    mean_mono fun u _ => (hf u).2
  rw [mean_const, mean_add] at h₁
  rw [mean_add, mean_const] at h₂
  change mean μ e ≤ D at he
  change A - D ≤ mean μ f ∧ mean μ f ≤ B + D
  constructor <;> linarith

private theorem small_moment (ℓ : ℕ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hl : 4096 * ℓ * p ≤ 1) :
    bias (fun u : Word (ℓ ^ 2) => (16 : ℝ) ^ weight u) p hp ≤ 2 ^ ℓ := by
  refine (moment _ hp (by norm_num : (0 : ℝ) ≤ 16)).trans ?_
  have hs : Real.exp (1 / 2) ≤ 2 := by
    have he : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_three]
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hs ℓ)
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_pow]
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) ℓ)]

private theorem large_moment (ℓ : ℕ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hl : 32 ≤ ℓ * p) :
    bias (fun u : Word (ℓ ^ 2) => (1/2 : ℝ) ^ weight u) p hp ≤ 1 / 64 ^ ℓ := by
  refine (moment _ hp (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
  have hs : (64 : ℝ) ≤ Real.exp 6 := by
    convert pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 6 using 1
    · norm_num
    · rw [← Real.exp_nat_mul]; norm_num
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by norm_num) hs ℓ))
  rw [one_div (Real.exp 6 ^ ℓ : ℝ), ← Real.exp_nat_mul, ← Real.exp_neg, Real.exp_le_exp, Nat.cast_pow]
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) ℓ)]

private theorem growth (hg : Low d g) (h : RawGap ℓ a k g) (hd : d ≤ ℓ/2)
    (u : Word (ℓ ^ 2)) : |g u| ≤ 3 ^ weight u * (2 ^ a + 1) :=
  hg.growth (by positivity) (fun x hx => h.1 x (hx.trans hd)) u

private theorem small_bias (hg : Low d g) (h : RawGap ℓ a k g) (hd : d ≤ ℓ/2)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hl : 4096 * ℓ * p ≤ 1) :
    |bias g p hp| ≤ 4 * 2 ^ a := by
  let B : ℝ := 2 ^ a + 1
  let e (u : Word (ℓ ^ 2)) := (B / 2 ^ ℓ) * 16 ^ weight u
  have he : bias e p hp ≤ B := by
    unfold e bias
    rw [mean_scale]
    refine (mul_le_mul_of_nonneg_left (small_moment ℓ hp hl)
      (show 0 ≤ B / 2 ^ ℓ by unfold B; positivity)).trans ?_
    rw [div_mul_cancel₀ _ (by positivity)]
  have hu (u : Word (ℓ ^ 2)) : |g u| ≤ B + e u := by
    by_cases hw : weight u ≤ ℓ/2
    · exact (h.1 u hw).trans (le_add_of_nonneg_right (by unfold e B; positivity))
    refine (growth hg h hd u).trans (le_trans ?_ (le_add_of_nonneg_left
      (show 0 ≤ B by unfold B; positivity)))
    unfold e
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ B, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by unfold B; positivity)
    calc
      _ ≤ 3 ^ weight u * (2 : ℝ) ^ (2 * weight u) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      _ ≤ _ := by
        rw [pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  obtain ⟨hlo, hhi⟩ := envelope (f := g) (A := -B) (B := B) hp he
    (fun u => by constructor <;> linarith [(abs_le.mp (hu u)).1, (abs_le.mp (hu u)).2])
  unfold B at hlo hhi
  exact abs_le.mpr (by constructor <;> linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := a)])

private theorem tail_bound (hℓ : 1 ≤ ℓ) (ha : a ≤ ℓ) (hk : k ≤ ℓ) {w : ℕ} (hw : w ≤ ℓ) :
    (2 : ℝ)^k + 3^w * (2^a + 1) ≤ 64^ℓ * (1/2)^w := by
  have two : (2 : ℝ) ≤ 2 ^ ℓ := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hℓ
  have hb : (2 : ℝ)^a + 1 ≤ 4^ℓ := by
    calc
      _ ≤ 2 * (2 : ℝ)^ℓ := by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ha]
      _ ≤ 2^ℓ * 2^ℓ := mul_le_mul_of_nonneg_right two (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  have h₁ : (2 : ℝ)^k ≤ 12^ℓ := (pow_le_pow_right₀ (by norm_num) hk).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) ℓ)
  have h₂ : (3 : ℝ)^w * (2^a + 1) ≤ 12^ℓ := by
    have hi := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hw) hb
      (by positivity) (by positivity)
    rw [← mul_pow] at hi
    norm_num at hi
    exact hi
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul (show (2 : ℝ)^k + 3^w * (2^a + 1) ≤ 2^ℓ * 12^ℓ by
      nlinarith [mul_le_mul_of_nonneg_right two (show (0 : ℝ) ≤ 12^ℓ by positivity)])
    (pow_le_pow_right₀ (by norm_num) hw) (by positivity) (by positivity)) ?_
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

private theorem large_bias (hg : Low d g) (h : RawGap ℓ a k g) (hd : d ≤ ℓ/2)
    (ha : a ≤ ℓ) (hk : k ≤ ℓ) (hk' : 2 ≤ k)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hl : 32 ≤ ℓ * p) :
    2 ^ k / 2 ≤ bias g p hp ∧ bias g p hp ≤ 4 * 2 ^ a * 3 ^ k := by
  let e (u : Word (ℓ ^ 2)) := (64 : ℝ)^ℓ * (1/2)^weight u
  have he : bias e p hp ≤ 1 := by
    unfold bias e
    rw [mean_scale]
    refine (mul_le_mul_of_nonneg_left (large_moment ℓ hp hl)
      (show (0 : ℝ) ≤ 64 ^ ℓ by positivity)).trans ?_
    rw [← mul_div_assoc, mul_one, div_self (by positivity)]
  have hu (u : Word (ℓ ^ 2)) :
      2 ^ k - 1 - e u ≤ g u ∧ g u ≤ 2 ^ a * 3 ^ k + 1 + e u := by
    by_cases hw : ℓ ≤ weight u
    · have hn : 0 ≤ e u := by unfold e; positivity
      constructor <;> linarith [(h.2 u hw).1, (h.2 u hw).2]
    have ht : 2 ^ k + |g u| ≤ e u :=
      (add_le_add_right (growth hg h hd u) _).trans (tail_bound (by omega) ha hk (by omega))
    constructor <;> linarith [le_abs_self (g u), neg_le_abs (g u),
      show (0 : ℝ) ≤ 2 ^ k by positivity, show (0 : ℝ) ≤ 2 ^ a * 3 ^ k by positivity]
  obtain ⟨hlo, hhi⟩ := envelope hp he hu
  have h₂ := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk'
  have h₃ : (1 : ℝ) ≤ 2 ^ a * 3 ^ k :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  constructor <;> linarith

/-- The averaged polynomial has two controlled intervals of biases. -/
def Smooth (ℓ a k : ℕ) (P : ℝ[X]) : Prop :=
  (∀ p ∈ Set.Icc (0 : ℝ) 1, 4096 * ℓ * p ≤ 1 → |P.eval p| ≤ 4 * 2 ^ a) ∧
  (∀ p ∈ Set.Icc (0 : ℝ) 1, 32 ≤ ℓ * p →
    2 ^ k / 2 ≤ P.eval p ∧ P.eval p ≤ 4 * 2 ^ a * 3 ^ k)

theorem smoothing (hg : Low d g) (h : RawGap ℓ a k g) (hd : d ≤ ℓ/2)
    (ha : a ≤ ℓ) (hk : k ≤ ℓ) (hk' : 2 ≤ k) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ Smooth ℓ a k P := by
  obtain ⟨P, hP, he⟩ := hg.polynomial
  refine ⟨P, hP, fun p hp hl => ?_, fun p hp hl => ?_⟩
  · rw [he p hp]
    exact small_bias hg h hd hp hl
  · rw [he p hp]
    exact large_bias hg h hd ha hk hk' hp hl

end
end CommunicationComplexity.QMA
