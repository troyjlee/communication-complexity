import CommunicationComplexity.SBP.Rectangles

/-!
# An index lifting theorem for the two-copy SBP witness

The rectangle error is paid once per accepting leaf. The threshold
charge in the communication model absorbs this error after averaging
over the public coins.
-/

namespace CommunicationComplexity.SBP.Index

open Finset
open scoped BigOperators
noncomputable section

variable {ι : Type} {M q d : ℕ}

/-- Each party has one input to the index gadget per query variable. -/
def lift (M : ℕ) (f : Bits ι → Bool) : Addr ι M → Table ι M → Bool :=
  fun x y => f (select x y)

variable [Fintype ι] [DecidableEq ι]

private def pay (π : Protocol (Addr ι M) (Table ι M) Bool)
    (A : Finset (Addr ι M)) (B : Finset (Table ι M)) (z : Bits ι) : ℝ :=
  ∑ x ∈ A, 𝔼 y, if y ∈ B then score univ z x y * bit (π.run x y) else 0

private theorem pay_alice (f : Addr ι M → Bool)
    (next : Bool → Protocol (Addr ι M) (Table ι M) Bool)
    (A : Finset (Addr ι M)) (B : Finset (Table ι M)) (z : Bits ι) :
    pay (.alice f next) A B z =
      pay (next false) (A.filter fun x => f x = false) B z +
      pay (next true) (A.filter fun x => f x = true) B z := by
  unfold pay
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases h : f x <;> simp only [Protocol.run, h, Bool.false_eq_true, Bool.true_eq_false,
    ite_false, ite_true, add_zero, zero_add]

private theorem pay_bob (f : Table ι M → Bool)
    (next : Bool → Protocol (Addr ι M) (Table ι M) Bool)
    (A : Finset (Addr ι M)) (B : Finset (Table ι M)) (z : Bits ι) :
    pay (.bob f next) A B z =
      pay (next false) A (B.filter fun y => f y = false) z +
      pay (next true) A (B.filter fun y => f y = true) z := by
  unfold pay
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← expect_add_distrib]
  refine expect_congr rfl fun y _ => ?_
  cases h : f y <;> simp [Protocol.run, h]

variable {F : Bits ι → Bool} (W : Witness (total F) d (36 / 25))
include W in
private theorem protocol (hq : 64 ≤ q) (hn : 64 * Fintype.card (ι ⊕ ι) ≤ q)
    (hd : d ≤ Fintype.card (ι ⊕ ι))
    (π : Protocol (Addr (ι ⊕ ι) (width q)) (Table (ι ⊕ ι) (width q)) Bool)
    (A : Finset (Addr (ι ⊕ ι) (width q))) (B : Finset (Table (ι ⊕ ι) (width q))) :
    mean W.yes (fun p => pay π A B (join p)) ≤
      7 / 4 * mean W.no (fun p => pay π A B (join p)) +
        2 ^ π.depth * (4 * (Fintype.card (Addr (ι ⊕ ι) (width q)) / 256 ^ d)) := by
  let E : ℝ := 4 * (Fintype.card (Addr (ι ⊕ ι) (width q)) / 256 ^ d)
  have step {a b x y : ℝ} {r s : ℕ} (hx : x ≤ 7 / 4 * a + 2 ^ r * E)
      (hy : y ≤ 7 / 4 * b + 2 ^ s * E) :
      x + y ≤ 7 / 4 * (a + b) + 2 ^ (max r s + 1) * E := by
    have hE : 0 ≤ E := by unfold E; positivity
    have hl := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_max_left r s)) hE
    have hr := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_max_right r s)) hE
    rw [pow_succ]
    linarith
  induction π generalizing A B with
  | output b =>
    cases b
    · simp [pay, bit, Protocol.run, Protocol.depth, mean_const]
      positivity
    · simpa only [pay, bit, Protocol.run, Protocol.depth, ite_true, mul_one, pow_zero, one_mul,
        rect] using rectangle W hq hn hd A B
  | alice f next ih =>
    simp only [pay_alice, mean_add, Protocol.depth]
    exact step (ih false _ _) (ih true _ _)
  | bob f next ih =>
    simp only [pay_bob, mean_add, Protocol.depth]
    exact step (ih false _ _) (ih true _ _)

private theorem avg_pay {n : ℕ} (μ : FinDist (Fin n))
    (π : Fin n → Protocol (Addr ι M) (Table ι M) Bool) (z : Bits ι) :
    mean μ (fun r => pay (π r) univ univ z) =
      ∑ x, 𝔼 y, score univ z x y * mean μ (fun r => bit ((π r).run x y)) := by
  simp only [pay, mean, mem_univ, ite_true, Finset.mul_sum, Finset.mul_expect]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← expect_sum_comm]
  exact expect_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem avg_gap {n : ℕ} {α : ℝ} {g : Bits ι → Bool}
    {μ : FinDist (Fin n)} {π : Fin n → Protocol (Addr ι M) (Table ι M) Bool}
    (hg : ∀ x y, (x, y) ∈ (Problem.total (lift M g)).domain →
      gap α ((Problem.total (lift M g)).value x y)
        (mean μ fun r => bit ((π r).run x y))) (z : Bits ι) :
    gap (Fintype.card (Addr ι M) * α) (g z) (mean μ (fun r => pay (π r) univ univ z)) := by
  have h (x : Addr ι M) (y : Table ι M) :
      gap (score univ z x y * α) (g z)
        (score univ z x y * mean μ fun r => bit ((π r).run x y)) := by
    by_cases hs : score univ z x y = 0
    · simp [hs, gap]
    have hxy := hg x y trivial
    change gap α (g (select x y)) _ at hxy
    rw [selected hs] at hxy
    cases he : g z <;> simp [gap, he] at hxy ⊢
    · rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hxy (score_nonneg _ _ _ _)
    · exact mul_le_mul_of_nonneg_left hxy (score_nonneg _ _ _ _)
  have hn (b : ℝ) : (∑ x : Addr ι M, 𝔼 y, score univ z x y * b) =
      Fintype.card (Addr ι M) * b := by
    simp only [← expect_mul, score_mean, one_mul, sum_const, card_univ, nsmul_eq_mul]
  rw [avg_pay]
  cases he : g z <;> simp only [gap, he, Bool.false_eq_true, ite_false, ite_true] at h ⊢
  · rw [mul_div_assoc, ← hn]
    exact sum_le_sum fun x _ => expect_le_expect fun y _ => by
      rw [← mul_div_assoc]; exact h x y
  · rw [← hn]
    exact sum_le_sum fun x _ => expect_le_expect fun y _ => h x y

private theorem budget {α K : ℝ} {b c : ℕ} (hk : 0 < K) (hα : (2 ^ b : ℝ)⁻¹ ≤ α)
    (h : K * α ≤ 7 / 4 * (K * α / 2) + 2 ^ c * (4 * (K / 256 ^ d))) :
    8 * d ≤ b + c + 5 := by
  have hx : K * (2 ^ b : ℝ)⁻¹ ≤ 32 * 2 ^ c * (K / 256 ^ d) := by
    linarith only [h, mul_le_mul_of_nonneg_left hα hk.le]
  have hy : (2 ^ b : ℝ)⁻¹ ≤ 32 * 2 ^ c / 256 ^ d := by
    apply le_of_mul_le_mul_left _ hk
    exact hx.trans_eq (by ring)
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hy
  have hz : (2 : ℝ) ^ (8 * d) ≤ 2 ^ (b + c + 5) := by
    rw [pow_mul, pow_add, pow_add]
    norm_num
    linarith only [hy]
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hz

include W in
/-- **Two-copy index lifting for SBP.** The column count is polynomial
in the number of query variables. Both communication and the cost of
the inverse acceptance threshold contribute to the lower bound. -/
theorem cost (hq : 64 ≤ q) (hn : 64 * Fintype.card (ι ⊕ ι) ≤ q)
    (hd : d ≤ Fintype.card (ι ⊕ ι)) {k : ℕ}
    (h : HasSBPProtocol (Problem.total (lift (width q) (both (total F)).value)) k) :
    8 * d ≤ k + 5 := by
  obtain ⟨b, c, α, hbc, hα, n, μ, π, ht, hg⟩ := h
  let K := (Fintype.card (Addr (ι ⊕ ι) (width q)) : ℝ)
  have hw : 0 < width q := by
    have : 0 < q := by omega
    unfold width rate
    positivity
  let : NeZero (width q) := ⟨hw.ne'⟩
  have hk : 0 < K := by unfold K; positivity
  let f := fun (p : Pair ι) (r : Fin n) => pay (π r) univ univ (join p)
  have hy : K * α ≤ mean W.yes (fun p => mean μ (f p)) := by
    rw [← mean_const W.yes (K * α)]
    apply mean_mono
    intro p hp
    have hval := (W.onYes p hp).2
    simpa only [gap, hval, ite_true] using avg_gap hg (join p)
  have hn' : mean W.no (fun p => mean μ (f p)) ≤ K * α / 2 := by
    rw [← mean_const W.no (K * α / 2)]
    apply mean_mono
    intro p hp
    have hval := (W.onNo p hp).2
    simpa only [gap, hval, Bool.false_eq_true, ite_false] using avg_gap hg (join p)
  refine le_trans (budget hk hα ?_) (Nat.add_le_add_right hbc 5)
  refine hy.trans (le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left hn' (by norm_num : (0 : ℝ) ≤ 7 / 4)) le_rfl))
  rw [mean_swap, mean_swap W.no, ← mean_scale,
    ← mean_const μ (2 ^ c * (4 * (K / 256 ^ d))), ← mean_add]
  refine mean_mono fun r hr => (protocol W hq hn hd (π r) univ univ).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (ht r hr)) (by positivity))

end
end CommunicationComplexity.SBP.Index
