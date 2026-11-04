import CommunicationComplexity.Randomized.Basic
import CommunicationComplexity.Protocol.Compose
import CommunicationComplexity.Probability.Independent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

/-!
# Amplification

Repeat a public-coin protocol `k` times with independent seeds, one run after another, and
combine the `k` public outputs.

* `HasOneSidedPublicCoinProtocol.amplify`: one-sided error `ε` becomes `ε ^ k` at cost `k * c`.
  Errors occur only on inputs with value `b`; output `b` as soon as some run outputs `b`.
* `HasPublicCoinProtocol.amplify`: two-sided error `ε`, with `0 < ε ≤ 1/2`, becomes
  `2ε (4ε(1-ε))^t` at cost `(2t+1) * c`, by majority vote over `2t+1` runs. For `ε < 1/2` the
  base `4ε(1-ε)` is below `1`, so the error decays exponentially in `t`.

The majority bound uses exponential moments. With `λ = (1-ε)/ε ≥ 1`, majority is wrong only if at
least `t+1` runs are wrong, and then `λ ^ (#wrong) / λ ^ (t+1) ≥ 1`. Independence factors the
expectation of `λ ^ (#wrong)` into `(1 + (λ-1)·p)^(2t+1)`, where `p ≤ ε` is the error of one run.

Seeds of the repeated protocol are tuples `Fin k → Fin n`, transported to `Fin (n ^ k)` by
`finFunctionFinEquiv`. Only communication is counted; rounds are not modeled.
-/

namespace CommunicationComplexity

open Protocol

variable {X Y : Type*} {P : Problem X Y}

/-! ### Repeated seeds -/

/-- The seed law of `k` independent repetitions, on `Fin (n ^ k)`. -/
noncomputable def repeatDist {n : ℕ} (μ : FinDist (Fin n)) (k : ℕ) : FinDist (Fin (n ^ k)) :=
  (μ.pi k).law finFunctionFinEquiv

theorem repeatDist_support {n : ℕ} {μ : FinDist (Fin n)} {k : ℕ} {r : Fin (n ^ k)}
    (hr : (repeatDist μ k).prob r ≠ 0) (i : Fin k) :
    μ.prob (finFunctionFinEquiv.symm r i) ≠ 0 := by
  obtain ⟨s, rfl, hs⟩ := FinDist.exists_of_law_prob_ne_zero (μ.pi k) finFunctionFinEquiv hr
  simpa using FinDist.pi_prob_ne_zero μ hs i

/-- The error of a protocol built from the repeated seed is an average over seed tuples. -/
theorem errProb_repeatDist {n : ℕ} (μ : FinDist (Fin n)) (k : ℕ)
    (F : (Fin k → Fin n) → Protocol X Y Bool) (x : X) (y : Y) :
    errProb P (repeatDist μ k) (fun r => F (finFunctionFinEquiv.symm r)) x y =
      ∑ s, (μ.pi k).prob s * wrong P ((F s).run x y) x y := by
  unfold errProb repeatDist
  rw [FinDist.sum_law_mul (μ.pi k) finFunctionFinEquiv
    (fun r => wrong P ((F (finFunctionFinEquiv.symm r)).run x y) x y)]
  simp

/-! ### One-sided amplification -/

/-- Output `b` if some run output `b`, and `!b` otherwise. -/
def anyEq (b : Bool) {k : ℕ} (v : Fin k → Bool) : Bool :=
  if ∃ i, v i = b then b else !b

/-- Run the protocols in order. Stop with output `b` as soon as one outputs `b`, and output `!b`
if none does. -/
def firstEq (b : Bool) : (k : ℕ) → (Fin k → Protocol X Y Bool) → Protocol X Y Bool
  | 0, _ => output (!b)
  | k + 1, πs => (πs 0).bind fun o => if o = b then output b else firstEq b k fun i => πs i.succ

/-- `firstEq` computes `anyEq` of the individual outputs. -/
theorem run_firstEq (b : Bool) (k : ℕ) (πs : Fin k → Protocol X Y Bool) (x : X) (y : Y) :
    (firstEq b k πs).run x y = anyEq b fun i => (πs i).run x y := by
  induction k with
  | zero => simp [firstEq, anyEq, run]
  | succ k ih =>
    simp only [firstEq, run_bind]
    by_cases h0 : (πs 0).run x y = b
    · simp only [h0, ite_true, run, anyEq]
      rw [ite_eq_left ⟨0, h0⟩]
    · simp only [h0, ite_false, ih, anyEq, Fin.exists_fin_succ, false_or]

/-- Stopping early never costs more than running all `k` protocols. -/
theorem depth_firstEq_le (b : Bool) (k : ℕ) (πs : Fin k → Protocol X Y Bool) {d : ℕ}
    (h : ∀ i, (πs i).depth ≤ d) : (firstEq b k πs).depth ≤ k * d := by
  induction k with
  | zero => simp [firstEq, depth]
  | succ k ih =>
    simp only [firstEq]
    refine (depth_bind_le _ _ (d := k * d) fun o => ?_).trans ?_
    · split_ifs
      · simp [depth]
      · exact ih _ fun i => h _
    · have := h 0
      rw [Nat.succ_mul]
      omega

theorem wrong_anyEq_le {b : Bool} {x : X} {y : Y} {k : ℕ} (v : Fin k → Bool)
    (hb : P.value x y = b) : wrong P (anyEq b v) x y ≤ ∏ i, wrong P (v i) x y := by
  unfold anyEq
  split_ifs with hex
  · have h0 : wrong P b x y = 0 := by simp [wrong, hb]
    rw [h0]
    exact Finset.prod_nonneg fun j _ => wrong_nonneg _ _ _ _
  · have h1 : ∀ i, wrong P (v i) x y = 1 := fun i => by
      have : v i ≠ b := fun h => hex ⟨i, h⟩
      simp [wrong, hb, this]
    simp only [h1, Finset.prod_const_one]
    unfold wrong
    split_ifs <;> norm_num

/-- **One-sided amplification.** Repeating `k` times multiplies the cost by `k` and raises the
one-sided error to the `k`-th power. -/
theorem HasOneSidedPublicCoinProtocol.amplify {b : Bool} {ε : ℝ} {c : ℕ}
    (h : HasOneSidedPublicCoinProtocol P b ε c) (k : ℕ) :
    HasOneSidedPublicCoinProtocol P b (ε ^ k) (k * c) := by
  obtain ⟨n, μ, π, hd, hgood, herr⟩ := h
  let F : (Fin k → Fin n) → Protocol X Y Bool := fun s => firstEq b k fun i => π (s i)
  refine ⟨n ^ k, repeatDist μ k, fun r => F (finFunctionFinEquiv.symm r), fun r hr => ?_,
    fun x y hv hb r hr => ?_, fun x y hv hb => ?_⟩
  · exact depth_firstEq_le _ _ _ fun i => hd _ (repeatDist_support hr i)
  · have hall : ∀ i, (π (finFunctionFinEquiv.symm r i)).run x y = P.value x y := fun i =>
      hgood x y hv hb _ (repeatDist_support hr i)
    have hno : ¬ ∃ i, (π (finFunctionFinEquiv.symm r i)).run x y = b := by
      rintro ⟨i, hi⟩
      exact hb ((hall i).symm.trans hi)
    simp only [F, run_firstEq, anyEq, hno, ite_false]
    cases b <;> cases hP : P.value x y <;> simp_all
  · rw [errProb_repeatDist]
    calc ∑ s, (μ.pi k).prob s * wrong P ((F s).run x y) x y
        ≤ ∑ s, (μ.pi k).prob s * ∏ i, wrong P ((π (s i)).run x y) x y :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            (by simpa [F, run_firstEq] using wrong_anyEq_le (fun i => (π (s i)).run x y) hb)
            ((μ.pi k).nonneg s)
      _ = (∑ r, μ.prob r * wrong P ((π r).run x y) x y) ^ k :=
          FinDist.sum_pi_mul_prod μ k fun r => wrong P ((π r).run x y) x y
      _ ≤ ε ^ k := pow_le_pow_left₀
          (Finset.sum_nonneg fun r _ => mul_nonneg (μ.nonneg r) (wrong_nonneg _ _ _ _))
          (herr x y hv hb) k

/-! ### Majority amplification -/

/-- Majority of `2t+1` bits: `true` iff at least `t + 1` of them are `true`. -/
def majority (t : ℕ) (v : Fin (2 * t + 1) → Bool) : Bool :=
  decide (t + 1 ≤ (Finset.univ.filter fun i => v i = true).card)

/-- If at most `t` of the `2t+1` bits differ from `b`, the majority is `b`. -/
theorem majority_eq_of_card_le {t : ℕ} {v : Fin (2 * t + 1) → Bool} {b : Bool}
    (h : (Finset.univ.filter fun i => ¬ v i = b).card ≤ t) : majority t v = b := by
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => v i = true)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  cases b with
  | true =>
    unfold majority
    rw [decide_eq_true_iff]
    omega
  | false =>
    have e : (Finset.univ.filter fun i => ¬ v i = false) =
        Finset.univ.filter fun i => v i = true := by
      ext i
      simp
    rw [e] at h
    unfold majority
    rw [decide_eq_false_iff_not]
    omega

/-- The final estimate: `(2(1-ε))^(2t+1) / ((1-ε)/ε)^(t+1) = 2ε (4ε(1-ε))^t`. -/
theorem majority_bound_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (t : ℕ) :
    (2 * (1 - ε)) ^ (2 * t + 1) / ((1 - ε) / ε) ^ (t + 1) = 2 * ε * (4 * ε * (1 - ε)) ^ t := by
  have ha : 0 < 1 - ε := by linarith
  rw [div_eq_iff (pow_pos (div_pos ha hε0) _).ne', div_pow, mul_div_assoc',
    eq_div_iff (pow_pos hε0 _).ne']
  generalize 1 - ε = a
  rw [pow_succ (2 * a) (2 * t), pow_mul (2 * a) 2 t]
  ring

/-- **Majority amplification.** For `0 < ε ≤ 1/2`, majority over `2t+1` independent runs has
error at most `2ε (4ε(1-ε))^t` and cost `(2t+1) * c`. -/
theorem HasPublicCoinProtocol.amplify {ε : ℝ} {c : ℕ} (h : HasPublicCoinProtocol P ε c)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (t : ℕ) :
    HasPublicCoinProtocol P (2 * ε * (4 * ε * (1 - ε)) ^ t) ((2 * t + 1) * c) := by
  obtain ⟨n, μ, π, hd, herr⟩ := h
  let F : (Fin (2 * t + 1) → Fin n) → Protocol X Y Bool := fun s =>
    (seqAll (2 * t + 1) fun i => π (s i)).map (majority t)
  refine ⟨n ^ (2 * t + 1), repeatDist μ (2 * t + 1), fun r => F (finFunctionFinEquiv.symm r),
    fun r hr => ?_, fun x y hv => ?_⟩
  · simp only [F, depth_map]
    exact depth_seqAll_le _ _ fun i => hd _ (repeatDist_support hr i)
  set l : ℝ := (1 - ε) / ε with hl_def
  have hl : 1 ≤ l := by
    rw [hl_def, le_div_iff₀ hε0]
    linarith
  have hl0 : 0 < l := by linarith
  let g : Fin n → ℝ := fun r => if (π r).run x y = P.value x y then 1 else l
  -- Pointwise: majority is wrong only if at least `t + 1` runs are wrong.
  have hpt : ∀ s : Fin (2 * t + 1) → Fin n,
      wrong P ((F s).run x y) x y ≤ (∏ i, g (s i)) / l ^ (t + 1) := by
    intro s
    set W := (Finset.univ.filter fun i => ¬ (π (s i)).run x y = P.value x y).card with hW
    have hprod : ∏ i, g (s i) = l ^ W := by
      simp only [g]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    rw [hprod]
    by_cases hWt : W ≤ t
    · have hmaj : majority t (fun i => (π (s i)).run x y) = P.value x y :=
        majority_eq_of_card_le hWt
      have : wrong P ((F s).run x y) x y = 0 := by
        simp [F, wrong, hmaj]
      rw [this]
      positivity
    · have hle : l ^ (t + 1) ≤ l ^ W := pow_le_pow_right₀ hl (by omega)
      have h1 : 1 ≤ l ^ W / l ^ (t + 1) := by
        rw [le_div_iff₀ (pow_pos hl0 _)]
        simpa using hle
      refine le_trans ?_ h1
      unfold wrong
      split_ifs <;> norm_num
  -- One run: the expectation of `g` is `1 + (l - 1) p ≤ 2 (1 - ε)`.
  have hg : ∑ r, μ.prob r * g r ≤ 2 * (1 - ε) := by
    have hgw : ∀ r, g r = 1 + (l - 1) * wrong P ((π r).run x y) x y := fun r => by
      simp only [g, wrong]
      split_ifs <;> ring
    have hsum : ∑ r, μ.prob r * g r = 1 + (l - 1) * errProb P μ π x y := by
      simp only [hgw, errProb, mul_add, mul_one, Finset.sum_add_distrib, μ.sum_eq_one,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hsum]
    have hlε : l * ε = 1 - ε := by
      rw [hl_def]
      field_simp
    nlinarith [herr x y hv, hl]
  have hg0 : 0 ≤ ∑ r, μ.prob r * g r :=
    Finset.sum_nonneg fun r _ => mul_nonneg (μ.nonneg r) (by simp only [g]; split_ifs <;> linarith)
  rw [errProb_repeatDist]
  calc ∑ s, (μ.pi (2 * t + 1)).prob s * wrong P ((F s).run x y) x y
      ≤ ∑ s, (μ.pi (2 * t + 1)).prob s * ((∏ i, g (s i)) / l ^ (t + 1)) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) ((μ.pi _).nonneg s)
    _ = (∑ r, μ.prob r * g r) ^ (2 * t + 1) / l ^ (t + 1) := by
        rw [← FinDist.sum_pi_mul_prod, Finset.sum_div]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ (2 * (1 - ε)) ^ (2 * t + 1) / l ^ (t + 1) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hg0 hg _) (pow_pos hl0 _).le
    _ = 2 * ε * (4 * ε * (1 - ε)) ^ t := majority_bound_eq hε0 (by linarith) t

end CommunicationComplexity
