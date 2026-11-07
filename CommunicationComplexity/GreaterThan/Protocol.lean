import CommunicationComplexity.GreaterThan.PrefixTest
import CommunicationComplexity.GreaterThan.NoisySearch
import CommunicationComplexity.Protocol.Compose

/-!
# Greater-than: the public-coin protocol by noisy binary search

This file assembles the noisy binary search of `GREATER_THAN_PLAN.md` §2.3 into public-coin
protocols and proves the upper bound `O(log n + log (1/ε))`:

* `gt_hasPublicCoin_explicit`: error `(1/2)^k` with `72 ⌈log₂ (n + 1)⌉ + 96 k + 145` bits;
* `gtPublicCoinUpperBound`: the target `GtPublicCoinUpperBound`, with `K = 145`.

## The protocol

Let `D = ⌈log₂ (n + 1)⌉`, so the index `j*` of `PrefixTest.lean` satisfies `j* ≤ n < 2 ^ D`. A
step seed `ω₀ : Fin 3 → Fin t → Fin n → Bool` holds the hash strings of three prefix tests.

* `Search.stepProtocol D t σ ω₀` runs the three prefix tests at the thresholds `thr D σ` of the
  current state (`Protocol.seqAll`) and outputs the next state `step D σ`. It costs
  `3 (t + 1)` bits.
* `Search.walkProtocol D t T σ ω` chains `T` steps with `Protocol.bind`. Its run is the process
  `FinDist.runSteps (walkStep D (answers D t x y))` of `NoisySearch.lean` (`run_walkProtocol`).
* `Search.gtProtocol D t T ω` adds the final bit: at an accepting leaf `b` Alice announces
  `leafAnswer b x`, and otherwise the output is `false`.

The seed `ω : Fin T → (Fin 3 → Fin t → Fin n → Bool)` is drawn from `T` independent copies of
the step law `stepDist n t`, three independent tests of `t` uniform hash strings each, and is
transported to `Fin m` by `Fintype.equivFin`.

## The error

A step is bad when some of its three test answers differs from the truth `agree x y (thr D σ i)`,
which is `j* ≤ thr D σ i`. By the one-sided test bound and the union bound, a step from any
state is bad with probability at most `3 · (1/2)^t` (`sum_stepDist_isBad_le`). If fewer than
`K` steps are bad and `D + 2K ≤ T`, the walk ends at the target leaf `j*` with a positive
counter (`runSteps_root_eq_target`) and the output is correct (`wrong_gtProtocol_le`). The tail
bound `FinDist.sum_pi_badCount_ge_le` finishes the proof. With `t = 7`, `T = 3D + 4k + 6` and
`K = D + 2k + 3`, the error is at most `(33/32)^T / 2^K ≤ (1/2)^k`, and the cost is
`24 T + 1 = 72 D + 96 k + 145`.
-/

namespace CommunicationComplexity.GreaterThan

open CommunicationComplexity Protocol

namespace Search

variable {n : ℕ}

/-! ### One step -/

/-- The seed of one step: the hash strings of three prefix tests. -/
abbrev StepSeed (n t : ℕ) : Type :=
  Fin 3 → Fin t → Fin n → Bool

/-- The law of a step seed: three independent tests, each with `t` uniform hash strings. -/
noncomputable def stepDist (n t : ℕ) : FinDist (StepSeed n t) :=
  (testDist n t).pi 3

/-- The answers of the three prefix tests at the thresholds of `σ`. -/
def answers (D t : ℕ) (x y : Fin (2 ^ n)) (σ : State) (ω₀ : StepSeed n t) : Fin 3 → Bool :=
  fun i => testAnswer t (thr D σ i) (ω₀ i) x y

/-- One step of the walk as a protocol: three prefix tests, then the next state. -/
def stepProtocol (D t : ℕ) (σ : State) (ω₀ : StepSeed n t) :
    Protocol (Fin (2 ^ n)) (Fin (2 ^ n)) State :=
  (seqAll 3 fun i => testProtocol t (thr D σ i) (ω₀ i)).map (step D σ)

theorem run_stepProtocol (D t : ℕ) (σ : State) (ω₀ : StepSeed n t) (x y : Fin (2 ^ n)) :
    (stepProtocol D t σ ω₀).run x y = walkStep D (answers D t x y) σ ω₀ := by
  simp only [stepProtocol, run_map, run_seqAll, run_testProtocol]
  rfl

theorem depth_stepProtocol (D t : ℕ) (σ : State) (ω₀ : StepSeed n t) :
    (stepProtocol D t σ ω₀).depth ≤ 3 * (t + 1) := by
  rw [stepProtocol, depth_map]
  exact depth_seqAll_le 3 _ fun i => depth_testProtocol t _ _

/-! ### The walk and the final bit -/

/-- `T` steps of the walk from `σ`, chained with `bind`. -/
def walkProtocol (D t : ℕ) :
    (T : ℕ) → State → (Fin T → StepSeed n t) → Protocol (Fin (2 ^ n)) (Fin (2 ^ n)) State
  | 0, σ, _ => output σ
  | T + 1, σ, ω => (stepProtocol D t σ (ω 0)).bind fun σ' => walkProtocol D t T σ' (Fin.tail ω)

/-- The walk protocol runs the process `runSteps` with the test answers. -/
theorem run_walkProtocol (D t T : ℕ) (σ : State) (ω : Fin T → StepSeed n t)
    (x y : Fin (2 ^ n)) :
    (walkProtocol D t T σ ω).run x y = FinDist.runSteps (walkStep D (answers D t x y)) T σ ω := by
  induction T generalizing σ with
  | zero => rfl
  | succ T ih =>
    rw [walkProtocol, run_bind, run_stepProtocol, ih, FinDist.runSteps_succ]

theorem depth_walkProtocol (D t T : ℕ) (σ : State) (ω : Fin T → StepSeed n t) :
    (walkProtocol D t T σ ω).depth ≤ T * (3 * (t + 1)) := by
  induction T generalizing σ with
  | zero => simp [walkProtocol, depth]
  | succ T ih =>
    rw [walkProtocol]
    refine (depth_bind_le _ _ fun σ' => ih σ' _).trans ?_
    have := depth_stepProtocol D t σ (ω 0)
    rw [Nat.add_mul T 1, one_mul]
    omega

/-- The final bit: at an accepting leaf `b`, Alice announces `leafAnswer b x`; otherwise the
output is `false`. -/
def finalProtocol (D : ℕ) (σ : State) : Protocol (Fin (2 ^ n)) (Fin (2 ^ n)) Bool :=
  if Accepts D σ then alice (leafAnswer σ.idx) fun β => output β else output false

theorem depth_finalProtocol_le (D : ℕ) (σ : State) :
    (finalProtocol (n := n) D σ).depth ≤ 1 := by
  unfold finalProtocol
  split_ifs <;> simp [depth]

/-- **The protocol for one seed**: `T` steps of the walk from the root, then the final bit. -/
def gtProtocol (D t T : ℕ) (ω : Fin T → StepSeed n t) :
    Protocol (Fin (2 ^ n)) (Fin (2 ^ n)) Bool :=
  (walkProtocol D t T root ω).bind (finalProtocol D)

theorem depth_gtProtocol (D t T : ℕ) (ω : Fin T → StepSeed n t) :
    (gtProtocol D t T ω).depth ≤ T * (3 * (t + 1)) + 1 :=
  (depth_bind_le _ _ fun σ => depth_finalProtocol_le D σ).trans
    (Nat.add_le_add_right (depth_walkProtocol D t T root ω) 1)

/-! ### Correctness with few bad steps -/

/-- The truth of a threshold query is agreement above the threshold. -/
theorem truth_jstar (D : ℕ) (x y : Fin (2 ^ n)) (σ : State) (i : Fin 3) :
    truth D (jstar x y) σ i = decide (agree x y (thr D σ i)) := by
  simp only [truth, decide_eq_decide]
  exact agree_iff_jstar_le.symm

/-- **Few bad steps, correct output.** If fewer than `K` steps are bad and `D + 2K ≤ T`, the
protocol outputs the value of `GT`; in any case the error indicator is at most `1`. -/
theorem wrong_gtProtocol_le {D t T K : ℕ} (hT : D + 2 * K ≤ T) {x y : Fin (2 ^ n)}
    (hj : jstar x y < 2 ^ D) (ω : Fin T → StepSeed n t) :
    wrong (greaterThan n) ((gtProtocol D t T ω).run x y) x y ≤
      if K ≤ FinDist.badCount (walkStep D (answers D t x y))
        (IsBad D (jstar x y) (answers D t x y)) T root ω then 1 else 0 := by
  split_ifs with hK
  · unfold wrong
    split_ifs <;> norm_num
  · have hbad : D + 2 * FinDist.badCount (walkStep D (answers D t x y))
        (IsBad D (jstar x y) (answers D t x y)) T root ω < T := by omega
    obtain ⟨hl, hi, hc⟩ := runSteps_root_eq_target hj (answers D t x y) T ω hbad
    have hacc : Accepts D (FinDist.runSteps (walkStep D (answers D t x y)) T root ω) :=
      ⟨hl, hc⟩
    simp only [gtProtocol, run_bind, run_walkProtocol, finalProtocol, hacc, ite_true, run, hi,
      leafAnswer_jstar]
    simp [wrong]

/-! ### The error of one step -/

/-- **A step is bad with probability at most `3 · (1/2)^t`** from every state, by the union bound
over the three tests. -/
theorem sum_stepDist_isBad_le (D t : ℕ) (x y : Fin (2 ^ n)) (σ : State) :
    ∑ ω₀, (stepDist n t).prob ω₀ *
        (if IsBad D (jstar x y) (answers D t x y) σ ω₀ then 1 else 0) ≤
      3 * (1 / 2 : ℝ) ^ t := by
  -- The wrong-answer indicator of test `i` on its hash strings `s`.
  let f : Fin 3 → (Fin t → Fin n → Bool) → ℝ := fun i s =>
    if testAnswer t (thr D σ i) s x y = decide (agree x y (thr D σ i)) then 0 else 1
  have hunion : ∀ ω₀ : StepSeed n t,
      (if IsBad D (jstar x y) (answers D t x y) σ ω₀ then (1 : ℝ) else 0) ≤
        ∑ i, f i (ω₀ i) := by
    intro ω₀
    have hf : ∀ i, 0 ≤ f i (ω₀ i) := fun i => by
      simp only [f]
      split_ifs <;> norm_num
    split_ifs with hb
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      have hfi : f i (ω₀ i) = 1 := by
        simp only [f]
        split_ifs with h
        · rw [truth_jstar] at hi
          exact absurd h hi
        · rfl
      calc (1 : ℝ) = f i (ω₀ i) := hfi.symm
        _ ≤ ∑ i, f i (ω₀ i) :=
          Finset.single_le_sum (f := fun i => f i (ω₀ i)) (fun i _ => hf i) (Finset.mem_univ i)
    · exact Finset.sum_nonneg fun i _ => hf i
  calc ∑ ω₀, (stepDist n t).prob ω₀ *
        (if IsBad D (jstar x y) (answers D t x y) σ ω₀ then 1 else 0)
      ≤ ∑ ω₀, (stepDist n t).prob ω₀ * ∑ i, f i (ω₀ i) :=
        Finset.sum_le_sum fun ω₀ _ =>
          mul_le_mul_of_nonneg_left (hunion ω₀) ((stepDist n t).nonneg ω₀)
    _ = ∑ i, ∑ s, (testDist n t).prob s * f i s := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact FinDist.sum_pi_mul_apply (testDist n t) 3 i (f i)
    _ ≤ ∑ _i : Fin 3, (1 / 2 : ℝ) ^ t :=
        Finset.sum_le_sum fun i _ => sum_testDist_wrong_le t (thr D σ i) x y
    _ = 3 * (1 / 2 : ℝ) ^ t := by simp

/-- The final estimate: `(33/32)^(3D + 4k + 6) / 2^(D + 2k + 3) ≤ (1/2)^k`. -/
theorem tail_estimate (D k : ℕ) :
    (1 + 1 / 32 : ℝ) ^ (3 * D + 4 * k + 6) / 2 ^ (D + 2 * k + 3) ≤ (1 / 2 : ℝ) ^ k := by
  set q : ℝ := 1 + 1 / 32
  have hq : 0 ≤ q := by norm_num
  have h3 : q ^ 3 ≤ 2 := by norm_num [q]
  have h4 : q ^ 4 ≤ 2 := by norm_num [q]
  have h6 : q ^ 6 ≤ 8 := by norm_num [q]
  have hsplit : q ^ (3 * D + 4 * k + 6) = (q ^ 3) ^ D * (q ^ 4) ^ k * q ^ 6 := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  have hnum : q ^ (3 * D + 4 * k + 6) ≤ 2 ^ D * 2 ^ k * 8 := by
    rw [hsplit]
    gcongr
  have hden : (2 : ℝ) ^ (D + 2 * k + 3) = 2 ^ D * 2 ^ k * 8 * 2 ^ k := by
    ring
  rw [hden, div_le_iff₀ (by positivity)]
  calc q ^ (3 * D + 4 * k + 6) ≤ 2 ^ D * 2 ^ k * 8 := hnum
    _ = (1 / 2) ^ k * (2 ^ D * 2 ^ k * 8 * 2 ^ k) := by
        rw [one_div_pow]
        field_simp

end Search

open Search

/-- **Greater-than by noisy binary search, explicit form.** Error `(1/2)^k` with
`72 ⌈log₂ (n + 1)⌉ + 96 k + 145` bits of public-coin communication. -/
theorem gt_hasPublicCoin_explicit (n k : ℕ) :
    HasPublicCoinProtocol (greaterThan n) ((1 / 2) ^ k)
      (72 * Nat.clog 2 (n + 1) + 96 * k + 145) := by
  set D := Nat.clog 2 (n + 1) with hD
  set T := 3 * D + 4 * k + 6 with hT
  have hn : n < 2 ^ D := Nat.lt_of_succ_le (Nat.le_pow_clog one_lt_two (n + 1))
  let e : (Fin T → StepSeed n 7) ≃ Fin (Fintype.card (Fin T → StepSeed n 7)) :=
    Fintype.equivFin _
  refine ⟨_, ((stepDist n 7).pi T).law e, fun r => gtProtocol D 7 T (e.symm r),
    fun r _ => ?_, fun x y _ => ?_⟩
  · refine (depth_gtProtocol D 7 T _).trans ?_
    omega
  · have hj : jstar x y < 2 ^ D := lt_of_le_of_lt (jstar_le x y) hn
    unfold errProb
    rw [FinDist.sum_law_mul ((stepDist n 7).pi T) e
      (fun r => wrong (greaterThan n) ((gtProtocol D 7 T (e.symm r)).run x y) x y)]
    simp only [Equiv.symm_apply_apply]
    have hp : ∀ σ, ∑ ω₀, (stepDist n 7).prob ω₀ *
        (if IsBad D (jstar x y) (answers D 7 x y) σ ω₀ then 1 else 0) ≤
          (1 / 32 : ℝ) := fun σ =>
      (sum_stepDist_isBad_le D 7 x y σ).trans (by norm_num)
    calc ∑ ω, ((stepDist n 7).pi T).prob ω *
          wrong (greaterThan n) ((gtProtocol D 7 T ω).run x y) x y
        ≤ ∑ ω, ((stepDist n 7).pi T).prob ω *
          (if D + 2 * k + 3 ≤ FinDist.badCount (walkStep D (answers D 7 x y))
            (IsBad D (jstar x y) (answers D 7 x y)) T root ω then 1 else 0) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (wrong_gtProtocol_le (by omega) hj ω) (((stepDist n 7).pi T).nonneg ω)
      _ ≤ (1 + 1 / 32) ^ T / 2 ^ (D + 2 * k + 3) :=
          FinDist.sum_pi_badCount_ge_le _ _ _ hp T root _
      _ ≤ (1 / 2) ^ k := tail_estimate D k

/-- **Public coins, upper bound**: the target `GtPublicCoinUpperBound` holds with `K = 145`. -/
theorem gtPublicCoinUpperBound : GtPublicCoinUpperBound :=
  ⟨145, fun n k => (gt_hasPublicCoin_explicit n k).mono le_rfl (by nlinarith)⟩

end CommunicationComplexity.GreaterThan
