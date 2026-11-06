import CommunicationComplexity.Rounds.Interfaces
import CommunicationComplexity.Probability.MutualInformation
import CommunicationComplexity.Probability.Uniform
import CommunicationComplexity.Rectangle.Basic

/-!
# Round transcripts and rectangle histories (Stage 2a of `BOUNDED_ROUNDS_PLAN.md`)

The infrastructure for the conditionings of Section 7 of `docs/nondeterministic.pdf` (plan §2
items 1–3). Section 7 conditions on nested histories `Γ_{i−1}`, `M_i`, revealed inputs and, in
Section 7.2, virtual messages. Each such event is a rectangle of Alice's and Bob's inputs, and
under the uniform prior its conditional law is uniform on a product set. This file proves that
once, for general finite products, together with the protocol facts that make the histories
rectangles.

## Round prefixes (plan §2 item 3)

* `LProtocol.roundPrefix π i x y`: the bits sent in the first `i` rounds, in the round
  convention of `LProtocol.WithinRounds` (Section 3, footnote 10): round 1 is Alice's, a change
  of speaker starts a new round, rounds may be empty, and a path may end early.
* `roundPrefix_isRectangle`, `rectFibers_roundPrefix`: its fibers are rectangles;
  `rectFibers_roundPrefix_reveal`: so is the paper's `Γ_i`, the prefix together with revealed
  data of each party.
* `roundPrefix_succ_determined`: the `(i + 1)`-round prefix is a function of the `i`-round
  prefix and the input of the sender of round `i + 1` alone.
* `run_determined_by_receiver`: in an `r`-round protocol, the output is a function of the
  `r`-round prefix and the input of the receiver of round `r` alone (`replayA`, `replayB`).
* `card_range_roundPrefix_le`: at most `2 ^ c` prefixes for depth `≤ c`. The prefixes are cut
  paths of the tree (`roundPrefixes`); the forms `card_image_roundPrefix_left_le` and
  `card_image_roundPrefix_right_le` fix one party's input, as in the proof of Lemma 7.5.

## Rectangle histories (plan §2 item 2)

A history is any `H : Ωᴬ × Ωᴮ → ι`; `RectFibers H` says each fiber `{H = h}` is closed under
cross pairs, hence equals `fiberA H h ×ˢ fiberB H h` (`RectFibers.preimage_eq`).

* Closure: functions of one side (`rectFibers_fst`, `rectFibers_snd`), pairs
  (`RectFibers.pair`), and the one-sided refinements `refineA H g` and `refineB H g`, which
  reveal `g (H ω) ωᴬ` or `g (H ω) ωᴮ` (`refineA_rectFibers`, `refineB_rectFibers`).
* `condLaw_rectFiber_eq_prod`: under the uniform law on `Ωᴬ × Ωᴮ`, the conditional law on a
  fiber of positive mass is `uniform S ⊗ uniform T`; hence `law_fst_cond_rectFiber`,
  `law_snd_cond_rectFiber` and independence (`law_pair_cond_rectFiber`).
* `law_refineA_bob_eq`, `law_refineB_alice_eq`: a refinement by one party leaves the
  conditional law of every function of the other party's input unchanged.

The underlying statements about rectangles (`cond_unif_rect`, `law_cond_unif_rect_fst`,
`law_cond_unif_rect_snd`) and the product laws (`FinDist.law_prod_comp_fst`,
`FinDist.law_prod_comp_snd`, `FinDist.law_prod_comp_pair`, `FinDist.law_cond_congr`) mention no
protocols.

## Coin fixing and `IP∘PC`

* `HasRoundPublicCoinProtocol.exists_det_avgErr_le`: a supported seed gives a deterministic
  `r`-round protocol of depth `≤ c` with average error `≤ ε` under any input distribution
  supported on the promise; `exists_det_sum_wrong_le` is the count form for the uniform law.
* `ipPcU`, `ipPcW`, `ipPcZ`: the paper's `U_i`, `W_i`, `Z_i` (plan §2 item 1), with ownership
  (`ipPcU_eq_of_odd`, `ipPcU_eq_of_even`) and `ipPC_value_eq_dot_W_Z`: the answer is
  `⟨W_r, Z_r⟩`.

Conditioning is only on events of positive mass, whose proofs are arguments of `FinDist.cond`,
and uniform laws are taken on nonempty sets. No statement relies on `x / 0 = 0`.
-/

namespace CommunicationComplexity

namespace LProtocol

universe u v w

variable {X : Type u} {Y : Type v} {O : Type w}

/-! ### Transcripts and round prefixes -/

/-- The bits sent on input `(x, y)`, in order, until a leaf. -/
def transcript : LProtocol X Y O → X → Y → List Bool
  | outA _, _, _ => []
  | outB _, _, _ => []
  | alice f next, x, y => f x :: (next (f x)).transcript x y
  | bob g next, x, y => g y :: (next (g y)).transcript x y

/-- `roundPrefixFrom s k π x y`: the bits sent on `(x, y)` during the next `k` rounds, where the
current round belongs to `s` (`false` for Alice) and counts as the first of them. As in
`WithinRounds`, the current speaker continues the current round, and a change of speaker starts
a new round, which is included only while `2 ≤ k`. -/
def roundPrefixFrom : Bool → ℕ → LProtocol X Y O → X → Y → List Bool
  | _, _, outA _, _, _ => []
  | _, _, outB _, _, _ => []
  | false, k, alice f next, x, y =>
      if 1 ≤ k then f x :: (next (f x)).roundPrefixFrom false k x y else []
  | true, k, alice f next, x, y =>
      if 2 ≤ k then f x :: (next (f x)).roundPrefixFrom false (k - 1) x y else []
  | true, k, bob g next, x, y =>
      if 1 ≤ k then g y :: (next (g y)).roundPrefixFrom true k x y else []
  | false, k, bob g next, x, y =>
      if 2 ≤ k then g y :: (next (g y)).roundPrefixFrom true (k - 1) x y else []

/-- **The transcript of the first `i` rounds** (Section 7.1, the messages `M_{≤ i}` of `Γ_i`), in
the paper's round convention (Section 3, footnote 10), which `WithinRounds` formalizes: round 1
is Alice's, the speakers alternate, and a change of speaker starts a new round. Rounds may be
empty: if Bob speaks first, round 1 is empty and Bob's first bits belong to round 2. A path may
end before round `i`, and then the prefix is the whole transcript. -/
def roundPrefix (π : LProtocol X Y O) (i : ℕ) (x : X) (y : Y) : List Bool :=
  π.roundPrefixFrom false i x y

theorem roundPrefix_eq (π : LProtocol X Y O) (i : ℕ) (x : X) (y : Y) :
    π.roundPrefix i x y = π.roundPrefixFrom false i x y :=
  rfl

@[simp] theorem roundPrefixFrom_zero (π : LProtocol X Y O) (s : Bool) (x : X) (y : Y) :
    π.roundPrefixFrom s 0 x y = [] := by
  cases π <;> cases s <;> simp [roundPrefixFrom]

/-- Before round 1 nothing has been sent. -/
@[simp] theorem roundPrefix_zero (π : LProtocol X Y O) (x : X) (y : Y) :
    π.roundPrefix 0 x y = [] :=
  roundPrefixFrom_zero π false x y

/-- Within the round budget, the round prefix is the whole transcript. -/
theorem roundPrefixFrom_eq_transcript {x : X} {y : Y} :
    ∀ {π : LProtocol X Y O} {s : Bool} {k : ℕ}, π.WithinRounds s k →
      π.roundPrefixFrom s k x y = π.transcript x y
  | outA _, s, _, _ => by cases s <;> rfl
  | outB _, s, _, _ => by cases s <;> rfl
  | alice f next, false, k, h => by
      simp only [roundPrefixFrom, transcript, ite_eq_left h.1,
        roundPrefixFrom_eq_transcript (h.2 _)]
  | alice f next, true, k, h => by
      simp only [roundPrefixFrom, transcript, ite_eq_left h.1,
        roundPrefixFrom_eq_transcript (h.2 _)]
  | bob g next, true, k, h => by
      simp only [roundPrefixFrom, transcript, ite_eq_left h.1,
        roundPrefixFrom_eq_transcript (h.2 _)]
  | bob g next, false, k, h => by
      simp only [roundPrefixFrom, transcript, ite_eq_left h.1,
        roundPrefixFrom_eq_transcript (h.2 _)]

/-- For a protocol with at most `r` rounds, the prefix of the first `r` rounds is the whole
transcript. -/
theorem roundPrefix_eq_transcript {π : LProtocol X Y O} {r : ℕ} (h : π.WithinRounds false r)
    (x : X) (y : Y) : π.roundPrefix r x y = π.transcript x y :=
  roundPrefixFrom_eq_transcript h

/-! ### Rectangle property of round prefixes -/

/-- **Rectangle property.** If `(x, y)` and `(x', y')` have the same `k`-round prefix, then so
does `(x, y')`. -/
theorem roundPrefixFrom_cross {x x' : X} {y y' : Y} :
    ∀ (π : LProtocol X Y O) (s : Bool) (k : ℕ),
      π.roundPrefixFrom s k x y = π.roundPrefixFrom s k x' y' →
        π.roundPrefixFrom s k x y' = π.roundPrefixFrom s k x y
  | outA _, s, _, _ => by cases s <;> rfl
  | outB _, s, _, _ => by cases s <;> rfl
  | alice f next, false, k, h => by
      by_cases hk : 1 ≤ k
      · simp only [roundPrefixFrom, ite_eq_left hk, List.cons.injEq] at h ⊢
        obtain ⟨h₁, h₂⟩ := h
        rw [← h₁] at h₂
        exact ⟨trivial, roundPrefixFrom_cross _ _ _ h₂⟩
      · simp only [roundPrefixFrom, ite_eq_right hk]
  | alice f next, true, k, h => by
      by_cases hk : 2 ≤ k
      · simp only [roundPrefixFrom, ite_eq_left hk, List.cons.injEq] at h ⊢
        obtain ⟨h₁, h₂⟩ := h
        rw [← h₁] at h₂
        exact ⟨trivial, roundPrefixFrom_cross _ _ _ h₂⟩
      · simp only [roundPrefixFrom, ite_eq_right hk]
  | bob g next, true, k, h => by
      by_cases hk : 1 ≤ k
      · simp only [roundPrefixFrom, ite_eq_left hk, List.cons.injEq] at h ⊢
        obtain ⟨h₁, h₂⟩ := h
        rw [← h₁] at h₂
        rw [← h₁]
        exact ⟨rfl, roundPrefixFrom_cross _ _ _ h₂⟩
      · simp only [roundPrefixFrom, ite_eq_right hk]
  | bob g next, false, k, h => by
      by_cases hk : 2 ≤ k
      · simp only [roundPrefixFrom, ite_eq_left hk, List.cons.injEq] at h ⊢
        obtain ⟨h₁, h₂⟩ := h
        rw [← h₁] at h₂
        rw [← h₁]
        exact ⟨rfl, roundPrefixFrom_cross _ _ _ h₂⟩
      · simp only [roundPrefixFrom, ite_eq_right hk]

/-- **Rectangle property of round prefixes**, in cross form. -/
theorem roundPrefix_cross (π : LProtocol X Y O) (i : ℕ) {x x' : X} {y y' : Y}
    (h : π.roundPrefix i x y = π.roundPrefix i x' y') :
    π.roundPrefix i x y' = π.roundPrefix i x y :=
  roundPrefixFrom_cross π false i h

/-! ### Sender determination -/

/-- If Alice sends in relative round `k + 1` (the current round belongs to `s`; round `k + 1` is
Alice's when `k` is even and `s = false`, or `k` is odd and `s = true`), the `(k + 1)`-round
prefix is determined by the `k`-round prefix and Alice's input. -/
theorem roundPrefixFrom_succ_of_alice {x : X} {y y' : Y} :
    ∀ (π : LProtocol X Y O) (s : Bool) (k : ℕ), k % 2 = (if s then 1 else 0) →
      π.roundPrefixFrom s k x y = π.roundPrefixFrom s k x y' →
        π.roundPrefixFrom s (k + 1) x y = π.roundPrefixFrom s (k + 1) x y'
  | outA _, s, _, _, _ => by cases s <;> rfl
  | outB _, s, _, _, _ => by cases s <;> rfl
  | alice f next, false, k, hk, h => by
      simp only [roundPrefixFrom, ite_eq_left (show 1 ≤ k + 1 by omega), List.cons.injEq,
        true_and]
      refine roundPrefixFrom_succ_of_alice _ false k hk ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp
      · simpa only [roundPrefixFrom, ite_eq_left (show 1 ≤ k by omega), List.cons.injEq,
          true_and] using h
  | alice f next, true, k, hk, h => by
      simp only [ite_true] at hk
      simp only [roundPrefixFrom, ite_eq_left (show 2 ≤ k + 1 by omega), List.cons.injEq,
        true_and, Nat.add_sub_cancel]
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · obtain rfl : k = 1 := by omega
        exact roundPrefixFrom_succ_of_alice _ false 0 rfl (by simp)
      · have h' := roundPrefixFrom_succ_of_alice (next (f x)) false (k - 1) (by simp; omega)
          (by simpa only [roundPrefixFrom, ite_eq_left hk2, List.cons.injEq, true_and] using h)
        rwa [Nat.sub_add_cancel (by omega)] at h'
  | bob g next, false, k, hk, h => by
      simp only [Bool.false_eq_true, ite_false] at hk
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp [roundPrefixFrom]
      · have hk2 : 2 ≤ k := by omega
        simp only [roundPrefixFrom, ite_eq_left hk2, List.cons.injEq] at h
        obtain ⟨h₁, h₂⟩ := h
        rw [← h₁] at h₂
        simp only [roundPrefixFrom, ite_eq_left (show 2 ≤ k + 1 by omega), Nat.add_sub_cancel,
          ← h₁, List.cons.injEq, true_and]
        have h' := roundPrefixFrom_succ_of_alice (next (g y)) true (k - 1) (by simp; omega) h₂
        rwa [Nat.sub_add_cancel (by omega)] at h'
  | bob g next, true, k, hk, h => by
      simp only [ite_true] at hk
      have hk1 : 1 ≤ k := by omega
      simp only [roundPrefixFrom, ite_eq_left hk1, List.cons.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      rw [← h₁] at h₂
      simp only [roundPrefixFrom, ite_eq_left (show 1 ≤ k + 1 by omega), ← h₁, List.cons.injEq,
        true_and]
      exact roundPrefixFrom_succ_of_alice _ true k (by simp; omega) h₂

/-- If Bob sends in relative round `k + 1`, the `(k + 1)`-round prefix is determined by the
`k`-round prefix and Bob's input. -/
theorem roundPrefixFrom_succ_of_bob {x x' : X} {y : Y} :
    ∀ (π : LProtocol X Y O) (s : Bool) (k : ℕ), k % 2 = (if s then 0 else 1) →
      π.roundPrefixFrom s k x y = π.roundPrefixFrom s k x' y →
        π.roundPrefixFrom s (k + 1) x y = π.roundPrefixFrom s (k + 1) x' y
  | outA _, s, _, _, _ => by cases s <;> rfl
  | outB _, s, _, _, _ => by cases s <;> rfl
  | bob g next, true, k, hk, h => by
      simp only [roundPrefixFrom, ite_eq_left (show 1 ≤ k + 1 by omega), List.cons.injEq,
        true_and]
      refine roundPrefixFrom_succ_of_bob _ true k hk ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp
      · simpa only [roundPrefixFrom, ite_eq_left (show 1 ≤ k by omega), List.cons.injEq,
          true_and] using h
  | bob g next, false, k, hk, h => by
      simp only [Bool.false_eq_true, ite_false] at hk
      simp only [roundPrefixFrom, ite_eq_left (show 2 ≤ k + 1 by omega), List.cons.injEq,
        true_and, Nat.add_sub_cancel]
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · obtain rfl : k = 1 := by omega
        exact roundPrefixFrom_succ_of_bob _ true 0 rfl (by simp)
      · have h' := roundPrefixFrom_succ_of_bob (next (g y)) true (k - 1) (by simp; omega)
          (by simpa only [roundPrefixFrom, ite_eq_left hk2, List.cons.injEq, true_and] using h)
        rwa [Nat.sub_add_cancel (by omega)] at h'
  | alice f next, true, k, hk, h => by
      simp only [ite_true] at hk
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp [roundPrefixFrom]
      · have hk2 : 2 ≤ k := by omega
        simp only [roundPrefixFrom, ite_eq_left hk2, List.cons.injEq] at h
        obtain ⟨h₁, h₂⟩ := h
        rw [← h₁] at h₂
        simp only [roundPrefixFrom, ite_eq_left (show 2 ≤ k + 1 by omega), Nat.add_sub_cancel,
          ← h₁, List.cons.injEq, true_and]
        have h' := roundPrefixFrom_succ_of_bob (next (f x)) false (k - 1) (by simp; omega) h₂
        rwa [Nat.sub_add_cancel (by omega)] at h'
  | alice f next, false, k, hk, h => by
      simp only [Bool.false_eq_true, ite_false] at hk
      have hk1 : 1 ≤ k := by omega
      simp only [roundPrefixFrom, ite_eq_left hk1, List.cons.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      rw [← h₁] at h₂
      simp only [roundPrefixFrom, ite_eq_left (show 1 ≤ k + 1 by omega), ← h₁, List.cons.injEq,
        true_and]
      exact roundPrefixFrom_succ_of_bob _ false k (by simp; omega) h₂

/-- Round `i + 1` is Alice's for even `i`: the `(i + 1)`-round prefix is determined by the
`i`-round prefix and Alice's input. -/
theorem roundPrefix_succ_eq_of_even (π : LProtocol X Y O) {i : ℕ} (hi : i % 2 = 0) {x : X}
    {y y' : Y} (h : π.roundPrefix i x y = π.roundPrefix i x y') :
    π.roundPrefix (i + 1) x y = π.roundPrefix (i + 1) x y' :=
  roundPrefixFrom_succ_of_alice π false i hi h

/-- Round `i + 1` is Bob's for odd `i`: the `(i + 1)`-round prefix is determined by the
`i`-round prefix and Bob's input. -/
theorem roundPrefix_succ_eq_of_odd (π : LProtocol X Y O) {i : ℕ} (hi : i % 2 = 1) {x x' : X}
    {y : Y} (h : π.roundPrefix i x y = π.roundPrefix i x' y) :
    π.roundPrefix (i + 1) x y = π.roundPrefix (i + 1) x' y :=
  roundPrefixFrom_succ_of_bob π false i hi h

open Classical in
/-- **Sender determination** (Section 7.1, the rectangle property behind Lemmas 7.5–7.7): the
prefix of the first `i + 1` rounds is a function of the prefix of the first `i` rounds and the
input of the sender of round `i + 1` alone: Alice's if `i + 1` is odd, Bob's if it is even. -/
theorem roundPrefix_succ_determined (π : LProtocol X Y O) (i : ℕ) :
    (i % 2 = 0 → ∃ F : List Bool → X → List Bool,
      ∀ x y, π.roundPrefix (i + 1) x y = F (π.roundPrefix i x y) x) ∧
    (i % 2 = 1 → ∃ G : List Bool → Y → List Bool,
      ∀ x y, π.roundPrefix (i + 1) x y = G (π.roundPrefix i x y) y) := by
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · refine ⟨fun t x => if h : ∃ y, π.roundPrefix i x y = t then
      π.roundPrefix (i + 1) x h.choose else [], fun x y => ?_⟩
    have h : ∃ y', π.roundPrefix i x y' = π.roundPrefix i x y := ⟨y, rfl⟩
    beta_reduce
    rw [dite_eq_left h]
    exact (π.roundPrefix_succ_eq_of_even hi h.choose_spec).symm
  · refine ⟨fun t y => if h : ∃ x, π.roundPrefix i x y = t then
      π.roundPrefix (i + 1) h.choose y else [], fun x y => ?_⟩
    have h : ∃ x', π.roundPrefix i x' y = π.roundPrefix i x y := ⟨x, rfl⟩
    beta_reduce
    rw [dite_eq_left h]
    exact (π.roundPrefix_succ_eq_of_odd hi h.choose_spec).symm

/-! ### Output determination -/

/-- Bob's output at the leaf reached by following the bits `t` from the root, in a protocol in
which only Bob outputs. If `t` runs out before a leaf, the branch `false` is followed. -/
def replayB : (π : LProtocol X Y O) → π.OutputBy true → List Bool → Y → O
  | outA _, h, _, _ => nomatch h
  | outB g, _, _, y => g y
  | alice _ next, h, [], y => (next false).replayB (h false) [] y
  | alice _ next, h, b :: t, y => (next b).replayB (h b) t y
  | bob _ next, h, [], y => (next false).replayB (h false) [] y
  | bob _ next, h, b :: t, y => (next b).replayB (h b) t y

/-- Alice's output at the leaf reached by following the bits `t` from the root, in a protocol in
which only Alice outputs. If `t` runs out before a leaf, the branch `false` is followed. -/
def replayA : (π : LProtocol X Y O) → π.OutputBy false → List Bool → X → O
  | outA f, _, _, x => f x
  | outB _, h, _, _ => nomatch h
  | alice _ next, h, [], x => (next false).replayA (h false) [] x
  | alice _ next, h, b :: t, x => (next b).replayA (h b) t x
  | bob _ next, h, [], x => (next false).replayA (h false) [] x
  | bob _ next, h, b :: t, x => (next b).replayA (h b) t x

/-- If only Bob outputs, the output is a function of the transcript and Bob's input. -/
theorem run_eq_replayB : ∀ (π : LProtocol X Y O) (h : π.OutputBy true) (x : X) (y : Y),
    π.run x y = π.replayB h (π.transcript x y) y
  | outA _, h, _, _ => nomatch h
  | outB _, _, _, _ => rfl
  | alice f next, h, x, y => run_eq_replayB (next (f x)) (h _) x y
  | bob g next, h, x, y => run_eq_replayB (next (g y)) (h _) x y

/-- If only Alice outputs, the output is a function of the transcript and Alice's input. -/
theorem run_eq_replayA : ∀ (π : LProtocol X Y O) (h : π.OutputBy false) (x : X) (y : Y),
    π.run x y = π.replayA h (π.transcript x y) x
  | outA _, _, _, _ => rfl
  | outB _, h, _, _ => nomatch h
  | alice f next, h, x, y => run_eq_replayA (next (f x)) (h _) x y
  | bob g next, h, x, y => run_eq_replayA (next (g y)) (h _) x y

/-- **Output determination** (Section 7.1, proof of Lemma 7.7: "the receiver of `M_r` has to
output based only on its own input and the full transcript"). In an `r`-round protocol the
output is a function of the prefix of the first `r` rounds (the whole transcript) and the input
of the receiver of round `r` alone: Bob's if `r` is odd, Alice's if `r` is even. -/
theorem run_determined_by_receiver {π : LProtocol X Y O} {r : ℕ} (h : π.IsRoundProtocol r) :
    (r % 2 = 1 → ∃ F : List Bool → Y → O, ∀ x y, π.run x y = F (π.roundPrefix r x y) y) ∧
    (r % 2 = 0 → ∃ G : List Bool → X → O, ∀ x y, π.run x y = G (π.roundPrefix r x y) x) := by
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · have hb : π.OutputBy true := by simpa [hr] using h.2
    exact ⟨π.replayB hb, fun x y => by
      rw [roundPrefix_eq_transcript h.1, run_eq_replayB]⟩
  · have hb : π.OutputBy false := by simpa [hr] using h.2
    exact ⟨π.replayA hb, fun x y => by
      rw [roundPrefix_eq_transcript h.1, run_eq_replayA]⟩

/-- In an `r`-round protocol with `r` odd, inputs with the same Bob input and the same
`r`-round prefix have the same output. -/
theorem run_eq_of_roundPrefix_eq_of_odd {π : LProtocol X Y O} {r : ℕ} (h : π.IsRoundProtocol r)
    (hr : r % 2 = 1) {x x' : X} {y : Y} (hxy : π.roundPrefix r x y = π.roundPrefix r x' y) :
    π.run x y = π.run x' y := by
  obtain ⟨F, hF⟩ := (run_determined_by_receiver h).1 hr
  rw [hF, hF, hxy]

/-- In an `r`-round protocol with `r` even, inputs with the same Alice input and the same
`r`-round prefix have the same output. -/
theorem run_eq_of_roundPrefix_eq_of_even {π : LProtocol X Y O} {r : ℕ} (h : π.IsRoundProtocol r)
    (hr : r % 2 = 0) {x : X} {y y' : Y} (hxy : π.roundPrefix r x y = π.roundPrefix r x y') :
    π.run x y = π.run x y' := by
  obtain ⟨G, hG⟩ := (run_determined_by_receiver h).2 hr
  rw [hG, hG, hxy]

/-! ### Counting round prefixes -/

/-- Two finsets of bit lists, joined below a node: the lists of `S false` prefixed by `false`
and the lists of `S true` prefixed by `true`. -/
def branchPaths (S : Bool → Finset (List Bool)) : Finset (List Bool) :=
  (S false).map ⟨List.cons false, List.cons_injective⟩ ∪
    (S true).map ⟨List.cons true, List.cons_injective⟩

theorem cons_mem_branchPaths {S : Bool → Finset (List Bool)} {b : Bool} {t : List Bool}
    (h : t ∈ S b) : b :: t ∈ branchPaths S := by
  cases b <;> simp [branchPaths, h]

theorem card_branchPaths_le (S : Bool → Finset (List Bool)) (d : Bool → ℕ)
    (h : ∀ b, (S b).card ≤ 2 ^ d b) : (branchPaths S).card ≤ 2 ^ (max (d false) (d true) + 1) := by
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_map, Finset.card_map, pow_succ, mul_two]
  exact add_le_add ((h false).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
    ((h true).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

/-- The possible `k`-round prefixes from a round owned by `s`: the tree's paths, cut where
`roundPrefixFrom` stops. -/
def roundPrefixesFrom : Bool → ℕ → LProtocol X Y O → Finset (List Bool)
  | _, _, outA _ => {[]}
  | _, _, outB _ => {[]}
  | false, k, alice _ next =>
      if 1 ≤ k then branchPaths fun β => (next β).roundPrefixesFrom false k else {[]}
  | true, k, alice _ next =>
      if 2 ≤ k then branchPaths fun β => (next β).roundPrefixesFrom false (k - 1) else {[]}
  | true, k, bob _ next =>
      if 1 ≤ k then branchPaths fun β => (next β).roundPrefixesFrom true k else {[]}
  | false, k, bob _ next =>
      if 2 ≤ k then branchPaths fun β => (next β).roundPrefixesFrom true (k - 1) else {[]}

/-- The possible prefixes of the first `i` rounds. -/
def roundPrefixes (π : LProtocol X Y O) (i : ℕ) : Finset (List Bool) :=
  π.roundPrefixesFrom false i

theorem roundPrefixFrom_mem {x : X} {y : Y} :
    ∀ (π : LProtocol X Y O) (s : Bool) (k : ℕ),
      π.roundPrefixFrom s k x y ∈ π.roundPrefixesFrom s k
  | outA _, s, _ => by cases s <;> simp [roundPrefixFrom, roundPrefixesFrom]
  | outB _, s, _ => by cases s <;> simp [roundPrefixFrom, roundPrefixesFrom]
  | alice f next, false, k => by
      by_cases hk : 1 ≤ k
      · simp only [roundPrefixFrom, roundPrefixesFrom, ite_eq_left hk]
        exact cons_mem_branchPaths (roundPrefixFrom_mem _ _ _)
      · simp [roundPrefixFrom, roundPrefixesFrom, ite_eq_right hk]
  | alice f next, true, k => by
      by_cases hk : 2 ≤ k
      · simp only [roundPrefixFrom, roundPrefixesFrom, ite_eq_left hk]
        exact cons_mem_branchPaths (roundPrefixFrom_mem _ _ _)
      · simp [roundPrefixFrom, roundPrefixesFrom, ite_eq_right hk]
  | bob g next, true, k => by
      by_cases hk : 1 ≤ k
      · simp only [roundPrefixFrom, roundPrefixesFrom, ite_eq_left hk]
        exact cons_mem_branchPaths (roundPrefixFrom_mem _ _ _)
      · simp [roundPrefixFrom, roundPrefixesFrom, ite_eq_right hk]
  | bob g next, false, k => by
      by_cases hk : 2 ≤ k
      · simp only [roundPrefixFrom, roundPrefixesFrom, ite_eq_left hk]
        exact cons_mem_branchPaths (roundPrefixFrom_mem _ _ _)
      · simp [roundPrefixFrom, roundPrefixesFrom, ite_eq_right hk]

theorem card_roundPrefixesFrom_le :
    ∀ (π : LProtocol X Y O) (s : Bool) (k : ℕ), (π.roundPrefixesFrom s k).card ≤ 2 ^ π.depth
  | outA _, s, _ => by cases s <;> simp [roundPrefixesFrom, depth]
  | outB _, s, _ => by cases s <;> simp [roundPrefixesFrom, depth]
  | alice f next, false, k => by
      simp only [roundPrefixesFrom, depth]
      split_ifs
      · exact card_branchPaths_le _ _ fun β => card_roundPrefixesFrom_le _ _ _
      · simpa using Nat.one_le_two_pow
  | alice f next, true, k => by
      simp only [roundPrefixesFrom, depth]
      split_ifs
      · exact card_branchPaths_le _ _ fun β => card_roundPrefixesFrom_le _ _ _
      · simpa using Nat.one_le_two_pow
  | bob g next, true, k => by
      simp only [roundPrefixesFrom, depth]
      split_ifs
      · exact card_branchPaths_le _ _ fun β => card_roundPrefixesFrom_le _ _ _
      · simpa using Nat.one_le_two_pow
  | bob g next, false, k => by
      simp only [roundPrefixesFrom, depth]
      split_ifs
      · exact card_branchPaths_le _ _ fun β => card_roundPrefixesFrom_le _ _ _
      · simpa using Nat.one_le_two_pow

/-- Every `i`-round prefix lies in `roundPrefixes π i`. -/
theorem roundPrefix_mem_roundPrefixes (π : LProtocol X Y O) (i : ℕ) (x : X) (y : Y) :
    π.roundPrefix i x y ∈ π.roundPrefixes i :=
  roundPrefixFrom_mem π false i

/-- **At most `2 ^ depth` round prefixes.** The `i`-round prefixes are cut paths of a tree of
that depth. -/
theorem card_roundPrefixes_le (π : LProtocol X Y O) (i : ℕ) :
    (π.roundPrefixes i).card ≤ 2 ^ π.depth :=
  card_roundPrefixesFrom_le π false i

/-- On any finite set of inputs, the `i`-round prefixes take at most `2 ^ depth` values. -/
theorem card_image_roundPrefix_le (π : LProtocol X Y O) (i : ℕ) (s : Finset (X × Y)) :
    (s.image fun p => π.roundPrefix i p.1 p.2).card ≤ 2 ^ π.depth :=
  (Finset.card_le_card (Finset.image_subset_iff.2 fun p _ =>
    π.roundPrefix_mem_roundPrefixes i p.1 p.2)).trans (π.card_roundPrefixes_le i)

/-- With Bob's input fixed, the `i`-round prefixes of any finite set of Alice's inputs take at
most `2 ^ depth` values (the count in the proof of Lemma 7.5). -/
theorem card_image_roundPrefix_left_le (π : LProtocol X Y O) (i : ℕ) (s : Finset X) (y : Y) :
    (s.image fun x => π.roundPrefix i x y).card ≤ 2 ^ π.depth :=
  (Finset.card_le_card (Finset.image_subset_iff.2 fun x _ =>
    π.roundPrefix_mem_roundPrefixes i x y)).trans (π.card_roundPrefixes_le i)

/-- With Alice's input fixed, the `i`-round prefixes of any finite set of Bob's inputs take at
most `2 ^ depth` values. -/
theorem card_image_roundPrefix_right_le (π : LProtocol X Y O) (i : ℕ) (x : X) (t : Finset Y) :
    (t.image fun y => π.roundPrefix i x y).card ≤ 2 ^ π.depth :=
  (Finset.card_le_card (Finset.image_subset_iff.2 fun y _ =>
    π.roundPrefix_mem_roundPrefixes i x y)).trans (π.card_roundPrefixes_le i)

/-- **At most `2 ^ c` round prefixes** (Section 7.1, proof of Lemma 7.5: the messages of the
first `i` rounds subdivide the inputs into at most `2^{L_i}` parts). For a protocol of depth at
most `c` and every `i`, the prefixes of the first `i` rounds over all inputs take at most `2 ^ c`
values. The prefixes are cut paths of the tree, so they form a prefix-free set; lists of length
at most `c` alone would number `2^{c+1} − 1`. -/
theorem card_range_roundPrefix_le [Fintype X] [Fintype Y] (π : LProtocol X Y O) {c : ℕ}
    (hc : π.depth ≤ c) (i : ℕ) :
    (Finset.univ.image fun p : X × Y => π.roundPrefix i p.1 p.2).card ≤ 2 ^ c :=
  (π.card_image_roundPrefix_le i _).trans (Nat.pow_le_pow_right (by decide) hc)

end LProtocol

/-! ### Generic finite-probability facts -/

namespace FinDist

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- If the `μ`-average of `f` is at most `ε`, some outcome of positive probability has
`f ≤ ε`. -/
theorem exists_prob_ne_zero_le_of_expect_le (μ : FinDist Ω) (f : Ω → ℝ) {ε : ℝ}
    (h : ∑ ω, μ.prob ω * f ω ≤ ε) : ∃ ω, μ.prob ω ≠ 0 ∧ f ω ≤ ε := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ω₀, hω₀⟩ : ∃ ω₀, μ.prob ω₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    have := μ.sum_eq_one
    simp [h0] at this
  have hlt : ε < ∑ ω, μ.prob ω * f ω := by
    calc ε = ∑ ω, μ.prob ω * ε := by rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
      _ < ∑ ω, μ.prob ω * f ω := by
        refine Finset.sum_lt_sum (fun ω _ => ?_) ⟨ω₀, Finset.mem_univ _, ?_⟩
        · by_cases hω : μ.prob ω = 0
          · simp [hω]
          · exact mul_le_mul_of_nonneg_left (hcon ω hω).le (μ.nonneg ω)
        · exact mul_lt_mul_of_pos_left (hcon ω₀ hω₀) (lt_of_le_of_ne (μ.nonneg ω₀) (Ne.symm hω₀))
  linarith

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

omit [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] in
/-- Random variables that agree on the conditioning event have the same conditional law. -/
theorem law_cond_congr (μ : FinDist Ω) {E : Set Ω} (hE : 0 < μ.eventMass E) {V V' : Ω → α}
    (h : ∀ ω ∈ E, V ω = V' ω) : (μ.cond E hE).law V = (μ.cond E hE).law V' :=
  ext (funext fun a => by
    simp only [law_prob]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : ω ∈ E
    · rw [h ω hω]
    · simp [cond_prob_of_notMem μ hE hω])

omit [Fintype Ω] [DecidableEq α] [DecidableEq β] [Fintype δ] [DecidableEq δ] in
/-- Under a product distribution, a function of the first coordinate has the law of the first
factor. -/
theorem law_prod_comp_fst (μ : FinDist α) (ν : FinDist β) (F : α → γ) :
    (μ.prod ν).law (fun p => F p.1) = μ.law F :=
  ext (funext fun u => by
    simp only [law_prob, prod_prob, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · rw [← Finset.mul_sum, ν.sum_eq_one, mul_one]
    · simp)

omit [Fintype Ω] [DecidableEq α] [DecidableEq β] [Fintype γ] [DecidableEq γ] in
/-- Under a product distribution, a function of the second coordinate has the law of the second
factor. -/
theorem law_prod_comp_snd (μ : FinDist α) (ν : FinDist β) (G : β → δ) :
    (μ.prod ν).law (fun p => G p.2) = ν.law G :=
  ext (funext fun v => by
    simp only [law_prob, prod_prob, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
    · simp)

omit [Fintype Ω] [DecidableEq α] [DecidableEq β] in
/-- **Independence under a product.** Functions of the two coordinates of `μ ⊗ ν` have the
product law. -/
theorem law_prod_comp_pair (μ : FinDist α) (ν : FinDist β) (F : α → γ) (G : β → δ) :
    (μ.prod ν).law (fun p => (F p.1, G p.2)) = (μ.law F).prod (ν.law G) :=
  law_prod_map_eq_prod μ ν F G

end FinDist

/-! ### Rectangle histories -/

namespace Rounds

open FinDist

section RectFibers

variable {Ωa Ωb ι κ : Type*}

/-- **Rectangle fibers** (plan §2 item 2; "the rectangle property of deterministic communication
protocols" of Section 7). A history `H` of Alice's and Bob's inputs has rectangle fibers when
each fiber is closed under cross pairs, so that each event `{H = h}` is a rectangle `S ×ˢ T`
(`rectFibers_iff`). -/
def RectFibers (H : Ωa × Ωb → ι) : Prop :=
  ∀ a a' b b', H (a, b) = H (a', b') → H (a, b') = H (a, b)

theorem rectFibers_def (H : Ωa × Ωb → ι) :
    RectFibers H ↔ ∀ a a' b b', H (a, b) = H (a', b') → H (a, b') = H (a, b) :=
  Iff.rfl

/-- A history has rectangle fibers iff each of its fibers is a product set. -/
theorem rectFibers_iff (H : Ωa × Ωb → ι) :
    RectFibers H ↔ ∀ h, ∃ (A : Set Ωa) (B : Set Ωb), {ω | H ω = h} = A ×ˢ B := by
  constructor
  · intro hH h
    rw [exists_eq_prod_iff]
    intro x y x' y' h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
    rw [hH x x' y y' (h1.trans h2.symm), h1]
  · intro hH a a' b b' hab
    obtain ⟨A, B, hAB⟩ := hH (H (a, b))
    have h1 : (a, b) ∈ {ω | H ω = H (a, b)} := rfl
    have h2 : (a', b') ∈ {ω | H ω = H (a, b)} := hab.symm
    rw [hAB] at h1 h2
    have h3 : (a, b') ∈ {ω | H ω = H (a, b)} := by
      rw [hAB]
      exact ⟨h1.1, h2.2⟩
    exact h3

/-- The other cross pair of a rectangle fiber. -/
theorem RectFibers.cross_left {H : Ωa × Ωb → ι} (hH : RectFibers H) {a a' : Ωa} {b b' : Ωb}
    (h : H (a, b) = H (a', b')) : H (a', b) = H (a, b) :=
  (hH a' a b' b h.symm).trans h.symm

/-- Revealing a function of Alice's input alone gives rectangle fibers. -/
theorem rectFibers_fst (f : Ωa → ι) : RectFibers fun ω : Ωa × Ωb => f ω.1 :=
  fun _ _ _ _ _ => rfl

/-- Revealing a function of Bob's input alone gives rectangle fibers. -/
theorem rectFibers_snd (g : Ωb → ι) : RectFibers fun ω : Ωa × Ωb => g ω.2 :=
  fun _ _ _ _ h => h.symm

/-- The empty history. -/
theorem rectFibers_const (c : ι) : RectFibers fun _ : Ωa × Ωb => c :=
  fun _ _ _ _ _ => rfl

/-- **Pairing.** Revealing two histories with rectangle fibers together keeps rectangle
fibers: the fibers of the pair are intersections of rectangles. -/
theorem RectFibers.pair {H₁ : Ωa × Ωb → ι} {H₂ : Ωa × Ωb → κ} (h₁ : RectFibers H₁)
    (h₂ : RectFibers H₂) : RectFibers fun ω => (H₁ ω, H₂ ω) := fun a a' b b' h => by
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨h₁ a a' b b' h.1, h₂ a a' b b' h.2⟩

/-- Rectangle fibers depend only on the partition into fibers. -/
theorem RectFibers.of_fiber_iff {H : Ωa × Ωb → ι} {H' : Ωa × Ωb → κ} (hH : RectFibers H)
    (h : ∀ ω ω', H' ω = H' ω' ↔ H ω = H ω') : RectFibers H' :=
  fun a a' b b' e => (h _ _).2 (hH a a' b b' ((h _ _).1 e))

/-- Relabeling a history injectively keeps rectangle fibers. -/
theorem RectFibers.comp_injective {H : Ωa × Ωb → ι} (hH : RectFibers H) {F : ι → κ}
    (hF : Function.Injective F) : RectFibers fun ω => F (H ω) :=
  fun a a' b b' e => congrArg F (hH a a' b b' (hF e))

/-- **Alice's refinement** of the history `H`: Alice reveals `g h ωᴬ`, a function of the current
history `h = H ω` and her own input (a round message, a revealed input, or a virtual message of
Section 7.2). -/
def refineA (H : Ωa × Ωb → ι) (g : ι → Ωa → κ) : Ωa × Ωb → ι × κ :=
  fun ω => (H ω, g (H ω) ω.1)

/-- **Bob's refinement** of the history `H`: Bob reveals `g h ωᴮ`. -/
def refineB (H : Ωa × Ωb → ι) (g : ι → Ωb → κ) : Ωa × Ωb → ι × κ :=
  fun ω => (H ω, g (H ω) ω.2)

theorem refineA_apply (H : Ωa × Ωb → ι) (g : ι → Ωa → κ) (ω : Ωa × Ωb) :
    refineA H g ω = (H ω, g (H ω) ω.1) :=
  rfl

theorem refineB_apply (H : Ωa × Ωb → ι) (g : ι → Ωb → κ) (ω : Ωa × Ωb) :
    refineB H g ω = (H ω, g (H ω) ω.2) :=
  rfl

/-- **Refining by Alice keeps rectangle fibers** (plan §2 item 2; Section 7.1, proof of
Lemma 7.5: a message of Alice "subdivid[es] Alice's possible input", and keeps Bob's). -/
theorem refineA_rectFibers {H : Ωa × Ωb → ι} (hH : RectFibers H) (g : ι → Ωa → κ) :
    RectFibers (refineA H g) := fun a a' b b' h => by
  simp only [refineA, Prod.mk.injEq] at h ⊢
  have e := hH a a' b b' h.1
  exact ⟨e, by rw [e]⟩

/-- Refining by Bob keeps rectangle fibers. -/
theorem refineB_rectFibers {H : Ωa × Ωb → ι} (hH : RectFibers H) (g : ι → Ωb → κ) :
    RectFibers (refineB H g) := fun a a' b b' h => by
  simp only [refineB, Prod.mk.injEq] at h ⊢
  have e := hH a a' b b' h.1
  refine ⟨e, ?_⟩
  calc g (H (a, b')) b' = g (H (a', b')) b' := by rw [e, h.1]
    _ = g (H (a, b)) b := h.2.symm

end RectFibers

/-! ### The uniform law on rectangles -/

section Uniform

variable {Ωa Ωb : Type*} [Fintype Ωa] [Fintype Ωb] [DecidableEq Ωa] [DecidableEq Ωb]
  [Nonempty Ωa] [Nonempty Ωb]

/-- The uniform law on a product is the product of the uniform laws. -/
theorem unif_prod_unif : (unif Ωa).prod (unif Ωb) = unif (Ωa × Ωb) :=
  ext (funext fun ω => by simp [prod_prob, unif_prob, Fintype.card_prod, mul_comm])

theorem unif_prob_pair (ω : Ωa × Ωb) :
    (unif (Ωa × Ωb)).prob ω = ((Fintype.card Ωa : ℝ) * Fintype.card Ωb)⁻¹ := by
  rw [unif_prob, Fintype.card_prod, Nat.cast_mul]

/-- Under the uniform law, the rectangle `S ×ˢ T` has probability `|S| |T| / (|Ωᴬ| |Ωᴮ|)`. -/
theorem eventMass_unif_rect (S : Finset Ωa) (T : Finset Ωb) :
    (unif (Ωa × Ωb)).eventMass ((S : Set Ωa) ×ˢ (T : Set Ωb)) =
      (S.card : ℝ) * T.card / ((Fintype.card Ωa : ℝ) * Fintype.card Ωb) := by
  rw [← Finset.coe_product, eventMass_coe_finset,
    Finset.sum_congr rfl fun ω _ => unif_prob_pair ω, Finset.sum_const, Finset.card_product,
    nsmul_eq_mul, Nat.cast_mul, div_eq_mul_inv]

/-- A rectangle has positive uniform probability iff both sides are nonempty. -/
theorem eventMass_unif_rect_pos_iff (S : Finset Ωa) (T : Finset Ωb) :
    0 < (unif (Ωa × Ωb)).eventMass ((S : Set Ωa) ×ˢ (T : Set Ωb)) ↔ S.Nonempty ∧ T.Nonempty := by
  have hA : (0 : ℝ) < Fintype.card Ωa := by exact_mod_cast Fintype.card_pos
  have hB : (0 : ℝ) < Fintype.card Ωb := by exact_mod_cast Fintype.card_pos
  rw [eventMass_unif_rect, div_pos_iff_of_pos_right (mul_pos hA hB), ← Finset.card_pos,
    ← Finset.card_pos]
  constructor
  · intro h
    by_contra hc
    rcases not_and_or.1 hc with h1 | h1 <;> simp_all
  · rintro ⟨h1, h2⟩
    exact mul_pos (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- **The uniform law conditioned on a rectangle** is the product of the uniform laws on its
sides. -/
theorem cond_unif_rect (S : Finset Ωa) (T : Finset Ωb)
    (hpos : 0 < (unif (Ωa × Ωb)).eventMass ((S : Set Ωa) ×ˢ (T : Set Ωb))) (hS : S.Nonempty)
    (hT : T.Nonempty) :
    (unif (Ωa × Ωb)).cond ((S : Set Ωa) ×ˢ (T : Set Ωb)) hpos =
      (uniform S hS).prod (uniform T hT) := by
  refine ext (funext fun ω => ?_)
  obtain ⟨a, b⟩ := ω
  rw [prod_prob, uniform_prob, uniform_prob]
  by_cases hab : (a, b) ∈ (S : Set Ωa) ×ˢ (T : Set Ωb)
  · have ha : a ∈ S := hab.1
    have hb : b ∈ T := hab.2
    have hS0 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have hT0 : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
    have hA : (0 : ℝ) < Fintype.card Ωa := by exact_mod_cast Fintype.card_pos
    have hB : (0 : ℝ) < Fintype.card Ωb := by exact_mod_cast Fintype.card_pos
    rw [cond_prob_of_mem _ _ hab, unif_prob_pair, eventMass_unif_rect, ite_eq_left ha,
      ite_eq_left hb]
    field_simp
  · rw [cond_prob_of_notMem _ _ hab]
    simp only [Set.mem_prod, Finset.mem_coe, not_and_or] at hab
    rcases hab with ha | hb
    · simp [ha]
    · simp [hb]

/-- Conditioned on a rectangle, a function of Alice's input has the law it has under the uniform
law on Alice's side. -/
theorem law_cond_unif_rect_fst {α : Type*} [Fintype α] [DecidableEq α] (S : Finset Ωa)
    (T : Finset Ωb) (hpos : 0 < (unif (Ωa × Ωb)).eventMass ((S : Set Ωa) ×ˢ (T : Set Ωb)))
    (hS : S.Nonempty) (F : Ωa → α) :
    ((unif (Ωa × Ωb)).cond ((S : Set Ωa) ×ˢ (T : Set Ωb)) hpos).law (fun ω => F ω.1) =
      (uniform S hS).law F := by
  rw [cond_unif_rect S T hpos hS ((eventMass_unif_rect_pos_iff S T).1 hpos).2,
    law_prod_comp_fst]

/-- Conditioned on a rectangle, a function of Bob's input has the law it has under the uniform
law on Bob's side. In particular it does not depend on Alice's side `S`. -/
theorem law_cond_unif_rect_snd {β : Type*} [Fintype β] [DecidableEq β] (S : Finset Ωa)
    (T : Finset Ωb) (hpos : 0 < (unif (Ωa × Ωb)).eventMass ((S : Set Ωa) ×ˢ (T : Set Ωb)))
    (hT : T.Nonempty) (G : Ωb → β) :
    ((unif (Ωa × Ωb)).cond ((S : Set Ωa) ×ˢ (T : Set Ωb)) hpos).law (fun ω => G ω.2) =
      (uniform T hT).law G := by
  rw [cond_unif_rect S T hpos ((eventMass_unif_rect_pos_iff S T).1 hpos).1 hT,
    law_prod_comp_snd]

end Uniform

/-! ### Conditional laws on the fibers of a rectangle history -/

section History

variable {Ωa Ωb ι κ : Type*} [Fintype Ωa] [Fintype Ωb] [DecidableEq ι] [DecidableEq κ]

/-- Alice's side of the fiber `{H = h}`: her inputs compatible with `h`. -/
def fiberA (H : Ωa × Ωb → ι) (h : ι) : Finset Ωa :=
  Finset.univ.filter fun a => ∃ b, H (a, b) = h

/-- Bob's side of the fiber `{H = h}`: his inputs compatible with `h`. -/
def fiberB (H : Ωa × Ωb → ι) (h : ι) : Finset Ωb :=
  Finset.univ.filter fun b => ∃ a, H (a, b) = h

theorem mem_fiberA {H : Ωa × Ωb → ι} {h : ι} {a : Ωa} : a ∈ fiberA H h ↔ ∃ b, H (a, b) = h := by
  simp [fiberA]

theorem mem_fiberB {H : Ωa × Ωb → ι} {h : ι} {b : Ωb} : b ∈ fiberB H h ↔ ∃ a, H (a, b) = h := by
  simp [fiberB]

/-- The fiber `{H = h}` of a rectangle history is the rectangle of its two sides. -/
theorem RectFibers.preimage_eq {H : Ωa × Ωb → ι} (hH : RectFibers H) (h : ι) :
    {ω | H ω = h} = (fiberA H h : Set Ωa) ×ˢ (fiberB H h : Set Ωb) := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_prod, Finset.mem_coe, mem_fiberA,
    mem_fiberB]
  constructor
  · intro hab
    exact ⟨⟨b, hab⟩, ⟨a, hab⟩⟩
  · rintro ⟨⟨b', hb'⟩, ⟨a', ha'⟩⟩
    rw [hH a a' b' b (hb'.trans ha'.symm), hb']

/-- A fiber of positive mass has a nonempty Alice side. -/
theorem fiberA_nonempty_of_pos {μ : FinDist (Ωa × Ωb)} {H : Ωa × Ωb → ι} {h : ι}
    (hpos : 0 < μ.eventMass {ω | H ω = h}) : (fiberA H h).Nonempty := by
  obtain ⟨ω, hω, -⟩ := (μ.eventMass_pos_iff _).1 hpos
  exact ⟨ω.1, mem_fiberA.2 ⟨ω.2, hω⟩⟩

/-- A fiber of positive mass has a nonempty Bob side. -/
theorem fiberB_nonempty_of_pos {μ : FinDist (Ωa × Ωb)} {H : Ωa × Ωb → ι} {h : ι}
    (hpos : 0 < μ.eventMass {ω | H ω = h}) : (fiberB H h).Nonempty := by
  obtain ⟨ω, hω, -⟩ := (μ.eventMass_pos_iff _).1 hpos
  exact ⟨ω.2, mem_fiberB.2 ⟨ω.1, hω⟩⟩

variable [DecidableEq Ωa] [DecidableEq Ωb] [Nonempty Ωa] [Nonempty Ωb]

/-- **Conditional laws on rectangle fibers** (plan §2 item 2; the rectangle property as used
throughout Section 7.1, e.g. "Alice always holds a uniform distribution on the remaining
support" in Lemma 7.5 and the conditional independence in Lemmas 7.6–7.7). Under the uniform
law on `Ωᴬ × Ωᴮ`, conditioned on a fiber `{H = h}` of positive mass of a history with rectangle
fibers, the inputs are independent and uniform on the two sides `S = fiberA H h` and
`T = fiberB H h` of the fiber. -/
theorem condLaw_rectFiber_eq_prod {H : Ωa × Ωb → ι} (hH : RectFibers H) (h : ι)
    (hpos : 0 < (unif (Ωa × Ωb)).eventMass {ω | H ω = h}) :
    (unif (Ωa × Ωb)).cond {ω | H ω = h} hpos =
      (uniform (fiberA H h) (fiberA_nonempty_of_pos hpos)).prod
        (uniform (fiberB H h) (fiberB_nonempty_of_pos hpos)) := by
  have hpos' : 0 < (unif (Ωa × Ωb)).eventMass
      ((fiberA H h : Set Ωa) ×ˢ (fiberB H h : Set Ωb)) := hH.preimage_eq h ▸ hpos
  rw [cond_congr_set _ (hH.preimage_eq h) hpos hpos']
  exact cond_unif_rect _ _ _ _ _

/-- On a fiber of a rectangle history, a function of Alice's input is distributed as under the
uniform law on Alice's side of the fiber. -/
theorem law_fst_cond_rectFiber {α : Type*} [Fintype α] [DecidableEq α] {H : Ωa × Ωb → ι}
    (hH : RectFibers H) (h : ι) (hpos : 0 < (unif (Ωa × Ωb)).eventMass {ω | H ω = h})
    (F : Ωa → α) :
    ((unif (Ωa × Ωb)).cond {ω | H ω = h} hpos).law (fun ω => F ω.1) =
      (uniform (fiberA H h) (fiberA_nonempty_of_pos hpos)).law F := by
  rw [condLaw_rectFiber_eq_prod hH h hpos, law_prod_comp_fst]

/-- On a fiber of a rectangle history, a function of Bob's input is distributed as under the
uniform law on Bob's side of the fiber. -/
theorem law_snd_cond_rectFiber {β : Type*} [Fintype β] [DecidableEq β] {H : Ωa × Ωb → ι}
    (hH : RectFibers H) (h : ι) (hpos : 0 < (unif (Ωa × Ωb)).eventMass {ω | H ω = h})
    (G : Ωb → β) :
    ((unif (Ωa × Ωb)).cond {ω | H ω = h} hpos).law (fun ω => G ω.2) =
      (uniform (fiberB H h) (fiberB_nonempty_of_pos hpos)).law G := by
  rw [condLaw_rectFiber_eq_prod hH h hpos, law_prod_comp_snd]

/-- **Independence on rectangle fibers.** On a fiber of a rectangle history, a function of
Alice's input and a function of Bob's input are independent, with the laws of
`law_fst_cond_rectFiber` and `law_snd_cond_rectFiber`. -/
theorem law_pair_cond_rectFiber {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {H : Ωa × Ωb → ι} (hH : RectFibers H) (h : ι)
    (hpos : 0 < (unif (Ωa × Ωb)).eventMass {ω | H ω = h}) (F : Ωa → α) (G : Ωb → β) :
    ((unif (Ωa × Ωb)).cond {ω | H ω = h} hpos).law (fun ω => (F ω.1, G ω.2)) =
      ((uniform (fiberA H h) (fiberA_nonempty_of_pos hpos)).law F).prod
        ((uniform (fiberB H h) (fiberB_nonempty_of_pos hpos)).law G) := by
  rw [condLaw_rectFiber_eq_prod hH h hpos, law_prod_comp_pair]

omit [DecidableEq Ωa] [DecidableEq Ωb] [Nonempty Ωa] [Nonempty Ωb] in
/-- The fiber of Alice's refinement: Alice's side shrinks to the inputs that reveal `k`, and
Bob's side is unchanged. -/
theorem RectFibers.preimage_refineA {H : Ωa × Ωb → ι} (hH : RectFibers H) (g : ι → Ωa → κ)
    (h : ι) (k : κ) :
    {ω | refineA H g ω = (h, k)} =
      (((fiberA H h).filter fun a => g h a = k : Finset Ωa) : Set Ωa) ×ˢ
        (fiberB H h : Set Ωb) := by
  ext ⟨a, b⟩
  have e : (a, b) ∈ {ω | H ω = h} ↔
      (a, b) ∈ (fiberA H h : Set Ωa) ×ˢ (fiberB H h : Set Ωb) := by
    rw [hH.preimage_eq h]
  simp only [Set.mem_ofPred_eq, Set.mem_prod, Finset.mem_coe] at e
  simp only [refineA, Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_prod,
    Finset.mem_coe, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1] at h2
    exact ⟨⟨(e.1 h1).1, h2⟩, (e.1 h1).2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : H (a, b) = h := e.2 ⟨h1, h3⟩
    rw [h4]
    exact ⟨rfl, h2⟩

omit [DecidableEq Ωa] [DecidableEq Ωb] [Nonempty Ωa] [Nonempty Ωb] in
/-- The fiber of Bob's refinement: Bob's side shrinks, and Alice's side is unchanged. -/
theorem RectFibers.preimage_refineB {H : Ωa × Ωb → ι} (hH : RectFibers H) (g : ι → Ωb → κ)
    (h : ι) (k : κ) :
    {ω | refineB H g ω = (h, k)} =
      (fiberA H h : Set Ωa) ×ˢ
        (((fiberB H h).filter fun b => g h b = k : Finset Ωb) : Set Ωb) := by
  ext ⟨a, b⟩
  have e : (a, b) ∈ {ω | H ω = h} ↔
      (a, b) ∈ (fiberA H h : Set Ωa) ×ˢ (fiberB H h : Set Ωb) := by
    rw [hH.preimage_eq h]
  simp only [Set.mem_ofPred_eq, Set.mem_prod, Finset.mem_coe] at e
  simp only [refineB, Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_prod,
    Finset.mem_coe, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1] at h2
    exact ⟨(e.1 h1).1, (e.1 h1).2, h2⟩
  · rintro ⟨h1, h3, h2⟩
    have h4 : H (a, b) = h := e.2 ⟨h1, h3⟩
    rw [h4]
    exact ⟨rfl, h2⟩

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq Ωa] [DecidableEq Ωb] [Nonempty Ωa]
  [Nonempty Ωb] in
/-- A refined fiber of positive mass lies in a coarse fiber of positive mass. -/
theorem eventMass_pos_of_refineA {μ : FinDist (Ωa × Ωb)} {H : Ωa × Ωb → ι} {g : ι → Ωa → κ}
    {h : ι} {k : κ} (hpos : 0 < μ.eventMass {ω | refineA H g ω = (h, k)}) :
    0 < μ.eventMass {ω | H ω = h} :=
  hpos.trans_le (μ.eventMass_mono fun _ hω => congrArg Prod.fst hω)

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq Ωa] [DecidableEq Ωb] [Nonempty Ωa]
  [Nonempty Ωb] in
/-- A refined fiber of positive mass lies in a coarse fiber of positive mass. -/
theorem eventMass_pos_of_refineB {μ : FinDist (Ωa × Ωb)} {H : Ωa × Ωb → ι} {g : ι → Ωb → κ}
    {h : ι} {k : κ} (hpos : 0 < μ.eventMass {ω | refineB H g ω = (h, k)}) :
    0 < μ.eventMass {ω | H ω = h} :=
  hpos.trans_le (μ.eventMass_mono fun _ hω => congrArg Prod.fst hω)

/-- **Alice's refinements leave Bob's laws unchanged** (plan §2 item 2 and §8; Section 7.1,
proof of Lemma 7.6: "additional conditioning does not change its distribution, due to the
rectangle property"). Refine a rectangle history `H` by a function `g` of the history and
Alice's input. On each refined fiber of positive mass, every function of Bob's input has the same
conditional law as on the coarser fiber. -/
theorem law_refineA_bob_eq {β : Type*} [Fintype β] [DecidableEq β] {H : Ωa × Ωb → ι}
    (hH : RectFibers H) (g : ι → Ωa → κ) (G : Ωb → β) (h : ι) (k : κ)
    (hpos : 0 < (unif (Ωa × Ωb)).eventMass {ω | refineA H g ω = (h, k)}) :
    ((unif (Ωa × Ωb)).cond {ω | refineA H g ω = (h, k)} hpos).law (fun ω => G ω.2) =
      ((unif (Ωa × Ωb)).cond {ω | H ω = h} (eventMass_pos_of_refineA hpos)).law
        (fun ω => G ω.2) := by
  have hpos₁ := hpos
  rw [hH.preimage_refineA g h k] at hpos₁
  rw [cond_congr_set _ (hH.preimage_refineA g h k) hpos hpos₁,
    law_cond_unif_rect_snd _ _ hpos₁ ((eventMass_unif_rect_pos_iff _ _).1 hpos₁).2,
    law_snd_cond_rectFiber hH h]

/-- **Bob's refinements leave Alice's laws unchanged**: the symmetric version of
`law_refineA_bob_eq`. -/
theorem law_refineB_alice_eq {α : Type*} [Fintype α] [DecidableEq α] {H : Ωa × Ωb → ι}
    (hH : RectFibers H) (g : ι → Ωb → κ) (F : Ωa → α) (h : ι) (k : κ)
    (hpos : 0 < (unif (Ωa × Ωb)).eventMass {ω | refineB H g ω = (h, k)}) :
    ((unif (Ωa × Ωb)).cond {ω | refineB H g ω = (h, k)} hpos).law (fun ω => F ω.1) =
      ((unif (Ωa × Ωb)).cond {ω | H ω = h} (eventMass_pos_of_refineB hpos)).law
        (fun ω => F ω.1) := by
  have hpos₁ := hpos
  rw [hH.preimage_refineB g h k] at hpos₁
  rw [cond_congr_set _ (hH.preimage_refineB g h k) hpos hpos₁,
    law_cond_unif_rect_fst _ _ hpos₁ ((eventMass_unif_rect_pos_iff _ _).1 hpos₁).1,
    law_fst_cond_rectFiber hH h]

end History

end Rounds

/-! ### Round prefixes as rectangle histories -/

namespace LProtocol

variable {X Y O : Type*}

/-- The prefix of the first `i` rounds is a rectangle history. -/
theorem rectFibers_roundPrefix (π : LProtocol X Y O) (i : ℕ) :
    Rounds.RectFibers fun p : X × Y => π.roundPrefix i p.1 p.2 :=
  fun _ _ _ _ h => π.roundPrefix_cross i h

/-- **Round prefixes are rectangles** (Section 7.1, "the rectangle property of deterministic
communication protocols"): for every `i` and every transcript `t`, the inputs whose first `i`
rounds produce `t` form a product set. -/
theorem roundPrefix_isRectangle (π : LProtocol X Y O) (i : ℕ) (t : List Bool) :
    ∃ (A : Set X) (B : Set Y), {p : X × Y | π.roundPrefix i p.1 p.2 = t} = A ×ˢ B :=
  (Rounds.rectFibers_iff _).1 (π.rectFibers_roundPrefix i) t

/-- **The paper's `Γ_i` is a rectangle history** (Section 7.1): the prefix of the first `i`
rounds together with any revealed data of Alice (`fa x`) and of Bob (`fb y`), such as the
revealed pairs `A_{<i}, B_{<i}` and `X, Y`. -/
theorem rectFibers_roundPrefix_reveal {α β : Type*} (π : LProtocol X Y O) (i : ℕ) (fa : X → α)
    (fb : Y → β) :
    Rounds.RectFibers fun p : X × Y => (fa p.1, fb p.2, π.roundPrefix i p.1 p.2) :=
  (Rounds.rectFibers_fst fa).pair ((Rounds.rectFibers_snd fb).pair (π.rectFibers_roundPrefix i))

end LProtocol

/-! ### Coin fixing -/

section CoinFixing

variable {X Y : Type*} {P : Problem X Y}

/-- **Coin fixing for round-bounded protocols** (Section 7.1: "We further assume that the
protocol is deterministic and has error probability `ε` on uniformly random input"). From an
`r`-round public-coin protocol of cost `≤ c` and worst-case error `≤ ε`, and any input
distribution `ν` supported on the promise, some supported seed gives a deterministic `r`-round
protocol of depth `≤ c` whose `ν`-average error is at most `ε`. For `IP∘PC`, take
`ν = unif (IpPcAlice n r × IpPcBob n r)`, or use `exists_det_sum_wrong_le`. -/
theorem HasRoundPublicCoinProtocol.exists_det_avgErr_le [Fintype X] [Fintype Y] {r : ℕ} {ε : ℝ}
    {c : ℕ} (h : HasRoundPublicCoinProtocol P r ε c) (ν : FinDist (X × Y))
    (hν : ∀ p, ν.prob p ≠ 0 → p ∈ P.domain) :
    ∃ π : LProtocol X Y Bool, π.depth ≤ c ∧ π.IsRoundProtocol r ∧
      ∑ p, ν.prob p * wrong P (π.run p.1 p.2) p.1 p.2 ≤ ε := by
  obtain ⟨m, μ, π, hπ, herr⟩ := h
  have hswap : ∑ s, μ.prob s * ∑ p, ν.prob p * wrong P ((π s).run p.1 p.2) p.1 p.2 =
      ∑ p, ν.prob p * oneWayErrProb P μ π p.1 p.2 := by
    simp only [oneWayErrProb, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => by ring
  have havg : ∑ s, μ.prob s * ∑ p, ν.prob p * wrong P ((π s).run p.1 p.2) p.1 p.2 ≤ ε := by
    rw [hswap]
    calc ∑ p, ν.prob p * oneWayErrProb P μ π p.1 p.2 ≤ ∑ p, ν.prob p * ε :=
          Finset.sum_le_sum fun p _ => by
            by_cases hp : ν.prob p = 0
            · simp [hp]
            · exact mul_le_mul_of_nonneg_left (herr _ _ (hν p hp)) (ν.nonneg p)
      _ = ε := by rw [← Finset.sum_mul, ν.sum_eq_one, one_mul]
  obtain ⟨s, hs, hle⟩ := μ.exists_prob_ne_zero_le_of_expect_le _ havg
  exact ⟨π s, (hπ s hs).1, (hπ s hs).2, hle⟩

/-- **Coin fixing under the uniform law, as a count.** For a total problem on finite nonempty
input types, an `r`-round public-coin protocol of cost `≤ c` and error `≤ ε` gives a
deterministic `r`-round protocol of depth `≤ c` that errs on at most `ε |X| |Y|` inputs. -/
theorem HasRoundPublicCoinProtocol.exists_det_sum_wrong_le [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] {r : ℕ} {ε : ℝ} {c : ℕ}
    (h : HasRoundPublicCoinProtocol P r ε c) (hP : P.domain = Set.univ) :
    ∃ π : LProtocol X Y Bool, π.depth ≤ c ∧ π.IsRoundProtocol r ∧
      ∑ p : X × Y, wrong P (π.run p.1 p.2) p.1 p.2 ≤ ε * Fintype.card (X × Y) := by
  classical
  obtain ⟨π, hd, hr, herr⟩ := h.exists_det_avgErr_le (FinDist.unif (X × Y))
    fun p _ => hP ▸ Set.mem_univ p
  refine ⟨π, hd, hr, ?_⟩
  have hcard : (0 : ℝ) < Fintype.card (X × Y) := by exact_mod_cast Fintype.card_pos
  simp only [FinDist.unif_prob, ← Finset.mul_sum] at herr
  rwa [inv_mul_le_iff₀ hcard, mul_comm] at herr

end CoinFixing

/-! ### `IP∘PC` bookkeeping -/

namespace Rounds

open Equiv

section IpPc

variable {n r : ℕ}

/-- Bob's inputs have decidable equality, so that the uniform law on
`IpPcAlice n r × IpPcBob n r` is available. Instance search does not find this product instance
unaided. -/
instance instDecidableEqIpPcBob (n r : ℕ) : DecidableEq (IpPcBob n r) :=
  instDecidableEqProd

@[simp] theorem permAct_one (w : Fin n → Bool) : permAct (1 : Perm (Fin n)) w = w :=
  rfl

/-- `permAct` is a left action. -/
theorem permAct_mul (σ τ : Perm (Fin n)) (w : Fin n → Bool) :
    permAct (σ * τ) w = permAct σ (permAct τ w) := by
  funext j
  simp [permAct, mul_inv_rev]

@[simp] theorem chainPerm_zero (f : Fin 0 → Perm (Fin n)) : chainPerm f = 1 :=
  rfl

/-- The last permutation of a chain acts last. -/
theorem chainPerm_succ {m : ℕ} (f : Fin (m + 1) → Perm (Fin n)) :
    chainPerm f = f (Fin.last m) * chainPerm fun i => f i.castSucc := by
  rw [chainPerm, chainPerm, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.prod_cons]

/-- **The pair `(A_i, B_i)` of round `i`** (Section 1.1), in the paper's indexing: for
`1 ≤ i ≤ r` it is `ipPcPair α β (i - 1)`, and `(1, 1)` otherwise. -/
def ipPcPerms (α : IpPcAlice n r) (β : IpPcBob n r) (i : ℕ) : Perm (Fin n) × Perm (Fin n) :=
  if h : 1 ≤ i ∧ i ≤ r then ipPcPair α β ⟨i - 1, by omega⟩ else (1, 1)

theorem ipPcPerms_succ (α : IpPcAlice n r) (β : IpPcBob n r) (i : Fin r) :
    ipPcPerms α β (i.val + 1) = ipPcPair α β i := by
  rw [ipPcPerms, dite_eq_left (⟨by omega, i.isLt⟩ : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ r)]
  rfl

/-- **The inputs `U_i` of Section 7.1** (plan §2 item 1): `U_0 = (X, Y)`, and `U_i = (A_i, B_i)`
for `1 ≤ i ≤ r`. The owner of `U_i` (Bob for even `i`, Alice for odd `i`) sends in round `i`.
The two kinds of components are kept apart by `Sum`. -/
def ipPcU (α : IpPcAlice n r) (β : IpPcBob n r) :
    ℕ → ((Fin n → Bool) × (Fin n → Bool)) ⊕ (Perm (Fin n) × Perm (Fin n))
  | 0 => .inl (β.1, β.2.1)
  | i + 1 => .inr (ipPcPerms α β (i + 1))

/-- **`W_i`** (Section 7.1): `W_0 = X` and `W_i = A_i W_{i−1}`. -/
def ipPcW (α : IpPcAlice n r) (β : IpPcBob n r) : ℕ → Fin n → Bool
  | 0 => β.1
  | i + 1 => permAct (ipPcPerms α β (i + 1)).1 (ipPcW α β i)

/-- **`Z_i`** (Section 7.1): `Z_0 = Y` and `Z_i = B_i Z_{i−1}`. -/
def ipPcZ (α : IpPcAlice n r) (β : IpPcBob n r) : ℕ → Fin n → Bool
  | 0 => β.2.1
  | i + 1 => permAct (ipPcPerms α β (i + 1)).2 (ipPcZ α β i)

theorem ipPcW_succ (α : IpPcAlice n r) (β : IpPcBob n r) (i : ℕ) :
    ipPcW α β (i + 1) = permAct (ipPcPerms α β (i + 1)).1 (ipPcW α β i) :=
  rfl

theorem ipPcZ_succ (α : IpPcAlice n r) (β : IpPcBob n r) (i : ℕ) :
    ipPcZ α β (i + 1) = permAct (ipPcPerms α β (i + 1)).2 (ipPcZ α β i) :=
  rfl

/-- The pairs of the odd (paper) rounds are Alice's: `ipPcPair α β i` for even `i` does not
depend on Bob's input. -/
theorem ipPcPair_eq_of_even (α : IpPcAlice n r) (β β' : IpPcBob n r) (i : Fin r)
    (hi : i.val % 2 = 0) : ipPcPair α β i = ipPcPair α β' i := by
  simp [ipPcPair, hi]

/-- The pairs of the even (paper) rounds are Bob's: `ipPcPair α β i` for odd `i` does not
depend on Alice's input. -/
theorem ipPcPair_eq_of_odd (α α' : IpPcAlice n r) (β : IpPcBob n r) (i : Fin r)
    (hi : i.val % 2 = 1) : ipPcPair α β i = ipPcPair α' β i := by
  simp [ipPcPair, show i.val % 2 ≠ 0 by omega]

/-- `(A_i, B_i)` for odd `i` is Alice's. -/
theorem ipPcPerms_eq_of_odd (α : IpPcAlice n r) (β β' : IpPcBob n r) {i : ℕ} (hi : i % 2 = 1) :
    ipPcPerms α β i = ipPcPerms α β' i := by
  unfold ipPcPerms
  split_ifs with h
  · exact ipPcPair_eq_of_even α β β' _ (by simp only; omega)
  · rfl

/-- `(A_i, B_i)` for even `i` is Bob's. -/
theorem ipPcPerms_eq_of_even (α α' : IpPcAlice n r) (β : IpPcBob n r) {i : ℕ} (hi : i % 2 = 0) :
    ipPcPerms α β i = ipPcPerms α' β i := by
  unfold ipPcPerms
  split_ifs with h
  · exact ipPcPair_eq_of_odd α α' β _ (by simp only; omega)
  · rfl

/-- **Ownership** (plan §2 item 1): `U_i` for odd `i` depends only on Alice's input. -/
theorem ipPcU_eq_of_odd (α : IpPcAlice n r) (β β' : IpPcBob n r) {i : ℕ} (hi : i % 2 = 1) :
    ipPcU α β i = ipPcU α β' i := by
  cases i with
  | zero => omega
  | succ j => simp only [ipPcU, ipPcPerms_eq_of_odd α β β' hi]

/-- **Ownership** (plan §2 item 1): `U_i` for even `i` depends only on Bob's input. -/
theorem ipPcU_eq_of_even (α α' : IpPcAlice n r) (β : IpPcBob n r) {i : ℕ} (hi : i % 2 = 0) :
    ipPcU α β i = ipPcU α' β i := by
  cases i with
  | zero => rfl
  | succ j => simp only [ipPcU, ipPcPerms_eq_of_even α α' β hi]

/-- `W_i` is a function of `U_0, …, U_i`. -/
theorem ipPcW_congr {α α' : IpPcAlice n r} {β β' : IpPcBob n r} {i : ℕ}
    (h : ∀ j ≤ i, ipPcU α β j = ipPcU α' β' j) : ipPcW α β i = ipPcW α' β' i := by
  induction i with
  | zero =>
    have h0 := h 0 le_rfl
    simp only [ipPcU, Sum.inl.injEq, Prod.mk.injEq] at h0
    exact h0.1
  | succ i ih =>
    have h1 := h (i + 1) le_rfl
    simp only [ipPcU, Sum.inr.injEq] at h1
    rw [ipPcW_succ, ipPcW_succ, h1, ih fun j hj => h j (by omega)]

/-- `Z_i` is a function of `U_0, …, U_i`. -/
theorem ipPcZ_congr {α α' : IpPcAlice n r} {β β' : IpPcBob n r} {i : ℕ}
    (h : ∀ j ≤ i, ipPcU α β j = ipPcU α' β' j) : ipPcZ α β i = ipPcZ α' β' i := by
  induction i with
  | zero =>
    have h0 := h 0 le_rfl
    simp only [ipPcU, Sum.inl.injEq, Prod.mk.injEq] at h0
    exact h0.2
  | succ i ih =>
    have h1 := h (i + 1) le_rfl
    simp only [ipPcU, Sum.inr.injEq] at h1
    rw [ipPcZ_succ, ipPcZ_succ, h1, ih fun j hj => h j (by omega)]

theorem permAct_chainPerm_fst (α : IpPcAlice n r) (β : IpPcBob n r) (m : ℕ) :
    permAct (chainPerm fun i : Fin m => (ipPcPerms α β (i.val + 1)).1) β.1 = ipPcW α β m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [chainPerm_succ, permAct_mul]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    rfl

theorem permAct_chainPerm_snd (α : IpPcAlice n r) (β : IpPcBob n r) (m : ℕ) :
    permAct (chainPerm fun i : Fin m => (ipPcPerms α β (i.val + 1)).2) β.2.1 = ipPcZ α β m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [chainPerm_succ, permAct_mul]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    rfl

/-- **The value of `IP∘PC` is `⟨W_r, Z_r⟩`** (plan §2 item 1; Section 7.1, where the answer
`⟨A_r ⋯ A_1 X, B_r ⋯ B_1 Y⟩` is written `⟨W_r, Z_r⟩`). -/
theorem ipPC_value_eq_dot_W_Z (α : IpPcAlice n r) (β : IpPcBob n r) :
    (ipPC n r).value α β = decide (Examples.dot (ipPcW α β r) (ipPcZ α β r) = 1) := by
  have h1 : (fun i : Fin r => (ipPcPair α β i).1) =
      fun i : Fin r => (ipPcPerms α β (i.val + 1)).1 := funext fun i => by rw [ipPcPerms_succ]
  have h2 : (fun i : Fin r => (ipPcPair α β i).2) =
      fun i : Fin r => (ipPcPerms α β (i.val + 1)).2 := funext fun i => by rw [ipPcPerms_succ]
  show decide (Examples.dot (permAct (chainPerm fun i => (ipPcPair α β i).1) β.1)
      (permAct (chainPerm fun i => (ipPcPair α β i).2) β.2.1) = 1) = _
  rw [h1, h2, permAct_chainPerm_fst, permAct_chainPerm_snd]

end IpPc

end Rounds

end CommunicationComplexity
