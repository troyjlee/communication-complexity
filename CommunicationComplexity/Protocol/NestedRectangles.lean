import CommunicationComplexity.Protocol.Compose
import Mathlib.Data.Set.Prod

/-!
# Locating the exit from a chain of rectangles

A chain of rectangles is a sequence `S t = A t ×ˢ B t` of products, `t : ℕ`. An input `(x, y)`
*exits* the chain at `j` if `(x, y) ∈ S j` but `(x, y) ∉ S (j + 1)`. When the chain is nested
(`S₀ ⊇ S₁ ⊇ ⋯`) and `S N` is empty, every input of `S 0` has exactly one exit `j < N`. This is
the situation of a phase of the rank-sensitive Nisan–Wigderson protocol (`LOVETT_RANK_PLAN.md`,
§7): the continuation rectangles of a phase form such a chain, and each input is handled by the
subprotocol of its exit.

The exit is found by binary search over the `N` possible indices, so the players do not walk the
chain one rectangle at a time. A probe at index `m` is an Alice node, where Alice sends whether
`x ∈ A m`, followed by a Bob node, where Bob sends whether `y ∈ B m`; afterwards both players
know whether `(x, y) ∈ S m`. Each probe costs two bits, and `Nat.clog 2 N` probes suffice.

The membership tests are local: they are defined on the ambient input types `X` and `Y`, not on
the starting rectangle. Correctness is only claimed for inputs of `S 0`. The search itself does
not use that the chain is nested: it always returns *some* index `j` with
`(x, y) ∈ S j \ S (j + 1)`, and nesting only makes that index unique (`exitIndex_unique`).

## Main definitions

* `Protocol.exitSearch inA inB d lo n`: binary search for an exit in `[lo, lo + n]` with `d`
  probes, for Boolean membership tests `inA : ℕ → X → Bool` and `inB : ℕ → Y → Bool`;
* `Protocol.exitProtocol inA inB N`: the search over `[0, N - 1]` with `Nat.clog 2 N` probes;
* `Protocol.chainExit A B N`: the same for a chain of set rectangles `A t ×ˢ B t`.

## Main results

* `Protocol.depth_exitProtocol_le`: depth at most `2 * Nat.clog 2 N`;
* `Protocol.exitProtocol_spec`, `Protocol.chainExit_spec`: on an input of `S 0` that is not in
  `S N`, the output is an exit index `j < N`;
* `Protocol.chainExit_eq_of_antitone`: for a nested chain, the output is *the* exit index;
* `HasProtocol.restrict_mono`: strengthening the promise preserves protocols;
* `hasProtocol_restrict_of_exits`: if for every `t < N` the inputs exiting at `t` are solved at
  depth `d`, then all inputs of `S 0` are solved at depth `2 * Nat.clog 2 N + d`. The exit index
  is the generic output of the search protocol, and the subprotocol is chosen by `bind`.
-/

namespace CommunicationComplexity

universe u v w

namespace Protocol

variable {X : Type u} {Y : Type v} {O : Type w}

/-- **Binary search for an exit.** Search the interval `[lo, lo + n]` with at most `d` probes.
A probe at `m = lo + ⌈n/2⌉` is an Alice node sending `inA m x` followed by a Bob node sending
`inB m y`. If both bits are `true` the search continues in `[m, lo + n]`, otherwise in
`[lo, m - 1]`. With no probes left, or an interval of one index, it outputs `lo`. -/
def exitSearch (inA : ℕ → X → Bool) (inB : ℕ → Y → Bool) : ℕ → ℕ → ℕ → Protocol X Y ℕ
  | 0, lo, _ => output lo
  | d + 1, lo, n =>
    if n = 0 then output lo
    else
      alice (inA (lo + (n + 1) / 2)) fun a =>
        bob (inB (lo + (n + 1) / 2)) fun b =>
          if (a && b) = true then exitSearch inA inB d (lo + (n + 1) / 2) (n / 2)
          else exitSearch inA inB d lo ((n - 1) / 2)

/-- Each probe costs two bits. -/
theorem depth_exitSearch_le (inA : ℕ → X → Bool) (inB : ℕ → Y → Bool) (d lo n : ℕ) :
    (exitSearch inA inB d lo n).depth ≤ 2 * d := by
  induction d generalizing lo n with
  | zero => simp [exitSearch, depth]
  | succ d ih =>
    unfold exitSearch
    split_ifs with hn
    · simp [depth]
    · have h₁ := ih (lo + (n + 1) / 2) (n / 2)
      have h₂ := ih lo ((n - 1) / 2)
      simp only [depth, Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte]
      omega

/-- **Correctness of the search.** Write `(x, y) ∈ S t` for `inA t x = true ∧ inB t y = true`.
If the interval `[lo, lo + n]` has at most `2 ^ d` indices, `(x, y) ∈ S lo` and
`(x, y) ∉ S (lo + n + 1)`, then the output `j` lies in the interval, `(x, y) ∈ S j` and
`(x, y) ∉ S (j + 1)`. No nesting of the sets is needed. -/
theorem exitSearch_spec (inA : ℕ → X → Bool) (inB : ℕ → Y → Bool) (x : X) (y : Y) :
    ∀ (d lo n : ℕ), n + 1 ≤ 2 ^ d → (inA lo x = true ∧ inB lo y = true) →
      ¬(inA (lo + n + 1) x = true ∧ inB (lo + n + 1) y = true) →
      lo ≤ (exitSearch inA inB d lo n).run x y ∧
        (exitSearch inA inB d lo n).run x y ≤ lo + n ∧
        (inA ((exitSearch inA inB d lo n).run x y) x = true ∧
          inB ((exitSearch inA inB d lo n).run x y) y = true) ∧
        ¬(inA ((exitSearch inA inB d lo n).run x y + 1) x = true ∧
          inB ((exitSearch inA inB d lo n).run x y + 1) y = true) := by
  intro d
  induction d with
  | zero =>
    intro lo n hn hlo hhi
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    exact ⟨le_rfl, le_rfl, hlo, hhi⟩
  | succ d ih =>
    intro lo n hn hlo hhi
    by_cases hn0 : n = 0
    · subst hn0
      simp only [exitSearch, ite_true, run]
      exact ⟨le_rfl, le_rfl, hlo, hhi⟩
    · have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; omega
      simp only [exitSearch, hn0, ite_false, run]
      by_cases hm : inA (lo + (n + 1) / 2) x = true ∧ inB (lo + (n + 1) / 2) y = true
      · have hab : (inA (lo + (n + 1) / 2) x && inB (lo + (n + 1) / 2) y) = true := by
          simp [hm.1, hm.2]
        rw [ite_eq_left hab]
        have hhi' : ¬(inA (lo + (n + 1) / 2 + n / 2 + 1) x = true ∧
            inB (lo + (n + 1) / 2 + n / 2 + 1) y = true) := by
          have : lo + (n + 1) / 2 + n / 2 + 1 = lo + n + 1 := by omega
          rw [this]
          exact hhi
        obtain ⟨h₁, h₂, h₃, h₄⟩ := ih (lo + (n + 1) / 2) (n / 2) (by omega) hm hhi'
        exact ⟨by omega, by omega, h₃, h₄⟩
      · have hab : ¬(inA (lo + (n + 1) / 2) x && inB (lo + (n + 1) / 2) y) = true := by
          simpa using hm
        rw [ite_eq_right hab]
        have hhi' : ¬(inA (lo + (n - 1) / 2 + 1) x = true ∧
            inB (lo + (n - 1) / 2 + 1) y = true) := by
          have : lo + (n - 1) / 2 + 1 = lo + (n + 1) / 2 := by omega
          rw [this]
          exact hm
        obtain ⟨h₁, h₂, h₃, h₄⟩ := ih lo ((n - 1) / 2) (by omega) hlo hhi'
        exact ⟨h₁, by omega, h₃, h₄⟩

/-- **The exit protocol.** Binary search over the `N` candidate exits `0, …, N - 1`, with
`Nat.clog 2 N` probes of two bits each. The output is the exit index. -/
def exitProtocol (inA : ℕ → X → Bool) (inB : ℕ → Y → Bool) (N : ℕ) : Protocol X Y ℕ :=
  exitSearch inA inB (Nat.clog 2 N) 0 (N - 1)

theorem depth_exitProtocol_le (inA : ℕ → X → Bool) (inB : ℕ → Y → Bool) (N : ℕ) :
    (exitProtocol inA inB N).depth ≤ 2 * Nat.clog 2 N :=
  depth_exitSearch_le inA inB _ _ _

/-- **Correctness of the exit protocol.** If `(x, y) ∈ S 0` and `(x, y) ∉ S N`, the output `j`
satisfies `j < N`, `(x, y) ∈ S j` and `(x, y) ∉ S (j + 1)`. -/
theorem exitProtocol_spec (inA : ℕ → X → Bool) (inB : ℕ → Y → Bool) (N : ℕ) {x : X} {y : Y}
    (h₀ : inA 0 x = true ∧ inB 0 y = true) (hN : ¬(inA N x = true ∧ inB N y = true)) :
    (exitProtocol inA inB N).run x y < N ∧
      (inA ((exitProtocol inA inB N).run x y) x = true ∧
        inB ((exitProtocol inA inB N).run x y) y = true) ∧
      ¬(inA ((exitProtocol inA inB N).run x y + 1) x = true ∧
        inB ((exitProtocol inA inB N).run x y + 1) y = true) := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hN h₀
  have hpow : N - 1 + 1 ≤ 2 ^ Nat.clog 2 N := by
    have := Nat.le_pow_clog Nat.one_lt_two N
    omega
  have hhi : ¬(inA (0 + (N - 1) + 1) x = true ∧ inB (0 + (N - 1) + 1) y = true) := by
    have : 0 + (N - 1) + 1 = N := by omega
    rw [this]
    exact hN
  obtain ⟨-, h₂, h₃, h₄⟩ := exitSearch_spec inA inB x y _ 0 (N - 1) hpow h₀ hhi
  exact ⟨by unfold exitProtocol; omega, h₃, h₄⟩

/-! ### Chains of set rectangles -/

open Classical in
/-- The exit protocol for the chain of rectangles `A t ×ˢ B t`: Alice tests `x ∈ A m` and Bob
tests `y ∈ B m` on the ambient input types. -/
noncomputable def chainExit (A : ℕ → Set X) (B : ℕ → Set Y) (N : ℕ) : Protocol X Y ℕ :=
  exitProtocol (fun t x => decide (x ∈ A t)) (fun t y => decide (y ∈ B t)) N

theorem depth_chainExit_le (A : ℕ → Set X) (B : ℕ → Set Y) (N : ℕ) :
    (chainExit A B N).depth ≤ 2 * Nat.clog 2 N :=
  depth_exitProtocol_le _ _ N

/-- **Locating an exit.** If `(x, y) ∈ A 0 ×ˢ B 0` and `A N ×ˢ B N` is empty, the output `j` of
`chainExit A B N` is an exit index of `(x, y)`: `j < N`, `(x, y) ∈ A j ×ˢ B j` and
`(x, y) ∉ A (j + 1) ×ˢ B (j + 1)`. -/
theorem chainExit_spec (A : ℕ → Set X) (B : ℕ → Set Y) {N : ℕ} (hN : A N ×ˢ B N = ∅) {x : X}
    {y : Y} (h₀ : (x, y) ∈ A 0 ×ˢ B 0) :
    (chainExit A B N).run x y < N ∧
      (x, y) ∈ A ((chainExit A B N).run x y) ×ˢ B ((chainExit A B N).run x y) ∧
      (x, y) ∉ A ((chainExit A B N).run x y + 1) ×ˢ B ((chainExit A B N).run x y + 1) := by
  classical
  have hN' : (x, y) ∉ A N ×ˢ B N := by rw [hN]; exact id
  have := exitProtocol_spec (fun t x => decide (x ∈ A t)) (fun t y => decide (y ∈ B t)) N
    (x := x) (y := y) (by simpa [Set.mem_prod] using h₀) (by simpa [Set.mem_prod] using hN')
  simpa [chainExit, Set.mem_prod] using this

/-- In a nested chain, an input has at most one exit index. -/
theorem exitIndex_unique (A : ℕ → Set X) (B : ℕ → Set Y)
    (hnest : ∀ i j, i ≤ j → A j ×ˢ B j ⊆ A i ×ˢ B i) {p : X × Y} {i j : ℕ}
    (hi : p ∈ A i ×ˢ B i \ A (i + 1) ×ˢ B (i + 1))
    (hj : p ∈ A j ×ˢ B j \ A (j + 1) ×ˢ B (j + 1)) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hi.2 (hnest (i + 1) j h hj.1)
  · exact hj.2 (hnest (j + 1) i h hi.1)

/-- **The output is the exit.** For a nested chain with `A N ×ˢ B N` empty and an input of
`A 0 ×ˢ B 0`, `chainExit` outputs the unique index `j` with
`(x, y) ∈ A j ×ˢ B j \ A (j + 1) ×ˢ B (j + 1)`. -/
theorem chainExit_eq_of_antitone (A : ℕ → Set X) (B : ℕ → Set Y)
    (hnest : ∀ i j, i ≤ j → A j ×ˢ B j ⊆ A i ×ˢ B i) {N : ℕ} (hN : A N ×ˢ B N = ∅) {x : X}
    {y : Y} (h₀ : (x, y) ∈ A 0 ×ˢ B 0) {j : ℕ}
    (hj : (x, y) ∈ A j ×ˢ B j \ A (j + 1) ×ˢ B (j + 1)) : (chainExit A B N).run x y = j := by
  obtain ⟨-, h₁, h₂⟩ := chainExit_spec A B hN h₀
  exact exitIndex_unique A B hnest ⟨h₁, h₂⟩ hj

/-- **Composing with the exit subprotocols.** Run `chainExit A B N`, then the protocol `k j`
chosen by its output `j`. On an input of `A 0 ×ˢ B 0` (with `A N ×ˢ B N` empty) the result is
the output of `k j` for an exit index `j < N` of the input. -/
theorem run_chainExit_bind (A : ℕ → Set X) (B : ℕ → Set Y) {N : ℕ} (hN : A N ×ˢ B N = ∅)
    (k : ℕ → Protocol X Y O) {x : X} {y : Y} (h₀ : (x, y) ∈ A 0 ×ˢ B 0) :
    ∃ j < N, (x, y) ∈ A j ×ˢ B j \ A (j + 1) ×ˢ B (j + 1) ∧
      ((chainExit A B N).bind k).run x y = (k j).run x y := by
  obtain ⟨h₁, h₂, h₃⟩ := chainExit_spec A B hN h₀
  exact ⟨_, h₁, ⟨h₂, h₃⟩, run_bind _ _ _ _⟩

end Protocol

open Protocol

variable {X : Type u} {Y : Type v}

/-- Strengthening the promise preserves protocols. -/
theorem HasProtocol.restrict_mono {P : Problem X Y} {D D' : Set (X × Y)} (hD : D' ⊆ D) {c : ℕ}
    (h : HasProtocol (P.restrict D) c) : HasProtocol (P.restrict D') c := by
  obtain ⟨π, hd, hπ⟩ := h
  exact ⟨π, hd, fun x y hv => hπ x y ⟨hv.1, hD hv.2⟩⟩

/-- **The nested-rectangle protocol.** Let `S t = A t ×ˢ B t` with `S N` empty. If for each
`t < N` the inputs that exit at `t` (those of `S t \ S (t + 1)`) can be solved by a protocol of
depth `d`, then all inputs of `S 0` can be solved at depth `2 * Nat.clog 2 N + d`: binary search
for the exit, then run the subprotocol of that exit. The local tests act on the ambient types and
correctness is only required on `S 0`. -/
theorem hasProtocol_restrict_of_exits (P : Problem X Y) (A : ℕ → Set X) (B : ℕ → Set Y)
    {N d : ℕ} (hN : A N ×ˢ B N = ∅)
    (h : ∀ t < N, HasProtocol (P.restrict (A t ×ˢ B t \ A (t + 1) ×ˢ B (t + 1))) d) :
    HasProtocol (P.restrict (A 0 ×ˢ B 0)) (2 * Nat.clog 2 N + d) := by
  classical
  have h' : ∀ t, ∃ π : Protocol X Y Bool, π.depth ≤ d ∧
      (t < N → π.Solves (P.restrict (A t ×ˢ B t \ A (t + 1) ×ˢ B (t + 1)))) := by
    intro t
    by_cases ht : t < N
    · obtain ⟨π, hd, hπ⟩ := h t ht
      exact ⟨π, hd, fun _ => hπ⟩
    · exact ⟨output false, Nat.zero_le _, fun h => absurd h ht⟩
  choose k hkd hk using h'
  refine ⟨(chainExit A B N).bind k, ?_, ?_⟩
  · exact (depth_bind_le _ _ hkd).trans (Nat.add_le_add_right (depth_chainExit_le A B N) d)
  · rintro x y ⟨hv, h₀⟩
    obtain ⟨j, hj, hexit, hrun⟩ := run_chainExit_bind A B hN k h₀
    rw [hrun]
    exact hk j hj x y ⟨hv, hexit⟩

end CommunicationComplexity
