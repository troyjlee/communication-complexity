import CommunicationComplexity.Rounds.IpPcWeakEvents
import CommunicationComplexity.Rounds.Reduction

/-!
# The weak lower bound for `IP∘PC` (Section 7.1; Stage 3 of `BOUNDED_ROUNDS_PLAN.md`)

`ipPcWeakLowerBound : IpPcWeakLowerBound`: every `r`-round public-coin protocol for
`IP∘PC_{n,r}` with error `ε < 1/2` costs at least `n log₂ n / (4r)`, for `n ≥ n₀(ε)` and
`1 ≤ r ≤ (log₂ n)/28`. Paper references are to `docs/nondeterministic.pdf`.

## The histories

* `LProtocol.roundPrefix_eq_of_le`: earlier round prefixes are functions of later ones.
* `ipPcHist π i = (U_0, …, U_{i−2}, M_{≤ i})`, the paper's `(Γ_{i−1}, M_i)` (`ipPcRevealed`
  and `roundPrefix`); `isRoundHistory_ipPcHist`.

## The lemmas

Write `E_i = CollisionGrowth (ipPcHist π) Φ i` with `Φ_i = weakThreshold n c i = i (c + 7n)/log₂ n`,
and `E'_i = MinEntropyLoss (ipPcHist π) (c + n) i`.

* `prob_minEntropyLoss_le` (Lemma 7.5): `Pr(E'_i) ≤ 2^{−n}`. Given the revealed inputs,
  `(A_i, B_i)` is uniform (`law_ipPcPi_condAt_revealed`, by symmetry), and the prefixes take at
  most `2^c` values (`card_image_ipPcHist_le`).
* `prob_collisionGrowth_le` (Lemma 7.6): `Pr(E_i ∧ ¬E_{i−1} ∧ ¬E'_i) ≤ 2^{−n / log₂ n}`.
* `final_advantage_le` (Lemma 7.7) on each history outside `E_{r−1} ∪ E'_r`, and
  `prob_correct_inter_good_le` averaged.
* `ipPc_correct_prob_le_weak`: the chained bound
  `Pr[correct] ≤ 1/2 + 2^{−n/4} + r (2^{−n} + 2^{−n / log₂ n})` when `Φ_r ≤ n/2`.
* `weak_tail_lt` and `ipPcWeakLowerBound`, with `a = 1/4`, `b = 1/28` and
  `n₀ = max 2 (⌈18225 / (1/2 − ε)²⌉ + 1)`.

## Departures from the plan

* Stage 2b's `collision_step` has `K₁ = 6` in place of `13`. So `Φ_i = i (c + 7n)/log₂ n` in
  place of `i (c + 14n)/log₂ n`, and `b = 1/28` in place of `1/56`.
* As in plan §2 item 5, `E'_i` uses the bound `c + n` in place of the paper's `L_i + n`.
-/

namespace CommunicationComplexity

namespace LProtocol

variable {X Y O : Type*}

/-- The `k`-round prefix is determined by the `(k + 1)`-round prefix. -/
theorem roundPrefixFrom_eq_of_succ_eq {x x' : X} {y y' : Y} :
    ∀ (π : LProtocol X Y O) (s : Bool) (k : ℕ),
      π.roundPrefixFrom s (k + 1) x y = π.roundPrefixFrom s (k + 1) x' y' →
        π.roundPrefixFrom s k x y = π.roundPrefixFrom s k x' y'
  | outA _, s, _, _ => by cases s <;> rfl
  | outB _, s, _, _ => by cases s <;> rfl
  | alice f next, false, k, h => by
      simp only [roundPrefixFrom, ite_eq_left (show 1 ≤ k + 1 by omega), List.cons.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp only [roundPrefixFrom, ite_eq_left (show 1 ≤ k by omega), List.cons.injEq]
        rw [← h₁] at h₂ ⊢
        exact ⟨rfl, roundPrefixFrom_eq_of_succ_eq _ false k h₂⟩
  | alice f next, true, k, h => by
      rcases Nat.lt_or_ge k 2 with hk | hk
      · simp only [roundPrefixFrom, ite_eq_right (show ¬2 ≤ k by omega)]
      · simp only [roundPrefixFrom, ite_eq_left (show 2 ≤ k + 1 by omega), Nat.add_sub_cancel,
          List.cons.injEq] at h
        obtain ⟨h₁, h₂⟩ := h
        simp only [roundPrefixFrom, ite_eq_left hk, List.cons.injEq]
        rw [← h₁] at h₂ ⊢
        refine ⟨rfl, roundPrefixFrom_eq_of_succ_eq _ false (k - 1) ?_⟩
        rwa [Nat.sub_add_cancel (by omega)]
  | bob g next, true, k, h => by
      simp only [roundPrefixFrom, ite_eq_left (show 1 ≤ k + 1 by omega), List.cons.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp only [roundPrefixFrom, ite_eq_left (show 1 ≤ k by omega), List.cons.injEq]
        rw [← h₁] at h₂ ⊢
        exact ⟨rfl, roundPrefixFrom_eq_of_succ_eq _ true k h₂⟩
  | bob g next, false, k, h => by
      rcases Nat.lt_or_ge k 2 with hk | hk
      · simp only [roundPrefixFrom, ite_eq_right (show ¬2 ≤ k by omega)]
      · simp only [roundPrefixFrom, ite_eq_left (show 2 ≤ k + 1 by omega), Nat.add_sub_cancel,
          List.cons.injEq] at h
        obtain ⟨h₁, h₂⟩ := h
        simp only [roundPrefixFrom, ite_eq_left hk, List.cons.injEq]
        rw [← h₁] at h₂ ⊢
        refine ⟨rfl, roundPrefixFrom_eq_of_succ_eq _ true (k - 1) ?_⟩
        rwa [Nat.sub_add_cancel (by omega)]

/-- **Earlier round prefixes are determined by later ones**: the `i`-round prefix is a function
of the `j`-round prefix for `i ≤ j` (Section 7.1: `Γ_{i−1}` is determined by `Γ_i`). -/
theorem roundPrefix_eq_of_le (π : LProtocol X Y O) {i j : ℕ} (hij : i ≤ j) {x x' : X}
    {y y' : Y} (h : π.roundPrefix j x y = π.roundPrefix j x' y') :
    π.roundPrefix i x y = π.roundPrefix i x' y' := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih (roundPrefixFrom_eq_of_succ_eq π false k h)

end LProtocol

namespace Rounds

open FinDist Finset Equiv

variable {n r : ℕ}

/-! ### The histories of Section 7.1 -/

/-- The type of the inputs `U_i`: `U_0 = (X, Y)` and `U_i = (A_i, B_i)` (`ipPcU`). -/
abbrev IpPcUType (n : ℕ) : Type :=
  ((Fin n → Bool) × (Fin n → Bool)) ⊕ (Perm (Fin n) × Perm (Fin n))

/-- Revealed inputs have decidable equality, so that conditional laws given them are available.
Instance search does not find this function-type instance unaided. -/
instance instDecidableEqRevealed : DecidableEq (Fin (r + 1) → Option (IpPcUType n)) :=
  Fintype.decidablePiFintype

/-- **The revealed inputs** of `Γ_{i−1}` (Section 7.1): `U_0, …, U_{i−2}`, that is `X, Y` and
`(A_j, B_j)` for `j < i − 1`; the entry `j` is `none` unless `j + 2 ≤ i`. -/
def ipPcRevealed (i : ℕ) (ω : IpPcΩ n r) : Fin (r + 1) → Option (IpPcUType n) :=
  fun j => if j.val + 2 ≤ i then some (ipPcU ω.1 ω.2 j) else none

/-- **The paper's `(Γ_{i−1}, M_i)`** (Section 7.1): the revealed inputs `U_0, …, U_{i−2}`
together with the messages of the first `i` rounds (`roundPrefix π i`). For `i = 1` nothing is
revealed (`Γ_0 = ∅`, footnote 18) and the history is the first message. -/
def ipPcHist (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ) (ω : IpPcΩ n r) :
    (Fin (r + 1) → Option (IpPcUType n)) × List Bool :=
  (ipPcRevealed i ω, π.roundPrefix i ω.1 ω.2)

theorem ipPcHist_eq (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ)
    (ω : IpPcΩ n r) : ipPcHist π i ω = (ipPcRevealed i ω, π.roundPrefix i ω.1 ω.2) :=
  rfl

theorem ipPcU_eq_of_ipPcRevealed_eq {i : ℕ} {ω ω' : IpPcΩ n r}
    (h : ipPcRevealed i ω = ipPcRevealed i ω') {j : ℕ} (hj : j + 2 ≤ i) (hjr : j ≤ r) :
    ipPcU ω.1 ω.2 j = ipPcU ω'.1 ω'.2 j := by
  have := congrFun h ⟨j, by omega⟩
  simp only [ipPcRevealed, ite_eq_left hj, Option.some.injEq] at this
  exact this

/-- Round `i + 1` is sent by the owner of `U_{i+1}`: inputs agreeing on its side and on the
`i`-round prefix have the same `(i + 1)`-round prefix. -/
theorem roundPrefix_succ_eq_of_sameSide (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool)
    {i : ℕ} {ω ω' : IpPcΩ n r} (hs : SameSide (ipPcOwner (i + 1)) ω ω')
    (h : π.roundPrefix i ω.1 ω.2 = π.roundPrefix i ω'.1 ω'.2) :
    π.roundPrefix (i + 1) ω.1 ω.2 = π.roundPrefix (i + 1) ω'.1 ω'.2 := by
  obtain ⟨a, b⟩ := ω
  obtain ⟨a', b'⟩ := ω'
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · have ho : ipPcOwner (i + 1) = false := ipPcOwner_eq_false_iff.2 (by omega)
    rw [ho] at hs
    change a = a' at hs
    subst hs
    exact π.roundPrefix_succ_eq_of_even hi h
  · have ho : ipPcOwner (i + 1) = true := ipPcOwner_eq_true_iff.2 (by omega)
    rw [ho] at hs
    change b = b' at hs
    subst hs
    exact π.roundPrefix_succ_eq_of_odd hi h

/-- **The histories `(Γ_{i−1}, M_i)` form a round history** (plan §2 items 2 and 5): `H_i`
determines `(Γ_{i−2}, W_{i−2}, Z_{i−2}, M_{i−1})`, and refines it by `U_{i−2}` and the round-`i`
messages, both of which belong to the sender of round `i`. -/
theorem isRoundHistory_ipPcHist (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) :
    IsRoundHistory (ipPcHist π) := by
  intro i hi hir
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  cases k with
  | zero =>
    refine ⟨fun _ _ _ => rfl, fun ω ω' hs _ => ?_⟩
    simp only [ipPcHist, Prod.mk.injEq]
    refine ⟨funext fun j => ?_, roundPrefix_succ_eq_of_sameSide π hs (by simp)⟩
    simp only [ipPcRevealed, ite_eq_right (show ¬(j.val + 2 ≤ 0 + 1) by omega)]
  | succ m =>
    refine ⟨fun ω ω' h => ?_, fun ω ω' hs h => ?_⟩
    · simp only [ipPcHist, Prod.mk.injEq] at h
      obtain ⟨hU, hM⟩ := h
      have hUj : ∀ j ≤ m, ipPcU ω.1 ω.2 j = ipPcU ω'.1 ω'.2 j := fun j hj =>
        ipPcU_eq_of_ipPcRevealed_eq hU (by omega) (by omega)
      simp only [histGamma_succ, ipPcHist, Option.some.injEq, Prod.mk.injEq, ipPcWZ]
      refine ⟨⟨funext fun j => ?_, π.roundPrefix_eq_of_le (by omega) hM⟩,
        ipPcW_congr hUj, ipPcZ_congr hUj⟩
      simp only [ipPcRevealed]
      by_cases hj : j.val + 2 ≤ m + 1
      · rw [ite_eq_left hj, ite_eq_left hj, ipPcU_eq_of_ipPcRevealed_eq hU (by omega) (by omega)]
      · rw [ite_eq_right hj, ite_eq_right hj]
    · simp only [histGamma_succ, ipPcHist, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨hU, hM⟩, -⟩ := h
      simp only [ipPcHist, Prod.mk.injEq]
      refine ⟨funext fun j => ?_, roundPrefix_succ_eq_of_sameSide π hs hM⟩
      simp only [ipPcRevealed]
      by_cases hj : j.val + 2 ≤ m + 1
      · have hj2 : j.val + 2 ≤ m + 1 + 1 := by omega
        rw [ite_eq_left hj2, ite_eq_left hj2, ipPcU_eq_of_ipPcRevealed_eq hU hj (by omega)]
      · by_cases hj' : j.val + 2 ≤ m + 1 + 1
        · have hjm : j.val = m := by omega
          have ho : ipPcOwner (m + 1 + 1) = ipPcOwner j.val := by
            rw [ipPcOwner_succ, ipPcOwner_succ, Bool.not_not, hjm]
          rw [ite_eq_left hj', ite_eq_left hj', ipPcU_eq_of_sameSide (ho ▸ hs)]
        · rw [ite_eq_right hj', ite_eq_right hj']

/-- `H_r` contains the whole transcript. -/
theorem refines_ipPcHist_roundPrefix (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ) :
    Refines (ipPcHist π i) fun ω => π.roundPrefix i ω.1 ω.2 := fun _ _ h => by
  simp only [ipPcHist, Prod.mk.injEq] at h
  exact h.2

/-! ### Lemma 7.5 -/

/-- Exchanging the values `z` and `z'` in the entry `k` of a tuple. -/
def tupleSwapAt {m : ℕ} {P : Type*} [DecidableEq P] (k : Fin m) (z z' : P) :
    (Fin m → P) ≃ (Fin m → P) :=
  Equiv.piCongrRight fun l => if l = k then Equiv.swap z z' else Equiv.refl P

theorem tupleSwapAt_apply_self {m : ℕ} {P : Type*} [DecidableEq P] (k : Fin m) (z z' : P)
    (f : Fin m → P) : tupleSwapAt k z z' f k = Equiv.swap z z' (f k) := by
  simp [tupleSwapAt]

theorem tupleSwapAt_apply_of_ne {m : ℕ} {P : Type*} [DecidableEq P] {k l : Fin m} (h : l ≠ k)
    (z z' : P) (f : Fin m → P) : tupleSwapAt k z z' f l = f l := by
  simp [tupleSwapAt, h]

/-- `(A_j, B_j)` only reads Alice's entry `(j − 1)/2` for odd `j`. -/
theorem ipPcPerms_eq_of_alice_eq {α α' : IpPcAlice n r} {β : IpPcBob n r} {j : ℕ}
    (k : Fin ((r + 1) / 2)) (h : ∀ l, l ≠ k → α l = α' l)
    (hj : j % 2 = 1 → (j - 1) / 2 ≠ k.val) : ipPcPerms α β j = ipPcPerms α' β j := by
  unfold ipPcPerms ipPcPair
  split_ifs with h1 h2
  · refine h _ (Fin.ne_of_val_ne ?_)
    dsimp only at h2 ⊢
    exact hj (by omega)
  · rfl
  · rfl

/-- `(A_j, B_j)` only reads Bob's entry `(j − 1)/2` for even `j`. -/
theorem ipPcPerms_eq_of_bob_eq {α : IpPcAlice n r} {β β' : IpPcBob n r} {j : ℕ}
    (k : Fin (r / 2)) (h : ∀ l, l ≠ k → β.2.2 l = β'.2.2 l)
    (hj : j % 2 = 0 → (j - 1) / 2 ≠ k.val) : ipPcPerms α β j = ipPcPerms α β' j := by
  unfold ipPcPerms ipPcPair
  split_ifs with h1 h2
  · rfl
  · refine h _ (Fin.ne_of_val_ne ?_)
    dsimp only at h2 ⊢
    exact hj (by omega)
  · rfl

/-- For odd `i`, `(A_i, B_i)` is Alice's entry `(i − 1)/2`. -/
theorem ipPcPerms_of_odd (α : IpPcAlice n r) (β : IpPcBob n r) {i : ℕ} (hpar : i % 2 = 1)
    (hi : 1 ≤ i) (hir : i ≤ r) : ipPcPerms α β i = α ⟨(i - 1) / 2, by omega⟩ := by
  unfold ipPcPerms
  rw [dite_eq_left (⟨hi, hir⟩ : 1 ≤ i ∧ i ≤ r)]
  unfold ipPcPair
  rw [dite_eq_left (show (i - 1) % 2 = 0 by omega)]

/-- For even `i ≥ 2`, `(A_i, B_i)` is Bob's entry `(i − 1)/2`. -/
theorem ipPcPerms_of_even (α : IpPcAlice n r) (β : IpPcBob n r) {i : ℕ} (hpar : i % 2 = 0)
    (hi : 1 ≤ i) (hir : i ≤ r) : ipPcPerms α β i = β.2.2 ⟨(i - 1) / 2, by omega⟩ := by
  unfold ipPcPerms
  rw [dite_eq_left (⟨hi, hir⟩ : 1 ≤ i ∧ i ≤ r)]
  unfold ipPcPair
  rw [dite_eq_right (show ¬(i - 1) % 2 = 0 by omega)]

/-- **`(A_i, B_i)` is uniform given the revealed `U_0, …, U_{i−2}`** (Section 7.1, proof of
Lemma 7.5: "revealing `A_{<(i−1)}, B_{<(i−1)}` (and `X, Y` for `i > 1`) does not change the fact
that Alice's remaining input permutations ... are still independent and uniformly random"). Two
values of `(A_i, B_i)` are exchanged by swapping them in the owner's entry, which keeps every
other `U_j`. -/
theorem law_ipPcPi_condAt_revealed {i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r) (ω₀ : IpPcΩ n r)
    (p : Perm (Fin n) × Perm (Fin n)) :
    ((condAt (ipPcRevealed i) ω₀).law (ipPcPi i)).prob p = ((n.factorial : ℝ) ^ 2)⁻¹ := by
  rw [law_condAt_prob_eq_inv_card _ ω₀ p]
  · simp [Fintype.card_prod, Fintype.card_perm, sq]
  intro z z'
  rcases Nat.mod_two_eq_zero_or_one i with hpar | hpar
  · let k : Fin (r / 2) := ⟨(i - 1) / 2, by omega⟩
    let e : IpPcΩ n r ≃ IpPcΩ n r := Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (tupleSwapAt k z z')))
    have hperm : ∀ ω : IpPcΩ n r, ∀ j, j % 2 = 0 → (j - 1) / 2 ≠ k.val →
        ipPcPerms (e ω).1 (e ω).2 j = ipPcPerms ω.1 ω.2 j := fun ω j _ hj =>
      ipPcPerms_eq_of_bob_eq k (fun l hl => tupleSwapAt_apply_of_ne hl z z' _)
        fun _ => hj
    refine ⟨e, fun ω => funext fun l => ?_, fun ω => ?_⟩
    · simp only [ipPcRevealed]
      split_ifs with hl
      · congr 1
        rcases hl0 : l.val with _ | j
        · rfl
        · simp only [ipPcU]
          congr 1
          rcases Nat.mod_two_eq_zero_or_one (j + 1) with hj | hj
          · exact hperm ω _ hj (by simp only [k]; omega)
          · exact ipPcPerms_eq_of_bob_eq k
              (fun l' hl' => tupleSwapAt_apply_of_ne hl' z z' _) fun h => by omega
      · rfl
    · simp only [ipPcPi]
      rw [ipPcPerms_of_even _ _ hpar hi hir, ipPcPerms_of_even _ _ hpar hi hir]
      exact tupleSwapAt_apply_self k z z' _
  · let k : Fin ((r + 1) / 2) := ⟨(i - 1) / 2, by omega⟩
    let e : IpPcΩ n r ≃ IpPcΩ n r := Equiv.prodCongr (tupleSwapAt k z z') (Equiv.refl _)
    refine ⟨e, fun ω => funext fun l => ?_, fun ω => ?_⟩
    · simp only [ipPcRevealed]
      split_ifs with hl
      · congr 1
        rcases hl0 : l.val with _ | j
        · rfl
        · simp only [ipPcU]
          congr 1
          exact ipPcPerms_eq_of_alice_eq k (fun l' hl' => tupleSwapAt_apply_of_ne hl' z z' _)
            fun h => by simp only [k]; omega
      · rfl
    · simp only [ipPcPi]
      rw [ipPcPerms_of_odd _ _ hpar hi hir, ipPcPerms_of_odd _ _ hpar hi hir]
      exact tupleSwapAt_apply_self k z z' _

/-- The messages of the first `i` rounds take at most `2^c` values on each fiber of the revealed
inputs (Section 7.1, proof of Lemma 7.5: the messages subdivide the inputs into at most `2^{L_i}`
parts). -/
theorem card_image_ipPcHist_le (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) {c : ℕ}
    (hc : π.depth ≤ c) (i : ℕ) (ω₀ : IpPcΩ n r) :
    ((univ.filter fun ω => ipPcRevealed i ω = ipPcRevealed i ω₀).image (ipPcHist π i)).card ≤
      2 ^ c := by
  set s := univ.filter fun ω : IpPcΩ n r => ipPcRevealed i ω = ipPcRevealed i ω₀
  have h : s.image (ipPcHist π i) =
      (s.image fun ω => π.roundPrefix i ω.1 ω.2).image fun t => (ipPcRevealed i ω₀, t) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun ω hω => ?_
    simp only [Function.comp, ipPcHist, (Finset.mem_filter.1 hω).2]
  rw [h]
  exact Finset.card_image_le.trans
    ((π.card_image_roundPrefix_le i s).trans (Nat.pow_le_pow_right (by norm_num) hc))

/-- **Lemma 7.5** (`Pr(E'_i) ≤ 2^{−n}`). For a deterministic protocol of depth at most `c` and
`1 ≤ i ≤ r`, the probability that `D∞(A_i, B_i | γ_{i−1}, m_i) > c + n`, i.e. that some pair
`p` has `(n!)² · Pr(U_i = p | Γ_{i−1}, M_i) > 2^{c+n}`, is at most `2^{−n}`. The paper's
threshold `L_i + n` is replaced by `c + n` (`L_i ≤ c`), which only shrinks the event. -/
theorem prob_minEntropyLoss_le (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) {c : ℕ}
    (hc : π.depth ≤ c) {i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r) :
    (unif (IpPcΩ n r)).eventMass
        {ω | MinEntropyLoss (ipPcHist π) (fun _ => (c : ℝ) + n) i ω} ≤ ((2 : ℝ) ^ n)⁻¹ := by
  have hset : {ω | MinEntropyLoss (ipPcHist π) (fun _ => (c : ℝ) + n) i ω} =
      {ω | ∃ p, ((2 ^ c : ℕ) : ℝ) * (2 : ℝ) ^ n <
        (n.factorial : ℝ) ^ 2 * ((condAt (ipPcHist π i) ω).law (ipPcPi i)).prob p} := by
    ext ω
    simp only [Set.mem_ofPred_eq, MinEntropyLoss, permLaw]
    rw [Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_natCast]
    push_cast
    rfl
  rw [hset]
  exact eventMass_condAt_large_le (ipPcRevealed i) (ipPcHist π i) (ipPcPi i)
    (fun ω ω' h => congrArg Prod.fst h) (card_image_ipPcHist_le π hc i) (by positivity)
    (fun ω₀ p => by rw [law_ipPcPi_condAt_revealed hi hir]; field_simp; rfl) (by positivity)

/-! ### Lemmas 7.6 and 7.7 with the thresholds of Section 7.1 -/

/-- **The thresholds of Section 7.1**: `Φ_i = i (c + 7n) / log₂ n`, in place of the paper's
`∑_{j ≤ i} (L_j + K n) / log n` (plan §2 item 5; `L_j ≤ c`). Each round adds `(d + 6n)/log₂ n`
with `d = c + n` (`collision_step`, `K₁ = 6`). `Φ_0 = 0`. -/
noncomputable def weakThreshold (n c i : ℕ) : ℝ :=
  i * ((c : ℝ) + 7 * n) / Real.logb 2 n

theorem weakThreshold_eq (n c i : ℕ) :
    weakThreshold n c i = i * ((c : ℝ) + 7 * n) / Real.logb 2 n :=
  rfl

@[simp] theorem weakThreshold_zero (n c : ℕ) : weakThreshold n c 0 = 0 := by
  simp [weakThreshold]

/-- `Φ_i = Φ_{i−1} + (c + n + 6n)/log₂ n`. -/
theorem weakThreshold_step (n c : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    weakThreshold n c (i - 1) + (((c : ℝ) + n) + 6 * n) / Real.logb 2 n = weakThreshold n c i := by
  rw [weakThreshold, weakThreshold, Nat.cast_sub hi, ← add_div]
  congr 1
  push_cast
  ring

/-- **`E_0` never happens** (Section 7.1, `E_0 = ∅`). -/
theorem not_collisionGrowth_zero (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (c : ℕ)
    (ω : IpPcΩ n r) : ¬CollisionGrowth (ipPcHist π) (fun j _ => weakThreshold n c j) 0 ω := by
  simp [CollisionGrowth, collisionAt_zero]

/-- **Lemma 7.6** (`Pr(E_i | ¬E_{i−1}, ¬E'_i) ≤ 2^{−n / log n}`, multiplied out): for
`1 ≤ i ≤ r`, `Pr(E_i ∧ ¬E_{i−1} ∧ ¬E'_i) ≤ 2^{−n / log₂ n}`, where `E_i` is
`D₂(W_i, Z_i | γ_{i−1}, w_{i−1}, z_{i−1}, m_i) > Φ_i` with `Φ_i = weakThreshold n c i`, and `E'_i`
is `D∞(A_i, B_i | γ_{i−1}, m_i) > c + n`. For `i = 1`, `E_0 = ∅` and `(W_0, Z_0) = (X, Y)` is
uniform given `M_1`. -/
theorem prob_collisionGrowth_le (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (c : ℕ)
    (hn : 2 ≤ n) {i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r) :
    (unif (IpPcΩ n r)).eventMass
        ({ω | CollisionGrowth (ipPcHist π) (fun j _ => weakThreshold n c j) i ω} ∩
          {ω | ¬CollisionGrowth (ipPcHist π) (fun j _ => weakThreshold n c j) (i - 1) ω} ∩
          {ω | ¬MinEntropyLoss (ipPcHist π) (fun _ => (c : ℝ) + n) i ω}) ≤
      (2 : ℝ) ^ (-(n : ℝ) / Real.logb 2 n) :=
  (isRoundHistory_ipPcHist π).prob_collisionGrowth_le hn hi hir
    (fun _ _ _ => ⟨rfl, rfl, rfl⟩) fun _ => (weakThreshold_step n c hi).le

/-- **Lemma 7.7** (`Pr(O = ⟨W_r, Z_r⟩ | ¬E_{r−1}, ¬E'_r) ≤ 1/2 + 2^{−Ω(n)}`), on each history: for
every value `h = (γ_{r−1}, m_r)` of `H_r` (the full transcript and `U_0, …, U_{r−2}`) outside
`E_{r−1} ∪ E'_r`, the protocol is correct with conditional probability at most
`1/2 + 2^{(−n + Φ_r)/2} / 2`. The output is the receiver of round `r`'s, who holds
`U_{r−1}`. -/
theorem final_advantage_le (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool)
    (hπ : π.IsRoundProtocol r) (c : ℕ) (hn : 2 ≤ n) (hr : 1 ≤ r) (ω₀ : IpPcΩ n r)
    (h1 : ¬CollisionGrowth (ipPcHist π) (fun j _ => weakThreshold n c j) (r - 1) ω₀)
    (h2 : ¬MinEntropyLoss (ipPcHist π) (fun _ => (c : ℝ) + n) r ω₀) :
    (condAt (ipPcHist π r) ω₀).eventMass {ω | π.run ω.1 ω.2 = (ipPC n r).value ω.1 ω.2} ≤
      1 / 2 + (2 : ℝ) ^ ((-(n : ℝ) + weakThreshold n c r) / 2) / 2 := by
  simp only [CollisionGrowth, MinEntropyLoss, not_lt, not_exists] at h1 h2
  refine ((isRoundHistory_ipPcHist π).condAt_correct_le hn hr hπ
    (refines_ipPcHist_roundPrefix π r) ω₀ h1 h2).trans ?_
  have hL : 0 < Real.logb 2 n := by linarith [one_le_logb_two hn]
  have hexp : (-(n : ℝ) + weakThreshold n c (r - 1) + ((c : ℝ) + n + 2 * n) / Real.logb 2 n) / 2
      ≤ (-(n : ℝ) + weakThreshold n c r) / 2 := by
    rw [← weakThreshold_step n c hr]
    have : ((c : ℝ) + n + 2 * n) / Real.logb 2 n ≤ ((c : ℝ) + n + 6 * n) / Real.logb 2 n := by
      gcongr
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  have := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
  linarith

/-- `¬E_{r−1} ∧ ¬E'_r` is a union of fibers of `H_r`. -/
theorem good_of_ipPcHist_eq (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (c : ℕ)
    (hr : 1 ≤ r) {ω ω' : IpPcΩ n r} (h : ipPcHist π r ω = ipPcHist π r ω')
    (hω : ω ∈ {ω | ¬CollisionGrowth (ipPcHist π) (fun j _ => weakThreshold n c j) (r - 1) ω} ∩
      {ω | ¬MinEntropyLoss (ipPcHist π) (fun _ => (c : ℝ) + n) r ω}) :
    ω' ∈ {ω | ¬CollisionGrowth (ipPcHist π) (fun j _ => weakThreshold n c j) (r - 1) ω} ∩
      {ω | ¬MinEntropyLoss (ipPcHist π) (fun _ => (c : ℝ) + n) r ω} := by
  obtain ⟨h1, h2⟩ := hω
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, CollisionGrowth] at h1 ⊢
    rwa [← collisionAt_congr ((isRoundHistory_ipPcHist π).refines hr le_rfl ω ω' h)]
  · simp only [Set.mem_ofPred_eq, MinEntropyLoss] at h2 ⊢
    rwa [← permLaw_congr h]

/-- **Lemma 7.7, averaged** (the paper's statement, multiplied out):
`Pr(O = ⟨W_r, Z_r⟩ ∧ ¬E_{r−1} ∧ ¬E'_r) ≤ (1/2 + 2^{(−n + Φ_r)/2}/2) · Pr(¬E_{r−1} ∧ ¬E'_r)`. -/
theorem prob_correct_inter_good_le (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool)
    (hπ : π.IsRoundProtocol r) (c : ℕ) (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (unif (IpPcΩ n r)).eventMass ({ω | π.run ω.1 ω.2 = (ipPC n r).value ω.1 ω.2} ∩
        ({ω | ¬CollisionGrowth (ipPcHist π) (fun j _ => weakThreshold n c j) (r - 1) ω} ∩
          {ω | ¬MinEntropyLoss (ipPcHist π) (fun _ => (c : ℝ) + n) r ω})) ≤
      (1 / 2 + (2 : ℝ) ^ ((-(n : ℝ) + weakThreshold n c r) / 2) / 2) *
        (unif (IpPcΩ n r)).eventMass
          ({ω | ¬CollisionGrowth (ipPcHist π) (fun j _ => weakThreshold n c j) (r - 1) ω} ∩
            {ω | ¬MinEntropyLoss (ipPcHist π) (fun _ => (c : ℝ) + n) r ω}) :=
  eventMass_inter_le_mul_of_condAt (ipPcHist π r) (fun _ _ h hω => good_of_ipPcHist_eq π c hr h hω)
    fun ω₀ hω₀ => final_advantage_le π hπ c hn hr ω₀ hω₀.1 hω₀.2

/-! ### The chained bound -/

/-- **The success probability of Section 7.1** (the chaining at the end of Section 7.1). A
deterministic `r`-round protocol for `IP∘PC_{n,r}` of depth at most `c` with
`Φ_r = r (c + 7n)/log₂ n ≤ n/2` is correct on a uniformly random input with probability at most
`1/2 + 2^{−n/4} + r (2^{−n} + 2^{−n / log₂ n})`: Lemmas 7.5–7.7 and
`Pr(E_i) ≤ Pr(E'_i) + Pr(E_{i−1}) + Pr(E_i ∧ ¬E_{i−1} ∧ ¬E'_i)`, with `E_0 = ∅`. -/
theorem ipPc_correct_prob_le_weak (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool)
    (hπ : π.IsRoundProtocol r) {c : ℕ} (hc : π.depth ≤ c) (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hΦ : weakThreshold n c r ≤ n / 2) :
    (unif (IpPcΩ n r)).eventMass {ω | π.run ω.1 ω.2 = (ipPC n r).value ω.1 ω.2} ≤
      1 / 2 + (2 : ℝ) ^ (-(n : ℝ) / 4) +
        r * (((2 : ℝ) ^ n)⁻¹ + (2 : ℝ) ^ (-(n : ℝ) / Real.logb 2 n)) := by
  set μ := unif (IpPcΩ n r)
  set E : ℕ → Set (IpPcΩ n r) :=
    fun i => {ω | CollisionGrowth (ipPcHist π) (fun j _ => weakThreshold n c j) i ω}
  set E' : ℕ → Set (IpPcΩ n r) :=
    fun i => {ω | MinEntropyLoss (ipPcHist π) (fun _ => (c : ℝ) + n) i ω}
  set C := {ω : IpPcΩ n r | π.run ω.1 ω.2 = (ipPC n r).value ω.1 ω.2}
  set a : ℝ := ((2 : ℝ) ^ n)⁻¹
  set b : ℝ := (2 : ℝ) ^ (-(n : ℝ) / Real.logb 2 n)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hCG : μ.eventMass (C ∩ ((E (r - 1))ᶜ ∩ (E' r)ᶜ)) ≤
      1 / 2 + (2 : ℝ) ^ (-(n : ℝ) / 4) / 2 := by
    refine eventMass_inter_le_of_condAt (ipPcHist π r) (by positivity)
      (fun _ _ h hω => good_of_ipPcHist_eq π c hr h hω) fun ω₀ hω₀ => ?_
    refine (final_advantage_le π hπ c hn hr ω₀ hω₀.1 hω₀.2).trans ?_
    have hexp : (-(n : ℝ) + weakThreshold n c r) / 2 ≤ -(n : ℝ) / 4 := by linarith
    have := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    linarith
  have hE : μ.eventMass (E (r - 1)) ≤ ((r : ℝ) - 1) * (a + b) := by
    have h0 : μ.eventMass (E 0) = 0 := by
      have : E 0 = ∅ := Set.eq_empty_of_forall_notMem fun ω => not_collisionGrowth_zero π c ω
      rw [this, eventMass_empty]
    have hch := eventMass_le_of_chain μ E E' h0 (r - 1) fun i hi hir =>
      prob_collisionGrowth_le π c hn hi (by omega)
    have hsum : ∑ i ∈ Finset.range (r - 1), μ.eventMass (E' (i + 1)) ≤ ((r - 1 : ℕ) : ℝ) * a :=
      calc ∑ i ∈ Finset.range (r - 1), μ.eventMass (E' (i + 1))
          ≤ ∑ _i ∈ Finset.range (r - 1), a := Finset.sum_le_sum fun i hi =>
            prob_minEntropyLoss_le π hc (by omega) (by rw [Finset.mem_range] at hi; omega)
        _ = ((r - 1 : ℕ) : ℝ) * a := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hr' : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
    rw [hr'] at hsum hch
    linarith
  have hE' : μ.eventMass (E' r) ≤ a := prob_minEntropyLoss_le π hc hr le_rfl
  have hsub : C ⊆ (C ∩ ((E (r - 1))ᶜ ∩ (E' r)ᶜ)) ∪ E (r - 1) ∪ E' r := by
    intro ω hω
    by_cases h1 : ω ∈ E (r - 1)
    · exact Or.inl (Or.inr h1)
    by_cases h2 : ω ∈ E' r
    · exact Or.inr h2
    exact Or.inl (Or.inl ⟨hω, h1, h2⟩)
  have hmono := μ.eventMass_mono hsub
  have hu1 := μ.eventMass_union_le ((C ∩ ((E (r - 1))ᶜ ∩ (E' r)ᶜ)) ∪ E (r - 1)) (E' r)
  have hu2 := μ.eventMass_union_le (C ∩ ((E (r - 1))ᶜ ∩ (E' r)ᶜ)) (E (r - 1))
  have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / 4) := by positivity
  have hra : ((r : ℝ) - 1) * (a + b) + a ≤ r * (a + b) := by nlinarith
  linarith

/-! ### Constants and the weak lower bound -/

/-- `2^y ≥ y²/5` for `y ≥ 0`, from `exp x ≥ 1 + x + x²/2` and `log 2 > 0.69`. -/
theorem sq_div_five_le_two_rpow {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / 5 ≤ (2 : ℝ) ^ y := by
  rw [Real.rpow_def_of_pos two_pos]
  have hl := Real.log_two_gt_d9
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hl2 : (2 / 5 : ℝ) ≤ Real.log 2 ^ 2 := by nlinarith
  have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg hl0 hy)
  nlinarith [mul_le_mul_of_nonneg_right hl2 (sq_nonneg y), mul_nonneg hl0 hy]

/-- **The tail of the chained bound is small** (end of Section 7.1, `= 1/2 + o(1)`): for
`n > 18225/δ²`, `n ≥ 2` and `1 ≤ r ≤ (log₂ n)/28`,
`2^{−n/4} + r (2^{−n} + 2^{−n / log₂ n}) < δ`. With `y = n / log₂ n`: the left side is at most
`log₂ n · 2^{−y} ≤ 5 (log₂ n)³ / n² ≤ 45 log₂ n / n`, using `2^y ≥ y²/5` and
`(log₂ n)² ≤ 9n`. -/
theorem weak_tail_lt {δ : ℝ} (hδ : 0 < δ) {n r : ℕ} (hn : 2 ≤ n) (hn₀ : 18225 / δ ^ 2 < n)
    (hr : 1 ≤ r) (hrL : (r : ℝ) ≤ 1 / 28 * Real.logb 2 n) :
    (2 : ℝ) ^ (-(n : ℝ) / 4) + r * (((2 : ℝ) ^ n)⁻¹ + (2 : ℝ) ^ (-(n : ℝ) / Real.logb 2 n)) <
      δ := by
  set L := Real.logb 2 n with hLdef
  have hL1 : 1 ≤ L := one_le_logb_two hn
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hL28 : 28 ≤ L := by linarith
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hLsq : L ^ 2 ≤ 9 * n := by
    have h3 := logb_two_le_three_mul_sqrt hn0
    have hs := Real.sq_sqrt hn0.le
    have hL0 : 0 ≤ L := by linarith
    nlinarith
  set y := (n : ℝ) / L with hy
  have hy0 : 0 < y := div_pos hn0 (by linarith)
  have h2y : (2 : ℝ) ^ (-y) ≤ 5 * L ^ 2 / (n : ℝ) ^ 2 := by
    rw [Real.rpow_neg two_pos.le]
    have hq := sq_div_five_le_two_rpow hy0.le
    have hpos : 0 < y ^ 2 / 5 := by positivity
    calc ((2 : ℝ) ^ y)⁻¹ ≤ (y ^ 2 / 5)⁻¹ := inv_anti₀ hpos hq
      _ = 5 * L ^ 2 / (n : ℝ) ^ 2 := by rw [hy]; field_simp
  have ha1 : (2 : ℝ) ^ (-(n : ℝ) / 4) ≤ (2 : ℝ) ^ (-y) := by
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    rw [hy, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hn0.le (by norm_num) (by linarith)
  have ha2 : ((2 : ℝ) ^ n)⁻¹ ≤ (2 : ℝ) ^ (-y) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    rw [hy, neg_le_neg_iff]
    exact div_le_self hn0.le hL1
  have ha3 : (2 : ℝ) ^ (-(n : ℝ) / L) = (2 : ℝ) ^ (-y) := by rw [hy, neg_div]
  have hT : (2 : ℝ) ^ (-(n : ℝ) / 4) + r * (((2 : ℝ) ^ n)⁻¹ + (2 : ℝ) ^ (-(n : ℝ) / L)) ≤
      L * (2 : ℝ) ^ (-y) := by
    rw [ha3]
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-y) := by positivity
    nlinarith
  have h45 : L * (2 : ℝ) ^ (-y) ≤ 45 * L / n := by
    calc L * (2 : ℝ) ^ (-y) ≤ L * (5 * L ^ 2 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h2y (by linarith)
      _ = 5 * L * L ^ 2 / (n : ℝ) ^ 2 := by ring
      _ ≤ 5 * L * (9 * n) / (n : ℝ) ^ 2 := by gcongr
      _ = 45 * L / n := by field_simp; ring
  have hsq : (45 * L / n) ^ 2 < δ ^ 2 := by
    have hδ2 : 0 < δ ^ 2 := by positivity
    have h1 : 18225 / (n : ℝ) < δ ^ 2 := by
      rw [div_lt_iff₀ hn0]
      rw [div_lt_iff₀ hδ2] at hn₀
      linarith
    calc (45 * L / n) ^ 2 = 2025 * L ^ 2 / (n : ℝ) ^ 2 := by ring
      _ ≤ 2025 * (9 * n) / (n : ℝ) ^ 2 := by gcongr
      _ = 18225 / n := by field_simp; ring
      _ < δ ^ 2 := h1
  have h45δ : 45 * L / n < δ := lt_of_pow_lt_pow_left₀ 2 hδ.le hsq
  linarith

/-- **The thresholds stay below `n/2`** (Section 7.1, `Φ_r = o(n)` for `L = o(n/r · log n)`):
if `c ≤ n log₂ n / (4r)` and `r ≤ (log₂ n)/28`, then `Φ_r = r (c + 7n)/log₂ n ≤ n/2`. -/
theorem weakThreshold_le_half {n r c : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hc : (c : ℝ) ≤ 1 / 4 * n * Real.logb 2 n / r) (hrL : (r : ℝ) ≤ 1 / 28 * Real.logb 2 n) :
    weakThreshold n c r ≤ n / 2 := by
  have hL : 0 < Real.logb 2 n := by linarith [one_le_logb_two hn]
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [weakThreshold, div_le_iff₀ hL]
  have h1 : (r : ℝ) * c ≤ n * Real.logb 2 n / 4 := by
    rw [le_div_iff₀ hr0] at hc
    linarith
  have h2 : (r : ℝ) * (7 * n) ≤ n * Real.logb 2 n / 4 := by
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  nlinarith

/-- **The weak lower bound of Section 7.1** (`IpPcWeakLowerBound`), with the explicit constants
`a = 1/4` and `b = 1/28` for every `ε < 1/2`, and `n₀ = max 2 (⌈18225 / (1/2 − ε)²⌉ + 1)`.
Coin fixing gives a deterministic protocol with error at most `ε` on uniform inputs, hence
success probability at least `1 − ε`. If `c < n log₂ n / (4r)` and `r ≤ (log₂ n)/28`, then
`Φ_r = r (c + 7n)/log₂ n < n/2`, and `ipPc_correct_prob_le_weak` and `weak_tail_lt` bound the
success probability by `1/2 + (1/2 − ε) = 1 − ε` strictly, a contradiction. -/
theorem ipPcWeakLowerBound : IpPcWeakLowerBound := by
  intro ε hε
  set δ : ℝ := 1 / 2 - ε with hδdef
  have hδ : 0 < δ := by linarith
  refine ⟨1 / 4, 1 / 28, by norm_num, by norm_num, max 2 (⌈18225 / δ ^ 2⌉₊ + 1), ?_⟩
  intro n hn r hr hrL c hP
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn₀ : 18225 / δ ^ 2 < n := by
    have h1 := Nat.le_ceil (18225 / δ ^ 2)
    have h2 : ((⌈18225 / δ ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast le_trans (le_max_right _ _) hn
    push_cast at h2
    linarith
  obtain ⟨π, hdepth, hround, herr⟩ :=
    hP.exists_det_avgErr_le (unif (IpPcΩ n r)) fun _ _ => Set.mem_univ _
  have hsplit : (unif (IpPcΩ n r)).eventMass {ω | π.run ω.1 ω.2 = (ipPC n r).value ω.1 ω.2} +
      ∑ p, (unif (IpPcΩ n r)).prob p * wrong (ipPC n r) (π.run p.1 p.2) p.1 p.2 = 1 := by
    classical
    rw [eventMass_eq_sum_ite, ← Finset.sum_add_distrib, ← (unif (IpPcΩ n r)).sum_eq_one]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : π.run p.1 p.2 = (ipPC n r).value p.1 p.2
    · simp [h, wrong]
    · simp [h, wrong]
  by_contra hlt
  push Not at hlt
  have hΦ := weakThreshold_le_half hn2 hr hlt.le hrL
  have hup := ipPc_correct_prob_le_weak π hround hdepth hn2 hr hΦ
  have htail := weak_tail_lt hδ hn2 hn₀ hr hrL
  linarith

end Rounds

end CommunicationComplexity
