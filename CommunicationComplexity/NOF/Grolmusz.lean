import CommunicationComplexity.NOF.Interfaces
import CommunicationComplexity.NOF.Protocol
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Grolmusz's protocol for generalized inner product

Stage 6 of `NOF_PLAN.md` (route in §2.5, design note in §1.4; [LS09] Lemma 9.1 and Remark 9.1,
after [Gro94]). `gipUpperBound : GipUpperBound`: for `k ≥ 2` players, `gip k n` has a
deterministic protocol of cost `(k − 1)(⌈n / (2^{k−1} − 1)⌉ + 1)`. Parities live in `ZMod 2`.
Helpers are in `CommunicationComplexity.NOF.Grolmusz`.

## The chain

The chain lemmas are stated for `m + 1` rows: row `0` and the rows `l.succ`, `l : Fin m`. Fix a
string `r : Fin m → Bool`, indexed by the rows `≥ 1`, and let `Z = {l | r l = false}`. For a
threshold `t`, `pat r t` is the column with `true` in row `0` and `r l || (t ≤ l)` in row
`l.succ`: it is `false` exactly on `S_t = {l ∈ Z | l < t}`. So `pat r 0` is all ones and, on the
rows `≥ 1`, `pat r m` is `r`. Player `i.succ` contributes, for a column `c`, the term
`chainTerm r i c`: `1` if `i ∈ Z` and `c` agrees with `pat r i` off row `i.succ`, else `0`. It
does not read row `i.succ`.

* `chainTerm_eq`: `chainTerm r i c = [c = pat r i] + [c = pat r (i + 1)]`. For `i ∈ Z` the two
  patterns differ exactly in row `i.succ`; for `i ∉ Z` they are equal and the sum is `0`.
* `sum_chainTerm` (one column): the sum over `i` telescopes to `[c = pat r 0] + [c = pat r m]`,
  that is, to `[c is all ones]` when `c` restricted to the rows `≥ 1` is not `r`.
* `sum_chainBit` (one block, [LS09] Lemma 9.1, parity case): if `r` is missing from the columns
  of a block `C`, the chain bits `chainBit C r i x = ∑_{j ∈ C} chainTerm r i (x · j)` sum to the
  number of all-ones columns of `C`, mod 2. For `i ∈ Z`, `chainBit C r i x` is the parity of the
  number of columns of `C` that agree with `pat r i` off row `i.succ` (`chainBit_eq_card`), and
  player `i.succ` can compute it (`chainBit_congr`).

## The protocol

The protocol is for `k = m + 2` players, written `m + 1 + 1`, so that the rows `≥ 1` are the
`l.succ` with `l : Fin (m + 1)` and the chain lemmas apply with `m + 1` in place of `m`.

* Blocks: `width m = 2^{m+1} − 1 ≥ 1` and `numBlocks m n = (n + 2^{m+1} − 2) / (2^{m+1} − 1)`,
  which is `⌈n / width m⌉`. Column `j` lies in block `j / width m < numBlocks m n` (`block`), and
  a block has at most `width m < 2^{m+1}` columns (`card_blockCols_le`).
* Player `0` sees the rows `≥ 1` and announces, for each block `β`, a string `missing y β` absent
  from the block (pigeonhole, `exists_missing`; a classical choice): `(m + 1) B` bits, where
  `B = numBlocks m n`.
* Player `i.succ` announces one bit: the sum over the blocks of its chain bits (`playerBit`).
* The output is the sum of these `m + 1` bits. Exchanging the two sums and applying
  `sum_chainBit` in each block gives the parity of the number of all-ones columns
  (`run_protocol`).

The cost is `(m + 1) B + (m + 1) = (k − 1)(B + 1)`, exactly the pinned count
(`depth_protocol_le`). The protocol is noncomputable (player `0`'s choice and
`NOFProtocol.sendVal`); the chain bits are computable.
-/
namespace CommunicationComplexity.NOF

open CommunicationComplexity Finset
open scoped BigOperators

namespace Grolmusz

/-! ### The chain in one block -/

section Chain

variable {m n : ℕ}

/-- `1` if `p` holds, else `0`, in `ZMod 2`. -/
def ind (p : Prop) [Decidable p] : ZMod 2 :=
  if p then 1 else 0

theorem ind_or {p q : Prop} [Decidable p] [Decidable q] (h : ¬ (p ∧ q)) :
    ind (p ∨ q) = ind p + ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all [ind]

/-- The pattern at threshold `t`: `true` in row `0`, and `r l || (t ≤ l)` in row `l.succ`. It is
`false` exactly on the rows `l.succ` with `r l = false` and `l < t`. -/
def pat (r : Fin m → Bool) (t : ℕ) : Fin (m + 1) → Bool :=
  Fin.cons true fun l => r l || decide (t ≤ (l : ℕ))

@[simp] theorem pat_zero_apply (r : Fin m → Bool) (t : ℕ) : pat r t 0 = true :=
  rfl

@[simp] theorem pat_succ_apply (r : Fin m → Bool) (t : ℕ) (l : Fin m) :
    pat r t l.succ = (r l || decide (t ≤ (l : ℕ))) :=
  Fin.cons_succ _ _ _

/-- At threshold `0` the pattern is the all-ones column. -/
theorem pat_zero (r : Fin m → Bool) : pat r 0 = fun _ => true := by
  funext l
  refine Fin.cases ?_ (fun l => ?_) l <;> simp

/-- At threshold `m`, on the rows `≥ 1`, the pattern is `r`. -/
theorem pat_last_succ (r : Fin m → Bool) (l : Fin m) : pat r m l.succ = r l := by
  simp [l.isLt]

/-- The patterns at thresholds `i` and `i + 1` agree off row `i.succ`. -/
theorem pat_succ_agree (r : Fin m → Bool) (i : Fin m) {l : Fin (m + 1)} (hl : l ≠ i.succ) :
    pat r (i + 1) l = pat r i l := by
  induction l using Fin.cases with
  | zero => simp
  | succ l =>
    have hli : (l : ℕ) ≠ i := fun h => hl (by rw [Fin.ext h])
    simp only [pat_succ_apply]
    congr 1
    exact decide_eq_decide.2 (by omega)

/-- If `r i = true`, the patterns at thresholds `i` and `i + 1` are equal. -/
theorem pat_succ_of_true (r : Fin m → Bool) {i : Fin m} (hi : r i = true) :
    pat r (i + 1) = pat r i := by
  funext l
  by_cases hl : l = i.succ
  · subst hl
    simp [hi]
  · exact pat_succ_agree r i hl

/-- Player `i.succ`'s term for a column `c`: `1` if `r i = false` and `c` agrees with
`pat r i` off row `i.succ`. -/
def chainTerm (r : Fin m → Bool) (i : Fin m) (c : Fin (m + 1) → Bool) : ZMod 2 :=
  ind (r i = false ∧ ∀ l, l ≠ i.succ → c l = pat r i l)

/-- **One link of the chain.** Player `i.succ`'s term is `[c = pat r i] + [c = pat r (i + 1)]`
mod 2. -/
theorem chainTerm_eq (r : Fin m → Bool) (i : Fin m) (c : Fin (m + 1) → Bool) :
    chainTerm r i c = ind (c = pat r i) + ind (c = pat r (i + 1)) := by
  cases hi : r i with
  | true =>
    rw [pat_succ_of_true r hi, CharTwo.add_self_eq_zero]
    simp [chainTerm, ind, hi]
  | false =>
    have hne : ¬ (c = pat r i ∧ c = pat r (i + 1)) := by
      rintro ⟨h₁, h₂⟩
      have := congrFun (h₁.symm.trans h₂) i.succ
      simp [hi] at this
    rw [← ind_or hne, chainTerm]
    congr 1
    refine propext ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨hi, fun l hl => ?_⟩⟩
    · cases hc : c i.succ with
      | true =>
        refine Or.inl (funext fun l => ?_)
        by_cases hl : l = i.succ
        · subst hl
          simp [hc]
        · exact h l hl
      | false =>
        refine Or.inr (funext fun l => ?_)
        by_cases hl : l = i.succ
        · subst hl
          simp [hc, hi]
        · rw [h l hl, pat_succ_agree r i hl]
    · rcases h with h | h
      · rw [h]
      · rw [h, pat_succ_agree r i hl]

/-- Telescoping mod 2: `∑_{i < m} (f i + f (i + 1)) = f 0 + f m`. -/
theorem sum_telescope (f : ℕ → ZMod 2) : ∀ m : ℕ, ∑ i : Fin m, (f i + f (i + 1)) = f 0 + f m
  | 0 => by simp [CharTwo.add_self_eq_zero]
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_telescope f m, add_assoc, ← add_assoc (f m), CharTwo.add_self_eq_zero, zero_add]

/-- **The chain for one column.** If the column `c`, restricted to the rows `≥ 1`, is not `r`,
the terms of the players sum to `1` exactly when `c` is all ones. -/
theorem sum_chainTerm (r : Fin m → Bool) (c : Fin (m + 1) → Bool)
    (hc : (fun l => c l.succ) ≠ r) : ∑ i, chainTerm r i c = ind (∀ l, c l = true) := by
  simp only [chainTerm_eq]
  rw [sum_telescope (fun t => ind (c = pat r t)) m, pat_zero]
  have hlast : ¬ c = pat r m := fun h => hc (funext fun l => by rw [h, pat_last_succ])
  have hall : (c = fun _ => true) ↔ ∀ l, c l = true := funext_iff
  simp only [ind, hlast, ite_false, add_zero, hall]

/-- Player `i.succ`'s chain bit for the block `C` with missing string `r`: the sum over the
columns of `C` of its terms. -/
def chainBit (C : Finset (Fin n)) (r : Fin m → Bool) (i : Fin m)
    (x : Fin (m + 1) → Fin n → Bool) : ZMod 2 :=
  ∑ j ∈ C, chainTerm r i fun l => x l j

/-- For `r i = false`, the chain bit is the parity of the number of columns of the block that
agree with `pat r i` off row `i.succ`; for `r i = true` it is `0`. -/
theorem chainBit_eq_card (C : Finset (Fin n)) (r : Fin m → Bool) (i : Fin m)
    (x : Fin (m + 1) → Fin n → Bool) :
    chainBit C r i x = if r i = false then
      ((C.filter fun j => ∀ l, l ≠ i.succ → x l j = pat r i l).card : ZMod 2) else 0 := by
  by_cases hi : r i = false <;> simp [chainBit, chainTerm, ind, hi]

/-- Player `i.succ` can compute its chain bit: it does not read row `i.succ`. -/
theorem chainBit_congr (C : Finset (Fin n)) (r : Fin m → Bool) (i : Fin m)
    {x y : Fin (m + 1) → Fin n → Bool} (h : ∀ l, l ≠ i.succ → x l = y l) :
    chainBit C r i x = chainBit C r i y := by
  refine sum_congr rfl fun j _ => ?_
  have : (∀ l, l ≠ i.succ → x l j = pat r i l) ↔ (∀ l, l ≠ i.succ → y l j = pat r i l) :=
    forall_congr' fun l => imp_congr_right fun hl => by rw [h l hl]
  simp only [chainTerm, ind, this]

/-- **The chain for one block** ([LS09] Lemma 9.1, parity case). If `r` is missing from the
columns of `C` (restricted to the rows `≥ 1`), the chain bits of the players `1, …, m` sum to the
number of all-ones columns of `C`, mod 2. -/
theorem sum_chainBit (C : Finset (Fin n)) (r : Fin m → Bool) (x : Fin (m + 1) → Fin n → Bool)
    (hr : ∀ j ∈ C, (fun l => x l.succ j) ≠ r) :
    ∑ i, chainBit C r i x = ((C.filter fun j => ∀ l, x l j = true).card : ZMod 2) := by
  simp only [chainBit]
  rw [sum_comm, sum_congr rfl fun j hj => sum_chainTerm r _ (hr j hj)]
  simp [ind]

end Chain

/-! ### Blocks -/

section Blocks

variable (m n : ℕ)

/-- The number of columns per block, `2^{m+1} − 1`. -/
def width : ℕ :=
  2 ^ (m + 1) - 1

/-- The number of blocks, `⌈n / (2^{m+1} − 1)⌉`, written as in `GipUpperBound`. -/
def numBlocks : ℕ :=
  (n + 2 ^ (m + 1) - 2) / (2 ^ (m + 1) - 1)

variable {m n}

theorem two_le_two_pow : 2 ≤ 2 ^ (m + 1) := by
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem width_pos : 0 < width m := by
  have := two_le_two_pow (m := m)
  unfold width
  omega

theorem width_lt : width m < 2 ^ (m + 1) := by
  have := two_le_two_pow (m := m)
  unfold width
  omega

theorem div_width_lt (j : Fin n) : (j : ℕ) / width m < numBlocks m n := by
  have h2 := two_le_two_pow (m := m)
  have hw := width_pos (m := m)
  rw [Nat.div_lt_iff_lt_mul hw]
  have hd := Nat.div_add_mod (n + 2 ^ (m + 1) - 2) (2 ^ (m + 1) - 1)
  have hmod := Nat.mod_lt (n + 2 ^ (m + 1) - 2) (show 0 < 2 ^ (m + 1) - 1 by omega)
  have hj := j.isLt
  unfold numBlocks width
  unfold width at hw
  rw [Nat.mul_comm] at hd
  omega

variable (m) in
/-- The block of column `j`: `j / width m`. -/
def block (j : Fin n) : Fin (numBlocks m n) :=
  ⟨(j : ℕ) / width m, div_width_lt j⟩

variable (m) in
/-- The columns of block `β`. -/
def blockCols (β : Fin (numBlocks m n)) : Finset (Fin n) :=
  univ.filter fun j => block m j = β

/-- A block has at most `width m` columns: `j ↦ j % width m` is injective on it. -/
theorem card_blockCols_le (β : Fin (numBlocks m n)) : (blockCols m β).card ≤ width m := by
  calc (blockCols m β).card ≤ (range (width m)).card := by
        refine card_le_card_of_injOn (fun j => (j : ℕ) % width m) (fun j _ => ?_) ?_
        · simpa using Nat.mod_lt _ width_pos
        · intro j hj j' hj' h
          simp only [blockCols, mem_coe, mem_filter, mem_univ, true_and, block,
            Fin.ext_iff] at hj hj'
          simp only at h
          have h1 := Nat.div_add_mod (j : ℕ) (width m)
          have h2 := Nat.div_add_mod (j' : ℕ) (width m)
          rw [hj, h] at h1
          rw [hj'] at h2
          exact Fin.ext (h1.symm.trans h2)
    _ = width m := card_range _

/-- **Pigeonhole.** Some string `r` of length `m + 1` is missing from the columns of block `β`,
restricted to the rows `≥ 1` (here the rows of `y`). -/
theorem exists_missing (y : Fin (m + 1) → Fin n → Bool) (β : Fin (numBlocks m n)) :
    ∃ r : Fin (m + 1) → Bool, ∀ j ∈ blockCols m β, (fun l => y l j) ≠ r := by
  have hcard : ((blockCols m β).image fun j l => y l j).card <
      (univ : Finset (Fin (m + 1) → Bool)).card := by
    calc _ ≤ (blockCols m β).card := card_image_le
      _ ≤ width m := card_blockCols_le β
      _ < 2 ^ (m + 1) := width_lt
      _ = _ := by simp
  obtain ⟨r, -, hr⟩ := exists_mem_notMem_of_card_lt_card hcard
  exact ⟨r, fun j hj h => hr (mem_image.2 ⟨j, hj, h⟩)⟩

/-- Player `0`'s choice of a missing string in block `β`, from the rows `y` it sees. -/
noncomputable def missing (y : Fin (m + 1) → Fin n → Bool) (β : Fin (numBlocks m n)) :
    Fin (m + 1) → Bool :=
  Classical.choose (exists_missing y β)

theorem missing_spec (y : Fin (m + 1) → Fin n → Bool) (β : Fin (numBlocks m n)) :
    ∀ j ∈ blockCols m β, (fun l => y l j) ≠ missing y β :=
  Classical.choose_spec (exists_missing y β)

end Blocks

/-! ### The protocol -/

section Protocol

variable {m n : ℕ}

/-- Player `i.succ`'s bit: the sum over the blocks of its chain bits, for the strings `R` that
player `0` announced. -/
def playerBit (R : Fin (numBlocks m n) → Fin (m + 1) → Bool) (i : Fin (m + 1))
    (x : Fin (m + 1 + 1) → Fin n → Bool) : ZMod 2 :=
  ∑ β, chainBit (blockCols m β) (R β) i x

/-- A bit as an element of `ZMod 2`. -/
def toZ (b : Bool) : ZMod 2 :=
  if b then 1 else 0

theorem toZ_decide (z : ZMod 2) : toZ (decide (z = 1)) = z := by
  revert z
  decide

theorem blind_playerBit (R : Fin (numBlocks m n) → Fin (m + 1) → Bool) (i : Fin (m + 1)) :
    Blind (X := fun _ : Fin (m + 1 + 1) => Fin n → Bool) i.succ
      fun x => decide (playerBit R i x = 1) := fun _ _ h =>
  congrArg (fun z => decide (z = 1))
    (sum_congr rfl fun β _ => chainBit_congr (blockCols m β) (R β) i h)

theorem blind_missing :
    Blind (X := fun _ : Fin (m + 1 + 1) => Fin n → Bool) 0
      fun x => missing (m := m) (n := n) fun l => x l.succ :=
  fun _ _ h => congrArg _ (funext fun l => h l.succ (Fin.succ_ne_zero l))

/-- Player `0`'s announcement as `B (m + 1)` bits. -/
def msgCode (m n : ℕ) :
    (Fin (numBlocks m n) → Fin (m + 1) → Bool) ↪ (Fin (numBlocks m n * (m + 1)) → Bool) :=
  ((Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl Bool))).toEmbedding

/-- The second round, after player `0` announced `R`: the players `1, …, m + 1` announce their
bits, and the output is their sum mod 2. -/
def secondRound (R : Fin (numBlocks m n) → Fin (m + 1) → Bool) :
    NOFProtocol (fun _ : Fin (m + 1 + 1) => Fin n → Bool) Bool :=
  (NOFProtocol.seqAll (m + 1) fun i =>
      NOFProtocol.speak i.succ (fun x => decide (playerBit R i x = 1)) (blind_playerBit R i)
        fun b => NOFProtocol.output b).map fun bs => decide (∑ i, toZ (bs i) = 1)

/-- **Grolmusz's protocol** for `gip (m + 2) n`. -/
noncomputable def protocol (m n : ℕ) :
    NOFProtocol (fun _ : Fin (m + 1 + 1) => Fin n → Bool) Bool :=
  NOFProtocol.sendVal 0 (msgCode m n) (fun x => missing fun l => x l.succ) blind_missing
    secondRound

theorem depth_secondRound_le (R : Fin (numBlocks m n) → Fin (m + 1) → Bool) :
    (secondRound R).depth ≤ m + 1 := by
  unfold secondRound
  rw [NOFProtocol.depth_map]
  simpa using NOFProtocol.depth_seqAll_le (m + 1) _ (d := 1) fun t => by simp

theorem depth_protocol_le : (protocol m n).depth ≤ (m + 1) * (numBlocks m n + 1) := by
  have := NOFProtocol.depth_sendVal_le 0 (msgCode m n) (fun x => missing fun l => x l.succ)
    blind_missing secondRound (d := m + 1) depth_secondRound_le
  calc (protocol m n).depth ≤ numBlocks m n * (m + 1) + (m + 1) := this
    _ = (m + 1) * (numBlocks m n + 1) := by ring

theorem run_secondRound (R : Fin (numBlocks m n) → Fin (m + 1) → Bool)
    (x : Fin (m + 1 + 1) → Fin n → Bool) :
    (secondRound R).run x = decide (∑ i, playerBit R i x = 1) := by
  simp [secondRound, toZ_decide]

/-- **Correctness.** The protocol outputs the parity of the number of all-ones columns. -/
theorem run_protocol (x : Fin (m + 1 + 1) → Fin n → Bool) :
    (protocol m n).run x = (gip (m + 1 + 1) n).value x := by
  rw [protocol, NOFProtocol.run_sendVal, run_secondRound, gip_value]
  set R := missing fun l => x l.succ
  have hblock : ∀ β, ∑ i, chainBit (blockCols m β) (R β) i x =
      (((blockCols m β).filter fun j => ∀ l, x l j = true).card : ZMod 2) := fun β =>
    sum_chainBit _ _ _ (missing_spec _ β)
  have hsum :
      ∑ i, playerBit R i x = ((univ.filter fun j => ∀ l, x l j = true).card : ZMod 2) := by
    simp only [playerBit]
    rw [sum_comm, sum_congr rfl fun β _ => hblock β]
    simp only [← sum_boole]
    exact sum_fiberwise univ (block m) _
  rw [hsum]
  exact decide_eq_decide.2 ZMod.natCast_eq_one_iff_odd

end Protocol

end Grolmusz

open Grolmusz

/-- **Grolmusz's protocol** ([Gro94]; [LS09] Lemma 9.1 and Remark 9.1): for `k ≥ 2` players,
generalized inner product has a deterministic protocol of cost
`(k − 1)(⌈n / (2^{k−1} − 1)⌉ + 1)`. -/
theorem gipUpperBound : GipUpperBound := by
  intro k n hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 + 1 := ⟨k - 2, by omega⟩
  have hk1 : m + 1 + 1 - 1 = m + 1 := rfl
  rw [hk1]
  exact ⟨protocol m n, depth_protocol_le, fun x _ => run_protocol x⟩

end CommunicationComplexity.NOF
