import CommunicationComplexity.NOF.Randomized
import CommunicationComplexity.NOF.DisjDet.Blocks

/-!
# The deterministic lower bound for disjointness

Stage 5 of `NOF_DISJ_DET_PLAN.md` (route §2.6): [RY15] Theorem 1, derived from the block
discrepancy bound `DisjBlockDiscBound` ([She12] Theorem 4.2, [RY15] Appendix B), which is taken
as a hypothesis here. Source: [RY15] A. Rao and A. Yehudayoff, *Simplified lower bounds on the
multiparty communication complexity of disjointness*, CCC 2015 (ECCC TR14-060, revision 1).

* `nofDisjDet_lowerBound_explicit_of`: for `k ≥ 2` and `n ≥ 1`, a deterministic protocol for
  `nofDisj k n` of cost `c` has `⌊n / ℓ⌋ + 1 ≤ c` with `ℓ = 16 (2^{k−1} − 1)²`.
* `nofDisjDet_lowerBound_of`: `NofDisjDetLowerBound`, that is `n / 4^{k+1} ≤ c`, since
  `ℓ < 4^{k+1}`.

## Layout (`Lower.block`, `Lower.valid`)

Let `p = k − 1 ≥ 1`, `ℓ = 16 (2^p − 1)²` (`Lower.blockLen`, at least `16`) and `m = ⌊n / ℓ⌋`.
In `U = Fin n`, block `t : Fin m` is `{tℓ, …, tℓ + ℓ − 1}` (`Lower.block`). The blocks are
pairwise disjoint (`Lower.pairwise_disjoint_block`) and have size `ℓ` (`Lower.card_block`); the
columns from `mℓ` on are padding. The default is `false` everywhere, so on a valid input a
padding column is never all ones (`Lower.exists_allOnes_iff`), and `V = Lower.valid p n ℓ m` has
`|V| = (ℓ (2^p − 1)^{ℓ−1} 2^ℓ)^m > 0` (`Lower.card_valid`, `Lower.card_valid_pos`).

## Relabeling (`Lower.relDisj`)

`nofDisj (p + 1) n` has players `Fin (p + 1)`; along `(finSuccEquiv p).symm` it becomes a
problem with players `Option (Fin p)`, whose inputs are `DisjDet.Inp p (Fin n)`
(`hasNOFProtocol_relabel_iff`), as in `NOF/Disjointness.lean`. Player `none` is the free player.

## The witness (`Lower.witness`)

`ψ = (−1)^m 1_V σ / |V|` with `σ = blockSign`.
* `Σ |ψ| = 1` (`Lower.sum_abs_witness`), since `|σ| = 1`.
* **The correlation** `δ = 2^{1−m}`, stated as `2 / 2^m` (`Lower.sum_witness_mul_sgn`), for
  `m ≥ 1`: on `V` the input is disjoint exactly when every block is disjoint, where `σ = (−1)^m`;
  these are a `2^{−m}` fraction of `V` (`card_validSet_allDisjoint`), and `Σ_V σ = 0`
  (`sum_validSet_blockSign`). This is `Lower.two_pow_mul_sum_blockSign_mul_sgn` for any
  pairwise disjoint blocks.
* **The mass bound** `|cylMass ψ C| ≤ 4^{−m}` on every cylinder intersection
  (`Lower.abs_cylMass_witness_le`), from `DisjBlockDiscBound` in squared form:
  `S² ℓ^m ≤ |V|² (2^p − 1)^{2m}` with `ℓ^m = 16^m (2^p − 1)^{2m}` gives `(4^m S)² ≤ |V|²`.

## The bound

`nofGeneralizedDiscrepancy` at error `0` gives `2 / 2^m ≤ 2^c / 4^m`, so `m + 1 ≤ c`
(`Lower.add_one_le`). For `m = 0` and `n ≥ 1`, a protocol of cost `0` is a leaf, so its output
is constant, while `nofDisj k n` is `true` at the all-`false` input and `false` at the all-`true`
input (`Lower.one_le_of_hasNOFProtocol`). Every division is by a quantity proved positive.

Helpers live in the namespace `DisjDet.Lower`.
-/

namespace CommunicationComplexity.NOF

open CommunicationComplexity Finset
open scoped BigOperators

namespace DisjDet.Lower

/-! ### The block layout -/

/-- **The block length** `ℓ = 16 (2^p − 1)²`, so that `(2^p − 1)² / ℓ = 1/16`. -/
def blockLen (p : ℕ) : ℕ := 16 * (2 ^ p - 1) ^ 2

/-- `ℓ` in `ℝ`; the subtraction is exact since `1 ≤ 2^p`. -/
theorem cast_blockLen (p : ℕ) : (blockLen p : ℝ) = 16 * ((2 : ℝ) ^ p - 1) ^ 2 := by
  rw [blockLen, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub Nat.one_le_two_pow]
  norm_num

/-- `2^p − 1 ≥ 1` for `p ≥ 1`. -/
theorem one_le_two_pow_sub_one {p : ℕ} (hp : 1 ≤ p) : 1 ≤ 2 ^ p - 1 := by
  have : 2 ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  omega

/-- `ℓ ≥ 16` for `p ≥ 1`; in particular every block is nonempty. -/
theorem sixteen_le_blockLen {p : ℕ} (hp : 1 ≤ p) : 16 ≤ blockLen p := by
  have h := one_le_two_pow_sub_one hp
  calc 16 = 16 * 1 ^ 2 := by norm_num
    _ ≤ 16 * (2 ^ p - 1) ^ 2 := by gcongr

/-- `ℓ < 4^{p+2}`, since `(2^p − 1)² < 4^p`. -/
theorem blockLen_lt (p : ℕ) : blockLen p < 4 ^ (p + 2) := by
  have h1 : 2 ^ p - 1 < 2 ^ p := Nat.sub_lt (Nat.two_pow_pos p) one_pos
  have h2 : (2 ^ p - 1) ^ 2 < (2 ^ p) ^ 2 := Nat.pow_lt_pow_left h1 two_ne_zero
  have h3 : (2 ^ p) ^ 2 * 16 = 4 ^ (p + 2) := by
    rw [← pow_mul, pow_add, mul_comm p 2, pow_mul]
    norm_num
  rw [blockLen, ← h3]
  omega

/-- **Block `t`** of length `ℓ` in `Fin n`: the elements `tℓ, …, tℓ + ℓ − 1`. -/
def block (n ℓ m : ℕ) (t : Fin m) : Finset (Fin n) :=
  univ.filter fun u => (t : ℕ) * ℓ ≤ u ∧ (u : ℕ) < t * ℓ + ℓ

/-- Membership in block `t`. -/
theorem mem_block {n ℓ m : ℕ} (t : Fin m) (u : Fin n) :
    u ∈ block n ℓ m t ↔ (t : ℕ) * ℓ ≤ u ∧ (u : ℕ) < t * ℓ + ℓ := by
  simp [block]

/-- The blocks are pairwise disjoint: `t < t'` gives `tℓ + ℓ ≤ t'ℓ`. -/
theorem pairwise_disjoint_block (n ℓ m : ℕ) :
    Pairwise fun t t' : Fin m => Disjoint (block n ℓ m t) (block n ℓ m t') := by
  have key : ∀ t t' : Fin m, (t : ℕ) < t' → ∀ u : Fin n, u ∈ block n ℓ m t →
      u ∉ block n ℓ m t' := by
    intro t t' h u hu hu'
    rw [mem_block] at hu hu'
    have := Nat.mul_le_mul_right ℓ (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    omega
  intro t t' hne
  rw [disjoint_left]
  intro u hu hu'
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · exact key t t' h u hu hu'
  · exact key t' t h u hu' hu

/-- Every block has `ℓ` elements when `mℓ ≤ n`. -/
theorem card_block {n ℓ m : ℕ} (h : m * ℓ ≤ n) (t : Fin m) : (block n ℓ m t).card = ℓ := by
  have ht : (t : ℕ) * ℓ + ℓ ≤ n := by
    have := Nat.mul_le_mul_right ℓ (Nat.succ_le_of_lt t.isLt)
    rw [Nat.succ_mul] at this
    omega
  have hmap : (block n ℓ m t).map Fin.valEmbedding = Ico ((t : ℕ) * ℓ) (t * ℓ + ℓ) := by
    ext a
    simp only [mem_map, mem_block, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro ha
      exact ⟨⟨a, by omega⟩, ha, rfl⟩
  rw [← card_map, hmap, Nat.card_Ico]
  omega

/-- The columns from `mℓ` on lie in no block. -/
theorem notMem_block_of_le {n ℓ m : ℕ} {u : Fin n} (hu : m * ℓ ≤ u) (t : Fin m) :
    u ∉ block n ℓ m t := by
  rw [mem_block]
  have := Nat.mul_le_mul_right ℓ (Nat.succ_le_of_lt t.isLt)
  rw [Nat.succ_mul] at this
  omega

/-- **The valid inputs** of the layout: `validSet` of the blocks with default `false`. -/
abbrev valid (p n ℓ m : ℕ) : Finset (Inp p (Fin n)) :=
  validSet (block n ℓ m) fun _ _ => false

/-- `|V| = (ℓ (2^p − 1)^{ℓ−1} 2^ℓ)^m`. -/
theorem card_valid {p n ℓ m : ℕ} (h : m * ℓ ≤ n) :
    (valid p n ℓ m).card = (ℓ * (2 ^ p - 1) ^ (ℓ - 1) * 2 ^ ℓ) ^ m := by
  rw [card_validSet (pairwise_disjoint_block n ℓ m)]
  simp only [card_blockValid, card_block h, prod_const, card_univ, Fintype.card_fin]

/-- `|V| > 0` for `p ≥ 1` and `ℓ ≥ 1`. -/
theorem card_valid_pos {p n ℓ m : ℕ} (hp : 1 ≤ p) (hℓ : 1 ≤ ℓ) (h : m * ℓ ≤ n) :
    0 < (valid p n ℓ m).card := by
  rw [card_valid h]
  have h1 := one_le_two_pow_sub_one hp
  exact pow_pos (Nat.mul_pos (Nat.mul_pos hℓ (pow_pos h1 _)) (pow_pos two_pos _)) _

/-! ### The sign and the answer on valid inputs -/

/-- `|σ| = 1`. -/
theorem abs_blockSign {p : ℕ} {U I : Type} [Fintype I] (B : I → Finset U) (x : Inp p U) :
    |blockSign B x| = 1 := by
  rw [blockSign_def, abs_prod]
  refine prod_eq_one fun i _ => ?_
  by_cases h : ∃ u ∈ B i, ∀ j, x j u = true
  · rw [ite_eq_left h, abs_one]
  · rw [ite_eq_right h, abs_neg, abs_one]

/-- On a valid input with default `false`, a column is all ones only inside a block: off the
blocks the free player's set is empty. -/
theorem exists_allOnes_iff {p : ℕ} {U I : Type} [Fintype U] [DecidableEq U] [Fintype I]
    {B : I → Finset U} {x : Inp p U} (hx : x ∈ validSet B fun _ _ => false) :
    (∃ u, ∀ j, x j u = true) ↔ ∃ i, ∃ u ∈ B i, ∀ j, x j u = true := by
  constructor
  · rintro ⟨u, hu⟩
    by_contra hne
    have hout : ∀ i, u ∉ B i := fun i hi => hne ⟨i, u, hi, hu⟩
    have h0 := ((mem_validSet B _ x).mp hx).1 u hout none
    rw [hu none] at h0
    exact Bool.noConfusion h0
  · rintro ⟨_, u, -, hu⟩
    exact ⟨u, hu⟩

/-- **The correlation of the sign with "every block is disjoint"**, for `|I| ≥ 1` pairwise
disjoint blocks: `2^{|I|} Σ_V σ · sgn(all blocks disjoint) = 2 (−1)^{|I|} |V|`. The all-disjoint
inputs have `σ = (−1)^{|I|}` and are a `2^{−|I|}` fraction of `V`, and `Σ_V σ = 0`. -/
theorem two_pow_mul_sum_blockSign_mul_sgn {p : ℕ} {U I : Type} [Fintype U] [DecidableEq U]
    [Fintype I] [Nonempty I] {B : I → Finset U} (hB : Pairwise fun i i' => Disjoint (B i) (B i'))
    (y : Inp p U) :
    2 ^ Fintype.card I * ∑ x ∈ validSet B y,
        blockSign B x * sgn (decide (∀ i, ¬ ∃ u ∈ B i, ∀ j, x j u = true)) =
      2 * (-1) ^ Fintype.card I * ((validSet B y).card : ℝ) := by
  have h1 : ∀ x : Inp p U,
      blockSign B x * sgn (decide (∀ i, ¬ ∃ u ∈ B i, ∀ j, x j u = true)) =
        2 * (if ∀ i, ¬ ∃ u ∈ B i, ∀ j, x j u = true then blockSign B x else 0) -
          blockSign B x := by
    intro x
    by_cases hx : ∀ i, ¬ ∃ u ∈ B i, ∀ j, x j u = true
    · rw [ite_eq_left hx, decide_eq_true hx]
      simp [sgn]
      ring
    · rw [ite_eq_right hx, decide_eq_false hx]
      simp [sgn]
  have h2 : ∀ x ∈ (validSet B y).filter fun x => ∀ i, ¬ ∃ u ∈ B i, ∀ j, x j u = true,
      blockSign B x = (-1) ^ Fintype.card I := by
    intro x hx
    rw [mem_filter] at hx
    rw [blockSign_def, prod_congr rfl fun i _ => ite_eq_right (hx.2 i), prod_const, card_univ]
  have h3 := card_validSet_allDisjoint hB y
  rw [sum_congr rfl fun x _ => h1 x, sum_sub_distrib, ← mul_sum, ← sum_filter,
    sum_congr rfl h2, sum_const, sum_validSet_blockSign hB, ← h3, nsmul_eq_mul]
  push_cast
  ring

/-! ### Relabeling the players -/

/-- `nofDisj (p + 1) n` with players `Option (Fin p)`, relabeled along `(finSuccEquiv p).symm`.
Its inputs are `Inp p (Fin n)`. -/
def relDisj (p n : ℕ) : NOFProblem (fun _ : Option (Fin p) => Fin n → Bool) :=
  (nofDisj (p + 1) n).relabel (finSuccEquiv p).symm

/-- After relabeling, a column is all ones exactly when it is all ones for the players
`Option (Fin p)`. -/
theorem forall_relabel_iff {p n : ℕ} (x : Inp p (Fin n)) (u : Fin n) :
    (∀ i, Equiv.piCongrLeft (fun _ : Fin (p + 1) => Fin n → Bool) (finSuccEquiv p).symm x i u =
      true) ↔ ∀ j, x j u = true := by
  rw [← (finSuccEquiv p).symm.forall_congr_right]
  simp only [Equiv.piCongrLeft_apply_apply]

/-- The relabeled problem is disjointness of the `p + 1` sets of `x`. -/
theorem relDisj_value {p n : ℕ} (x : Inp p (Fin n)) :
    (relDisj p n).value x = decide (¬ ∃ u, ∀ j, x j u = true) := by
  rw [relDisj, NOFProblem.relabel_value, nofDisj_value]
  simp only [forall_relabel_iff]

/-- A protocol for `nofDisj (p + 1) n` is one for `relDisj p n` (`hasNOFProtocol_relabel_iff`). -/
theorem hasNOFProtocol_relDisj {p n c : ℕ} (hc : HasNOFProtocol (nofDisj (p + 1) n) c) :
    HasNOFProtocol (relDisj p n) c :=
  (hasNOFProtocol_relabel_iff _).mpr hc

/-- On `V`, the relabeled problem answers "disjoint" exactly when every block is disjoint. -/
theorem relDisj_value_of_mem {p n ℓ m : ℕ} {x : Inp p (Fin n)} (hx : x ∈ valid p n ℓ m) :
    (relDisj p n).value x = decide (∀ t, ¬ ∃ u ∈ block n ℓ m t, ∀ j, x j u = true) := by
  rw [relDisj_value]
  exact decide_eq_decide.mpr (by rw [exists_allOnes_iff hx, not_exists])

/-! ### The witness -/

/-- **The witness** `ψ = (−1)^m 1_V σ / |V|`. It is used only where `|V| > 0`
(`card_valid_pos`). -/
noncomputable def witness (p n ℓ m : ℕ) (x : Inp p (Fin n)) : ℝ :=
  (-1) ^ m / ((valid p n ℓ m).card : ℝ) *
    if x ∈ valid p n ℓ m then blockSign (block n ℓ m) x else 0

/-- `Σ |ψ| = 1`. -/
theorem sum_abs_witness {p n ℓ m : ℕ} (hp : 1 ≤ p) (hℓ : 1 ≤ ℓ) (h : m * ℓ ≤ n) :
    ∑ x, |witness p n ℓ m x| = 1 := by
  have hV : (0 : ℝ) < (valid p n ℓ m).card := by exact_mod_cast card_valid_pos hp hℓ h
  have h1 : ∀ x : Inp p (Fin n), |witness p n ℓ m x| =
      1 / ((valid p n ℓ m).card : ℝ) * if x ∈ valid p n ℓ m then 1 else 0 := by
    intro x
    rw [witness, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hV]
    by_cases hx : x ∈ valid p n ℓ m
    · rw [ite_eq_left hx, ite_eq_left hx, abs_blockSign]
    · rw [ite_eq_right hx, ite_eq_right hx, abs_zero]
  rw [sum_congr rfl fun x _ => h1 x, ← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter]
  field_simp

/-- **The correlation** `δ = 2^{1−m}` (written `2 / 2^m`) of `ψ` with the relabeled
disjointness, for `m ≥ 1` blocks. -/
theorem sum_witness_mul_sgn {p n ℓ m : ℕ} (hp : 1 ≤ p) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (h : m * ℓ ≤ n) :
    ∑ x, witness p n ℓ m x * sgn ((relDisj p n).value x) = 2 / 2 ^ m := by
  have hV : (0 : ℝ) < (valid p n ℓ m).card := by exact_mod_cast card_valid_pos hp hℓ h
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hcor := two_pow_mul_sum_blockSign_mul_sgn (pairwise_disjoint_block n ℓ m)
    (fun _ _ => false : Inp p (Fin n))
  rw [Fintype.card_fin] at hcor
  replace hcor : 2 ^ m * ∑ x ∈ valid p n ℓ m,
      blockSign (block n ℓ m) x * sgn (decide (∀ t, ¬ ∃ u ∈ block n ℓ m t, ∀ j, x j u = true)) =
    2 * (-1) ^ m * ((valid p n ℓ m).card : ℝ) := by
    convert hcor
  have h1 : ∀ x : Inp p (Fin n), witness p n ℓ m x * sgn ((relDisj p n).value x) =
      (-1) ^ m / ((valid p n ℓ m).card : ℝ) * if x ∈ valid p n ℓ m then
        blockSign (block n ℓ m) x *
          sgn (decide (∀ t, ¬ ∃ u ∈ block n ℓ m t, ∀ j, x j u = true)) else 0 := by
    intro x
    rw [witness]
    by_cases hx : x ∈ valid p n ℓ m
    · rw [ite_eq_left hx, ite_eq_left hx, relDisj_value_of_mem hx]
      ring
    · rw [ite_eq_right hx, ite_eq_right hx]
      ring
  rw [sum_congr rfl fun x _ => h1 x, ← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  field_simp
  linear_combination (-1 : ℝ) ^ m * hcor + 2 * (valid p n ℓ m).card * hsq

/-- The mass of `ψ` on `C` is `(−1)^m / |V|` times the signed count of `C` on `V`. -/
theorem cylMass_witness {p n ℓ m : ℕ} (C : Set (Inp p (Fin n))) :
    cylMass (witness p n ℓ m) C = (-1) ^ m / ((valid p n ℓ m).card : ℝ) *
      ∑ x ∈ valid p n ℓ m, C.indicator (blockSign (block n ℓ m)) x := by
  have h1 : ∀ x : Inp p (Fin n), C.indicator (witness p n ℓ m) x =
      (-1) ^ m / ((valid p n ℓ m).card : ℝ) *
        if x ∈ valid p n ℓ m then C.indicator (blockSign (block n ℓ m)) x else 0 := by
    intro x
    by_cases hC : x ∈ C
    · rw [Set.indicator_of_mem hC, Set.indicator_of_mem hC, witness]
    · rw [Set.indicator_of_notMem hC, Set.indicator_of_notMem hC, ite_self, mul_zero]
  rw [cylMass_def, sum_congr rfl fun x _ => h1 x, ← mul_sum, ← sum_filter, filter_mem_eq_inter,
    univ_inter]

/-- **The mass bound** `|cylMass ψ C| ≤ 4^{−m}` on every cylinder intersection, from
`DisjBlockDiscBound` with `ℓ = 16 (2^p − 1)²`. -/
theorem abs_cylMass_witness_le (hD : DisjBlockDiscBound) {p n m : ℕ} (hp : 1 ≤ p)
    (h : m * blockLen p ≤ n) (C : Set (Inp p (Fin n))) (hC : IsCylIntersection C) :
    |cylMass (witness p n (blockLen p) m) C| ≤ 1 / 4 ^ m := by
  set ℓ := blockLen p with hℓdef
  have hℓ : 1 ≤ ℓ := le_trans (by norm_num) (sixteen_le_blockLen hp)
  have hV : (0 : ℝ) < (valid p n ℓ m).card := by exact_mod_cast card_valid_pos hp hℓ h
  set S := ∑ x ∈ valid p n ℓ m, C.indicator (blockSign (block n ℓ m)) x with hS
  have hb := hD p (block n ℓ m) (fun _ _ => false) C (pairwise_disjoint_block n ℓ m) hC
  rw [← hS] at hb
  simp only [card_block h, prod_const, card_univ, Fintype.card_fin] at hb
  rw [hℓdef, cast_blockLen] at hb
  have ha : (0 : ℝ) < ((2 : ℝ) ^ p - 1) ^ (2 * m) := by
    have : (1 : ℝ) ≤ 2 ^ p - 1 := by
      have : (2 : ℝ) ≤ 2 ^ p := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
      linarith
    positivity
  have hsq : (S * 4 ^ m) ^ 2 ≤ ((valid p n ℓ m).card : ℝ) ^ 2 := by
    have he : (16 * ((2 : ℝ) ^ p - 1) ^ 2) ^ m = (4 ^ m) ^ 2 * ((2 : ℝ) ^ p - 1) ^ (2 * m) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2, pow_mul (4 : ℝ) 2 m]
      norm_num
    rw [he] at hb
    have : (S * 4 ^ m) ^ 2 * ((2 : ℝ) ^ p - 1) ^ (2 * m) ≤
        ((valid p n ℓ m).card : ℝ) ^ 2 * ((2 : ℝ) ^ p - 1) ^ (2 * m) := by
      calc (S * 4 ^ m) ^ 2 * ((2 : ℝ) ^ p - 1) ^ (2 * m)
          = S ^ 2 * ((4 ^ m) ^ 2 * ((2 : ℝ) ^ p - 1) ^ (2 * m)) := by ring
        _ ≤ _ := hb
    exact le_of_mul_le_mul_right this ha
  have habs : |S| * 4 ^ m ≤ (valid p n ℓ m).card := by
    have := sq_le_sq.mp hsq
    rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ m), abs_of_pos hV] at this
  rw [cylMass_witness, ← hS, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos hV, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hV (by positivity), one_mul]
  exact habs

/-! ### The bound -/

/-- **`m + 1 ≤ c`** for `m ≥ 1` blocks of length `ℓ = 16 (2^p − 1)²` with `mℓ ≤ n`:
generalized discrepancy at error `0` with the witness `ψ` gives `2 / 2^m ≤ 2^c / 4^m`. -/
theorem add_one_le (hD : DisjBlockDiscBound) {p n m c : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (h : m * blockLen p ≤ n) (hc : HasNOFProtocol (nofDisj (p + 1) n) c) : m + 1 ≤ c := by
  have hℓ : 1 ≤ blockLen p := le_trans (by norm_num) (sixteen_le_blockLen hp)
  have key := nofGeneralizedDiscrepancy (relDisj p n) (witness p n (blockLen p) m) (2 / 2 ^ m)
    (1 / 4 ^ m) 0 c (fun _ _ => trivial) (sum_abs_witness hp hℓ h)
    (sum_witness_mul_sgn hp hℓ hm h).ge (abs_cylMass_witness_le hD hp h)
    ((hasNOFProtocol_relDisj hc).hasNOFPublicCoin le_rfl)
  have h4 : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by
    rw [← mul_pow]
    norm_num
  rw [mul_zero, sub_zero, h4, div_le_iff₀ (by positivity)] at key
  have h2 : (2 : ℝ) ^ (m + 1) ≤ 2 ^ c := by
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    rw [pow_succ]
    field_simp at key
    nlinarith
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2

/-- A protocol of cost `0` is a leaf, so it answers the same on all valid inputs. -/
theorem value_eq_of_hasNOFProtocol_zero {ι : Type*} {X : ι → Type*} {P : NOFProblem X}
    (hP : HasNOFProtocol P 0) {x y : ∀ i, X i} (hx : x ∈ P.domain) (hy : y ∈ P.domain) :
    P.value x = P.value y := by
  obtain ⟨π, hd, hπ⟩ := hP
  cases π with
  | output o => rw [← hπ x hx, ← hπ y hy, NOFProtocol.run_output, NOFProtocol.run_output]
  | speak i f hf next =>
    rw [NOFProtocol.depth_speak] at hd
    omega

/-- **Cost at least `1`**: with `k ≥ 1` players and `n ≥ 1` columns, `nofDisj k n` is `true` at
the all-`false` input and `false` at the all-`true` input, so it has no protocol of cost `0`. -/
theorem one_le_of_hasNOFProtocol {k n c : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hc : HasNOFProtocol (nofDisj k n) c) : 1 ≤ c := by
  by_contra h0
  have hc0 : HasNOFProtocol (nofDisj k n) 0 := by
    rwa [show c = 0 by omega] at hc
  have := value_eq_of_hasNOFProtocol_zero hc0 (x := fun _ _ => false) (y := fun _ _ => true)
    trivial trivial
  rw [nofDisj_value, nofDisj_value] at this
  have h1 : ¬ ∃ j : Fin n, ∀ i : Fin k, (fun (_ : Fin k) (_ : Fin n) => false) i j = true :=
    fun ⟨_, hj⟩ => Bool.noConfusion (hj ⟨0, hk⟩)
  have h2 : ∃ j : Fin n, ∀ i : Fin k, (fun (_ : Fin k) (_ : Fin n) => true) i j = true :=
    ⟨⟨0, hn⟩, fun _ => rfl⟩
  rw [decide_eq_true h1, decide_eq_false (not_not.mpr h2)] at this
  exact Bool.noConfusion this

end DisjDet.Lower

open DisjDet.Lower in
/-- **Deterministic disjointness, explicit form** ([RY15] Theorem 1), from the block discrepancy
bound: for `k ≥ 2` and `n ≥ 1`, a deterministic protocol for `nofDisj k n` of cost `c` has
`⌊n / ℓ⌋ + 1 ≤ c` with `ℓ = 16 (2^{k−1} − 1)²`. -/
theorem nofDisjDet_lowerBound_explicit_of (h : DisjBlockDiscBound) {k n c : ℕ} (hk : 2 ≤ k)
    (hn : 1 ≤ n) (hc : HasNOFProtocol (nofDisj k n) c) :
    n / (16 * (2 ^ (k - 1) - 1) ^ 2) + 1 ≤ c := by
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  have hp : 1 ≤ p := by omega
  rw [Nat.add_sub_cancel]
  change n / blockLen p + 1 ≤ c
  rcases Nat.eq_zero_or_pos (n / blockLen p) with hm | hm
  · rw [hm]
    exact one_le_of_hasNOFProtocol (by omega) hn hc
  · exact add_one_le h hp hm (Nat.div_mul_le_self n _) hc

open DisjDet.Lower in
/-- **Deterministic disjointness is hard** ([RY15] Theorem 1), from the block discrepancy bound:
`n / 4^{k+1} ≤ c`, since `n / 4^{k+1} ≤ n / ℓ < ⌊n / ℓ⌋ + 1` with `ℓ = 16 (2^{k−1} − 1)²`
(`nofDisjDet_lowerBound_explicit_of`). -/
theorem nofDisjDet_lowerBound_of (h : DisjBlockDiscBound) : NofDisjDetLowerBound := by
  intro k n c hk hc
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have hexp := nofDisjDet_lowerBound_explicit_of h hk hn hc
    obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
    have hp : 1 ≤ p := by omega
    rw [Nat.add_sub_cancel] at hexp
    change n / blockLen p + 1 ≤ c at hexp
    have hℓ : 0 < blockLen p := lt_of_lt_of_le (by norm_num) (sixteen_le_blockLen hp)
    have hℓ' : (0 : ℝ) < blockLen p := by exact_mod_cast hℓ
    have hlt : (blockLen p : ℝ) ≤ 4 ^ (p + 1 + 1) := by exact_mod_cast (blockLen_lt p).le
    have hfl : (n : ℝ) < ((n / blockLen p : ℕ) : ℝ) * blockLen p + blockLen p := by
      exact_mod_cast Nat.lt_div_mul_add hℓ
    have hc' : ((n / blockLen p : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast hexp
    calc (n : ℝ) / 4 ^ (p + 1 + 1) ≤ n / blockLen p :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hℓ' hlt
      _ ≤ ((n / blockLen p : ℕ) : ℝ) + 1 := by
          rw [div_le_iff₀ hℓ']
          linarith
      _ ≤ c := hc'

end CommunicationComplexity.NOF
