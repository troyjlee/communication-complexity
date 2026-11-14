import CommunicationComplexity.NOF.DisjRand.GammaMono

/-!
# The block game is non-increasing in `t`, and (4.30) for every `t`

Stage 10 of `NOF_DISJ_RAND_PLAN.md` (§2.1, §2.2 item 6; §4 Stage 10), first half. Source:
[She13] A. Sherstov, *Communication lower bounds using directional derivatives*, STOC 2013 (ECCC
TR13-005), proof of Corollary 4.19 (p. 58): "By Proposition 4.14, the left-hand side of (4.63)
cannot decrease if we replace `π_{k,m}` with `π_{k,m−1}`", and (4.30).

## Monotonicity in `t`

The block game at `t` draws `n` independent blocks from `γ = π_{k,t}` (`DisjRand.gamma`). By
`P1.gammaHist_eq`, `gammaHist k (t + 1) b = gammaHist k t b + H'_k`: a sample at `t + 1` is a
sample at `t` with one fixed copy `F` of `H'_k` appended and the columns re-permuted. `H'_k` has
no all-ones column, so `disjSign` does not change. Concretely:

* the block game is moved to lists of `n` matrices of width `gammaLen k t`
  (`Disc.toBlock`, a row-wise relabeling of the columns `⟨i, u⟩ ↦ (i, u)`), where its signed
  weight is `Disc.blockFn k t n` (`Disc.sum_block_eq`);
* `Disc.blockFn_eq`: given the bits `β` of the blocks, `blockFn` is
  `Σ_β ∏_i (bitSign β_i / 2) · listArrW (gammaHist k t ∘ β)`, from `P1.gamma_mul_disjSign`;
* `Disc.abs_sum_blockFn_succ_le`: at `t + 1` the law given `β` is the averaged push-forward of the
  law at `t` under `x ↦ σ · [x_i F]_i` (`Sim.listArrW_append_eq`), which is row-wise, so
  `Sim.abs_sum_indicator_le_of_pushforward_rowwise` applies with weights `1 / ∏_i (ℓ_{t+1})!`
  (the same argument as `Sim.abs_corr_add_le_gammaZ` for `Γ`);
* `Disc.abs_sum_block_succ_le` (**monotonicity in `t`**): every cylinder-intersection correlation
  of the block game at `t + 1` is bounded by any bound `B` on all those at `t`.

## The block game versus `Γ`

`Disc.abs_sum_le_Gamma_half`: for every `t`, every correlation of the block game at `t` with `n`
blocks is at most `Γ(k, ⌊t/2⌋, 0, 1, …, 1)`: for even `t = 2s` this is `abs_sum_le_Gamma`
((4.30), `γ = π_{k,2s}` is the first marginal of `μ_{k,s}`); for odd `t = 2s + 1` combine it with
the monotonicity in `t`.

Helpers live in `CommunicationComplexity.NOF.DisjRand.Disc`.
-/

namespace CommunicationComplexity.NOF.DisjRand

open Finset

namespace Disc

open P1 Sim

variable {k n : ℕ}

/-! ### The block game on lists of matrices -/

/-- A list of `n` matrices of width `ℓ` as an input of the block game: column `(i, u)` is column
`u` of entry `i`. -/
def toBlock {ℓ : ℕ} (y : LInp k (fun _ : Fin n => ℓ)) : Fin k → Fin n × Fin ℓ → Bool :=
  fun p c => y p ⟨c.1, c.2⟩

theorem toBlock_def {ℓ : ℕ} (y : LInp k (fun _ : Fin n => ℓ)) :
    toBlock y = fun p c => y p ⟨c.1, c.2⟩ :=
  rfl

/-- The inverse of `toBlock`. -/
def ofBlock {ℓ : ℕ} (x : Fin k → Fin n × Fin ℓ → Bool) : LInp k (fun _ : Fin n => ℓ) :=
  fun p c => x p (c.1, c.2)

theorem ofBlock_def {ℓ : ℕ} (x : Fin k → Fin n × Fin ℓ → Bool) :
    ofBlock x = fun p c => x p (c.1, c.2) :=
  rfl

/-- `toBlock` is a bijection between lists and inputs of the block game. -/
def blockEquiv (k n ℓ : ℕ) : LInp k (fun _ : Fin n => ℓ) ≃ (Fin k → Fin n × Fin ℓ → Bool) where
  toFun := toBlock
  invFun := ofBlock
  left_inv _ := rfl
  right_inv _ := rfl

theorem block_toBlock {ℓ : ℕ} (y : LInp k (fun _ : Fin n => ℓ)) (i : Fin n) :
    block (toBlock y) i = entry y i :=
  rfl

/-- `toBlock` is row-wise, so preimages of cylinder intersections are cylinder intersections. -/
theorem isCylIntersection_preimage_toBlock {ℓ : ℕ} {C : Set (Fin k → Fin n × Fin ℓ → Bool)}
    (hC : IsCylIntersection C) : IsCylIntersection (toBlock ⁻¹' C) :=
  isCylIntersection_preimage_rowwise
    (fun (_ : Fin k) (r : LCol (fun _ : Fin n => ℓ) → Bool) (c : Fin n × Fin ℓ) => r ⟨c.1, c.2⟩)
    hC

/-- `ofBlock` is row-wise, so preimages of cylinder intersections are cylinder intersections. -/
theorem isCylIntersection_preimage_ofBlock {ℓ : ℕ}
    {C : Set (LInp k (fun _ : Fin n => ℓ))} (hC : IsCylIntersection C) :
    IsCylIntersection (ofBlock ⁻¹' C) :=
  isCylIntersection_preimage_rowwise
    (fun (_ : Fin k) (r : Fin n × Fin ℓ → Bool) (c : LCol (fun _ : Fin n => ℓ)) => r (c.1, c.2))
    hC

/-- The signed weight of the block game on lists: `∏_i γ(entry i) · ∏_i disjSign(entry i)`. -/
noncomputable def blockFn (k t n : ℕ) (y : LInp k (fun _ : Fin n => gammaLen k t)) : ℝ :=
  (∏ i, gamma k t (entry y i)) * ∏ i, disjSign (entry y i)

theorem blockFn_def (k t n : ℕ) (y : LInp k (fun _ : Fin n => gammaLen k t)) :
    blockFn k t n y = (∏ i, gamma k t (entry y i)) * ∏ i, disjSign (entry y i) :=
  rfl

/-- The block game's correlation is the cylinder-intersection sum of `blockFn` on lists. -/
theorem sum_block_eq (t : ℕ) (C : Set (Fin k → Fin n × Fin (gammaLen k t) → Bool)) :
    ∑ x, C.indicator (fun x => (∏ i, gamma k t (block x i)) * ∏ i, disjSign (block x i)) x =
      ∑ y, (toBlock ⁻¹' C).indicator (blockFn k t n) y := by
  refine (Fintype.sum_equiv (blockEquiv k n (gammaLen k t)) _ _ fun y => ?_).symm
  simp only [Set.indicator, Set.mem_preimage]
  rfl

/-- **`blockFn` as an average over the bits of the blocks**: given the bits `β`, the blocks are
independent uniform arrangements of `gammaHist k t (β i)`, with sign `∏ bitSign (β i)`. -/
theorem blockFn_eq (k t n : ℕ) (y : LInp k (fun _ : Fin n => gammaLen k t)) :
    blockFn k t n y = ∑ β : Fin n → Bool, (∏ i, bitSign (β i) / 2) *
      listArrW (fun i => gammaHist k t (β i)) y := by
  rw [blockFn, ← Finset.prod_mul_distrib]
  simp only [gamma_mul_disjSign]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [listArrW, ← Finset.prod_mul_distrib]

/-! ### Monotonicity in `t` -/

/-- **Monotonicity in `t` on lists** ([She13] proof of Corollary 4.19, via Proposition 4.14):
given the bits, a block at `t + 1` is a uniformly permuted `[x_i F_i]` with `x_i` a block at `t`
and `F_i` a fixed arrangement of `H'_k` (`P1.gammaHist_eq`, `Sim.listArrW_append_eq`); appending
fixed columns, relabeling the widths and permuting are row-wise, so
`Sim.abs_sum_indicator_le_of_pushforward_rowwise` applies with the weights `1 / ∏_i (ℓ_{t+1})!`. -/
theorem abs_sum_blockFn_succ_le (hk : 1 ≤ k) {t : ℕ} {B : ℝ}
    (hB : ∀ C : Set (LInp k (fun _ : Fin n => gammaLen k t)), IsCylIntersection C →
      |∑ y, C.indicator (blockFn k t n) y| ≤ B)
    {C : Set (LInp k (fun _ : Fin n => gammaLen k (t + 1)))} (hC : IsCylIntersection C) :
    |∑ y, C.indicator (blockFn k (t + 1) n) y| ≤ B := by
  classical
  set W : Fin n → ℕ := fun _ => size (hcube' k)
  have hgh : ∀ b : Bool, gammaHist k (t + 1) b = gammaHist k t b + hcube' k := fun b => by
    rw [gammaHist_eq, gammaHist_eq, succ_nsmul, add_assoc]
  have hw : ∀ i : Fin n, gammaLen k (t + 1) = gammaLen k t + W i := fun _ => by
    rw [← size_gammaHist hk (t + 1) true, ← size_gammaHist hk t true, hgh, size_add]
  obtain ⟨F₀, hF₀⟩ := arrSet_nonempty (w := size (hcube' k)) (h := hcube' k) rfl
  set F : ∀ i : Fin n, Fin k → Fin (W i) → Bool := fun _ => F₀
  have hF : ∀ i, hist (F i) = hcube' k := fun _ => mem_arrSet.mp hF₀
  have hs : ∀ (β : Fin n → Bool) (i : Fin n), size (gammaHist k t (β i)) = gammaLen k t :=
    fun β i => size_gammaHist hk t (β i)
  have hsplit : ∀ β : Fin n → Bool, (fun i => gammaHist k (t + 1) (β i)) =
      fun i => gammaHist k t (β i) + hist (F i) :=
    fun β => funext fun i => by rw [hgh, hF i]
  set N : ℝ := ∏ _i : Fin n, ((gammaLen k (t + 1)).factorial : ℝ) with hN
  have hNpos : 0 < N := Finset.prod_pos fun _ _ => by exact_mod_cast Nat.factorial_pos _
  refine abs_sum_indicator_le_of_pushforward_rowwise
    (fun _ : (∀ _i : Fin n, Equiv.Perm (Fin (gammaLen k (t + 1)))) => 1 / N)
    (fun _ => by positivity) ?_ (fun σ x => listPerm σ (castCols hw (appendCols F x)))
    (fun σ => ((isRowwise_appendCols F).comp (isRowwise_castCols hw)).comp (isRowwise_listPerm σ))
    (blockFn k t n) (blockFn k (t + 1) n) (fun y => ?_) hB C hC
  · refine le_of_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← hN, mul_one_div_cancel hNpos.ne']
  · -- given the bits, the law at `t + 1` is the averaged push-forward of the law at `t`
    have hb : ∀ β : Fin n → Bool, listArrW (fun i => gammaHist k (t + 1) (β i)) y = ∑ σ, 1 / N *
        ∑ x, if listPerm σ (castCols hw (appendCols F x)) = y then
          listArrW (fun i => gammaHist k t (β i)) x else 0 := by
      intro β
      rw [hsplit β]
      exact listArrW_append_eq hw (hs β) F y
    simp only [blockFn_eq, hb, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    · simp

/-- **Monotonicity in `t`** ([She13] proof of Corollary 4.19, first step): every
cylinder-intersection correlation of the block game at `t + 1` is bounded by any bound `B` on all
the cylinder-intersection correlations of the block game at `t` (same `k` and `n`). -/
theorem abs_sum_block_succ_le (hk : 1 ≤ k) {t : ℕ} {B : ℝ}
    (hB : ∀ C : Set (Fin k → Fin n × Fin (gammaLen k t) → Bool), IsCylIntersection C →
      |∑ x, C.indicator (fun x => (∏ i, gamma k t (block x i)) *
        ∏ i, disjSign (block x i)) x| ≤ B)
    (C : Set (Fin k → Fin n × Fin (gammaLen k (t + 1)) → Bool)) (hC : IsCylIntersection C) :
    |∑ x, C.indicator (fun x => (∏ i, gamma k (t + 1) (block x i)) *
      ∏ i, disjSign (block x i)) x| ≤ B := by
  rw [sum_block_eq]
  refine abs_sum_blockFn_succ_le hk (fun C' hC' => ?_) (isCylIntersection_preimage_toBlock hC)
  have h := hB (ofBlock ⁻¹' C') (isCylIntersection_preimage_ofBlock hC')
  rwa [sum_block_eq] at h

/-! ### The block game versus `Γ` -/

/-- **The block game versus `Γ`** ([She13] (4.30) and the proof of Corollary 4.19): for every
`t`, every cylinder-intersection correlation of the block game at `t` with `n` blocks is at most
`Γ(k, ⌊t/2⌋, 0, 1, …, 1)`. Even `t = 2s` is `abs_sum_le_Gamma`; odd `t = 2s + 1` adds the
monotonicity in `t`. -/
theorem abs_sum_le_Gamma_half (hk : 2 ≤ k) (t : ℕ)
    (C : Set (Fin k → Fin n × Fin (gammaLen k t) → Bool)) (hC : IsCylIntersection C) :
    |∑ x, C.indicator (fun x => (∏ i, gamma k t (block x i)) *
      ∏ i, disjSign (block x i)) x| ≤ Gamma k (t / 2) 0 (fun _ : Fin n => 1) := by
  obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' t
  · rw [Nat.mul_div_cancel_left s two_pos]
    exact abs_sum_le_Gamma hk C hC
  · rw [show (2 * s + 1) / 2 = s by omega]
    exact abs_sum_block_succ_le (by omega) (fun C' hC' => abs_sum_le_Gamma hk C' hC') C hC

/-- The block game's correlations are at most `1` in absolute value (`Γ ≤ 1`). -/
theorem abs_sum_block_le_one (hk : 2 ≤ k) (t : ℕ)
    (C : Set (Fin k → Fin n × Fin (gammaLen k t) → Bool)) (hC : IsCylIntersection C) :
    |∑ x, C.indicator (fun x => (∏ i, gamma k t (block x i)) *
      ∏ i, disjSign (block x i)) x| ≤ 1 :=
  (abs_sum_le_Gamma_half hk t C hC).trans (Gamma_le_one _ _ _ _)

end Disc

end CommunicationComplexity.NOF.DisjRand
