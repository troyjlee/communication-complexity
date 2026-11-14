import CommunicationComplexity.NOF.DisjRand.Simulate

/-!
# `Γ` is non-increasing in `m`

Stage 8 of `NOF_DISJ_RAND_PLAN.md` (§2.2.6; used by Stage 10). Source: [She13] A. Sherstov,
*Communication lower bounds using directional derivatives*, STOC 2013 (ECCC TR13-005), proof of
Theorem 4.18 ("It follows from Proposition 4.14 that `Γ` is monotonically decreasing in the second
argument").

## Route

A `μ_{k,m+s}` sample is a `μ_{k,m}` sample with `H'_{k,2s}` appended to `A` and `H_{k,s}` to `B`,
re-permuted. On histograms (`Sim.encHist_add`): every entry of `enc` gains the bit-independent
histogram `Sim.extH k s Z e`, which is `2s • H'_k` on the `A` entries and `2s • H_k` on `[B B']`
and on `[B̄ B']` (the barred `B̄` gains `H̄_{k,s} = H_{k,s}`, [She13] (4.8)). The widths differ
accordingly:
`gammaLen k (2(m+s)) = gammaLen k (2m) + 2s (2^k − 1)` and `2 bLen k (m+s) = 2 bLen k m + 2s 2^k`;
they are matched by the explicit equalities `encWidth k (m+s) Z e = encWidth k m Z e + W e`
(`W e = size (extH k s Z e)`, from `P1.size_encHist`) and `Fin.cast`, never by rewriting types.

Fix an arrangement `F e` of `extH k s Z e` for every entry. Given the bits, the law of
`σ · enc` at `m + s` is (`Sim.listArrW_append_eq`) the average over `σ` of the push-forward of
the law at `m` under `x ↦ σ · [x_e F_e]_e` (`P1.listPerm`, `Sim.castCols`, `Sim.appendCols`),
which is row-wise. The signed weight `Sim.corrFn` (the sum over the bits) is linear, so it is
pushed forward in the same way, and `P1.abs_sum_indicator_le_of_pushforward` gives
`|corr k (m+s) d Z C| ≤ gammaZ k m d Z` for every cylinder intersection `C`
(`Sim.abs_corr_add_le_gammaZ`). Hence `Sim.gammaZ_antitone` and `Gamma_antitone`; off the domain
`ℓ_t ≤ 2^d` both sides of `Gamma_antitone` are `0`, and `m₁ = 0` needs no special case.

Helpers live in `CommunicationComplexity.NOF.DisjRand.Sim`.
-/

namespace CommunicationComplexity.NOF.DisjRand

open Finset

namespace Sim

open P1

variable {k d n : ℕ}

/-- The columns that the entries of `enc` gain when `m` grows by `s`: `2s` copies of `H'_k` in
the `A` entries (`H'_{k,2(m+s)} = H'_{k,2m} + H'_{k,2s}`), and `2s` copies of `H_k` in
`[B B']` and in `[B̄ B']` (each `B` gains `H_{k,s}`, and `B̄` gains `H̄_{k,s} = H_{k,s}`,
(4.8)). -/
def extH (k s : ℕ) (Z : Fin n → Finset (Fin d → Bool)) : EIdx Z → Col k → ℕ
  | .inl _ => (2 * s) • hcube' k
  | .inr _ => (2 * s) • hcube k

theorem extH_def (k s : ℕ) (Z : Fin n → Finset (Fin d → Bool)) (e : EIdx Z) :
    extH k s Z e = match e with
      | .inl _ => (2 * s) • hcube' k
      | .inr _ => (2 * s) • hcube k :=
  rfl

/-- The histograms of `enc` at `m + s` are those at `m` plus the bit-independent `extH k s Z`. -/
theorem encHist_add (k m s : ℕ) (Z : Fin n → Finset (Fin d → Bool)) (b : AIdx Z → Bool)
    (e : EIdx Z) : encHist k (m + s) Z b e = encHist k m Z b e + extH k s Z e := by
  funext v
  rcases e with a | ⟨q, _ | _⟩
  · simp only [encHist, encH, extH, gammaHist_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [encHist, encH, extH, bHist, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [encHist, encH, extH, bHist, barH, hcube, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

/-- The signed weight on encoded lists whose cylinder-intersection sums are `corr`:
`Σ_b ∏_a (DISJ(b_a) / 2) · Pr[σ · enc = x | b]`. -/
noncomputable def corrFn (k m : ℕ) (Z : Fin n → Finset (Fin d → Bool))
    (x : LInp k (encWidth k m Z)) : ℝ :=
  ∑ b : AIdx Z → Bool, (∏ a, bitSign (b a) / 2) * listArrW (encHist k m Z b) x

theorem corrFn_def (k m : ℕ) (Z : Fin n → Finset (Fin d → Bool))
    (x : LInp k (encWidth k m Z)) :
    corrFn k m Z x = ∑ b : AIdx Z → Bool, (∏ a, bitSign (b a) / 2) * listArrW (encHist k m Z b) x :=
  rfl

theorem corr_eq_sum_indicator_corrFn (k m : ℕ) (Z : Fin n → Finset (Fin d → Bool))
    (C : Set (LInp k (encWidth k m Z))) :
    P1.corr k m d Z C = ∑ x, C.indicator (corrFn k m Z) x := by
  have h : ∀ x, C.indicator (corrFn k m Z) x = ∑ b : AIdx Z → Bool,
      (∏ a, bitSign (b a) / 2) * C.indicator (listArrW (encHist k m Z b)) x := by
    intro x
    by_cases hx : x ∈ C
    · simp only [Set.indicator_of_mem hx, corrFn]
    · simp only [Set.indicator_of_notMem hx, mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_comm, P1.corr]
  simp only [Finset.mul_sum]

/-- **The monotonicity step** ([She13] proof of Theorem 4.18, via Proposition 4.14): a `μ_{k,m+s}`
sample is a `μ_{k,m}` sample with `H'_{k,2s}` appended to `A` and `H_{k,s}` to `B`, re-permuted.
On encoded lists: given the bits, each entry at `m + s` is a uniform arrangement of the entry's
histogram at `m` plus `extH k s Z`, i.e. (`Sim.listArrW_append_eq`) a uniformly permuted
`[x_e F_e]` with `x` an encoded list at `m` and `F_e` a fixed arrangement of `extH k s Z e`.
Appending fixed columns, relabeling the widths and permuting are row-wise, so
`Sim.abs_sum_indicator_le_of_pushforward_rowwise` applies with the weights `1 / ∏_e (w_e)!`. -/
theorem abs_corr_add_le_gammaZ (hk : 1 ≤ k) (m s : ℕ) (Z : Fin n → Finset (Fin d → Bool))
    {C : Set (LInp k (encWidth k (m + s) Z))} (hC : IsCylIntersection C) :
    |P1.corr k (m + s) d Z C| ≤ gammaZ k m d Z := by
  classical
  set W : EIdx Z → ℕ := fun e => size (extH k s Z e)
  have hw : ∀ e, encWidth k (m + s) Z e = encWidth k m Z e + W e := by
    intro e
    have h1 := size_encHist (m := m + s) hk Z (fun _ => true) e
    rw [encHist_add, size_add, size_encHist hk] at h1
    exact h1.symm
  have hex : ∀ e, ∃ F : Fin k → Fin (W e) → Bool, hist F = extH k s Z e := fun e => by
    obtain ⟨F, hF⟩ := arrSet_nonempty (w := W e) (h := extH k s Z e) rfl
    exact ⟨F, mem_arrSet.mp hF⟩
  choose F hF using hex
  have hsplit : ∀ b, encHist k (m + s) Z b = fun e => encHist k m Z b e + hist (F e) :=
    fun b => funext fun e => by rw [encHist_add, hF]
  set N : ℝ := ∏ e, ((encWidth k (m + s) Z e).factorial : ℝ) with hN
  have hNpos : 0 < N := Finset.prod_pos fun e _ => by exact_mod_cast Nat.factorial_pos _
  rw [corr_eq_sum_indicator_corrFn]
  refine abs_sum_indicator_le_of_pushforward_rowwise
    (fun _ : (∀ e, Equiv.Perm (Fin (encWidth k (m + s) Z e))) => 1 / N)
    (fun _ => by positivity) ?_ (fun σ x => listPerm σ (castCols hw (appendCols F x)))
    (fun σ => ((isRowwise_appendCols F).comp (isRowwise_castCols hw)).comp (isRowwise_listPerm σ))
    (corrFn k m Z) (corrFn k (m + s) Z) (fun y => ?_) (fun C' hC' => ?_) C hC
  · refine le_of_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← hN, mul_one_div_cancel hNpos.ne']
  · -- given the bits, the law at `m + s` is the averaged push-forward of the law at `m`
    have hb : ∀ b : AIdx Z → Bool, listArrW (encHist k (m + s) Z b) y = ∑ σ, 1 / N *
        ∑ x, if listPerm σ (castCols hw (appendCols F x)) = y then
          listArrW (encHist k m Z b) x else 0 := by
      intro b
      rw [hsplit b]
      exact listArrW_append_eq hw (size_encHist hk Z b) F y
    simp only [corrFn, hb, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    · simp
  · rw [← corr_eq_sum_indicator_corrFn]
    exact abs_corr_le_gammaZ Z hC'

/-- `Γ(k, m, d, Z)` is non-increasing in `m`. -/
theorem gammaZ_antitone {m₁ m₂ : ℕ} (hk : 1 ≤ k) (h : m₁ ≤ m₂)
    (Z : Fin n → Finset (Fin d → Bool)) :
    gammaZ k m₂ d Z ≤ gammaZ k m₁ d Z := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  exact gammaZ_le_of Z (fun C hC => abs_corr_add_le_gammaZ hk m₁ s Z hC) (gammaZ_nonneg Z)

end Sim

/-- **`Γ` is non-increasing in `m`** ([She13] proof of Theorem 4.18). For `m₁ ≤ m₂`, every
correlation at `m₂` is an average of correlations at `m₁` of preimages of the cylinder
intersection under row-wise maps (`Sim.abs_corr_add_le_gammaZ`). Off the domain `ℓ_t ≤ 2^d` both
sides are `0`. -/
theorem Gamma_antitone {k m₁ m₂ d n : ℕ} (hk : 1 ≤ k) (h : m₁ ≤ m₂) (ℓ : Fin n → ℕ) :
    Gamma k m₂ d ℓ ≤ Gamma k m₁ d ℓ := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  exact P1.Gamma_le_of (fun Z hZ _ hC =>
    (Sim.abs_corr_add_le_gammaZ hk m₁ s Z hC).trans (P1.gammaZ_le_Gamma hZ)) (Gamma_nonneg _ _ _ _)

end CommunicationComplexity.NOF.DisjRand
