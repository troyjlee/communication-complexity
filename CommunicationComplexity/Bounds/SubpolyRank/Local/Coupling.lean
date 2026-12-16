import CommunicationComplexity.Bounds.SubpolyRank.Local.Pins

/-!
# The coupling bound (6.1)

`couplingMass : CouplingMass`. Luo's (6.1) (l.1116–1146): for a probability law `p` on `Y`, the
coupling `π_{ix} = ((K^{1/2})_{ix})²` of the kernel `K_{ix} = √(p_i p_x) exp(-c‖w_i - w_x‖²)`
(Luo's `c = 1/(2L)`, the library's `coupling p c w`) and an event `B ⊆ Y × Y`,
`π(B) ≥ 1/100` gives `(p × p)(B) ≥ 1/(300000 (d+1)^s)` for points in `ℝ^d` with `2c‖w_i‖² ≤ A`
and `(e - 1)A + ln 2000 ≤ s`. With `s = ⌈(e - 1)R²/L + ln 2000⌉` this is the paper's
`exp(-O((1 + R²/L) ℓ))`.

## Proof

This is the route the milestone-0 referee found (its §4), which avoids the paper's top-`b`
spectral truncation and the Ky Fan principle. `trunc_proj_exists` gives an orthogonal projection
`E` with `tr E ≤ (d+1)^s` and `‖K^{1/2}(1 - E)‖_HS² ≤ exp((e-1)A - s) ≤ 1/2000`. Put
`T = 400 (d+1)^s`. Every pair of `B` falls into one of three classes:

* `π_{ix} > 4 p_i E_xx`: these pairs have total mass at most `4/2000` (`truncExcMass_le`);
* `E_xx > T p_x`: the anchors `x` with this property have mass at most `tr E / T ≤ 1/400`
  (`sum_trunc_threshold_le`), and the second marginal of `π` is `p`;
* otherwise `π_{ix} ≤ 4 p_i E_xx ≤ 4 T p_i p_x`.

Hence `1/100 ≤ 1/500 + 1/400 + 1600 (d+1)^s (p × p)(B)`, and `11/3200000 ≥ 1/300000`.
-/

namespace CommunicationComplexity.SubpolyRank.Local

open Matrix CubeRootRank
open scoped InnerProductSpace MatrixOrder

universe w

/-- The pointwise split of a coupling weight `π = S_ix²` into the three classes. -/
theorem coupling_split_le {π pi px Exx T : ℝ} (hπ : 0 ≤ π) (hpi : 0 ≤ pi) (hpx : 0 ≤ px)
    (hT : 0 ≤ T) :
    π ≤ (if 4 * (pi * Exx) < π then π else 0) + (if T * px < Exx then π else 0) +
      4 * T * (pi * px) := by
  have h0 : 0 ≤ 4 * T * (pi * px) := by positivity
  split_ifs with h1 h2 h2
  · linarith
  · linarith
  · linarith
  · push Not at h1 h2
    nlinarith [mul_le_mul_of_nonneg_left h2 hpi]

/-- **(6.1)**, the coupling bound. -/
theorem couplingMass : CouplingMass.{w} := by
  intro Y _ _ ι _ p hp c hc wp A hA s hs B hB
  set S : Matrix Y Y ℝ := CFC.sqrt (couplingKernel p c wp) with hS
  have hπ : ∀ i x, coupling p c wp i x = S i x ^ 2 := fun i x => rfl
  have hrow : ∀ i, ∑ x, S i x ^ 2 = p i := fun i => sum_coupling_right hp.1 hc wp i
  have hcol : ∀ x, ∑ i, S i x ^ 2 = p x := fun x => sum_coupling_left hp.1 hc wp x
  obtain ⟨E, hEt, hE, -, htr, hε⟩ := trunc_proj_exists hp hc wp s hA
  set N : ℝ := ((Fintype.card ι : ℝ) + 1) ^ s with hN
  have hNpos : 0 < N := by positivity
  set T : ℝ := 400 * N with hT
  have hTpos : 0 < T := by positivity
  have hε' : ∑ i, ∑ x, (S * (1 - E)) i x ^ 2 ≤ 1 / 2000 := by
    refine hε.trans ?_
    rw [show (1 / 2000 : ℝ) = Real.exp (-Real.log 2000) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
    exact Real.exp_le_exp.2 (by linarith)
  have hexc := truncExcMass_le hrow hEt hE
  have hExx : ∀ x, 0 ≤ E x x := fun x => by
    rw [← sum_sq_col_of_proj hEt hE x]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hthr := sum_trunc_threshold_le (μ := p) hExx hTpos
  -- the three classes
  set g₁ : Y × Y → ℝ := fun q => if 4 * (p q.1 * E q.2 q.2) < S q.1 q.2 ^ 2 then
    S q.1 q.2 ^ 2 else 0 with hg₁
  set g₂ : Y × Y → ℝ := fun q => if T * p q.2 < E q.2 q.2 then S q.1 q.2 ^ 2 else 0 with hg₂
  have hg₁0 : ∀ q, 0 ≤ g₁ q := fun q => by
    simp only [hg₁]; split_ifs <;> positivity
  have hg₂0 : ∀ q, 0 ≤ g₂ q := fun q => by
    simp only [hg₂]; split_ifs <;> positivity
  have hpoint : ∀ q ∈ B, coupling p c wp q.1 q.2 ≤ g₁ q + g₂ q + 4 * T * (p q.1 * p q.2) := by
    intro q _
    rw [hπ]
    exact coupling_split_le (sq_nonneg _) (hp.1 _) (hp.1 _) hTpos.le
  have hsum1 : ∑ q ∈ B, g₁ q ≤ 4 / 2000 := by
    calc ∑ q ∈ B, g₁ q ≤ ∑ q : Y × Y, g₁ q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => hg₁0 q
      _ = truncExcMass p S E := by
          rw [Fintype.sum_prod_type, truncExcMass, Finset.sum_comm]
          rfl
      _ ≤ 4 / 2000 := by linarith
  have hsum2 : ∑ q ∈ B, g₂ q ≤ 1 / 400 := by
    calc ∑ q ∈ B, g₂ q ≤ ∑ q : Y × Y, g₂ q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => hg₂0 q
      _ = ∑ x, (if T * p x < E x x then p x else 0) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [hg₂]
          split_ifs
          · exact hcol x
          · simp
      _ ≤ E.trace / T := hthr
      _ ≤ N / T := div_le_div_of_nonneg_right htr hTpos.le
      _ = 1 / 400 := by rw [hT]; field_simp
  have htot : 1 / 100 ≤ 4 / 2000 + 1 / 400 + 4 * T * ∑ q ∈ B, p q.1 * p q.2 := by
    calc 1 / 100 ≤ ∑ q ∈ B, coupling p c wp q.1 q.2 := hB
      _ ≤ ∑ q ∈ B, (g₁ q + g₂ q + 4 * T * (p q.1 * p q.2)) := Finset.sum_le_sum hpoint
      _ = ∑ q ∈ B, g₁ q + ∑ q ∈ B, g₂ q + 4 * T * ∑ q ∈ B, p q.1 * p q.2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith
  rw [div_le_iff₀ (by positivity)]
  rw [hT] at htot
  nlinarith

end CommunicationComplexity.SubpolyRank.Local
