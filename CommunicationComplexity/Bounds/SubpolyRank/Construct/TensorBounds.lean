import CommunicationComplexity.Bounds.SubpolyRank.Construct.TensorSpan

/-!
# Symmetry, hypothesis (i), and the input of Lemma 4.1 (§4.3, lines 595–611)

The part `TensorBounds` of `Construct/Pins.lean`, proved (`tensorBounds`): on a cycle
(`CycleHyps`), at every anchor `x`, the tensors `T_s = cycT …` (`Δ_s W` in the damped basis for a
qualified column, `0` otherwise; Luo §4.3, lines 595–597)

* are symmetric (`SymmT`; `Δ_s` treats its arguments alike), `symmT_cycT`;
* satisfy hypothesis (i) of Proposition 3.1 (`CondI`; lines 597–603), `condI_cycT`: by
  `norm_tensT_wPoly_le`, `‖T_s‖ ≤ 2 R^E (16 s/R)^s` for a qualified column (where `a ≥ T⁻¹ > 0`
  and `‖wprev‖ ≤ 2a`); as `16 s ≤ 32 D ≤ D^{10⁵} = R^{1/10}` for `s ≤ 2D`, this is at most
  `B = 4R^E`, and at most `B R^{-9s/10}` for `s > D` (milestone-0 report `sec4a-setup.md`,
  F27–F28);
* give `‖u_y‖ ≤ 1` for `u_y = (T_1, …, T_D)/c₀` (lines 606–610, F30), `norm_uVec_le`:
  `‖u_y‖² ≤ D B²/c₀² ≤ 1` as `c₀ = 1 + √D B`;
* span, as `y` varies, at most `rank F ≤ r` dimensions, both the list `u_y` and each `T_s(y)`
  (lines 610–611, F31), by `TensorSpan.lean`.

Of `CycleHyps` the proof uses only `rank F ≤ r` and that each `wprev x y` is the minimal fit of
stage `jp` (for the spans). It holds for every `c_*` and every `r`: no threshold is needed (the
regime is met with `c_* ≤ 1` and `r₀ = 0`). When `E = 0` the symmetry and (i) are vacuous
(`D = 0`).
-/
namespace CommunicationComplexity.SubpolyRank.Construct

namespace Tensor

open Heat
open scoped InnerProductSpace

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-! ### Symmetry -/

/-- `Δ_s W` is symmetric in its `s` slots. -/
theorem permT_tensT (gr : τ → ℕ) (base : Finset τ) (g : ℕ) (W : (τ → ℕ) → ℝ) {s : ℕ}
    (σ : Equiv.Perm (Fin s)) : permT σ (tensT gr base g W s) = tensT gr base g W s := by
  ext κ
  show tensT gr base g W s (κ ∘ σ) = tensT gr base g W s κ
  rw [tensT_apply, tensT_apply]
  simp only [Function.comp_apply]
  have h1 : ∑ k, bmon gr base g (κ (σ k)) = ∑ k, bmon gr base g (κ k) :=
    Equiv.sum_comp σ (fun k => bmon gr base g (κ k))
  have h2 : ∏ k, damp (mdeg (bmon gr base g (κ (σ k)))) =
      ∏ k, damp (mdeg (bmon gr base g (κ k))) :=
    Equiv.prod_comp σ (fun k => damp (mdeg (bmon gr base g (κ k))))
  have h3 : ∀ ν, splitCoef ν (fun k => bmon gr base g (κ (σ k))) =
      splitCoef ν (fun k => bmon gr base g (κ k)) := by
    intro ν
    unfold splitCoef
    rw [Equiv.prod_comp σ (fun k => mfact (bmon gr base g (κ k))),
      Equiv.prod_comp σ (fun k => (mdeg (bmon gr base g (κ k))).factorial)]
  rw [h1, h2, h3]

section Cyc

variable (gr : τ → ℕ) (base : Finset τ) (cs : ℝ) (r jp : ℕ)

/-- **Symmetry** (lines 595–597): the tensors of a column are symmetric. -/
theorem symmT_cycT {old : Finset τ} (w : EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
    (w' : EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1)))) :
    SymmT (pE cs r) (cycT gr base cs r jp w w') := by
  intro s _ _ σ
  unfold cycT
  split_ifs
  · exact permT_tensT _ _ _ _ σ
  · ext κ; rfl

end Cyc

/-! ### The constants -/

theorem rR_pos {E : ℕ} (hE : 1 ≤ E) : 0 < rR E := by
  unfold rR dD
  have : (1 : ℝ) ≤ ((20 * E : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 20 * E)
  positivity

theorem bB_nonneg (E : ℕ) : 0 ≤ bB E := by
  unfold bB rR; positivity

/-- `16 s ≤ D^{10⁵} = R^{1/10}` for `s ≤ 2D` (as `32 D ≤ D³` for `D ≥ 20`). -/
theorem sixteen_s_le {E : ℕ} (hE : 1 ≤ E) {s : ℕ} (hs : s ≤ 2 * dD E) :
    16 * (s : ℝ) ≤ (dD E : ℝ) ^ 100000 := by
  have hD : (20 : ℝ) ≤ dD E := by
    unfold dD; push_cast
    have : (1 : ℝ) ≤ E := by exact_mod_cast hE
    linarith
  have hs' : (s : ℝ) ≤ 2 * dD E := by exact_mod_cast hs
  have h3 : (dD E : ℝ) ^ 3 ≤ (dD E : ℝ) ^ 100000 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have h32 : 32 * (dD E : ℝ) ≤ (dD E : ℝ) ^ 3 := by
    have : (32 : ℝ) ≤ (dD E : ℝ) ^ 2 := by nlinarith
    calc 32 * (dD E : ℝ) ≤ (dD E : ℝ) ^ 2 * dD E :=
          mul_le_mul_of_nonneg_right this (by linarith)
      _ = (dD E : ℝ) ^ 3 := by ring
  linarith

/-- `16 s ≤ R` for `s ≤ 2D`. -/
theorem sixteen_s_le_rR {E : ℕ} (hE : 1 ≤ E) {s : ℕ} (hs : s ≤ 2 * dD E) :
    16 * (s : ℝ) ≤ rR E := by
  have hD : (1 : ℝ) ≤ dD E := by
    unfold dD; push_cast
    have : (1 : ℝ) ≤ E := by exact_mod_cast hE
    linarith
  refine (sixteen_s_le hE hs).trans ?_
  unfold rR
  exact pow_le_pow_right₀ hD (by norm_num)

/-- `R^{-9s/10} = (D^{900000 s})⁻¹`, for `E ≥ 1` (where `R > 0`). -/
theorem rR_rpow_neg {E : ℕ} (_hE : 1 ≤ E) (s : ℕ) :
    rR E ^ (-(9 * (s : ℝ) / 10)) = ((dD E : ℝ) ^ (900000 * s))⁻¹ := by
  unfold rR
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_neg (by positivity)]
  congr 1
  push_cast; ring

/-- For `s ≤ 2D`: `(16 s/R)^s ≤ R^{-9s/10}` (line 603, F28). -/
theorem ratio_pow_le {E : ℕ} (hE : 1 ≤ E) {s : ℕ} (hs : s ≤ 2 * dD E) :
    (16 * (s : ℝ) / rR E) ^ s ≤ rR E ^ (-(9 * (s : ℝ) / 10)) := by
  rw [rR_rpow_neg hE]
  have hD : (0 : ℝ) < dD E := by
    unfold dD; push_cast
    have : (1 : ℝ) ≤ E := by exact_mod_cast hE
    linarith
  have hRs : rR E ^ s = ((dD E : ℝ) ^ 100000) ^ s * (dD E : ℝ) ^ (900000 * s) := by
    unfold rR
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  have h16 : (16 * (s : ℝ)) ^ s ≤ ((dD E : ℝ) ^ 100000) ^ s :=
    pow_le_pow_left₀ (by positivity) (sixteen_s_le hE hs) s
  rw [div_pow, hRs, div_le_iff₀ (by positivity)]
  calc (16 * (s : ℝ)) ^ s ≤ ((dD E : ℝ) ^ 100000) ^ s := h16
    _ = ((dD E : ℝ) ^ (900000 * s))⁻¹ * (((dD E : ℝ) ^ 100000) ^ s *
          (dD E : ℝ) ^ (900000 * s)) := by
        field_simp

/-! ### Hypothesis (i) -/

section Cyc

variable (gr : τ → ℕ) (base : Finset τ) (cs : ℝ) (r jp : ℕ)

/-- **Hypothesis (i)** (lines 597–603): the tensors of a column satisfy (i). For a qualified
column `a ≥ T⁻¹ > 0` and `‖wprev‖ ≤ 2a`, so `‖T_s‖ ≤ 2R^E (16 s/R)^s`; for other columns
`T_s = 0`. -/
theorem condI_cycT {old : Finset τ} (w : EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
    (w' : EuclideanSpace ℝ (Mon gr old (pG cs r (jp + 1)))) :
    CondI (pE cs r) (cycT gr base cs r jp w w') := by
  intro s hs1 hs2
  have hE : 1 ≤ pE cs r := by unfold dD at hs2; omega
  have hR := rR_pos hE
  have hB := bB_nonneg (pE cs r)
  have hrp : 0 ≤ rR (pE cs r) ^ (-(9 * (s : ℝ) / 10)) := Real.rpow_nonneg hR.le _
  unfold cycT
  split_ifs with hQ
  · obtain ⟨hT, h2⟩ := hQ
    have hTpos : 0 < pT cs r := by unfold pT; positivity
    have ha : 0 < ‖w'‖ := lt_of_lt_of_le (inv_pos.2 hTpos) hT
    have hsR := sixteen_s_le_rR hE hs2
    have hb := norm_tensT_wPoly_le gr base cs r jp (g0 (pE cs r) (pG cs r (jp + 1))) w ha h2 hR
      hsR
    have hx0 : 0 ≤ 16 * (s : ℝ) / rR (pE cs r) := by positivity
    have hx1 : 16 * (s : ℝ) / rR (pE cs r) ≤ 1 := by rw [div_le_one hR]; exact hsR
    have hxs : (16 * (s : ℝ) / rR (pE cs r)) ^ s ≤ 1 := pow_le_one₀ hx0 hx1
    have hRE : 0 ≤ rR (pE cs r) ^ pE cs r := by positivity
    refine ⟨?_, fun _ => ?_⟩
    · calc _ ≤ 2 * rR (pE cs r) ^ pE cs r * (16 * s / rR (pE cs r)) ^ s := hb
        _ ≤ 2 * rR (pE cs r) ^ pE cs r * 1 := mul_le_mul_of_nonneg_left hxs (by positivity)
        _ ≤ bB (pE cs r) := by unfold bB; linarith
    · calc _ ≤ 2 * rR (pE cs r) ^ pE cs r * (16 * s / rR (pE cs r)) ^ s := hb
        _ ≤ 2 * rR (pE cs r) ^ pE cs r * rR (pE cs r) ^ (-(9 * (s : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_left (ratio_pow_le hE hs2) (by positivity)
        _ ≤ bB (pE cs r) * rR (pE cs r) ^ (-(9 * (s : ℝ) / 10)) := by
            unfold bB
            exact mul_le_mul_of_nonneg_right (by linarith) hrp
  · simp only [norm_zero]
    exact ⟨hB, fun _ => mul_nonneg hB hrp⟩

end Cyc

/-! ### `u_y` lies in the unit ball -/

/-- **`‖u_y‖ ≤ 1`** (lines 606–610, F30): if `‖T_s‖ ≤ B` for `1 ≤ s ≤ D`, then
`‖(T_1, …, T_D)/c₀‖² ≤ D B²/c₀² ≤ 1`, as `c₀ = 1 + √D B`. -/
theorem norm_uVec_le {n : ℕ} (E : ℕ) (T : ∀ s, VT n s)
    (hT : ∀ s, 1 ≤ s → s ≤ dD E → ‖T s‖ ≤ bB E) : ‖uVec E T‖ ≤ 1 := by
  have hsq : ‖uVec E T‖ ^ 2 = ((c0 E)⁻¹) ^ 2 * ∑ s : Fin (dD E), ‖T (s.1 + 1)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp only [uVec, PiLp.toLp_apply]
    ring
  have hB := bB_nonneg E
  have hc0 : 0 < c0 E := by unfold c0; positivity
  have hsum : ∑ s : Fin (dD E), ‖T (s.1 + 1)‖ ^ 2 ≤ (dD E : ℝ) * bB E ^ 2 := by
    calc _ ≤ ∑ _s : Fin (dD E), bB E ^ 2 :=
          Finset.sum_le_sum fun s _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hT _ (by omega) (by omega)) 2
      _ = _ := by simp
  have hc0sq : (dD E : ℝ) * bB E ^ 2 ≤ c0 E ^ 2 := by
    have hy : (Real.sqrt (dD E) * bB E) ^ 2 = (dD E : ℝ) * bB E ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hy0 : 0 ≤ Real.sqrt (dD E) * bB E := mul_nonneg (Real.sqrt_nonneg _) hB
    unfold c0
    nlinarith
  have h1 : ‖uVec E T‖ ^ 2 ≤ 1 := by
    rw [hsq]
    calc ((c0 E)⁻¹) ^ 2 * ∑ s : Fin (dD E), ‖T (s.1 + 1)‖ ^ 2
        ≤ ((c0 E)⁻¹) ^ 2 * ((dD E : ℝ) * bB E ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ ((c0 E)⁻¹) ^ 2 * c0 E ^ 2 := mul_le_mul_of_nonneg_left hc0sq (by positivity)
      _ = 1 := by field_simp
  nlinarith [norm_nonneg (uVec E T)]

end Tensor

open Tensor

universe u v

/-- **`TensorBounds`** (§4.3, lines 595–611): on a cycle, at every anchor, the tensors
`T_s = cycT …` are symmetric and satisfy hypothesis (i) of Proposition 3.1, `‖u_y‖ ≤ 1`, and both
the `u_y` and each `T_s(y)` span at most `r` dimensions. It holds for every `c_*` and every `r`. -/
theorem tensorBounds : TensorBounds.{u, v} := by
  refine ⟨1, one_pos, fun cs _ _ => ⟨0, fun r _ => ?_⟩⟩
  intro jp _ _ X Y _ _ F τ _ _ gr base old room C p wprev wcur hC x
  obtain ⟨-, hrank, -, -, -, -, -, -, -, hfit, -⟩ := hC
  refine ⟨fun y => symmT_cycT gr base cs r jp _ _, fun y => condI_cycT gr base cs r jp _ _,
    fun y => norm_uVec_le _ _ fun s hs1 hs2 =>
      (condI_cycT gr base cs r jp (wprev x y) (wcur x y) s hs1 (by omega)).1,
    (finrank_span_uVec_le gr base cs r jp F p wprev wcur hfit x).trans hrank,
    fun s => (finrank_span_cycT_le gr base cs r jp F p wprev wcur hfit x s).trans hrank⟩

end CommunicationComplexity.SubpolyRank.Construct
