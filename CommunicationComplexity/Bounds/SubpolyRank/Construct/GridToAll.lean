import CommunicationComplexity.Bounds.SubpolyRank.Construct.GridFlow

/-!
# (iv) from the grid

The last step of "Verifying the heat hypotheses" (Luo, §4.6, lines 804–808 of the source; the
part `GridToAll` of `Construct/Pins.lean`, cited there as lines 807–812): if every grid value
`g / N` (`N = gridN E = ⌈L^{20}⌉`, `0 ≤ g ≤ N`) of a test of (iv) is at most `L^{-11}`, then every
value on `[0, 1]` is at most `L^{-10}`.

Proof (the paper's): `‖A_s‖ ≤ 2^D L⁵` for `s ≤ D` (`Grid.norm_heatOp_le`, from (3.4), `λ_u ≤ L⁵`
and `‖Φ_u‖ ≤ 1`) and `e^{-tA_s}` is a contraction (`A_s ⪰ 0`), so
`‖Z_s(t) - Z_s(t₀)‖ ≤ 2^D L⁵ B (t - t₀)` (`Grid.norm_heatZ_sub_le`). The test is a bilinear
contraction (`Grid.norm_testT_le`), so between `t₀ = ⌊tN⌋/N` and `t` (`t - t₀ ≤ 1/N ≤ L^{-20}`) it
moves by at most `2 · 2^D L⁵ B² L^{-20}`, and `L^{-11} + 2^{D+1} L⁵ B² L^{-20} ≤ L^{-10}`
(`Grid.grid_arith`, from `2^{D+2} B² ≤ L⁵`, which holds for every `E ≥ 1`).
-/

namespace CommunicationComplexity.SubpolyRank.Construct

open Heat

namespace Grid

/-- `R ≥ 2` for `E ≥ 1`. -/
theorem two_le_rR {E : ℕ} (hE : 1 ≤ E) : (2 : ℝ) ≤ rR E := by
  have hD := twenty_le_dD hE
  calc (2 : ℝ) ≤ dD E := by linarith
    _ ≤ rR E := le_self_pow₀ (by linarith) (by norm_num)

/-- `L ≥ 2` for `E ≥ 1`. -/
theorem two_le_lL {E : ℕ} (hE : 1 ≤ E) : (2 : ℝ) ≤ lL E := by
  have hR := two_le_rR hE
  calc (2 : ℝ) ≤ rR E := hR
    _ ≤ lL E := le_self_pow₀ (by linarith) (by unfold dD; omega)

/-- `2^{D+2} B² ≤ L⁵` for `E ≥ 1`: `2^{D+2} B² = 2^{D+6} R^{2E}`, `L⁵ = R^{98E} R^{2E}` and
`2^{20E+6} ≤ 2^{98E} ≤ R^{98E}`. -/
theorem two_pow_mul_bB_sq_le {E : ℕ} (hE : 1 ≤ E) :
    (2 : ℝ) ^ (dD E + 2) * bB E ^ 2 ≤ lL E ^ 5 := by
  have hR := two_le_rR hE
  have h1 : (2 : ℝ) ^ (dD E + 2) * bB E ^ 2 = 2 ^ (dD E + 6) * rR E ^ (2 * E) := by
    unfold bB; ring
  have h2 : lL E ^ 5 = rR E ^ (98 * E) * rR E ^ (2 * E) := by
    unfold lL dD; rw [← pow_mul, ← pow_add]; congr 1; ring
  have h3 : (2 : ℝ) ^ (dD E + 6) ≤ rR E ^ (98 * E) :=
    (pow_le_pow_right₀ one_le_two (by unfold dD; omega)).trans
      (pow_le_pow_left₀ zero_le_two hR _)
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith) _)

/-- The final arithmetic: for `0 ≤ δ ≤ L^{-20}`, `L^{-11} + 2 (2^D L⁵ B δ) B ≤ L^{-10}`. -/
theorem grid_arith {E : ℕ} (hE : 1 ≤ E) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ * lL E ^ 20 ≤ 1) :
    (lL E ^ 11)⁻¹ + 2 * (2 ^ dD E * lL E ^ 5 * bB E * δ) * bB E ≤ (lL E ^ 10)⁻¹ := by
  have hℓ := two_le_lL hE
  have hK := two_pow_mul_bB_sq_le hE
  have hP : 0 < lL E ^ 10 := by positivity
  have h5 : 0 ≤ lL E ^ 5 := by positivity
  have ht2 : 2 * (2 ^ dD E * lL E ^ 5 * bB E * δ) * bB E ≤ lL E ^ 10 * δ / 2 := by
    have e1 : 2 * (2 ^ dD E * lL E ^ 5 * bB E * δ) * bB E =
        (2 ^ (dD E + 2) * bB E ^ 2) * lL E ^ 5 * δ / 2 := by ring
    have e2 : lL E ^ 10 * δ / 2 = lL E ^ 5 * lL E ^ 5 * δ / 2 := by ring
    rw [e1, e2]
    have : (2 ^ (dD E + 2) * bB E ^ 2) * lL E ^ 5 * δ ≤ lL E ^ 5 * lL E ^ 5 * δ := by
      gcongr
    have h0 : 0 ≤ lL E ^ 5 * lL E ^ 5 * δ := by positivity
    linarith
  have hδ' : lL E ^ 10 * δ ≤ (lL E ^ 10)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hP]
    calc lL E ^ 10 * δ * lL E ^ 10 = δ * lL E ^ 20 := by ring
      _ ≤ 1 := hδ
  have h11 : (lL E ^ 11)⁻¹ ≤ (lL E ^ 10)⁻¹ / 2 := by
    rw [div_eq_mul_inv, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    calc lL E ^ 10 * 2 ≤ lL E ^ 10 * lL E := mul_le_mul_of_nonneg_left hℓ hP.le
      _ = lL E ^ 11 := by ring
  linarith

end Grid

/-- **(iv) from the grid** (§4.6, lines 804–808): if every grid value of a test of (iv) is at
most `L^{-11}`, then every value on `[0, 1]` is at most `L^{-10}`. -/
theorem gridToAll : GridToAll := by
  intro E hE n μ _ _ Φ hΦ T hT a b s' l' F ha hb hs hl hgrid t ht
  obtain ⟨ht0, ht1⟩ := ht
  -- the grid point below `t`
  have hL20 : lL E ^ 20 ≤ (gridN E : ℝ) := Nat.le_ceil _
  have hLpos : 0 < lL E ^ 20 := by have := Grid.two_le_lL hE; positivity
  have hNpos : (0 : ℝ) < gridN E := hLpos.trans_le hL20
  have hg1 : (⌊t * gridN E⌋₊ : ℝ) ≤ t * gridN E := Nat.floor_le (by positivity)
  have hg2 : t * gridN E < ⌊t * gridN E⌋₊ + 1 := Nat.lt_floor_add_one _
  have hgN : ⌊t * gridN E⌋₊ ≤ gridN E := by
    have : (⌊t * gridN E⌋₊ : ℝ) ≤ gridN E := hg1.trans (by nlinarith)
    exact_mod_cast this
  have hgrid' := hgrid _ hgN
  set t₀ : ℝ := (⌊t * gridN E⌋₊ : ℝ) / gridN E with ht₀
  have ht00 : 0 ≤ t₀ := by positivity
  have ht0t : t₀ ≤ t := by rw [ht₀, div_le_iff₀ hNpos]; exact hg1
  have hδ : (t - t₀) * lL E ^ 20 ≤ 1 := by
    have h : (t - t₀) * gridN E < 1 := by
      rw [sub_mul, ht₀, div_mul_cancel₀ _ hNpos.ne']; linarith
    calc (t - t₀) * lL E ^ 20 ≤ (t - t₀) * gridN E :=
          mul_le_mul_of_nonneg_left hL20 (sub_nonneg.mpr ht0t)
      _ ≤ 1 := h.le
  -- the flows
  have hsD : a + s' ≤ 2 * dD E := by omega
  have hlD : b + l' ≤ 2 * dD E := by omega
  have hTs : ‖T (a + s')‖ ≤ bB E := hT _ (by omega) hsD
  have hTl : ‖T (b + l')‖ ≤ bB E := hT _ (by omega) hlD
  have hB0 : 0 ≤ bB E := (norm_nonneg _).trans hTs
  have hZl : ‖heatZ E Φ T (b + l') t‖ ≤ bB E :=
    (Grid.norm_heatZ_le E Φ T _ (ht00.trans ht0t)).trans hTl
  have hZs0 : ‖heatZ E Φ T (a + s') t₀‖ ≤ bB E := (Grid.norm_heatZ_le E Φ T _ ht00).trans hTs
  have hL5 : 0 ≤ lL E ^ 5 := by have := Grid.two_le_lL hE; positivity
  have hdt : 0 ≤ t - t₀ := sub_nonneg.mpr ht0t
  have hdS : ‖heatZ E Φ T (a + s') t - heatZ E Φ T (a + s') t₀‖ ≤
      2 ^ dD E * lL E ^ 5 * bB E * (t - t₀) := by
    refine (Grid.norm_heatZ_sub_le hE Φ hΦ T hsD ht00 ht0t).trans ?_
    have : (2 : ℝ) ^ (a + s') ≤ 2 ^ dD E := pow_le_pow_right₀ one_le_two hs
    gcongr
  have hdL : ‖heatZ E Φ T (b + l') t - heatZ E Φ T (b + l') t₀‖ ≤
      2 ^ dD E * lL E ^ 5 * bB E * (t - t₀) := by
    refine (Grid.norm_heatZ_sub_le hE Φ hΦ T hlD ht00 ht0t).trans ?_
    have : (2 : ℝ) ^ (b + l') ≤ 2 ^ dD E := pow_le_pow_right₀ one_le_two hl
    gcongr
  -- the test at `t` from the test at `t₀`
  have hsplit : testT F (heatZ E Φ T (a + s') t) (heatZ E Φ T (b + l') t) =
      testT F (heatZ E Φ T (a + s') t₀) (heatZ E Φ T (b + l') t₀) +
        (testT F (heatZ E Φ T (a + s') t - heatZ E Φ T (a + s') t₀) (heatZ E Φ T (b + l') t) +
          testT F (heatZ E Φ T (a + s') t₀)
            (heatZ E Φ T (b + l') t - heatZ E Φ T (b + l') t₀)) := by
    rw [Grid.testT_sub_left, Grid.testT_sub_right]
    abel
  set C := 2 ^ dD E * lL E ^ 5 * bB E * (t - t₀)
  have hC : 0 ≤ C := by positivity
  calc ‖testT F (heatZ E Φ T (a + s') t) (heatZ E Φ T (b + l') t)‖
      ≤ ‖testT F (heatZ E Φ T (a + s') t₀) (heatZ E Φ T (b + l') t₀)‖ +
          (‖testT F (heatZ E Φ T (a + s') t - heatZ E Φ T (a + s') t₀)
              (heatZ E Φ T (b + l') t)‖ +
            ‖testT F (heatZ E Φ T (a + s') t₀)
              (heatZ E Φ T (b + l') t - heatZ E Φ T (b + l') t₀)‖) := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ (lL E ^ 11)⁻¹ + (C * bB E + bB E * C) := by
        refine add_le_add hgrid' (add_le_add ?_ ?_)
        · exact (Grid.norm_testT_le F _ _).trans (mul_le_mul hdS hZl (norm_nonneg _) hC)
        · exact (Grid.norm_testT_le F _ _).trans (mul_le_mul hZs0 hdL (norm_nonneg _) hB0)
    _ = (lL E ^ 11)⁻¹ + 2 * C * bB E := by ring
    _ ≤ (lL E ^ 10)⁻¹ := Grid.grid_arith hE hdt hδ

end CommunicationComplexity.SubpolyRank.Construct
