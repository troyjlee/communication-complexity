import CommunicationComplexity.Bounds.SubpolyRank.Samples.LowRankSpread
import CommunicationComplexity.Bounds.SubpolyRank.Samples.LowRankConstants
import CommunicationComplexity.Bounds.SubpolyRank.Samples.Entropy

/-!
# §5.2: finding a low-rank projection

The pinned step `LowRankProjection` of Lemma 4.1 (§5.2 of the paper, lines 919–982, data
(5.3)–(5.4)), proved here as `lowRankProjection`.

Put `L = ln k / 4`, `κ = k^{1/4} = e^L`, `δ = κ^{-1/128}` and `√δ = k^{-1/1024}`. From a test `M`
with `E_{p,p} g ≤ 1/k` and `E_p g(i, i) > √δ` (`g(i, j) = quad M (u_i ⊗ u_j)`):

* the event `E = {g(i, i) ≥ √δ / 2}` has mass `> √δ / 2` (`mass_gt_of_mean_gt`, line 923);
* the entropy restriction of §5.1 (`exists_regular`) on the list `d_i = u_i ⊗ u_i` at `K = κ`,
  inside `E`, gives `ν` with the mgf bound (5.2) on `d` (lines 924–925); the dimension of the
  span of the `d_i` is at most `(dim span u)²` (`finrank_span_tv_le`);
* Jensen and `ν ≤ p / m` give `E_{ν,ν} g ≤ η` (`mean_le_of_mgf`, lines 927–931);
* `core_of_spread` (in `LowRankSpread`, then `core_of_window` in `LowRankWindow`) produces the
  core, with `m = ⌈L²⌉` dyadic classes and omitted mass `ε = κ^{-3}`; the constants are checked in
  `LowRankConstants`.

The threshold `k₀ = e^{4 max(L₀, 5)}` is existential (`L₀` from `constants`).
-/

namespace CommunicationComplexity.SubpolyRank.Samples.LowRank

open Matrix Real

section StageA

variable {Y : Type*} [Fintype Y]

/-- If `g ≤ 1` and `E_p g > s ≥ 0`, the event `{g ≥ s/2}` has mass above `s/2`. -/
theorem mass_gt_of_mean_gt (p : FinDist Y) {g : Y → ℝ} (hg : ∀ y, g y ≤ 1) {s : ℝ} (hs : 0 ≤ s)
    (h : s < ∑ y, p.prob y * g y) : s / 2 < p.eventMass {y | s / 2 ≤ g y} := by
  classical
  have h1 : ∀ y, p.prob y * g y ≤ (if y ∈ {y | s / 2 ≤ g y} then p.prob y else 0) +
      p.prob y * (s / 2) := fun y => by
    have hp := p.nonneg y
    split_ifs with hy
    · nlinarith [hg y]
    · simp only [Set.mem_ofPred_eq, not_le] at hy
      nlinarith
  have h2 : ∑ y, p.prob y * g y ≤ p.eventMass {y | s / 2 ≤ g y} + s / 2 := by
    calc ∑ y, p.prob y * g y ≤ ∑ y, ((if y ∈ {y | s / 2 ≤ g y} then p.prob y else 0) +
          p.prob y * (s / 2)) := Finset.sum_le_sum fun y _ => h1 y
      _ = p.eventMass {y | s / 2 ≤ g y} + s / 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_eq_one, one_mul,
            FinDist.eventMass_eq_sum_ite]
  linarith

/-- **Jensen's inequality and a density bound** (line 927). If `ν ≤ p/m` pointwise and
`E_{p,p}[e^{k g / 64}] ≤ 2`, then `E_{ν,ν}[g] ≤ (64/k)(ln 2 - 2 ln m)`. -/
theorem mean_le_of_mgf (p ν : FinDist Y) {m : ℝ} (hm : 0 < m)
    (hν : ∀ y, ν.prob y ≤ p.prob y / m) (g : Y → Y → ℝ) {k : ℝ} (hk : 0 < k)
    (h : ∑ y, ∑ y', p.prob y * p.prob y' * exp (k * g y y' / 64) ≤ 2) :
    ∑ y, ∑ y', ν.prob y * ν.prob y' * g y y' ≤ 64 / k * (log 2 - 2 * log m) := by
  have h1 : ∑ y, ∑ y', ν.prob y * ν.prob y' * exp (k * g y y' / 64) ≤ 2 / m ^ 2 := by
    calc ∑ y, ∑ y', ν.prob y * ν.prob y' * exp (k * g y y' / 64)
        ≤ ∑ y, ∑ y', p.prob y / m * (p.prob y' / m) * exp (k * g y y' / 64) :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ =>
            mul_le_mul_of_nonneg_right (mul_le_mul (hν y) (hν y') (ν.nonneg _)
              (div_nonneg (p.nonneg _) hm.le)) (exp_pos _).le
      _ = (∑ y, ∑ y', p.prob y * p.prob y' * exp (k * g y y' / 64)) / m ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun y' _ => ?_
          field_simp
      _ ≤ 2 / m ^ 2 := div_le_div_of_nonneg_right h (by positivity)
  have hJ : exp (∑ y, ∑ y', ν.prob y * ν.prob y' * (k * g y y' / 64)) ≤
      ∑ y, ∑ y', ν.prob y * ν.prob y' * exp (k * g y y' / 64) := by
    have := exp_sum_le (I := Y × Y) (w := fun q => ν.prob q.1 * ν.prob q.2)
      (X := fun q => k * g q.1 q.2 / 64) (fun q => mul_nonneg (ν.nonneg _) (ν.nonneg _))
      (by rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum, ν.sum_eq_one, mul_one])
    simpa only [Fintype.sum_prod_type] using this
  have h2 : ∑ y, ∑ y', ν.prob y * ν.prob y' * (k * g y y' / 64) ≤ log 2 - 2 * log m := by
    have h3 := hJ.trans h1
    have h4 : 0 < 2 / m ^ 2 := by positivity
    have h5 := (le_log_iff_exp_le h4).2 h3
    rwa [log_div (by norm_num) (by positivity), log_pow, Nat.cast_ofNat] at h5
  have e : ∑ y, ∑ y', ν.prob y * ν.prob y' * (k * g y y' / 64) =
      k / 64 * ∑ y, ∑ y', ν.prob y * ν.prob y' * g y y' := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y' _ => by ring
  rw [e] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hk]
  nlinarith

/-- The law conditioned twice is at most `p / (p(E) p(S | E))`. -/
theorem cond_cond_prob_le (p : FinDist Y) {E S : Set Y} (hE : 0 < p.eventMass E)
    (hS : 0 < (p.cond E hE).eventMass S) (y : Y) :
    ((p.cond E hE).cond S hS).prob y ≤
      p.prob y / (p.eventMass E * (p.cond E hE).eventMass S) := by
  rw [FinDist.cond_prob]
  have h1 : S.indicator (p.cond E hE).prob y ≤ (p.cond E hE).prob y :=
    Set.indicator_le_self' (fun y _ => ((p.cond E hE).nonneg y)) y
  have h2 : (p.cond E hE).prob y ≤ p.prob y / p.eventMass E := by
    rw [FinDist.cond_prob]
    exact div_le_div_of_nonneg_right
      (Set.indicator_le_self' (fun y _ => p.nonneg y) y) hE.le
  calc S.indicator (p.cond E hE).prob y / (p.cond E hE).eventMass S
      ≤ (p.prob y / p.eventMass E) / (p.cond E hE).eventMass S :=
        div_le_div_of_nonneg_right (h1.trans h2) hS.le
    _ = p.prob y / (p.eventMass E * (p.cond E hE).eventMass S) := by rw [div_div]

end StageA

/-- `dl (exp L) = exp(-L/128)`. -/
theorem dl_exp (L : ℝ) : dl (exp L) = exp (-(L / 128)) := by
  rw [dl_def, rpow_def_of_pos (exp_pos L), log_exp]
  congr 1
  ring

/-- `d (2^m)⁻¹ ≤ e^{-3L}` when `d ≤ e^{1.6·10⁻⁷ L²}`, `m ≥ L²` and `L ≥ 5`. -/
theorem le_of_classes {d L : ℝ} {m : ℕ} (hd : d ≤ exp (1.6e-7 * L ^ 2)) (hm : L ^ 2 ≤ m)
    (hL : 5 ≤ L) : d * ((2 : ℝ) ^ m)⁻¹ ≤ exp (-(3 * L)) := by
  have h2 : ((2 : ℝ) ^ m)⁻¹ = exp (-(m * log 2)) := by
    rw [← rpow_natCast, rpow_def_of_pos two_pos, ← exp_neg]
    ring_nf
  have hlog2 := log_two_gt_d9
  have h3 : ((2 : ℝ) ^ m)⁻¹ ≤ exp (-(L ^ 2 * log 2)) := by
    rw [h2]
    exact exp_le_exp.2 (by nlinarith)
  calc d * ((2 : ℝ) ^ m)⁻¹ ≤ exp (1.6e-7 * L ^ 2) * exp (-(L ^ 2 * log 2)) :=
        mul_le_mul hd h3 (by positivity) (exp_pos _).le
    _ = exp (1.6e-7 * L ^ 2 - L ^ 2 * log 2) := by rw [← exp_add]; ring_nf
    _ ≤ exp (-(3 * L)) := exp_le_exp.2 (by nlinarith)

end CommunicationComplexity.SubpolyRank.Samples.LowRank

namespace CommunicationComplexity.SubpolyRank.Samples

open Matrix Real LowRank

/-- **§5.2, finding a low-rank projection** (lines 919–982): the pinned step
`LowRankProjection` of Lemma 4.1. For `k` beyond a threshold, a list `u` of vectors of norm
`≤ 1` with `log(2 + 2 dim span u) ≤ 10⁻⁸ (log k)²` and the mgf bound at `k`, and a contraction
test `M` with independent response `≤ 1/k` and repeated response `> k^{-1/1024}`, yield a
`Core (k^{1/4}) (2 + 2 dim span u)`: the data (5.3)–(5.4). -/
theorem lowRankProjection : LowRankProjection := by
  obtain ⟨L₀, hL₀⟩ := constants
  refine ⟨exp (4 * max L₀ 5), fun k hk Y _ p ι _ _ u hu hlogN hmgf M hM hind hrep => ?_⟩
  classical
  have hk0 : 0 < k := lt_of_lt_of_le (exp_pos _) hk
  set L := log k / 4 with hLdef
  have hlk : log k = 4 * L := by rw [hLdef]; ring
  have hL : max L₀ 5 ≤ L := by
    have := log_le_log (exp_pos _) hk
    rw [log_exp] at this
    linarith
  have hL5 : 5 ≤ L := le_trans (le_max_right _ _) hL
  have hkL : k = exp (4 * L) := by rw [← hlk, exp_log hk0]
  have hκ : k ^ (1 / 4 : ℝ) = exp L := by
    rw [rpow_def_of_pos hk0, hlk]; congr 1; ring
  have hs : k ^ (-(1 / 1024 : ℝ)) = exp (-(L / 256)) := by
    rw [rpow_def_of_pos hk0, hlk]; congr 1; ring
  rw [hκ]
  rw [hs] at hrep
  set dn := Module.finrank ℝ (Submodule.span ℝ (Set.range u)) with hdn
  set N : ℝ := 2 + 2 * (dn : ℝ) with hN
  set κ := exp L with hκdef
  set s := exp (-(L / 256)) with hsdef
  have hκ0 : 0 < κ := exp_pos L
  have hs0 : 0 < s := exp_pos _
  have hN0 : 0 < N := by positivity
  have hlogN' : log N ≤ 1.6e-7 * L ^ 2 := by
    have := hlogN
    rw [hlk] at this
    linarith
  -- the test on the list `u`
  set g : Y → Y → ℝ := fun y y' => quad M (tv (u y) (u y')) with hg
  have hg1 : ∀ y y', g y y' ≤ 1 := fun y y' => by
    calc g y y' ≤ tv (u y) (u y') ⬝ᵥ tv (u y) (u y') := quad_le_of_isContr hM _
      _ = (u y ⬝ᵥ u y) * (u y' ⬝ᵥ u y') := tv_dotProduct _ _
      _ ≤ 1 * 1 := mul_le_mul (hu y) (hu y') (dotProduct_self_star_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  -- the event of large repeated response
  set E : Set Y := {y | s / 2 ≤ g y y} with hEdef
  have hE : s / 2 < p.eventMass E :=
    mass_gt_of_mean_gt p (g := fun y => g y y) (fun y => hg1 y y) hs0.le hrep
  have hE0 : 0 < p.eventMass E := lt_trans (by positivity) hE
  -- the second entropy restriction, on the list `u ⊗ u` at `K = κ`
  set d : Y → ι × ι → ℝ := fun y => tv (u y) (u y) with hddef
  have hd : ∀ y, d y ⬝ᵥ d y ≤ 1 := fun y => by
    rw [hddef, tv_dotProduct]
    calc (u y ⬝ᵥ u y) * (u y ⬝ᵥ u y) ≤ 1 * 1 :=
          mul_le_mul (hu y) (hu y) (dotProduct_self_star_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨S, hS0, hSmass, hreg⟩ := exists_regular (p.cond E hE0) hd hκ0
  set ν := (p.cond E hE0).cond S hS0 with hνdef
  have hmgfν : MgfBound ν d κ := mgfBound_of_regular hd hκ0 hreg
  set m := p.eventMass E * (p.cond E hE0).eventMass S with hmdef
  have hm0 : 0 < m := mul_pos hE0 hS0
  have hνle : ∀ y, ν.prob y ≤ p.prob y / m := cond_cond_prob_le p hE0 hS0
  have hνE : ∀ y, 0 < ν.prob y → y ∈ E := fun y hy => by
    have h1 := lt_of_lt_of_le hy (hνle y)
    by_contra hyE
    have h2 : ν.prob y ≤ (p.cond E hE0).prob y / (p.cond E hE0).eventMass S := by
      rw [hνdef, FinDist.cond_prob]
      exact div_le_div_of_nonneg_right
        (Set.indicator_le_self' (fun y _ => ((p.cond E hE0).nonneg y)) y) hS0.le
    rw [FinDist.cond_prob_of_notMem _ _ hyE, zero_div] at h2
    linarith
  -- the repeated response under `ν`
  have hdiag : s / 2 ≤ ∑ y, ν.prob y * quad M (tv (u y) (u y)) := by
    calc s / 2 = ∑ y, ν.prob y * (s / 2) := by rw [← Finset.sum_mul, ν.sum_eq_one, one_mul]
      _ ≤ ∑ y, ν.prob y * quad M (tv (u y) (u y)) := Finset.sum_le_sum fun y _ => by
          rcases (ν.nonneg y).lt_or_eq with hy | hy
          · exact mul_le_mul_of_nonneg_left (hνE y hy) hy.le
          · rw [← hy, zero_mul, zero_mul]
  -- the independent response under `ν` (Jensen)
  have hJ := mean_le_of_mgf p ν hm0 hνle g hk0 (hmgf M hM hind)
  set D := Module.finrank ℝ (Submodule.span ℝ (Set.range d)) with hDdef
  have hD : (D : ℝ) ≤ (dn : ℝ) ^ 2 := by exact_mod_cast finrank_span_tv_le u
  have hlogD : log (1 + D) ≤ 2 * (1.6e-7 * L ^ 2) := by
    have h1 : (1 : ℝ) + D ≤ N ^ 2 := by
      rw [hN]
      nlinarith [Nat.cast_nonneg (α := ℝ) dn]
    calc log (1 + D) ≤ log (N ^ 2) := log_le_log (by positivity) h1
      _ = 2 * log N := by rw [log_pow]; norm_num
      _ ≤ 2 * (1.6e-7 * L ^ 2) := by linarith
  have hlogm : -(L / 256) - log 2 - κ * log (1 + D) ≤ log m := by
    have h1 : s / 2 * exp (-(κ * log (1 + D))) ≤ m :=
      mul_le_mul hE.le hSmass (exp_pos _).le hE0.le
    have h2 := log_le_log (by positivity) h1
    rwa [log_mul (by positivity) (exp_pos _).ne', log_div hs0.ne' two_ne_zero, hsdef, log_exp,
      log_exp] at h2
  set η := 64 * exp (-(4 * L)) * (3 * log 2 + L / 128 + 4 * 1.6e-7 * κ * L ^ 2) with hηdef
  have hη : ∑ y, ∑ y', ν.prob y * ν.prob y' * quad M (tv (u y) (u y')) ≤ η := by
    refine hJ.trans ?_
    rw [hkL, hηdef, div_eq_mul_inv, ← exp_neg]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  -- the constants
  obtain ⟨hc1, hc2⟩ := hL₀ L (le_trans (le_max_left _ _) hL)
  set mc := ⌈L ^ 2⌉₊ with hmcdef
  have hmc1 : L ^ 2 ≤ mc := Nat.le_ceil _
  have hmc2 : (mc : ℝ) ≤ L ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg L)).le
  have hmc0 : 0 < mc := Nat.ceil_pos.2 (by positivity)
  have hdnN : (dn : ℝ) ≤ N := by rw [hN]; linarith [Nat.cast_nonneg (α := ℝ) dn]
  have hNe : N ≤ exp (1.6e-7 * L ^ 2) := by
    calc N = exp (log N) := (exp_log hN0).symm
      _ ≤ exp (1.6e-7 * L ^ 2) := exp_le_exp.2 hlogN'
  refine core_of_spread ν u hu hκ0 hmc0 hdnN
    (le_of_classes (hdnN.trans hNe) hmc1 hL5) ?_ ?_ hmgfν M hM hdiag hη
  · rw [hκdef, dl_exp, hηdef]
    calc 4 * exp L * (64 * exp (-(4 * L)) * (3 * log 2 + L / 128 + 4 * 1.6e-7 * exp L * L ^ 2))
        = 4 * exp L * (64 * exp (-(4 * L)) * (3 * log 2 + L / 128 + 4 * 1.6e-7 * exp L * L ^ 2)) :=
          rfl
      _ ≤ exp (-(L / 128)) := hc1
  · rw [hκdef, dl_exp]
    have h4 : (mc : ℝ) ^ 4 ≤ (L ^ 2 + 1) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmc2 4
    have h5 : 6 * exp (-(L / 128)) * (mc : ℝ) ^ 4 ≤ 6 * exp (-(L / 128)) * (L ^ 2 + 1) ^ 4 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith

end CommunicationComplexity.SubpolyRank.Samples
