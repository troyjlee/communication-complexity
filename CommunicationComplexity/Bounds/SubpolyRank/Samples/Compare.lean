import CommunicationComplexity.Bounds.SubpolyRank.Samples.CompareBounds
import CommunicationComplexity.Bounds.SubpolyRank.Samples.CompareSelect
import CommunicationComplexity.Bounds.SubpolyRank.Samples.CompareNumeric

/-!
# §5.5: comparing the two experiments, (5.7)

The pin `Comparison` of `Pins.lean`: §5.5 of Luo's *A Subpolynomial Bound for the Log-Rank
Problem* (Hexagon 2612.02635v1, lines 1058–1104), from the pins `SymmBound` (§5.3) and
`TailBound` (§5.4): for `κ` large, `ln N ≤ 1.6·10⁻⁷ ln² κ` and a `Core κ N` are contradictory.

Choices (recorded here; the paper leaves some of them open):

* `ε = 1/κ = e^{-x}` with `x = ln κ`, the vectors `z_i = ξ_i ⊗ υ_i` on `W = α × β`, and
  `L₀ = ln(|W|/ε) = ln |W| + x ≤ 3.2·10⁻⁷ x² + x`.
* The scales `l = 2^{J + j}`, `t = 4l`, `j < J = ⌊x/8⌋` (`scl J j = t`); so `l < t`,
  `l/t = 1/4`, `e^{x/16} ≤ t` and `l ≤ e^{x/4} = κ^{1/4}`.
* The bin length `h = t x/1000`, so `θ/φ ≤ e^{5h} = κ^{l/50}` (the paper's `κ^{l/50}`).
* The good scale comes from the telescoping sum (lines 1071–1076) and the averaging over labels
  (line 1077); the bins from `exists_bin` (lines 1077–1079), with `N_b ≤ 2000 L₀/x + 1` bins per
  coordinate.

`select` packages the choice of the scale and of the bins; `core_false` is the comparison of the
lower bound `lower_label` with the upper bound `upper_bound` and the moment step `moment_shift`,
closed by the numerical lemmas `conc_bound` and `final_bound`.
-/

namespace CommunicationComplexity.SubpolyRank.Samples.Compare

open Matrix

/-- The scale `t_j = 4 · 2^{J + j}`. -/
def scl (J j : ℕ) : ℕ := 4 * 2 ^ (J + j)

theorem scl_succ (J j : ℕ) : scl J (j + 1) = scl J j + scl J j := by
  simp only [scl, ← add_assoc, pow_succ]
  ring

theorem scl_pos (J j : ℕ) : 0 < scl J j := by
  unfold scl
  positivity

section Select

variable {Z W : Type} [Fintype Z] [Fintype W] [DecidableEq W]

/-- **The choice of the scale and of the bins** (lines 1071–1079). -/
theorem select [Nonempty W] (π : FinDist Z) (z : Z → W → ℝ)
    (hz : ∀ i, 0 < π.prob i → z i ⬝ᵥ z i = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ}
    (hx : 0 < x) {J : ℕ} (hJ : 1 ≤ J)
    (hJL : 2 * Real.log (Fintype.card W / ε) ≤ J * x / 1000) :
    ∃ j < J, ∃ a b Nb : ℝ, ∃ E : Finset Z, 1 ≤ Nb ∧
      Nb ≤ 2000 * Real.log (Fintype.card W / ε) / x + 1 ∧
      1 / J / Nb ^ 2 ≤ ∑ i ∈ E, π.prob i ∧ b - a < 2 * ((scl J j : ℝ) * x / 1000) ∧
      ∀ i ∈ E, 0 < π.prob i ∧ a ≤ tmean π z ε (scl J j + scl J j) (z i) ∧
        2 * tmean π z ε (scl J j) (z i) < b + (scl J j : ℝ) * x / 1000 := by
  classical
  set L := Real.log (Fintype.card W / ε) with hL
  let good : ℕ → Z → Prop := fun j i =>
    2 * tmean π z ε (scl J j) (z i) - tmean π z ε (scl J (j + 1)) (z i) ≤ (scl J j : ℝ) * x / 1000
  have hcover : ∀ i, 0 < π.prob i → ∃ j ∈ Finset.range J, good j i := fun i hi => by
    have hT : ∀ j, (scl J (j + 1) : ℝ) = 2 * scl J j := fun j => by
      rw [scl_succ]
      push_cast
      ring
    have hT0 : ∀ j, (0 : ℝ) < scl J j := fun j => by exact_mod_cast scl_pos J j
    have hM : ∀ j, 0 ≤ tmean π z ε (scl J j) (z i) := fun j =>
      (tmean_bounds π z hz hε0 hε1 _ (hz i hi)).1
    obtain ⟨j, hj, hg⟩ := exists_good_scale (fun j => tmean π z ε (scl J j) (z i))
      (fun j => (scl J j : ℝ)) hT hT0 hM (tmean_bounds π z hz hε0 hε1 _ (hz i hi)).2 hJ hJL
    exact ⟨j, Finset.mem_range.mpr hj, hg⟩
  obtain ⟨j, hjJ, hmass⟩ := exists_heavy π (Finset.range J)
    (Finset.nonempty_range_iff.mpr (by omega)) good hcover
  rw [Finset.card_range] at hmass
  have hjJ' : j < J := Finset.mem_range.mp hjJ
  set t := scl J j with ht
  have ht0 : (0 : ℝ) < t := by exact_mod_cast scl_pos J j
  set h := (t : ℝ) * x / 1000 with hh
  have hh0 : 0 < h := by positivity
  set G := Finset.univ.filter (fun i => 0 < π.prob i ∧ good j i) with hG
  have hGmass : ∑ i ∈ G, π.prob i = ∑ i, if good j i then π.prob i else 0 := by
    rw [hG, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hg : good j i
    · by_cases hp : 0 < π.prob i
      · simp only [hg, hp, and_self, ite_true]
      · have h0 : π.prob i = 0 := le_antisymm (not_lt.mp hp) (π.nonneg i)
        rw [h0]
        simp
    · simp only [hg, and_false, ite_false]
  have hbd : ∀ i ∈ G, (0 ≤ tmean π z ε (t + t) (z i) ∧ tmean π z ε (t + t) (z i) ≤ 2 * t * L) ∧
      (0 ≤ 2 * tmean π z ε t (z i) ∧ 2 * tmean π z ε t (z i) ≤ 2 * t * L) := fun i hi => by
    have hp := (Finset.mem_filter.mp hi).2.1
    have b1 := tmean_bounds π z hz hε0 hε1 (t + t) (hz i hp)
    have b2 := tmean_bounds π z hz hε0 hε1 t (hz i hp)
    push_cast at b1
    refine ⟨⟨b1.1, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨a, b, hbin⟩ := exists_bin (fun i => π.prob i) π.nonneg G
    (fun i => tmean π z ε (t + t) (z i)) (fun i => 2 * tmean π z ε t (z i)) hh0
    (fun i hi => (hbd i hi).1) (fun i hi => (hbd i hi).2)
  set E := G.filter (fun i => a ≤ tmean π z ε (t + t) (z i) ∧ tmean π z ε (t + t) (z i) < a + h ∧
    b ≤ 2 * tmean π z ε t (z i) ∧ 2 * tmean π z ε t (z i) < b + h) with hE
  set Nb : ℝ := ((⌊2 * t * L / h⌋₊ + 1 : ℕ) : ℝ) with hNb
  have hNb1 : 1 ≤ Nb := by
    rw [hNb]
    exact_mod_cast Nat.le_add_left 1 _
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have hEmass : 1 / J / Nb ^ 2 ≤ ∑ i ∈ E, π.prob i := by
    refine le_trans ?_ hbin
    rw [hGmass]
    exact div_le_div_of_nonneg_right hmass (by positivity)
  have hEpos : 0 < ∑ i ∈ E, π.prob i := lt_of_lt_of_le (by positivity) hEmass
  have hmemE : ∀ i ∈ E, i ∈ G ∧ a ≤ tmean π z ε (t + t) (z i) ∧
      tmean π z ε (t + t) (z i) < a + h ∧ b ≤ 2 * tmean π z ε t (z i) ∧
      2 * tmean π z ε t (z i) < b + h := fun i hi => Finset.mem_filter.mp hi
  refine ⟨j, hjJ', a, b, Nb, E, hNb1, ?_, hEmass, ?_, fun i hi => ?_⟩
  · rw [hNb]
    push_cast
    have hL0 : 0 ≤ L := Real.log_nonneg (by
      rw [le_div_iff₀ hε0, one_mul]
      exact hε1.trans (by exact_mod_cast Fintype.card_pos))
    have hfl := Nat.floor_le (a := 2 * t * L / h)
      (div_nonneg (mul_nonneg (by positivity) hL0) hh0.le)
    have heq : 2 * t * L / h = 2000 * L / x := by
      rw [hh]
      field_simp
      ring
    linarith
  · obtain ⟨i, hi⟩ := Finset.nonempty_of_sum_ne_zero hEpos.ne'
    obtain ⟨hiG, -, hu2, hv1, -⟩ := hmemE i hi
    have hg : good j i := (Finset.mem_filter.mp hiG).2.2
    have hg' : 2 * tmean π z ε t (z i) - tmean π z ε (t + t) (z i) ≤ h := by
      have := hg
      simp only [good, scl_succ] at this
      exact this
    linarith
  · obtain ⟨hiG, hu1, -, -, hv2⟩ := hmemE i hi
    exact ⟨(Finset.mem_filter.mp hiG).2.1, hu1, hv2⟩

end Select

section Core

/-- `δ^{-k} = e^{k ln κ / 128}`. -/
theorem dl_pow_inv {κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    (dl κ ^ k)⁻¹ = Real.exp (k * Real.log κ / 128) := by
  rw [dl, Real.rpow_def_of_pos hκ, ← Real.exp_nat_mul, ← Real.exp_neg]
  congr 1
  ring

/-- **(5.7) for one `κ`**: under the numerical conditions `Good (ln κ)`, a `Core κ N` with
`ln N ≤ 1.6·10⁻⁷ ln² κ` is contradictory. The hypothesis `2 ≤ N` (from the pin) is not used:
`N` enters only through `|α × β| ≤ N²` and the bound on `ln N`. -/
theorem core_false (hS : SymmBound) (hT : TailBound) {κ N : ℝ} (hκ : 0 < κ)
    (hG : Good (Real.log κ)) (_hN : 2 ≤ N) (hlogN : Real.log N ≤ 1.6e-7 * Real.log κ ^ 2)
    (core : Core κ N) : False := by
  classical
  obtain ⟨Z, π, α, β, card_le, P, hs, hi, ξ, υ, C, hwit, hmom⟩ :=
    core
  have hx := hG.x_ge
  have hx0 : 0 < Real.log κ := by linarith
  -- a label of positive mass, so `α × β` is nonempty
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < π.prob i := by
    by_contra hcon
    push Not at hcon
    have : ∑ i, π.prob i ≤ 0 := Finset.sum_nonpos fun i _ => hcon i
    rw [π.sum_eq_one] at this
    norm_num at this
  have hα : Nonempty α := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := (hwit i₀ hi₀).xi_unit
    simp [dotProduct, Finset.univ_eq_empty] at this
  have hβ : Nonempty β := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := (hwit i₀ hi₀).ups_unit
    simp [dotProduct, Finset.univ_eq_empty] at this
  -- `ε = 1/κ` and `L₀ = ln(|W|/ε)`
  have hε0 : 0 < Real.exp (-Real.log κ) := Real.exp_pos _
  have hε1 : Real.exp (-Real.log κ) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hn1 : (1 : ℝ) ≤ Fintype.card (α × β) := by exact_mod_cast Fintype.card_pos
  have hLeq : Real.log (Fintype.card (α × β) / Real.exp (-Real.log κ)) =
      Real.log (Fintype.card (α × β)) + Real.log κ := by
    rw [Real.log_div (by positivity) hε0.ne', Real.log_exp]
    ring
  have hnN : (Fintype.card (α × β) : ℝ) ≤ N ^ 2 := by
    rw [Fintype.card_prod]
    push_cast
    exact card_le
  have hlogn : Real.log (Fintype.card (α × β)) ≤ 3.2e-7 * Real.log κ ^ 2 := by
    have h1 : Real.log (Fintype.card (α × β)) ≤ Real.log (N ^ 2) :=
      Real.log_le_log (by positivity) hnN
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlog0 : 0 ≤ Real.log (Fintype.card (α × β)) := Real.log_nonneg hn1
  have hL1 : Real.log κ ≤ Real.log (Fintype.card (α × β) / Real.exp (-Real.log κ)) := by
    linarith
  have hLmax : Real.log (Fintype.card (α × β) / Real.exp (-Real.log κ)) ≤
      3.2e-7 * Real.log κ ^ 2 + Real.log κ := by
    linarith
  have hz : ∀ i, 0 < π.prob i → zv ξ υ i ⬝ᵥ zv ξ υ i = 1 := fun i hi =>
    dot_tv_self (hwit i hi).xi_unit (hwit i hi).ups_unit
  -- the number of scales `J = ⌊x/8⌋`
  have hJx : (⌊Real.log κ / 8⌋₊ : ℝ) ≤ Real.log κ / 8 := Nat.floor_le (by positivity)
  have hJx' : Real.log κ / 8 - 1 < ⌊Real.log κ / 8⌋₊ := Nat.sub_one_lt_floor _
  have hJ1 : 1 ≤ ⌊Real.log κ / 8⌋₊ := by
    have : (0 : ℝ) < ⌊Real.log κ / 8⌋₊ := by linarith
    exact_mod_cast this
  have hJL : 2 * Real.log (Fintype.card (α × β) / Real.exp (-Real.log κ)) ≤
      ⌊Real.log κ / 8⌋₊ * Real.log κ / 1000 := by
    nlinarith
  obtain ⟨j, hjJ, a, b, Nb, E, hNb1, hNb, hmass, hab, hE⟩ :=
    select π (zv ξ υ) hz hε0 hε1.le hx0 hJ1 hJL
  -- the scales `l = 2^{J + j}`, `t = 4l`, and `h = t x / 1000`
  set J := ⌊Real.log κ / 8⌋₊ with hJ
  set x := Real.log κ with hxdef
  set ε := Real.exp (-x) with hε
  set L := Real.log (Fintype.card (α × β) / ε) with hL
  set l : ℕ := 2 ^ (J + j) with hl
  set t := scl J j with ht
  have htl : t = 4 * l := rfl
  have hl1 : 1 ≤ l := Nat.one_le_two_pow
  have hlt : l < t := by omega
  have ht0 : (0 : ℝ) < t := by exact_mod_cast scl_pos J j
  set h := (t : ℝ) * x / 1000 with hh
  have hh0 : 0 < h := by positivity
  have hX : (dl κ)⁻¹ = Real.exp (x / 128) := by
    have := dl_pow_inv hκ 1
    rw [pow_one] at this
    rw [this]
    congr 1
    push_cast
    ring
  have hX0 : 0 ≤ (dl κ)⁻¹ := by rw [hX]; exact (Real.exp_pos _).le
  -- `t ≥ e^{x/16}` and `l ≤ e^{x/4}`
  have hte : Real.exp (x / 16) ≤ t := by
    have e1 : 1 / 2 ≤ Real.exp (-(1 / 2)) := by linarith [Real.add_one_le_exp (-(1 / 2))]
    have e2 : Real.exp (1 / 2) ≤ 2 := by
      have h2 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by
        rw [← Real.exp_add]
        norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    have e3 : Real.exp (1 / 2) ^ J ≤ (2 : ℝ) ^ (J + j) :=
      (pow_le_pow_left₀ (Real.exp_pos _).le e2 J).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have e4 : Real.exp (1 / 2) ^ J = Real.exp (J * (1 / 2)) := (Real.exp_nat_mul _ _).symm
    have e5 : Real.exp (x / 16) = Real.exp (x / 16 - 1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]
      ring_nf
    have e6 : Real.exp (x / 16 - 1 / 2) ≤ Real.exp (J * (1 / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have ht' : (t : ℝ) = 4 * 2 ^ (J + j) := by
      rw [ht, scl]
      push_cast
      ring
    rw [ht', e5]
    calc Real.exp (x / 16 - 1 / 2) * Real.exp (1 / 2) ≤ Real.exp (J * (1 / 2)) * 2 :=
          mul_le_mul e6 e2 (Real.exp_pos _).le (Real.exp_pos _).le
      _ ≤ 2 ^ (J + j) * 2 := by
          rw [← e4]
          exact mul_le_mul_of_nonneg_right e3 (by norm_num)
      _ ≤ 4 * 2 ^ (J + j) := by
          have : (0 : ℝ) ≤ 2 ^ (J + j) := by positivity
          linarith
  have hle : (l : ℝ) ≤ Real.exp (x / 4) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc (l : ℝ) = 2 ^ (J + j) := by rw [hl]; push_cast; ring
      _ ≤ 2 ^ (2 * J) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ Real.exp 1 ^ (2 * J) := pow_le_pow_left₀ (by norm_num) h2e _
      _ = Real.exp ((2 * J : ℕ) * 1) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (x / 4) := Real.exp_le_exp.mpr (by push_cast; linarith)
  -- the lower bound on `E`
  have hLW : 1 ≤ L := by linarith
  have hlow : ∀ i ∈ E, 1 / 4 ≤ (dl κ)⁻¹ ^ l *
      ((bMat t l P *ᵥ (vProj π (zv ξ υ) ε t (Real.exp (-b - 2 * h)) *ᵥ
        (uProj π (zv ξ υ) ε t (Real.exp (-a + h)) *ᵥ wvec t (zv ξ υ i)))) ⬝ᵥ
      (bMat t l P *ᵥ (vProj π (zv ξ υ) ε t (Real.exp (-b - 2 * h)) *ᵥ
        (uProj π (zv ξ υ) ε t (Real.exp (-a + h)) *ᵥ wvec t (zv ξ υ i))))) := fun i hiE => by
    obtain ⟨hpi, ha, hb⟩ := hE i hiE
    refine lower_label hS hs (hwit i hpi) hlt _ _
      (fun v => dot_specProj_le (eV_mul_transpose π (zv ξ υ) ε t)
        (transpose_mul_eV π (zv ξ υ) ε t) v) ?_
    have h1 := tail_U hT π (zv ξ υ) (fun i hi => (hz i hi).le) hε0 hε1 hLW (by omega : 1 ≤ t)
      (hz i hpi) hh0.le ha
    have h2 := tail_V hT π (zv ξ υ) hz hε0 hε1 hLW (by omega : 1 ≤ t) (hz i hpi) hh0.le hb
    have hlt' : (1 - ((l : ℝ) / (t : ℝ)) ^ 2) = 15 / 16 := by
      have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
      rw [htl]
      push_cast
      field_simp
      ring
    rw [hlt']
    exact conc_bound hG hL1 hLmax hX hte h2 h1 (dot_self_nonneg _) (dot_self_nonneg _)
  -- the upper bound
  have hunit : ∀ i, 0 < π.prob i → ξ i ⬝ᵥ ξ i = 1 ∧ υ i ⬝ᵥ υ i = 1 := fun i hi =>
    ⟨(hwit i hi).xi_unit, (hwit i hi).ups_unit⟩
  have hup := upper_bound π hs hi hunit hε0.le hε1 hlt.le (θ := Real.exp (-a + h))
    (φ := Real.exp (-b - 2 * h)) (Real.exp_pos _).le (Real.exp_pos _)
  have hκ1 : 1 ≤ κ := by
    rw [← Real.exp_log hκ]
    exact Real.one_le_exp hx0.le
  have hmom' := moment_shift hκ1 hmom (c := 2 * ε) (by positivity) l
  have hS2 : 0 ≤ ∑ i, ∑ j, π.prob i * π.prob j * (pairResp P (ξ i) (υ j) + 2 * ε) ^ l :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (π.nonneg i) (π.nonneg j))
        (pow_nonneg (add_nonneg (dot_self_nonneg _) (by positivity)) l)
  have hθφ : Real.exp (-a + h) / Real.exp (-b - 2 * h) ≤ Real.exp (5 * h) := by
    rw [← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith)
  have hc0 : 0 ≤ ((1 - ε) ^ (t + t))⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
  have hupper : ∑ i, π.prob i * ((bMat t l P *ᵥ (vProj π (zv ξ υ) ε t (Real.exp (-b - 2 * h)) *ᵥ
        (uProj π (zv ξ υ) ε t (Real.exp (-a + h)) *ᵥ wvec t (zv ξ υ i)))) ⬝ᵥ
      (bMat t l P *ᵥ (vProj π (zv ξ υ) ε t (Real.exp (-b - 2 * h)) *ᵥ
        (uProj π (zv ξ υ) ε t (Real.exp (-a + h)) *ᵥ wvec t (zv ξ υ i))))) ≤
      ((1 - ε) ^ (t + t))⁻¹ * Real.exp (5 * h) *
          (2 * (dl κ ^ 2)⁻¹ * (l * (64 * (dl κ ^ 4)⁻¹ / κ) + 2 * ε) ^ l) := hup.trans (by
    rw [mul_div_assoc]
    calc ((1 - ε) ^ (t + t))⁻¹ * (Real.exp (-a + h) / Real.exp (-b - 2 * h)) *
          ∑ i, ∑ j, π.prob i * π.prob j * (pairResp P (ξ i) (υ j) + 2 * ε) ^ l
        ≤ ((1 - ε) ^ (t + t))⁻¹ * Real.exp (5 * h) *
          ∑ i, ∑ j, π.prob i * π.prob j * (pairResp P (ξ i) (υ j) + 2 * ε) ^ l :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθφ hc0) hS2
      _ ≤ ((1 - ε) ^ (t + t))⁻¹ * Real.exp (5 * h) *
          (2 * (dl κ ^ 2)⁻¹ * (l * (64 * (dl κ ^ 4)⁻¹ / κ) + 2 * ε) ^ l) :=
          mul_le_mul_of_nonneg_left hmom' (by positivity))
  -- the lower bound, summed over `E`
  have hsumE : 1 / J / Nb ^ 2 * (1 / 4) ≤ (dl κ)⁻¹ ^ l *
      ∑ i, π.prob i * ((bMat t l P *ᵥ (vProj π (zv ξ υ) ε t (Real.exp (-b - 2 * h)) *ᵥ
        (uProj π (zv ξ υ) ε t (Real.exp (-a + h)) *ᵥ wvec t (zv ξ υ i)))) ⬝ᵥ
      (bMat t l P *ᵥ (vProj π (zv ξ υ) ε t (Real.exp (-b - 2 * h)) *ᵥ
        (uProj π (zv ξ υ) ε t (Real.exp (-a + h)) *ᵥ wvec t (zv ξ υ i))))) := by
    calc 1 / J / Nb ^ 2 * (1 / 4) ≤ (∑ i ∈ E, π.prob i) * (1 / 4) :=
          mul_le_mul_of_nonneg_right hmass (by norm_num)
      _ = ∑ i ∈ E, π.prob i * (1 / 4) := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ E, π.prob i * ((dl κ)⁻¹ ^ l *
          ((bMat t l P *ᵥ (vProj π (zv ξ υ) ε t (Real.exp (-b - 2 * h)) *ᵥ
            (uProj π (zv ξ υ) ε t (Real.exp (-a + h)) *ᵥ wvec t (zv ξ υ i)))) ⬝ᵥ
          (bMat t l P *ᵥ (vProj π (zv ξ υ) ε t (Real.exp (-b - 2 * h)) *ᵥ
            (uProj π (zv ξ υ) ε t (Real.exp (-a + h)) *ᵥ wvec t (zv ξ υ i)))))) :=
          Finset.sum_le_sum fun i hiE => mul_le_mul_of_nonneg_left (hlow i hiE) (π.nonneg i)
      _ = (dl κ)⁻¹ ^ l * ∑ i ∈ E, π.prob i *
          ((bMat t l P *ᵥ (vProj π (zv ξ υ) ε t (Real.exp (-b - 2 * h)) *ᵥ
            (uProj π (zv ξ υ) ε t (Real.exp (-a + h)) *ᵥ wvec t (zv ξ υ i)))) ⬝ᵥ
          (bMat t l P *ᵥ (vProj π (zv ξ υ) ε t (Real.exp (-b - 2 * h)) *ᵥ
            (uProj π (zv ξ υ) ε t (Real.exp (-a + h)) *ᵥ wvec t (zv ξ υ i))))) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
            fun i _ _ => mul_nonneg (π.nonneg i) (dot_self_nonneg _)) (pow_nonneg hX0 l)
  -- the numbers
  have hNb' : Nb ≤ 2002 * x := by
    have : 2000 * L / x ≤ 2000 * (3.2e-7 * x + 1) := by
      rw [div_le_iff₀ hx0]
      calc 2000 * L ≤ 2000 * (3.2e-7 * x ^ 2 + x) := by linarith
        _ = 2000 * (3.2e-7 * x + 1) * x := by ring
    linarith
  have hfinal := final_bound hG hJ1 hJx hNb1 hNb' hl1 hle (X := (dl κ)⁻¹)
    (c := ((1 - ε) ^ (t + t))⁻¹) (E5 := Real.exp (5 * h)) (D2 := (dl κ ^ 2)⁻¹)
    (D4 := (dl κ ^ 4)⁻¹) (K := κ) (ε := ε) hX
    (by rw [show t + t = 8 * l by omega])
    (by rw [hh, htl]; push_cast; ring_nf)
    (by rw [dl_pow_inv hκ 2]; congr 1; push_cast; ring)
    (by rw [dl_pow_inv hκ 4]; congr 1; push_cast; ring)
    (Real.exp_log hκ).symm rfl
  have hcontra := lt_of_le_of_lt (hsumE.trans (mul_le_mul_of_nonneg_left hupper
    (pow_nonneg hX0 l))) hfinal
  linarith

end Core

end CommunicationComplexity.SubpolyRank.Samples.Compare

namespace CommunicationComplexity.SubpolyRank.Samples

/-- **§5.5, (5.7)** (Luo, lines 1058–1104): the pins `SymmBound` (§5.3) and `TailBound` (§5.4)
give `CoreFalse`. -/
theorem comparison : Comparison := by
  intro hS hT
  obtain ⟨x₀, hx₀⟩ := Compare.eventually_good
  refine ⟨Real.exp x₀, fun κ hκ N hN hlogN core => ?_⟩
  have hκ0 : 0 < κ := lt_of_lt_of_le (Real.exp_pos _) hκ
  have hx : x₀ ≤ Real.log κ := by
    rw [← Real.log_exp x₀]
    exact Real.log_le_log (Real.exp_pos _) hκ
  exact Compare.core_false hS hT hκ0 (hx₀ _ hx) hN hlogN core

end CommunicationComplexity.SubpolyRank.Samples
