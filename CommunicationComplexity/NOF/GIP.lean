import CommunicationComplexity.NOF.Interfaces

/-!
# Generalized inner product: the lower bound

Stage 4 of `NOF_PLAN.md` (route §2.3): the Babai–Nisan–Szegedy lower bound [BNS92] for
generalized inner product, through the cube bound ([LS09] Theorem 8.6, the variant of [Cha07])
and the discrepancy method ([LS09] §8.1). Both tools are taken as hypotheses here:
`gip_lowerBound_of` derives `GipLowerBound` from `NofDiscrepancyMethod` and `CubeBound`. [LS09]
states the tools but not the GIP computation, which follows [BNS92] as `NOF_PLAN.md` §2.3 lays
it out.

## The computation

Let `ν` be the uniform distribution on inputs `Fin k → Fin n → Bool`, and apply the cube bound
with player `i₀` and `M = sgn ∘ gip`. Write `T = univ.erase i₀`.

* `GIP.sgn_gip`: `sgn (gip x) = −∏ⱼ colSign (column j of x)`, where `colSign c` is `−1` if the
  column `c` is all ones and `1` otherwise.
* `GIP.corner_prod`: column `j` of the corner `update (U.piecewise b a) i₀ z` is the corner of
  the columns, so the product over the `2^{k−1}` corners is `±∏ⱼ colCorner (aⱼ, bⱼ, z j)`. The
  global sign disappears under the absolute value, so the parity of `2^{k−1}` is not needed.
* `GIP.expect_colCorner`: averaging one column over `z j`,
  `𝔼_u colCorner (s, t, u) = 1 − ∏_{i ∈ T} [s i ≠ t i]`. At `u = false` every corner has a zero
  in row `i₀`; at `u = true` the product is `(−1)^{N}` with
  `N = ∏_{i ∈ T} ([t i] + [s i])` the number of all-ones corners (`Finset.prod_add`), and `N` is
  odd exactly when `s i ≠ t i` for every `i ∈ T`.
* `GIP.cornerAvg`: the columns are independent (`GIP.expect_pi_prod`, after transposing the
  inputs with `Equiv.piComm`), so the right side of the cube bound is `(1 − 2^{1−k})^n`.
* `GIP.gip_cylDiscBound`: hence `|cylBias|^{2^{k−1}} ≤ (1 − 2^{1−k})^n` for every cylinder
  intersection, that is, `CylDiscBound` with `γ = ((1 − 2^{1−k})^n)^{1/2^{k−1}}`.

## The bound

`gip_lowerBound_of`: the discrepancy method gives `1 − 2ε ≤ 2^c γ`. Since `1 − 2ε ≥ 0`, raising
to the power `2^{k−1}` gives the exponential form. For `ε < 1/2` the logarithmic form follows by
taking `log₂` of the exponential form (every argument is positive) and using
`log₂ (1 − t) ≤ −t / log 2 ≤ −t` with `t = 2^{1−k}`, and `2^{k−1} · 4^{−(k−1)} = 2^{1−k}`.
-/

namespace CommunicationComplexity.NOF

open CommunicationComplexity Finset
open scoped BigOperators

namespace GIP

/-! ### Averages over independent coordinates -/

/-- **Product rule for independent coordinates**: the uniform average over `x : ι → α` of a
product of functions of the coordinates is the product of the averages. -/
theorem expect_pi_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (f : ι → α → ℝ) : 𝔼 x : ι → α, ∏ i, f i (x i) = ∏ i, 𝔼 t, f i t := by
  rw [Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum]
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fun]
  push_cast
  rfl

/-- The columns of a uniform `k × n` Boolean matrix are independent and uniform. -/
theorem expect_prod_cols {k n : ℕ} (g : Fin n → (Fin k → Bool) → ℝ) :
    𝔼 x : Fin k → Fin n → Bool, ∏ j, g j (fun i => x i j) = ∏ j, 𝔼 c, g j c := by
  rw [← expect_pi_prod]
  exact Fintype.expect_equiv (Equiv.piComm fun _ _ => Bool) _ _ fun _ => rfl

/-! ### The sign of generalized inner product -/

/-- The sign of a column: `-1` if the column is all ones, `1` otherwise. -/
noncomputable def colSign {k : ℕ} (c : Fin k → Bool) : ℝ :=
  if ∀ i, c i = true then -1 else 1

theorem sgn_decide_odd (m : ℕ) : sgn (decide (Odd m)) = -(-1) ^ m := by
  by_cases h : Odd m
  · simp [sgn, h, h.neg_one_pow]
  · simp [sgn, h, (Nat.not_odd_iff_even.mp h).neg_one_pow]

/-- `sgn (gip x) = −∏ⱼ colSign (column j of x)`. -/
theorem sgn_gip (k n : ℕ) (x : Fin k → Fin n → Bool) :
    sgn ((gip k n).value x) = -∏ j, colSign fun i => x i j := by
  rw [gip_value, sgn_decide_odd]
  congr 1
  unfold colSign
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-! ### The corners of one column -/

/-- The product of `colSign` over the `2^{k−1}` corners of one column: rows `U` from `t`, the
other rows outside `i₀` from `s`, and row `i₀` equal to `u`. -/
noncomputable def colCorner {k : ℕ} (i₀ : Fin k) (s t : Fin k → Bool) (u : Bool) : ℝ :=
  ∏ U ∈ (univ.erase i₀).powerset, colSign (Function.update (U.piecewise t s) i₀ u)

/-- Column `j` of a corner is the corner of the columns. -/
theorem col_corner {k n : ℕ} (i₀ : Fin k) (a b : Fin k → Fin n → Bool) (z : Fin n → Bool)
    (U : Finset (Fin k)) (j : Fin n) :
    (fun i => Function.update (U.piecewise b a) i₀ z i j) =
      Function.update (U.piecewise (fun i => b i j) (fun i => a i j)) i₀ (z j) := by
  funext i
  by_cases hi : i = i₀
  · subst hi
    simp
  · simp only [Function.update_of_ne hi]
    by_cases hU : i ∈ U <;> simp [Finset.piecewise, hU]

/-- **The corner product** of `sgn ∘ gip` factors over the columns, up to a global sign. -/
theorem corner_prod {k n : ℕ} (i₀ : Fin k) (a b : Fin k → Fin n → Bool) (z : Fin n → Bool) :
    ∏ U ∈ (univ.erase i₀).powerset,
        sgn ((gip k n).value (Function.update (U.piecewise b a) i₀ z)) =
      (-1) ^ #(univ.erase i₀).powerset *
        ∏ j, colCorner i₀ (fun i => a i j) (fun i => b i j) (z j) := by
  simp_rw [sgn_gip, Finset.prod_neg]
  congr 1
  refine Finset.prod_comm.trans (Finset.prod_congr rfl fun j _ => ?_)
  refine Finset.prod_congr rfl fun U _ => ?_
  rw [col_corner]

/-- With row `i₀` equal to `0`, no corner is all ones. -/
theorem colCorner_false {k : ℕ} (i₀ : Fin k) (s t : Fin k → Bool) :
    colCorner i₀ s t false = 1 :=
  Finset.prod_eq_one fun _ _ => ite_eq_right fun h => by simpa using h i₀

theorem allOnes_iff {k : ℕ} (i₀ : Fin k) (s t : Fin k → Bool) {U : Finset (Fin k)}
    (hU : U ⊆ univ.erase i₀) :
    (∀ i, Function.update (U.piecewise t s) i₀ true i = true) ↔
      (∀ i ∈ U, t i = true) ∧ ∀ i ∈ univ.erase i₀ \ U, s i = true := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hne : i ≠ i₀ := Finset.ne_of_mem_erase (hU hi)
      simpa [Function.update_of_ne hne, hi] using h i
    · rw [Finset.mem_sdiff, Finset.mem_erase] at hi
      simpa [Function.update_of_ne hi.1.1, hi.2] using h i
  · rintro ⟨ht, hs⟩ i
    by_cases hi : i = i₀
    · subst hi
      simp
    · rw [Function.update_of_ne hi]
      by_cases hiU : i ∈ U
      · simp [hiU, ht i hiU]
      · simp [hiU, hs i (by simp [hi, hiU])]

/-- The number of all-ones corners of a column with row `i₀` equal to `1` is
`∏_{i ∈ T} ([t i] + [s i])`. -/
theorem card_allOnes {k : ℕ} (i₀ : Fin k) (s t : Fin k → Bool) :
    #{U ∈ (univ.erase i₀).powerset | ∀ i, Function.update (U.piecewise t s) i₀ true i = true} =
      ∏ i ∈ univ.erase i₀, ((if t i then 1 else 0) + if s i then 1 else 0) := by
  rw [Finset.card_filter, Finset.prod_add]
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [Finset.mem_powerset] at hU
  rw [Finset.prod_boole, Finset.prod_boole]
  simp only [allOnes_iff i₀ s t hU, ite_zero_mul_ite_zero, mul_one]

theorem colCorner_true {k : ℕ} (i₀ : Fin k) (s t : Fin k → Bool) :
    colCorner i₀ s t true =
      (-1) ^ (∏ i ∈ univ.erase i₀, ((if t i then 1 else 0) + if s i then 1 else 0) : ℕ) := by
  unfold colCorner colSign
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, card_allOnes]

/-- The parity of the number of all-ones corners: odd exactly when `s` and `t` differ on every
row of `T`. -/
theorem neg_one_pow_card {k : ℕ} (i₀ : Fin k) (s t : Fin k → Bool) :
    (-1 : ℝ) ^ (∏ i ∈ univ.erase i₀, ((if t i then 1 else 0) + if s i then 1 else 0) : ℕ) =
      1 - 2 * ∏ i ∈ univ.erase i₀, (if s i = t i then (0 : ℝ) else 1) := by
  by_cases h : ∀ i ∈ univ.erase i₀, s i ≠ t i
  · have h₁ : ∏ i ∈ univ.erase i₀, ((if t i then 1 else 0) + if s i then 1 else 0) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have := h i hi
        cases hs : s i <;> cases ht : t i <;> simp_all
    have h₂ : ∏ i ∈ univ.erase i₀, (if s i = t i then (0 : ℝ) else 1) = 1 :=
      Finset.prod_eq_one fun i hi => ite_eq_right (h i hi)
    rw [h₁, h₂]
    norm_num
  · push Not at h
    obtain ⟨i, hi, hst⟩ := h
    have h₁ : Even (∏ i ∈ univ.erase i₀, ((if t i then 1 else 0) + if s i then 1 else 0)) := by
      rw [even_iff_two_dvd]
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hi)
      rw [hst]
      cases t i <;> simp
    have h₂ : ∏ i ∈ univ.erase i₀, (if s i = t i then (0 : ℝ) else 1) = 0 :=
      Finset.prod_eq_zero hi (ite_eq_left hst)
    rw [h₁.neg_one_pow, h₂]
    norm_num

/-- **One column, averaged over row `i₀`**: `𝔼_u colCorner (s, t, u) = 1 − ∏_{i ∈ T} [s i ≠ t i]`,
which is `0` if `s` and `t` differ on every row of `T` and `1` otherwise. -/
theorem expect_colCorner {k : ℕ} (i₀ : Fin k) (s t : Fin k → Bool) :
    𝔼 u, colCorner i₀ s t u = 1 - ∏ i ∈ univ.erase i₀, (if s i = t i then (0 : ℝ) else 1) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool, colCorner_true,
    colCorner_false, neg_one_pow_card]
  push_cast
  ring

theorem expect_colCorner_nonneg {k : ℕ} (i₀ : Fin k) (s t : Fin k → Bool) :
    0 ≤ 𝔼 u, colCorner i₀ s t u := by
  rw [expect_colCorner, sub_nonneg]
  exact Finset.prod_le_one₀ (fun i _ => by split_ifs <;> norm_num)
    (fun i _ => by split_ifs <;> norm_num)

/-- For a fixed `s`, a uniform `t` differs from `s` on every row of `T` with probability
`2^{1−k}`. -/
theorem expect_prod_ne {k : ℕ} (i₀ : Fin k) (s : Fin k → Bool) :
    𝔼 t : Fin k → Bool, ∏ i ∈ univ.erase i₀, (if s i = t i then (0 : ℝ) else 1) =
      (1 / 2) ^ (k - 1) := by
  set f : Fin k → Bool → ℝ :=
    fun i u => if i ∈ univ.erase i₀ then (if s i = u then 0 else 1) else 1 with hf
  have h₁ : ∀ t : Fin k → Bool,
      ∏ i ∈ univ.erase i₀, (if s i = t i then (0 : ℝ) else 1) = ∏ i, f i (t i) :=
    fun t => (Fintype.prod_ite_mem _ _).symm
  have h₂ : ∀ i, 𝔼 u, f i u = if i ∈ univ.erase i₀ then 1 / 2 else 1 := by
    intro i
    by_cases hi : i ∈ univ.erase i₀
    · rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
      simp only [hf, hi, ↓reduceIte]
      cases s i <;> norm_num
    · simp only [hf, hi, ↓reduceIte]
      exact Fintype.expect_const _
  rw [Finset.expect_congr rfl fun t _ => h₁ t, expect_pi_prod f,
    Finset.prod_congr rfl fun i _ => h₂ i, Fintype.prod_ite_mem, Finset.prod_const,
    Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- **The single-column average**: `𝔼_{s,t} 𝔼_u colCorner (s, t, u) = 1 − 2^{1−k}`. -/
theorem expect_expect_colCorner {k : ℕ} (i₀ : Fin k) :
    𝔼 s : Fin k → Bool, 𝔼 t : Fin k → Bool, 𝔼 u, colCorner i₀ s t u = 1 - (1 / 2) ^ (k - 1) := by
  simp_rw [expect_colCorner, Finset.expect_sub_distrib, expect_prod_ne, Fintype.expect_const]

/-! ### The right side of the cube bound -/

/-- **The corner average for generalized inner product**: the right side of `CubeBound` for
`M = sgn ∘ gip` is `(1 − 2^{1−k})^n`, for every player `i₀`. -/
theorem cornerAvg (k n : ℕ) (i₀ : Fin k) :
    𝔼 a : Fin k → Fin n → Bool, 𝔼 b : Fin k → Fin n → Bool, |𝔼 z : Fin n → Bool,
      ∏ U ∈ (univ.erase i₀).powerset,
        sgn ((gip k n).value (Function.update (U.piecewise b a) i₀ z))| =
      (1 - (1 / 2 : ℝ) ^ (k - 1)) ^ n := by
  have step : ∀ a b : Fin k → Fin n → Bool, |𝔼 z : Fin n → Bool,
      ∏ U ∈ (univ.erase i₀).powerset,
        sgn ((gip k n).value (Function.update (U.piecewise b a) i₀ z))| =
      ∏ j, 𝔼 u, colCorner i₀ (fun i => a i j) (fun i => b i j) u := by
    intro a b
    simp_rw [corner_prod]
    rw [← Finset.mul_expect,
      expect_pi_prod (fun j u => colCorner i₀ (fun i => a i j) (fun i => b i j) u), abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
    exact Finset.prod_congr rfl fun j _ => abs_of_nonneg (expect_colCorner_nonneg _ _ _)
  simp_rw [step]
  calc 𝔼 a : Fin k → Fin n → Bool, 𝔼 b : Fin k → Fin n → Bool,
        ∏ j, 𝔼 u, colCorner i₀ (fun i => a i j) (fun i => b i j) u
      = 𝔼 a : Fin k → Fin n → Bool,
          ∏ j, 𝔼 t, 𝔼 u, colCorner i₀ (fun i => a i j) t u :=
        Finset.expect_congr rfl fun a _ =>
          expect_prod_cols fun j t => 𝔼 u, colCorner i₀ (fun i => a i j) t u
    _ = ∏ _j : Fin n, 𝔼 s : Fin k → Bool, 𝔼 t : Fin k → Bool, 𝔼 u, colCorner i₀ s t u :=
        expect_prod_cols fun _ s => 𝔼 t, 𝔼 u, colCorner i₀ s t u
    _ = (1 - (1 / 2 : ℝ) ^ (k - 1)) ^ n := by
        rw [expect_expect_colCorner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Discrepancy -/

/-- Under the uniform distribution, the bias on `C` is the uniform average of `1_C · sgn ∘ gip`. -/
theorem cylBias_uniform (k n : ℕ) (C : Set (Fin k → Fin n → Bool)) :
    cylBias (gip k n) (FinDist.uniform univ univ_nonempty) C =
      𝔼 x, C.indicator (fun x => sgn ((gip k n).value x)) x := by
  rw [cylBias_def, Fintype.expect_eq_sum_div_card, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [FinDist.uniform_prob, ite_eq_left (mem_univ x), Finset.card_univ, inv_mul_eq_div]

/-- **The discrepancy of generalized inner product** ([BNS92]): under the uniform
distribution, `|cylBias|^{2^{k−1}} ≤ (1 − 2^{1−k})^n` on every cylinder intersection, so
`CylDiscBound` holds with `γ = ((1 − 2^{1−k})^n)^{1/2^{k−1}}`. -/
theorem gip_cylDiscBound (hC : CubeBound) (k n : ℕ) (hk : 1 ≤ k) :
    CylDiscBound (gip k n) (FinDist.uniform univ univ_nonempty)
      (((1 - (1 / 2 : ℝ) ^ (k - 1)) ^ n) ^ (((2 ^ (k - 1) : ℕ) : ℝ)⁻¹)) := by
  intro C hCyl
  have hcube := hC (⟨0, hk⟩ : Fin k) (fun x => sgn ((gip k n).value x)) C hCyl
  rw [Fintype.card_fin] at hcube
  have h₂ : |cylBias (gip k n) (FinDist.uniform univ univ_nonempty) C| ^ 2 ^ (k - 1) ≤
      (1 - (1 / 2 : ℝ) ^ (k - 1)) ^ n := by
    rw [cylBias_uniform]
    exact hcube.trans_eq (cornerAvg k n _)
  calc |cylBias (gip k n) (FinDist.uniform univ univ_nonempty) C|
      = (|cylBias (gip k n) (FinDist.uniform univ univ_nonempty) C| ^ 2 ^ (k - 1)) ^
          (((2 ^ (k - 1) : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (abs_nonneg _) (by positivity)).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h₂ (by positivity)

end GIP

/-! ### The lower bound -/

/-- **The generalized inner product lower bound** ([BNS92]), from the discrepancy method and the
cube bound: for `k ≥ 2` and `ε ≤ 1/2`, a public-coin protocol of cost `c` and error `ε` has
`(1 − 2ε)^{2^{k−1}} ≤ 2^{c 2^{k−1}} (1 − 2^{1−k})^n`, and `n / 4^{k−1} + log₂ (1 − 2ε) ≤ c` when
`ε < 1/2`. -/
theorem gip_lowerBound_of (hD : NofDiscrepancyMethod) (hC : CubeBound) : GipLowerBound := by
  intro k n ε c hk hε hP
  have hN0 : (2 ^ (k - 1) : ℕ) ≠ 0 := by positivity
  have ht1 : (1 / 2 : ℝ) ^ (k - 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (k - 1) ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := pow_one _
  have hq : 0 < 1 - (1 / 2 : ℝ) ^ (k - 1) := by linarith
  have h₁ := hD (gip k n) (FinDist.uniform univ univ_nonempty) _ ε c (fun x _ => Set.mem_univ x)
    (GIP.gip_cylDiscBound hC k n (by omega)) hP
  have hexp : (1 - 2 * ε) ^ 2 ^ (k - 1) ≤
      2 ^ (c * 2 ^ (k - 1)) * (1 - (1 / 2 : ℝ) ^ (k - 1)) ^ n := by
    calc (1 - 2 * ε) ^ 2 ^ (k - 1)
        ≤ (2 ^ c * ((1 - (1 / 2 : ℝ) ^ (k - 1)) ^ n) ^ (((2 ^ (k - 1) : ℕ) : ℝ)⁻¹)) ^
            2 ^ (k - 1) := pow_le_pow_left₀ (by linarith) h₁ _
      _ = 2 ^ (c * 2 ^ (k - 1)) * (1 - (1 / 2 : ℝ) ^ (k - 1)) ^ n := by
        rw [mul_pow, ← pow_mul, Real.rpow_inv_natCast_pow (pow_nonneg hq.le n) hN0]
  refine ⟨hexp, fun hlt => ?_⟩
  have hpos : 0 < 1 - 2 * ε := by linarith
  have hlog := Real.logb_le_logb_of_le one_lt_two (pow_pos hpos _) hexp
  rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_pow, Real.logb_self_eq_one one_lt_two] at hlog
  -- `log₂ (1 − t) ≤ −t` for `t = 2^{1−k}`
  have hlq : Real.logb 2 (1 - (1 / 2 : ℝ) ^ (k - 1)) ≤ -(1 / 2 : ℝ) ^ (k - 1) := by
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hl2' : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
      linarith
    have hle := Real.log_le_sub_one_of_pos hq
    rw [Real.logb, div_le_iff₀ hl2]
    have ht0 : 0 ≤ (1 / 2 : ℝ) ^ (k - 1) := by positivity
    nlinarith
  have h4 : (4 : ℝ) ^ (k - 1) = 2 ^ (k - 1) * 2 ^ (k - 1) := by
    rw [← mul_pow]
    norm_num
  have hNpos : (0 : ℝ) < 2 ^ (k - 1) := by positivity
  have key : (2 : ℝ) ^ (k - 1) * ((n : ℝ) / 4 ^ (k - 1) + Real.logb 2 (1 - 2 * ε)) ≤
      2 ^ (k - 1) * c := by
    have hn : (2 : ℝ) ^ (k - 1) * ((n : ℝ) / 4 ^ (k - 1)) = n * (1 / 2) ^ (k - 1) := by
      rw [h4, one_div_pow]
      field_simp
    push_cast at hlog
    nlinarith [hn, mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact le_of_mul_le_mul_left key hNpos

end CommunicationComplexity.NOF
