import CommunicationComplexity.Bounds.CubeRootRank.Prediction

/-!
# One observation for all binary linear tests: the information bound

Part (a) of Song–Zhang's lemma "Simultaneous conditional-variance bounds", for the coupling
`obsCoupling` and the observation with bins `binCoupling` of `Prediction.lean`.

## Setting

As in `Prediction.lean`. `mutualInfo π` is the mutual information
`∑ π(y,z) log(π(y,z) / (π_Y(y) π_Z(z)))` of a finite joint law `π : Y → Z → ℝ`; it is the
relative entropy `klSum` of the joint law from the product of its marginals
(`mutualInfo_eq_klSum`). `dyadicBin r w L y` is the index of the paper's interval `[0,1]`,
`(2^{j-1}, 2^j]` containing `‖w_y‖² / L`.

## Results

* `obsRoot_mul_proj_sq_le`: `|(R P)_xy|² ≤ μ_x P_yy` for an orthogonal projection `P`.
* `excMass_le_sum_sq`, `excMass_le_exp`: the mass `δ` of the exceptional set
  `{π_xy > 4 μ_x P_yy}` is at most `4 ‖R (I - P)‖_HS² ≤ 4 exp((e-1) A - s)` when `P` contains
  the range of the part of `K` of degree at most `s` and `‖w_y‖² / L ≤ A` on the support.
* `mutualInfo_obsCoupling_le`: `I(Y; Z) ≤ log(4 tr P) + 1 + δ log |Y|`.
* `exists_proj_low`: such a projection exists with `1 ≤ tr P ≤ (d + 1)^s`, `d` the dimension
  (`lowFeat` are the features of degree at most `s` in coordinates, `lowFeat_mul_transpose`
  their Gram matrix, `exists_proj_of_mul_transpose` the projection onto their range).
* `mutualInfo_obsCoupling_le_of_bound` (the bounded case):
  `I(Y; Z) ≤ log(4 (d+1)^s) + 1 + 4 exp((e-1) A - s) log |Y|` for every `s`.
* `mutualInfo_binCoupling`: the chain rule
  `I(Y; B, Z_B) = H(B) + ∑_b Pr[B = b] I(Y; Z_b ∣ B = b)` (an identity for nonnegative weights;
  the reading as informations needs `IsLaw μ`), and `mutualInfo_binCoupling_le`, the resulting
  bound for any bins.
* `mutualInfo_dyadic_le` (**Part (a)**): for `r ≥ 2`, a probability law on at most `2^r` points,
  dimension at most `r + 1`, `‖w_y‖ ≤ r^{10}` and `L ≥ 1`,
  `I(Y; B, Z_B) ≤ 28 (1 + E[‖w‖²] / L) log²(2r)`.

## Differences from the paper

* The paper's `≲` is the explicit constant `28`.
* The paper bounds `I(Y; Z)` for bounded points through the indicator `J` of the exceptional
  set, data processing and the chain rule, and gets `log(32 N)`. Here the sum defining
  `I(Y; Z)` is split over the exceptional set and its complement and each part is bounded by
  `log t ≤ t - 1` (`mul_log_inv_le`, `mul_log_four_mul_div_le`); the result is
  `log(4 N) + 1 + δ log |Y|` with `N = tr P`. No conditional mutual information is defined.
* `P` is the projection onto the range of the weighted low-degree part of `K` (as the paper's
  `ran U_{≤s}^*`), and its trace is bounded by the number of multi-indices of degree at most
  `s`: `tr P ≤ ∑_{m ≤ s} d^m ≤ (d+1)^s`, where the paper has `N ≤ (r+2)^{s+1}`.
* The chain rule for `(B, Z_B)` is proved directly for this observation
  (`mutualInfo_binCoupling`), with the conditional law `binLaw`. The general chain rule is
  `mutualInfo_fiberCompose` (`ObservationCompose.lean`), proved later; data processing is not
  formalized.
* The number of bins is fixed to `20 r + 1` (an index type `Fin (20 r + 1)`; bins above the
  range of `‖w_y‖² / L ≤ r^{20}` are empty), and `H(B) ≤ log(20 r + 1) ≤ 3 log(2r)` replaces the
  paper's `H(B) ≲ log(2r)`, which counts `O(log(2r))` nonempty bins. `dyadicBin` cuts the index
  off at `20 r`; under the hypotheses of `mutualInfo_dyadic_le` the cutoff is not reached
  (`dyadicBin_spec`).
* The truncation degree in the bin `b` is `s_b = ⌈10 (2^b + log(2r))⌉`, as in the paper; the
  tail is only bounded by `exp(-log(2r))`, which suffices.
* Weights may vanish (the paper has positive weights); bounds on `‖w_y‖² / L` in a bin are
  needed only on the support of the law.
* `mutualInfo_obsCoupling_le` assumes `1 ≤ tr P`. Every nonzero orthogonal projection has
  this property; that is not proved in general, only for the projection of `exists_proj_low`.

## Not proved

Nothing of Part (a) is missing. The lemma "Recursive prediction at one anchor" (the matrices
`F_i`, the composition of the observations on the fibers of the previous one, the information
bound `O(k log³(2r))` and the bound `4 r^{-10} I` on the averaged posterior covariance) is in
`ObservationCompose.lean` and `RecursivePrediction.lean`.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder InnerProductSpace

/-! ### Mutual information of a finite joint law -/

section MutualInfo

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- The mutual information `I(Y; Z)` of the joint weights `π y z = Pr[Y = y, Z = z]`:
`∑ π(y,z) log(π(y,z) / (π_Y(y) π_Z(z)))`, with `0 log 0 = 0`. -/
noncomputable def mutualInfo (π : Y → Z → ℝ) : ℝ :=
  ∑ y, ∑ z, π y z * Real.log (π y z / ((∑ z', π y z') * ∑ y', π y' z))

/-- The mutual information is the relative entropy of the joint law from the product of its
marginals. -/
theorem mutualInfo_eq_klSum (π : Y → Z → ℝ) :
    mutualInfo π = klSum (fun p : Y × Z => π p.1 p.2)
      (fun p : Y × Z => (∑ z', π p.1 z') * ∑ y', π y' p.2) := by
  rw [mutualInfo, klSum, Fintype.sum_prod_type]

end MutualInfo

/-! ### Two scalar inequalities -/

/-- For `0 ≤ p ≤ μ` and `c > 0`: `p log(1/μ) ≤ c - p - p log c`. -/
theorem mul_log_inv_le {p μ c : ℝ} (hp : 0 ≤ p) (hpμ : p ≤ μ) (hc : 0 < c) :
    p * Real.log (1 / μ) ≤ c - p - p * Real.log c := by
  rcases hp.eq_or_lt with rfl | hp'
  · simpa using hc.le
  · have hμ : 0 < μ := hp'.trans_le hpμ
    have h1 : Real.log (1 / μ) ≤ Real.log (1 / p) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hp' hpμ)
    have h2 : Real.log (c / p) ≤ c / p - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h3 : Real.log (c / p) = Real.log c + Real.log (1 / p) := by
      rw [div_eq_mul_one_div, Real.log_mul hc.ne' (by positivity)]
    have h4 : p * (c / p - 1) = c - p := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hp, mul_le_mul_of_nonneg_left h2 hp]

/-- For `0 ≤ q ≤ μ`, `t ≥ 0` with `q = 0` whenever `t = 0`, and `N > 0`:
`q log(4t/μ) ≤ q log(4N) + t/N - q`. -/
theorem mul_log_four_mul_div_le {q μ t N : ℝ} (hq : 0 ≤ q) (hqμ : q ≤ μ) (ht : 0 ≤ t)
    (hq0 : t = 0 → q = 0) (hN : 0 < N) :
    q * Real.log (4 * t / μ) ≤ q * Real.log (4 * N) + t / N - q := by
  rcases hq.eq_or_lt with rfl | hq'
  · have : 0 ≤ t / N := by positivity
    simpa using this
  · have hμ : 0 < μ := hq'.trans_le hqμ
    have ht' : 0 < t := ht.lt_of_ne fun h => hq'.ne' (hq0 h.symm)
    have h1 : Real.log (4 * t / μ) ≤ Real.log (4 * t / q) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) hq' hqμ)
    have h2 : Real.log (t / N / q) ≤ t / N / q - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h3 : Real.log (4 * t / q) = Real.log (4 * N) + Real.log (t / N / q) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    have h4 : q * (t / N / q - 1) = t / N - q := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hq, mul_le_mul_of_nonneg_left h2 hq]

/-! ### The exceptional set -/

section Exceptional

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {E : Type*} [NormedAddCommGroup E]

omit [DecidableEq Y] in
theorem sum_sq_col_of_proj {P : Matrix Y Y ℝ} (hPt : Pᵀ = P) (hP : P * P = P) (y : Y) :
    ∑ z, P z y ^ 2 = P y y := by
  conv_rhs => rw [← hP]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h : P y z = P z y := by
    conv_lhs => rw [← hPt]
    rfl
  rw [h, sq]

omit [DecidableEq Y] in
/-- The diagonal of an orthogonal projection is nonnegative. -/
theorem diag_nonneg_of_proj {P : Matrix Y Y ℝ} (hPt : Pᵀ = P) (hP : P * P = P) (y : Y) :
    0 ≤ P y y := by
  rw [← sum_sq_col_of_proj hPt hP]
  exact Finset.sum_nonneg fun z _ => sq_nonneg _

/-- The mass `δ = π(𝓔)` of the exceptional set `𝓔 = {(x, y) : π_xy > 4 μ_x P_yy}`. -/
noncomputable def excMass (μ : Y → ℝ) (w : Y → E) (L : ℝ) (P : Matrix Y Y ℝ) : ℝ :=
  ∑ x, ∑ y, if 4 * (μ x * P y y) < obsCoupling μ w L x y then obsCoupling μ w L x y else 0

theorem excMass_nonneg (μ : Y → ℝ) (w : Y → E) (L : ℝ) (P : Matrix Y Y ℝ) :
    0 ≤ excMass μ w L P :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    split_ifs
    · exact obsCoupling_nonneg μ w L x y
    · exact le_rfl

variable [InnerProductSpace ℝ E]

/-- `|(R P)_xy|² ≤ μ_x P_yy` for an orthogonal projection `P`: Cauchy–Schwarz for row `x` of
`R` and column `y` of `P`. -/
theorem obsRoot_mul_proj_sq_le {μ : Y → ℝ} (w : Y → E) {L : ℝ} (hL : 0 < L) {P : Matrix Y Y ℝ}
    (hPt : Pᵀ = P) (hP : P * P = P) {x : Y} (hμ : 0 ≤ μ x) (y : Y) :
    (obsRoot μ w L * P) x y ^ 2 ≤ μ x * P y y := by
  rw [Matrix.mul_apply]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => obsRoot μ w L x z)
    (fun z => P z y)
  have h2 := sum_obsCoupling w hL hμ
  simp only [obsCoupling] at h2
  rwa [sum_sq_col_of_proj hPt hP, h2] at h

/-- **The exceptional mass.** `δ ≤ 4 ‖R (I - P)‖_HS²` for an orthogonal projection `P`. -/
theorem excMass_le_sum_sq {μ : Y → ℝ} (hμ : ∀ x, 0 ≤ μ x) (w : Y → E) {L : ℝ} (hL : 0 < L)
    {P : Matrix Y Y ℝ} (hPt : Pᵀ = P) (hP : P * P = P) :
    excMass μ w L P ≤ 4 * ∑ x, ∑ y, (obsRoot μ w L * (1 - P)) x y ^ 2 := by
  rw [excMass, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with h
  · have hb := obsRoot_mul_proj_sq_le w hL hPt hP (hμ x) y
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
    rw [obsCoupling] at h ⊢
    generalize obsRoot μ w L x y = a at h ⊢
    generalize (obsRoot μ w L * P) x y = b at hb ⊢
    have h1 : (2 * b) ^ 2 < a ^ 2 := by nlinarith
    have h2 := sq_lt_sq.1 h1
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha] at h2
      have h3 := abs_lt.1 h2
      nlinarith [mul_pos (sub_pos.2 h3.2) (by linarith : 0 < 3 * a - 2 * b)]
    · rw [abs_of_nonpos ha] at h2
      have h3 := abs_lt.1 h2
      nlinarith [mul_pos (by linarith : 0 < 2 * b - a) (by linarith : 0 < 2 * b - 3 * a)]
  · positivity

/-- **The exceptional mass and the truncation tail.** Let `μ` be a probability law with
`‖w_y‖² / L ≤ A` for every `y` of positive weight, and let the orthogonal projection `P` contain
the range of the part of the kernel of degree at most `s` (hypothesis `hlow`). Then
`δ ≤ 4 exp((e - 1) A - s)`. -/
theorem excMass_le_exp {μ : Y → ℝ} (hμ : IsLaw μ) (w : Y → E) {L : ℝ} (hL : 0 < L) (s : ℕ)
    {P : Matrix Y Y ℝ} (hPt : Pᵀ = P) (hP : P * P = P)
    (hlow : (vecMulVec (fun y => √(μ y)) (fun y => √(μ y)) ⊙
      gaussGramLow (1 / (2 * L)) w (s + 1)) * (1 - P) = 0) {A : ℝ}
    (hA : ∀ y, μ y ≠ 0 → ‖w y‖ ^ 2 / L ≤ A) :
    excMass μ w L P ≤ 4 * Real.exp ((Real.exp 1 - 1) * A - s) := by
  refine (excMass_le_sum_sq hμ.1 w hL hPt hP).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hM : (obsRoot μ w L * (1 - P))ᵀ * (obsRoot μ w L * (1 - P)) =
      (1 - P) * (vecMulVec (fun y => √(μ y)) (fun y => √(μ y)) ⊙ gaussGram (1 / (2 * L)) w) *
        (1 - P) := by
    rw [transpose_mul, transpose_sub, transpose_one, hPt, obsRoot_transpose]
    have h := obsRoot_mul_self μ w hL
    rw [obsKernel] at h
    rw [← h]
    simp only [Matrix.mul_assoc]
  have he : 0 ≤ Real.exp 1 - 1 := sub_nonneg.2 (Real.one_le_exp zero_le_one)
  rw [sum_sq_eq_trace, hM]
  refine (trace_compress_weighted_le (by positivity) w (fun y => √(μ y)) s hPt hP hlow).trans ?_
  calc ∑ i, √(μ i) ^ 2 * Real.exp ((Real.exp 1 - 1) * (2 * (1 / (2 * L)) * ‖w i‖ ^ 2) - s)
      ≤ ∑ i, μ i * Real.exp ((Real.exp 1 - 1) * A - s) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.sq_sqrt (hμ.1 i)]
        by_cases hi : μ i = 0
        · rw [hi, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (sub_le_sub_right
            (mul_le_mul_of_nonneg_left ?_ he) _)) (hμ.1 i)
          refine le_trans (le_of_eq ?_) (hA i hi)
          field_simp
    _ = Real.exp ((Real.exp 1 - 1) * A - s) := by rw [← Finset.sum_mul, hμ.2, one_mul]

/-! ### The information bound for bounded points -/

/-- **The information of the auxiliary channel.** For a probability law `μ` and an orthogonal
projection `P` with `tr P ≥ 1`:
`I(Y; Z) ≤ log(4 tr P) + 1 + δ log |Y|`, where `δ` is the mass of the exceptional set
`{π_xy > 4 μ_x P_yy}`. -/
theorem mutualInfo_obsCoupling_le {μ : Y → ℝ} (hμ : IsLaw μ) (w : Y → E) {L : ℝ} (hL : 0 < L)
    {P : Matrix Y Y ℝ} (hPt : Pᵀ = P) (hP : P * P = P) (hN : 1 ≤ P.trace) :
    mutualInfo (obsCoupling μ w L) ≤
      Real.log (4 * P.trace) + 1 + excMass μ w L P * Real.log (Fintype.card Y) := by
  classical
  set π := obsCoupling μ w L with hπdef
  have hrow : ∀ x, ∑ z, π x z = μ x := fun x => sum_obsCoupling w hL (hμ.1 x)
  have hcol : ∀ y, ∑ x, π x y = μ y := fun y => sum_obsCoupling_left w hL (hμ.1 y)
  have hπ0 : ∀ x y, 0 ≤ π x y := obsCoupling_nonneg μ w L
  have hπx : ∀ x y, π x y ≤ μ x := fun x y => by
    rw [← hrow x]
    exact Finset.single_le_sum (fun z _ => hπ0 x z) (Finset.mem_univ y)
  have hπy : ∀ x y, π x y ≤ μ y := fun x y => by
    rw [← hcol y]
    exact Finset.single_le_sum (fun z _ => hπ0 z y) (Finset.mem_univ x)
  have hPd : ∀ y, 0 ≤ P y y := diag_nonneg_of_proj hPt hP
  set N := P.trace with hNdef
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
  have hne : Nonempty Y := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have := hμ.2
    simp at this
  have hcard : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  set eπ : Y → Y → ℝ := fun x y => if 4 * (μ x * P y y) < π x y then π x y else 0 with heπ
  set nπ : Y → Y → ℝ := fun x y => if 4 * (μ x * P y y) < π x y then 0 else π x y with hnπ
  have hsplit : ∀ x y, eπ x y + nπ x y = π x y := fun x y => by
    simp only [heπ, hnπ]
    split_ifs <;> simp
  have heπ0 : ∀ x y, 0 ≤ eπ x y := fun x y => by
    simp only [heπ]
    split_ifs
    · exact hπ0 x y
    · exact le_rfl
  have hnπ0 : ∀ x y, 0 ≤ nπ x y := fun x y => by
    simp only [hnπ]
    split_ifs
    · exact le_rfl
    · exact hπ0 x y
  -- the termwise bound
  have hterm : ∀ x y, π x y * Real.log (π x y / (μ x * μ y)) ≤
      eπ x y * Real.log (1 / μ x) + nπ x y * Real.log (4 * P y y / μ y) := by
    intro x y
    rcases (hπ0 x y).eq_or_lt with h0 | hpos
    · have h1 : eπ x y = 0 := le_antisymm (by linarith [hsplit x y, hnπ0 x y]) (heπ0 x y)
      have h2 : nπ x y = 0 := by linarith [hsplit x y]
      rw [← h0, h1, h2]
      simp
    · have hμx : 0 < μ x := hpos.trans_le (hπx x y)
      have hμy : 0 < μ y := hpos.trans_le (hπy x y)
      by_cases hE : 4 * (μ x * P y y) < π x y
      · have h1 : eπ x y = π x y := by simp only [heπ, hE, ↓reduceIte]
        have h2 : nπ x y = 0 := by simp only [hnπ, hE, ↓reduceIte]
        rw [h1, h2, zero_mul, add_zero]
        refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hpos.le
        rw [div_le_div_iff₀ (by positivity) hμx]
        nlinarith [hπy x y]
      · have h1 : eπ x y = 0 := by simp only [heπ, hE, ↓reduceIte]
        have h2 : nπ x y = π x y := by simp only [hnπ, hE, ↓reduceIte]
        rw [h1, h2, zero_mul, zero_add]
        refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hpos.le
        rw [div_le_div_iff₀ (by positivity) hμy]
        nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hE) hμy.le]
  set p : Y → ℝ := fun x => ∑ y, eπ x y with hp
  set q : Y → ℝ := fun y => ∑ x, nπ x y with hq
  have hp0 : ∀ x, 0 ≤ p x := fun x => Finset.sum_nonneg fun y _ => heπ0 x y
  have hq0 : ∀ y, 0 ≤ q y := fun y => Finset.sum_nonneg fun x _ => hnπ0 x y
  have hpμ : ∀ x, p x ≤ μ x := fun x => by
    rw [← hrow x]
    exact Finset.sum_le_sum fun y _ => by linarith [hsplit x y, hnπ0 x y]
  have hqμ : ∀ y, q y ≤ μ y := fun y => by
    rw [← hcol y]
    exact Finset.sum_le_sum fun x _ => by linarith [hsplit x y, heπ0 x y]
  have hqz : ∀ y, P y y = 0 → q y = 0 := fun y hy => by
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [hnπ]
    split_ifs with h
    · rfl
    · rw [hy, mul_zero, mul_zero] at h
      exact le_antisymm (not_lt.1 h) (hπ0 x y)
  have hδ : ∑ x, p x = excMass μ w L P := rfl
  have hQ : ∑ y, q y = 1 - excMass μ w L P := by
    rw [← hδ, eq_sub_iff_add_eq, add_comm]
    simp only [hp, hq]
    rw [Finset.sum_comm (f := fun y x => nπ x y), ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, hsplit, hrow]
    exact hμ.2
  have hδ0 := excMass_nonneg μ w L P
  have hlogN : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  have hc : (0 : ℝ) < 1 / Fintype.card Y := by positivity
  calc mutualInfo π
      = ∑ x, ∑ y, π x y * Real.log (π x y / (μ x * μ y)) := by
        simp only [mutualInfo, hrow, hcol]
    _ ≤ ∑ x, ∑ y, (eπ x y * Real.log (1 / μ x) + nπ x y * Real.log (4 * P y y / μ y)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
    _ = ∑ x, p x * Real.log (1 / μ x) + ∑ y, q y * Real.log (4 * P y y / μ y) := by
        simp only [Finset.sum_add_distrib, hp, hq, Finset.sum_mul]
        congr 1
        exact Finset.sum_comm
    _ ≤ ∑ x, (1 / Fintype.card Y - p x - p x * Real.log (1 / Fintype.card Y)) +
          ∑ y, (q y * Real.log (4 * N) + P y y / N - q y) :=
        add_le_add (Finset.sum_le_sum fun x _ => mul_log_inv_le (hp0 x) (hpμ x) hc)
          (Finset.sum_le_sum fun y _ =>
            mul_log_four_mul_div_le (hq0 y) (hqμ y) (hPd y) (hqz y) hN0)
    _ = (1 - excMass μ w L P + excMass μ w L P * Real.log (Fintype.card Y)) +
          ((1 - excMass μ w L P) * Real.log (4 * N) + 1 - (1 - excMass μ w L P)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.sum_div, hδ, hQ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have htr : ∑ y, P y y = N := rfl
        rw [htr, div_self hN0.ne']
        simp only [one_div, Real.log_inv]
        field_simp
        ring
    _ ≤ Real.log (4 * N) + 1 + excMass μ w L P * Real.log (Fintype.card Y) := by
        nlinarith [mul_nonneg hδ0 hlogN]

/-- **The information bound for bounded points, in terms of the projection.** Let `μ` be a
probability law with `‖w_y‖² / L ≤ A` for every `y` of positive weight, and let the orthogonal
projection `P`,
`tr P ≥ 1`, contain the range of the part of the kernel of degree at most `s`. Then
`I(Y; Z) ≤ log(4 tr P) + 1 + 4 exp((e - 1) A - s) log |Y|`. -/
theorem mutualInfo_obsCoupling_le_of_low {μ : Y → ℝ} (hμ : IsLaw μ) (w : Y → E) {L : ℝ}
    (hL : 0 < L) (s : ℕ) {P : Matrix Y Y ℝ} (hPt : Pᵀ = P) (hP : P * P = P)
    (hN : 1 ≤ P.trace)
    (hlow : (vecMulVec (fun y => √(μ y)) (fun y => √(μ y)) ⊙
      gaussGramLow (1 / (2 * L)) w (s + 1)) * (1 - P) = 0) {A : ℝ}
    (hA : ∀ y, μ y ≠ 0 → ‖w y‖ ^ 2 / L ≤ A) :
    mutualInfo (obsCoupling μ w L) ≤ Real.log (4 * P.trace) + 1 +
      4 * Real.exp ((Real.exp 1 - 1) * A - s) * Real.log (Fintype.card Y) := by
  refine (mutualInfo_obsCoupling_le hμ w hL hPt hP hN).trans ?_
  have hlog : 0 ≤ Real.log (Fintype.card Y) := Real.log_natCast_nonneg _
  have := mul_le_mul_of_nonneg_right (excMass_le_exp hμ w hL s hPt hP hlow hA) hlog
  linarith

end Exceptional

/-! ### A projection containing the low-degree part -/

section Projection

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- For every matrix `V` with columns indexed by `T` there is an orthogonal projection `P` that
contains the range of `V V^T`, of trace at most `|T|`, and of trace at least one unless
`V V^T = 0`. (`P` is the projection onto the range of `V V^T` and `tr P` its rank.) -/
theorem exists_proj_of_mul_transpose {T : Type*} [Fintype T] (V : Matrix Y T ℝ) :
    ∃ P : Matrix Y Y ℝ, Pᵀ = P ∧ P * P = P ∧ V * Vᵀ * (1 - P) = 0 ∧
      P.trace ≤ Fintype.card T ∧ (V * Vᵀ ≠ 0 → 1 ≤ P.trace) := by
  classical
  have hrank : (V * Vᵀ).rank ≤ Fintype.card T :=
    (Matrix.rank_mul_le_left V Vᵀ).trans (Matrix.rank_le_card_width V)
  have hA : (V * Vᵀ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  generalize V * Vᵀ = A at hrank hA ⊢
  obtain ⟨U, hUtU, hUUt, hAU⟩ := exists_orthogonal_diag hA
  set lam := hA.eigenvalues with hlam
  set D : Matrix Y Y ℝ := diagonal fun i => if lam i = 0 then 0 else 1 with hD
  have hDD : D * D = D := by
    rw [hD, diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp
  have hLD : diagonal lam * D = diagonal lam := by
    rw [hD, diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs with h <;> simp [h]
  have htr : (U * D * Uᵀ).trace = Fintype.card {i // lam i ≠ 0} := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul, hD, trace_diagonal,
      Fintype.card_subtype, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp_all
  refine ⟨U * D * Uᵀ, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [transpose_mul, transpose_transpose, hD, diagonal_transpose, Matrix.mul_assoc]
  · calc U * D * Uᵀ * (U * D * Uᵀ) = U * D * (Uᵀ * U) * D * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * D * Uᵀ := by rw [hUtU, Matrix.mul_one, Matrix.mul_assoc U D D, hDD]
  · rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, hAU]
    calc U * diagonal lam * Uᵀ = U * (diagonal lam * D) * Uᵀ := by rw [hLD]
      _ = U * diagonal lam * (Uᵀ * U) * D * Uᵀ := by
          rw [hUtU]
          simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = U * diagonal lam * Uᵀ * (U * D * Uᵀ) := by simp only [Matrix.mul_assoc]
  · rw [htr, ← hA.rank_eq_card_non_zero_eigs]
    exact_mod_cast hrank
  · intro hne
    rw [htr]
    have : ∃ i, lam i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hne ?_
      rw [hAU, show lam = fun _ => 0 from funext hcon]
      simp
    obtain ⟨i, hi⟩ := this
    have : 0 < Fintype.card {i // lam i ≠ 0} := Fintype.card_pos_iff.2 ⟨⟨i, hi⟩⟩
    exact_mod_cast this

end Projection

/-! ### The low-degree features and the bounded information bound -/

section LowFeat

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {ι : Type*} [Fintype ι]

omit [Fintype Y] [DecidableEq Y] [Fintype ι] in
/-- `∑_{m ≤ s} d^m ≤ (d + 1)^s`. -/
theorem sum_range_pow_le (d s : ℕ) : ∑ m ∈ Finset.range (s + 1), d ^ m ≤ (d + 1) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, pow_succ (d + 1), mul_add, mul_one, pow_succ d]
    have : d ^ s * d ≤ (d + 1) ^ s * d :=
      Nat.mul_le_mul_right d (Nat.pow_le_pow_left (Nat.le_succ d) s)
    omega

omit [Fintype Y] [DecidableEq Y] in
/-- The weighted Gaussian features of degree below `N`, in coordinates: the entry at the point
`x` and the multi-index `(k_1, …, k_m)`, `m < N`, is
`√μ_x e^{-a‖w_x‖²} √((2a)^m / m!) ∏_i (w_x)_{k_i}`. -/
noncomputable def lowFeat (μ : Y → ℝ) (w : Y → EuclideanSpace ℝ ι) (a : ℝ) (N : ℕ) :
    Matrix Y (Σ m : Fin N, (Fin m → ι)) ℝ :=
  of fun x t => √(μ x) * gaussKernel a (w x) 0 *
    √((2 * a) ^ (t.1 : ℕ) / ((t.1 : ℕ).factorial : ℝ)) * ∏ i, w x (t.2 i)

omit [Fintype Y] [DecidableEq Y] in
/-- The low-degree features have the weighted low-degree part of the kernel as Gram matrix. -/
theorem lowFeat_mul_transpose (μ : Y → ℝ) (w : Y → EuclideanSpace ℝ ι) {a : ℝ} (ha : 0 ≤ a)
    (N : ℕ) : lowFeat μ w a N * (lowFeat μ w a N)ᵀ =
      vecMulVec (fun y => √(μ y)) (fun y => √(μ y)) ⊙ gaussGramLow a w N := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  simp only [lowFeat, of_apply, transpose_apply, hadamard_apply, vecMulVec_apply, gaussGramLow,
    Matrix.sum_apply, Matrix.smul_apply, hpow_apply, gram_apply, smul_eq_mul]
  rw [← Fin.sum_univ_eq_sum_range (fun m => (2 * a) ^ m / (m.factorial : ℝ) * ⟪w x, w y⟫_ℝ ^ m) N,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [euclideanSpace_inner_eq_sum, Fintype.sum_pow, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib]
  have h := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (2 * a) ^ (m : ℕ) / ((m : ℕ).factorial))
  generalize √((2 * a) ^ (m : ℕ) / ((m : ℕ).factorial : ℝ)) = sc at h ⊢
  rw [← h]
  ring

omit [Fintype Y] [DecidableEq Y] in
theorem card_lowFeat_index_le (s : ℕ) :
    Fintype.card (Σ m : Fin (s + 1), (Fin m → ι)) ≤ (Fintype.card ι + 1) ^ s := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => (Fintype.card ι ^ m : ℕ)) (s + 1)]
  exact sum_range_pow_le _ s

/-- **Existence of the truncation projection.** For a probability law `μ` there is an orthogonal
projection `P` that contains the range of the part of the kernel of degree at most `s`, with
`1 ≤ tr P ≤ (d + 1)^s`, `d` the dimension. -/
theorem exists_proj_low {μ : Y → ℝ} (hμ : IsLaw μ) (w : Y → EuclideanSpace ℝ ι) {L : ℝ}
    (hL : 0 < L) (s : ℕ) :
    ∃ P : Matrix Y Y ℝ, Pᵀ = P ∧ P * P = P ∧
      (vecMulVec (fun y => √(μ y)) (fun y => √(μ y)) ⊙
        gaussGramLow (1 / (2 * L)) w (s + 1)) * (1 - P) = 0 ∧
      1 ≤ P.trace ∧ P.trace ≤ ((Fintype.card ι : ℝ) + 1) ^ s := by
  have ha : (0 : ℝ) ≤ 1 / (2 * L) := by positivity
  obtain ⟨P, hPt, hP, hlow, htr, hone⟩ :=
    exists_proj_of_mul_transpose (lowFeat μ w (1 / (2 * L)) (s + 1))
  rw [lowFeat_mul_transpose μ w ha] at hlow hone
  refine ⟨P, hPt, hP, hlow, hone ?_, htr.trans ?_⟩
  · -- the low-degree part does not vanish: a diagonal entry is positive
    obtain ⟨x, hx⟩ : ∃ x, μ x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have := hμ.2
      simp [hcon] at this
    intro h0
    have h1 := congrFun (congrFun h0 x) x
    simp only [hadamard_apply, vecMulVec_apply, gaussGramLow, Matrix.sum_apply,
      Matrix.smul_apply, hpow_apply, gram_apply, smul_eq_mul, Matrix.zero_apply,
      Real.mul_self_sqrt (hμ.1 x)] at h1
    have hpos : 0 < ∑ m ∈ Finset.range (s + 1),
        (2 * (1 / (2 * L))) ^ m / (m.factorial : ℝ) * ⟪w x, w x⟫_ℝ ^ m := by
      refine lt_of_lt_of_le one_pos ?_
      have := Finset.single_le_sum (f := fun m : ℕ =>
        (2 * (1 / (2 * L))) ^ m / (m.factorial : ℝ) * ⟪w x, w x⟫_ℝ ^ m)
        (fun m _ => by have := real_inner_self_nonneg (x := w x); positivity)
        (Finset.mem_range.2 (Nat.succ_pos s))
      simpa using this
    have hg := gaussKernel_pos (1 / (2 * L)) (w x) 0
    have hμx : 0 < μ x := lt_of_le_of_ne (hμ.1 x) (Ne.symm hx)
    have : 0 < μ x * (gaussKernel (1 / (2 * L)) (w x) 0 * gaussKernel (1 / (2 * L)) (w x) 0 *
        ∑ m ∈ Finset.range (s + 1),
          (2 * (1 / (2 * L))) ^ m / (m.factorial : ℝ) * ⟪w x, w x⟫_ℝ ^ m) := by positivity
    exact this.ne' h1
  · exact_mod_cast card_lowFeat_index_le (ι := ι) s

/-- **The information bound for bounded points** (the paper's bound
`I(Y; Z) ≤ log(32 N)`, `N ≤ (r + 2)^{s+1}`, with other constants). For a probability law `μ` on
points of `ℝ^ι`, `d = |ι|`, with `‖w_y‖² / L ≤ A` for every `y` of positive weight, and every
truncation degree `s`:
`I(Y; Z) ≤ log(4 (d + 1)^s) + 1 + 4 exp((e - 1) A - s) log |Y|`. -/
theorem mutualInfo_obsCoupling_le_of_bound {μ : Y → ℝ} (hμ : IsLaw μ)
    (w : Y → EuclideanSpace ℝ ι) {L : ℝ} (hL : 0 < L) (s : ℕ) {A : ℝ}
    (hA : ∀ y, μ y ≠ 0 → ‖w y‖ ^ 2 / L ≤ A) :
    mutualInfo (obsCoupling μ w L) ≤ Real.log (4 * ((Fintype.card ι : ℝ) + 1) ^ s) + 1 +
      4 * Real.exp ((Real.exp 1 - 1) * A - s) * Real.log (Fintype.card Y) := by
  obtain ⟨P, hPt, hP, hlow, hone, htr⟩ := exists_proj_low hμ w hL s
  refine (mutualInfo_obsCoupling_le_of_low hμ w hL s hPt hP hone hlow hA).trans ?_
  have : Real.log (4 * P.trace) ≤ Real.log (4 * ((Fintype.card ι : ℝ) + 1) ^ s) :=
    Real.log_le_log (by linarith) (by linarith)
  linarith

end LowFeat

/-! ### The information of the observation with bins -/

section BinInfo

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {β : Type*} [Fintype β] [DecidableEq β]

omit [DecidableEq Y] [Fintype β] in
/-- The mass `Pr[B = b]` of the bin `b`. -/
def binMass (bin : Y → β) (μ : Y → ℝ) (b : β) : ℝ :=
  ∑ y, binWeight bin μ b y

omit [DecidableEq Y] [Fintype β] in
/-- The conditional law of `Y` given `B = b`: `μ_y / Pr[B = b]` on the bin, zero outside. (It is
identically zero when the bin has mass zero.) -/
noncomputable def binLaw (bin : Y → β) (μ : Y → ℝ) (b : β) (y : Y) : ℝ :=
  (binMass bin μ b)⁻¹ * binWeight bin μ b y

omit [DecidableEq Y] [Fintype β] in
theorem binMass_nonneg (bin : Y → β) {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y) (b : β) :
    0 ≤ binMass bin μ b :=
  Finset.sum_nonneg fun y _ => binWeight_nonneg bin hμ b y

omit [DecidableEq Y] in
/-- `∑_b Pr[B = b] f(b) = E[f(bin(Y))]`. -/
theorem sum_binMass_mul (bin : Y → β) (μ : Y → ℝ) (f : β → ℝ) :
    ∑ b, binMass bin μ b * f b = ∑ y, μ y * f (bin y) := by
  simp only [binMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [binWeight]

omit [DecidableEq Y] in
theorem sum_binMass (bin : Y → β) (μ : Y → ℝ) : ∑ b, binMass bin μ b = ∑ y, μ y := by
  simpa using sum_binMass_mul bin μ fun _ => 1

omit [DecidableEq Y] [Fintype β] in
theorem isLaw_binLaw (bin : Y → β) {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y) {b : β}
    (hb : binMass bin μ b ≠ 0) : IsLaw (binLaw bin μ b) :=
  ⟨fun y => mul_nonneg (inv_nonneg.2 (binMass_nonneg bin hμ b)) (binWeight_nonneg bin hμ b y), by
    simp only [binLaw]
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hb⟩

omit [Fintype Y] [DecidableEq Y] [DecidableEq β] in
/-- The entropy of a law on `β` is at most `log |β|`. -/
theorem sum_mul_log_inv_le {m : β → ℝ} (hm : IsLaw m) :
    ∑ b, m b * Real.log (1 / m b) ≤ Real.log (Fintype.card β) := by
  have hne : Nonempty β := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have := hm.2
    simp at this
  have hcard : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have h := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
    mul_log_inv_le (hm.1 b) le_rfl (by positivity : (0 : ℝ) < 1 / Fintype.card β)
  refine h.trans (le_of_eq ?_)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hm.2, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, one_div, Real.log_inv]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fintype β] in
/-- On a bin of positive mass the observation with bins is `Pr[B = b]` times the coupling built
from the conditional law of `Y` given `B = b`. -/
theorem binCoupling_eq_binMass_mul (bin : Y → β) {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y) (w : Y → E)
    {L : ℝ} (hL : 0 < L) {b : β} (hb : binMass bin μ b ≠ 0) (x z : Y) :
    binCoupling bin μ w L x (b, z) =
      binMass bin μ b * obsCoupling (binLaw bin μ b) w L x z := by
  rw [← obsCoupling_smul (binMass_nonneg bin hμ b) (binLaw bin μ b) w hL]
  show obsCoupling (binWeight bin μ b) w L x z = _
  congr 1
  funext y
  rw [binLaw, mul_inv_cancel_left₀ hb]

/-- **The chain rule for the observation with bins**:
`I(Y; B, Z_B) = H(B) + ∑_b Pr[B = b] I(Y; Z_b ∣ B = b)`, where the last information is that of the
coupling built from the conditional law of `Y` given `B = b`. The identity is algebraic and holds
for nonnegative weights; its reading as entropy and mutual information (the Shannon chain rule)
needs `IsLaw μ`. For example, on a single point of weight `2` the left side is `-2 log 2`. -/
theorem mutualInfo_binCoupling (bin : Y → β) {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y) (w : Y → E)
    {L : ℝ} (hL : 0 < L) :
    mutualInfo (binCoupling bin μ w L) =
      ∑ b, binMass bin μ b * Real.log (1 / binMass bin μ b) +
        ∑ b, binMass bin μ b * mutualInfo (obsCoupling (binLaw bin μ b) w L) := by
  have hrow : ∀ x, ∑ p, binCoupling bin μ w L x p = μ x := fun x =>
    sum_binCoupling bin w hL (hμ x)
  have hcol : ∀ p : β × Y, ∑ x, binCoupling bin μ w L x p = binWeight bin μ p.1 p.2 := fun p =>
    sum_binCoupling_left bin hμ w hL p.1 p.2
  simp only [mutualInfo, hrow, hcol]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  set m := binMass bin μ b with hm
  have hm0 : 0 ≤ m := binMass_nonneg bin hμ b
  rcases hm0.eq_or_lt with h0 | hpos
  · have hz : ∀ y, binWeight bin μ b y = 0 := fun y =>
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => binWeight_nonneg bin hμ b y).1
        (show ∑ y, binWeight bin μ b y = 0 from h0.symm) y (Finset.mem_univ y)
    have hz' : ∀ x z, binCoupling bin μ w L x (b, z) = 0 := fun x z =>
      obsCoupling_eq_zero_of_eq_zero w hL (hz x) z
    simp [hz', ← h0]
  · have hlaw := isLaw_binLaw bin hμ (b := b) hpos.ne'
    set ν := binLaw bin μ b with hν
    set π' := obsCoupling ν w L with hπ'
    have hwt : ∀ y, binWeight bin μ b y = m * ν y := fun y => by
      rw [hν, binLaw, ← hm, mul_inv_cancel_left₀ hpos.ne']
    have hsm : ∀ x z, binCoupling bin μ w L x (b, z) = m * π' x z := fun x z => by
      rw [hπ', ← obsCoupling_smul hpos.le ν w hL]
      show obsCoupling (binWeight bin μ b) w L x z = _
      congr 1
      funext y
      exact hwt y
    have hrow' : ∀ x, ∑ z, π' x z = ν x := fun x => sum_obsCoupling w hL (hlaw.1 x)
    have hcol' : ∀ z, ∑ x, π' x z = ν z := fun z => sum_obsCoupling_left w hL (hlaw.1 z)
    have hπ0 : ∀ x z, 0 ≤ π' x z := obsCoupling_nonneg ν w L
    have htot : ∑ x, ∑ z, π' x z = 1 := by
      simp only [hrow']
      exact hlaw.2
    have hterm : ∀ x z, binCoupling bin μ w L x (b, z) *
        Real.log (binCoupling bin μ w L x (b, z) / (μ x * binWeight bin μ b z)) =
        m * Real.log (1 / m) * π' x z + m * (π' x z * Real.log (π' x z / (ν x * ν z))) := by
      intro x z
      rw [hsm]
      rcases (hπ0 x z).eq_or_lt with h0 | hp
      · rw [← h0]
        simp
      · have hνx : 0 < ν x := hp.trans_le (by
          rw [← hrow' x]
          exact Finset.single_le_sum (fun z _ => hπ0 x z) (Finset.mem_univ z))
        have hνz : 0 < ν z := hp.trans_le (by
          rw [← hcol' z]
          exact Finset.single_le_sum (fun x _ => hπ0 x z) (Finset.mem_univ x))
        have hμx : μ x = m * ν x := by
          rw [← hwt x]
          have hne : binWeight bin μ b x ≠ 0 := by
            rw [hwt x]
            positivity
          unfold binWeight at hne ⊢
          split_ifs at hne ⊢ with hb
          · rfl
          · exact absurd rfl hne
        rw [hμx, hwt z]
        have h1 : m * π' x z / (m * ν x * (m * ν z)) = 1 / m * (π' x z / (ν x * ν z)) := by
          field_simp
        rw [h1, Real.log_mul (by positivity) (by positivity)]
        ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, htot, mul_one]
    congr 1
    simp only [hrow', hcol']

/-- **The information of the observation with bins.** Let `μ` be a probability law on points of
`ℝ^ι`, `d = |ι|`, and suppose `‖w_y‖² / L ≤ A_{bin y}` for every `y` of positive weight. For any
truncation degrees `s_b`,
`I(Y; B, Z_B) ≤ log |β| + ∑_b Pr[B = b] (log(4 (d+1)^{s_b}) + 1 + 4 e^{(e-1) A_b - s_b} log |Y|)`.
-/
theorem mutualInfo_binCoupling_le {ι : Type*} [Fintype ι] (bin : Y → β) {μ : Y → ℝ}
    (hμ : IsLaw μ) (w : Y → EuclideanSpace ℝ ι) {L : ℝ} (hL : 0 < L) (s : β → ℕ) (A : β → ℝ)
    (hA : ∀ y, μ y ≠ 0 → ‖w y‖ ^ 2 / L ≤ A (bin y)) :
    mutualInfo (binCoupling bin μ w L) ≤ Real.log (Fintype.card β) +
      ∑ b, binMass bin μ b * (Real.log (4 * ((Fintype.card ι : ℝ) + 1) ^ s b) + 1 +
        4 * Real.exp ((Real.exp 1 - 1) * A b - s b) * Real.log (Fintype.card Y)) := by
  rw [mutualInfo_binCoupling bin hμ.1 w hL]
  have hmlaw : IsLaw (binMass bin μ) :=
    ⟨binMass_nonneg bin hμ.1, (sum_binMass bin μ).trans hμ.2⟩
  refine add_le_add (sum_mul_log_inv_le hmlaw) (Finset.sum_le_sum fun b _ => ?_)
  rcases (binMass_nonneg bin hμ.1 b).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ hpos.le
    refine mutualInfo_obsCoupling_le_of_bound (isLaw_binLaw bin hμ.1 hpos.ne') w hL (s b)
      fun y hy => ?_
    have hne : binWeight bin μ b y ≠ 0 := fun h => hy (by rw [binLaw, h, mul_zero])
    unfold binWeight at hne
    split_ifs at hne with hb
    · rw [← hb]
      exact hA y hne
    · exact absurd rfl hne

end BinInfo

/-! ### Dyadic bins and Part (a) -/

section Dyadic

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {E : Type*} [NormedAddCommGroup E]

omit [Fintype Y] [DecidableEq Y] in
/-- The dyadic bin of `y`: `0` if `‖w_y‖² / L ≤ 1`, and `j ≥ 1` if
`2^{j-1} < ‖w_y‖² / L ≤ 2^j`, cut off at `20 r` (the cutoff is not reached when
`‖w_y‖ ≤ r^{10}` and `L ≥ 1`, see `dyadicBin_spec`). -/
noncomputable def dyadicBin (r : ℕ) (w : Y → E) (L : ℝ) (y : Y) : Fin (20 * r + 1) :=
  ⟨min (Nat.clog 2 ⌈‖w y‖ ^ 2 / L⌉₊) (20 * r), Nat.lt_succ_of_le (min_le_right _ _)⟩

omit [Fintype Y] [DecidableEq Y] in
/-- With `A_b = 2^b` the upper endpoint of the bin `b`: `‖w_y‖² / L ≤ A_{bin y} ≤
1 + 2 ‖w_y‖² / L`. -/
theorem dyadicBin_spec {r : ℕ} {w : Y → E} {L : ℝ} (hL : 1 ≤ L) {y : Y}
    (hw : ‖w y‖ ≤ (r : ℝ) ^ 10) :
    ‖w y‖ ^ 2 / L ≤ 2 ^ (dyadicBin r w L y : ℕ) ∧
      (2 : ℝ) ^ (dyadicBin r w L y : ℕ) ≤ 1 + 2 * (‖w y‖ ^ 2 / L) := by
  have hL0 : 0 < L := by linarith
  have hj0 : (dyadicBin r w L y : ℕ) = min (Nat.clog 2 ⌈‖w y‖ ^ 2 / L⌉₊) (20 * r) := rfl
  generalize (dyadicBin r w L y : ℕ) = j at hj0 ⊢
  set t := ‖w y‖ ^ 2 / L with ht
  have ht0 : 0 ≤ t := by positivity
  have htr : t ≤ ((2 ^ (20 * r) : ℕ) : ℝ) := by
    have h1 : t ≤ ‖w y‖ ^ 2 := div_le_self (sq_nonneg _) hL
    have h2 : ‖w y‖ ^ 2 ≤ ((r : ℝ) ^ 10) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    have h3 : (r : ℝ) ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
    have h4 : ((r : ℝ) ^ 10) ^ 2 ≤ ((2 : ℝ) ^ r) ^ 20 := by
      rw [← pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg r) h3 20
    push_cast
    rw [mul_comm 20 r, pow_mul]
    linarith
  have hc : Nat.clog 2 ⌈t⌉₊ ≤ 20 * r := Nat.clog_le_of_le_pow (Nat.ceil_le.2 htr)
  rw [min_eq_left hc] at hj0
  subst hj0
  constructor
  · have h1 : ⌈t⌉₊ ≤ 2 ^ Nat.clog 2 ⌈t⌉₊ := Nat.le_pow_clog one_lt_two _
    calc t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
      _ ≤ 2 ^ Nat.clog 2 ⌈t⌉₊ := by exact_mod_cast h1
  · rcases Nat.eq_zero_or_pos (Nat.clog 2 ⌈t⌉₊) with h0 | hpos
    · rw [h0, pow_zero]
      linarith
    · have hx : 1 < ⌈t⌉₊ := by
        by_contra hcon
        have := Nat.clog_of_right_le_one (not_lt.1 hcon) 2
        omega
      have h1 := Nat.pow_pred_clog_lt_self one_lt_two hx
      have h2 : ((2 ^ (Nat.clog 2 ⌈t⌉₊).pred : ℕ) : ℝ) + 1 ≤ ⌈t⌉₊ := by
        exact_mod_cast Nat.succ_le_of_lt h1
      have h3 := Nat.ceil_lt_add_one ht0
      have h4 : (2 : ℝ) ^ Nat.clog 2 ⌈t⌉₊ = 2 * 2 ^ (Nat.clog 2 ⌈t⌉₊).pred := by
        rw [← pow_succ']
        congr 1
        exact (Nat.succ_pred_eq_of_pos hpos).symm
      push_cast at h2
      rw [h4]
      linarith

/-- **Simultaneous conditional-variance bounds, Part (a).** Let `r ≥ 2`, let `μ` be a
probability law on at most `2^r` points `y`, with vectors `w_y` in dimension at most `r + 1`,
`‖w_y‖ ≤ r^{10}`, and let `L ≥ 1`. The observation `(B, Z_B)` with the dyadic bins satisfies
`I(Y; B, Z_B) ≤ 28 (1 + E[‖w‖²] / L) log²(2r)`. -/
theorem mutualInfo_dyadic_le {ι : Type*} [Fintype ι] {r : ℕ} (hr : 2 ≤ r) {μ : Y → ℝ}
    (hμ : IsLaw μ) (hY : Fintype.card Y ≤ 2 ^ r) (hι : Fintype.card ι ≤ r + 1)
    (w : Y → EuclideanSpace ℝ ι) (hw : ∀ y, ‖w y‖ ≤ (r : ℝ) ^ 10) {L : ℝ} (hL : 1 ≤ L) :
    mutualInfo (binCoupling (dyadicBin r w L) μ w L) ≤
      28 * (1 + (∑ y, μ y * ‖w y‖ ^ 2) / L) * Real.log (2 * r) ^ 2 := by
  have hL0 : 0 < L := by linarith
  set l := Real.log (2 * r) with hl
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hl4 : Real.log 4 ≤ l := Real.log_le_log (by norm_num) (by linarith)
  have hl1 : 1 ≤ l := by linarith
  have hll : l ≤ l ^ 2 := by nlinarith
  set A : Fin (20 * r + 1) → ℝ := fun b => 2 ^ (b : ℕ) with hAdef
  set s : Fin (20 * r + 1) → ℕ := fun b => ⌈10 * (A b + l)⌉₊ with hsdef
  have hspec := fun y => dyadicBin_spec (r := r) (w := w) hL (hw y)
  refine (mutualInfo_binCoupling_le (dyadicBin r w L) hμ w hL0 s A
    fun y _ => (hspec y).1).trans ?_
  have hne : Nonempty Y := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have := hμ.2
    simp at this
  -- the entropy of the bin
  have hcardβ : Real.log (Fintype.card (Fin (20 * r + 1))) ≤ 3 * l := by
    have h3 : 3 * l = Real.log ((2 * r) ^ 3) := by
      rw [Real.log_pow]
      norm_num
      exact hl
    rw [h3, Fintype.card_fin]
    refine Real.log_le_log (by positivity) ?_
    push_cast
    have : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ r)]
  -- the information in one bin
  have hbr : ∀ b, Real.log (4 * ((Fintype.card ι : ℝ) + 1) ^ s b) + 1 +
      4 * Real.exp ((Real.exp 1 - 1) * A b - s b) * Real.log (Fintype.card Y) ≤
      (10 * A b + 15) * l ^ 2 := by
    intro b
    have hA1 : 1 ≤ A b := one_le_pow₀ (by norm_num)
    have hs1 : 10 * (A b + l) ≤ s b := Nat.le_ceil _
    have hs2 : (s b : ℝ) < 10 * (A b + l) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hι' : (Fintype.card ι : ℝ) ≤ r + 1 := by exact_mod_cast hι
    have hι0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hd : Real.log ((Fintype.card ι : ℝ) + 1) ≤ l :=
      Real.log_le_log (by positivity) (by linarith)
    have h1 : Real.log (4 * ((Fintype.card ι : ℝ) + 1) ^ s b) ≤ l + s b * l := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (s b))
      linarith
    have h2 : 4 * Real.exp ((Real.exp 1 - 1) * A b - s b) * Real.log (Fintype.card Y) ≤ 2 := by
      have he : Real.exp 1 - 1 ≤ 2 := by
        have := Real.exp_one_lt_d9
        linarith
      have hexp : Real.exp ((Real.exp 1 - 1) * A b - s b) ≤ (2 * (r : ℝ))⁻¹ := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 * (r : ℝ))⁻¹), Real.log_inv]
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ A b)]
      have hY' : Real.log (Fintype.card Y) ≤ r := by
        have hpos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
        have h := Real.log_le_log hpos (by exact_mod_cast hY : (Fintype.card Y : ℝ) ≤ 2 ^ r)
        rw [Real.log_pow] at h
        nlinarith
      have hY0 : 0 ≤ Real.log (Fintype.card Y) := Real.log_natCast_nonneg _
      calc 4 * Real.exp ((Real.exp 1 - 1) * A b - s b) * Real.log (Fintype.card Y)
          ≤ 4 * (2 * (r : ℝ))⁻¹ * r := by gcongr
        _ = 2 := by
          field_simp
          norm_num
    have hsl : (s b : ℝ) * l ≤ (10 * (A b + l) + 1) * l :=
      mul_le_mul_of_nonneg_right hs2.le (by linarith)
    have hAl : A b * l ≤ A b * l ^ 2 := mul_le_mul_of_nonneg_left hll (by linarith)
    nlinarith
  have hM : 0 ≤ (∑ y, μ y * ‖w y‖ ^ 2) / L :=
    div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hμ.1 y) (sq_nonneg _)) hL0.le
  calc Real.log (Fintype.card (Fin (20 * r + 1))) +
        ∑ b, binMass (dyadicBin r w L) μ b *
          (Real.log (4 * ((Fintype.card ι : ℝ) + 1) ^ s b) + 1 +
            4 * Real.exp ((Real.exp 1 - 1) * A b - s b) * Real.log (Fintype.card Y))
      ≤ 3 * l + ∑ b, binMass (dyadicBin r w L) μ b * ((10 * A b + 15) * l ^ 2) :=
        add_le_add hcardβ (Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (hbr b) (binMass_nonneg _ hμ.1 b))
    _ = 3 * l + ∑ y, μ y * ((10 * A (dyadicBin r w L y) + 15) * l ^ 2) := by
        rw [sum_binMass_mul]
    _ ≤ 3 * l + ∑ y, μ y * ((10 * (1 + 2 * (‖w y‖ ^ 2 / L)) + 15) * l ^ 2) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left ?_ (hμ.1 y))
        have := (hspec y).2
        have h0 : 0 ≤ l ^ 2 := sq_nonneg l
        exact mul_le_mul_of_nonneg_right (by linarith) h0
    _ = 3 * l + (25 + 20 * ((∑ y, μ y * ‖w y‖ ^ 2) / L)) * l ^ 2 := by
        have h : ∀ y, μ y * ((10 * (1 + 2 * (‖w y‖ ^ 2 / L)) + 15) * l ^ 2) =
            25 * l ^ 2 * μ y + 20 * l ^ 2 / L * (μ y * ‖w y‖ ^ 2) := fun y => by
          field_simp
          ring
        simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hμ.2]
        field_simp
    _ ≤ 28 * (1 + (∑ y, μ y * ‖w y‖ ^ 2) / L) * l ^ 2 := by
        nlinarith [mul_nonneg hM (sq_nonneg l)]

end Dyadic

end CommunicationComplexity.CubeRootRank
