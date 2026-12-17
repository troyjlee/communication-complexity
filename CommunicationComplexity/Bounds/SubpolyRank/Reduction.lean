import CommunicationComplexity.Bounds.SubpolyRank.Interfaces
import CommunicationComplexity.Bounds.CubeRootRank.Reduction

/-!
# Theorem 1.1 from Lemma 2.1 and Proposition 2.2

Milestone 1 of `docs/plans/SUBPOLY_RANK_PLAN.md`: the proof of Theorem 1.1 of J. Luo, *A
Subpolynomial Bound for the Log-Rank Problem* (Hexagon 2612.02635v1, §2, after Proposition 2.2),

`LocalInterpBound → CommonRowRepr → MainBound` (`mainBound_of_local_common`).

The two hypotheses are the pinned statements of Lemma 2.1 and Proposition 2.2 in
`Bounds/SubpolyRank/Interfaces.lean`; they are explicit arguments, and nothing is assumed.

## Steps

* **The rate.** `H_C(r) = exp(C s(r))` with `s(r) = √(ℓ(r) ℓ(ℓ(r)))` (`sqrtLogLog`), `ℓ ≥ 1`.
  It is monotone in `C`, and for `C ≥ 0` in `r ≥ 1`; `H_C H_{C'} = H_{C+C'}`,
  `K H_C ≤ H_{C + ln K}` for `K ≥ 1`, `H_C(r+1) ≤ H_{2C}(r)` for `C ≥ 0`, and
  `ln r ≤ ℓ(r) ≤ H_1(r)`.
* **The parameter `k`** (`two_le_kFloor`, `kParam_le_subRate`). Above the explicit threshold
  `J = ln r ≥ max(e, 64/c_*⁴)` (`kThreshold`), `E = ⌊c_* √(J / ln J)⌋ ≥ 2` and
  `E ≥ (c_*/2) √(J / ln J)`, so `ln k = J/E ≤ (2/c_*) √(J ln J)` and `k ≤ H_{2/c_*}(r)`. Nothing
  uses the value of `kParam` at `E = 0`.
* **Averaging** (`le_sum_pairs_of_rows`, `exists_rectParams_of_local_common`). The column sets of
  Proposition 2.2 at each row give, under any row law `μ`, a set of pairs of `μ × ν`-mass at
  least `c`, which is the hypothesis of Lemma 2.1 (paper: "Averaging the conclusion of
  Proposition 2.2 over `μ`").
* **The cost** (`cost_le`, `exists_rect_of_large_rank`). With `a, M, ln n₀, ln(1/c) ≤ k^{C₃}` and
  `ℓ = log₂(16 + r² + n₀) ≤ 40 H`, the cost of Lemma 2.1 is at most `6·10⁶ C₂ H⁵` for
  `H = H_{max(1, 2C₃/c_*)}(r)`, hence at most `H_{C}(r)` for one constant `C` (paper: "The cost is
  `k^{O(1)} = H_{O(1)}(r)`").
* **Bounded ranks** (`exists_forall_rect`). For sign-matrix rank `r < r₁` the `0/1` rank is at most
  `r₁`, and `CubeRootRank.hasWeightedMonoRect_of_rank` gives mass `2^{-(r₁+1)} ≥ e^{-H_C(r)}` once
  `C ≥ r₁ + 1`, since `H_C ≥ e^C` (paper: "For bounded rank take a most probable row profile and
  its majority sign").
* **The protocol** (`logDepth_recurrence`, `hasProtocol_logDepth`, `mainBound_of_forall_rect`).
  `SqrtRank.nisanWigdersonBound` with the exponent `q(k) = ⌈ρ(k)/ln 2⌉` and the depth
  `D(k) = ⌈150 (ρ(k+1) + ln(k+2)) ln(k+2)⌉`, for any rate `ρ ≥ 0` monotone on `k ≥ 1`. A
  subpolynomial rate does not shrink by a constant factor from `k` to `3k/4`; here the factor
  `ln(k+2)` drops by at least `ln(6/5) ≥ 1/6`, which pays for the phase. For `ρ = H_C` the depth
  is at most `1801 H_{max(2C,1)}(r)² ≤ H_{C'}(r)`. This replaces the paper's citation of Lovett's
  Theorem 1.4 (`O(log² r + ∑_j c(r/2^j))`) by the library's complete Nisan–Wigderson theorem.

## Companions

* `subRate_le_rpow`: `H_C(r) ≤ r^ε` for large `r`, every `C` and every `ε > 0`.
* `subRate_le_rate`: `H_C(r) ≤ r^{1/3} ln⁷(2r)` (`CubeRootRank.rate`) for large `r`.
* `mainBound_boolRank`: `MainBound` with the rank of the `0/1` matrix in place of the sign-matrix
  rank, for another constant; the two ranks differ by at most one and `H_C(r+1) ≤ H_{2C}(r)`.
-/

namespace CommunicationComplexity.SubpolyRank

open Matrix SqrtRank CubeRootRank

universe u v

/-! ### The logarithm `ℓ` -/

theorem one_le_logOne (x : ℝ) : 1 ≤ logOne x := le_max_left _ _

theorem log_le_logOne (x : ℝ) : Real.log x ≤ logOne x := le_max_right _ _

theorem logOne_le_logOne {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : logOne x ≤ logOne y :=
  max_le_max le_rfl (Real.log_le_log hx hxy)

theorem logOne_le_self {x : ℝ} (hx : 1 ≤ x) : logOne x ≤ x :=
  max_le hx ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))

theorem logOne_mul_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logOne (x * y) ≤ logOne x + logOne y := by
  refine max_le ?_ ?_
  · linarith [one_le_logOne x, one_le_logOne y]
  · rw [Real.log_mul hx.ne' hy.ne']
    exact add_le_add (log_le_logOne x) (log_le_logOne y)

theorem logOne_two : logOne 2 = 1 := max_eq_left (by linarith [Real.log_two_lt_d9])

theorem logOne_eq_log {x : ℝ} (hx : Real.exp 1 ≤ x) : logOne x = Real.log x := by
  have h : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx
  exact max_eq_right h

/-- `ln x ≤ 2 √x` for `x > 0`. -/
theorem log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at h
  linarith [Real.sqrt_nonneg x]

/-! ### The rate `H_C` -/

/-- The exponent `s(r) = √(ℓ(r) ℓ(ℓ(r)))`, so that `H_C(r) = exp(C s(r))`. -/
noncomputable def sqrtLogLog (r : ℕ) : ℝ := Real.sqrt (logOne r * logOne (logOne r))

theorem subRate_eq_exp (C : ℝ) (r : ℕ) : subRate C r = Real.exp (C * sqrtLogLog r) := rfl

theorem one_le_sqrtLogLog (r : ℕ) : 1 ≤ sqrtLogLog r :=
  Real.one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le (one_le_logOne _) (one_le_logOne _))

theorem sqrtLogLog_nonneg (r : ℕ) : 0 ≤ sqrtLogLog r := Real.sqrt_nonneg _

/-- `ℓ(ℓ(r)) ≤ s(r)`, since `ℓ(ℓ(r)) ≤ ℓ(r)`. -/
theorem logOne_logOne_le_sqrtLogLog (r : ℕ) : logOne (logOne r) ≤ sqrtLogLog r := by
  have h1 := one_le_logOne (r : ℝ)
  have h2 : logOne (logOne r) ≤ logOne r := logOne_le_self h1
  have h3 := one_le_logOne (logOne r)
  unfold sqrtLogLog
  rw [Real.le_sqrt (by linarith) (by positivity)]
  nlinarith

/-- `ℓ(r) ≤ e^{s(r)} = H_1(r)`. -/
theorem logOne_le_subRate_one (r : ℕ) : logOne r ≤ subRate 1 r := by
  have h1 := one_le_logOne (r : ℝ)
  rw [subRate_eq_exp, one_mul]
  calc logOne r = Real.exp (Real.log (logOne r)) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp (sqrtLogLog r) :=
        Real.exp_le_exp.2 ((log_le_logOne _).trans (logOne_logOne_le_sqrtLogLog r))

theorem sqrtLogLog_le_sqrtLogLog {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    sqrtLogLog m ≤ sqrtLogLog n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h1 : logOne m ≤ logOne n := logOne_le_logOne hm' hmn'
  have h2 : logOne (logOne m) ≤ logOne (logOne n) :=
    logOne_le_logOne (by linarith [one_le_logOne (m : ℝ)]) h1
  exact Real.sqrt_le_sqrt (mul_le_mul h1 h2 (by linarith [one_le_logOne (logOne (m : ℝ))])
    (by linarith [one_le_logOne (n : ℝ)]))

/-- `s(2r) ≤ 2 s(r)`: `ℓ(2r) ≤ 1 + ℓ(r) ≤ 2 ℓ(r)`, and likewise one level up. -/
theorem sqrtLogLog_two_mul_le {r : ℕ} (hr : 1 ≤ r) : sqrtLogLog (2 * r) ≤ 2 * sqrtLogLog r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set L := logOne (r : ℝ) with hL
  set LL := logOne L with hLL
  have hL1 : 1 ≤ L := one_le_logOne _
  have hLL1 : 1 ≤ LL := one_le_logOne _
  have h1 : logOne ((2 * r : ℕ) : ℝ) ≤ 2 * L := by
    have := logOne_mul_le (by norm_num : (0 : ℝ) < 2) hr'
    rw [logOne_two] at this
    push_cast
    linarith
  have h2 : logOne (logOne ((2 * r : ℕ) : ℝ)) ≤ 2 * LL := by
    have h3 : logOne (logOne ((2 * r : ℕ) : ℝ)) ≤ logOne (2 * L) :=
      logOne_le_logOne (by linarith [one_le_logOne ((2 * r : ℕ) : ℝ)]) h1
    have h4 := logOne_mul_le (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < L)
    rw [logOne_two] at h4
    linarith
  have h5 : logOne ((2 * r : ℕ) : ℝ) * logOne (logOne ((2 * r : ℕ) : ℝ)) ≤ 2 ^ 2 * (L * LL) := by
    have := mul_le_mul h1 h2 (by linarith [one_le_logOne (logOne ((2 * r : ℕ) : ℝ))])
      (by linarith)
    linarith
  unfold sqrtLogLog
  calc Real.sqrt (logOne ((2 * r : ℕ) : ℝ) * logOne (logOne ((2 * r : ℕ) : ℝ)))
      ≤ Real.sqrt (2 ^ 2 * (L * LL)) := Real.sqrt_le_sqrt h5
    _ = 2 * Real.sqrt (L * LL) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem subRate_pos (C : ℝ) (r : ℕ) : 0 < subRate C r := Real.exp_pos _

/-- `H_C` is monotone in `r ≥ 1` for `C ≥ 0`. -/
theorem subRate_le_subRate {C : ℝ} (hC : 0 ≤ C) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    subRate C m ≤ subRate C n :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sqrtLogLog_le_sqrtLogLog hm hmn) hC)

/-- `H_C(r)` is monotone in `C`. -/
theorem subRate_le_subRate_of_le {C C' : ℝ} (h : C ≤ C') (r : ℕ) : subRate C r ≤ subRate C' r :=
  Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (sqrtLogLog_nonneg r))

theorem subRate_mul_subRate (C C' : ℝ) (r : ℕ) :
    subRate C r * subRate C' r = subRate (C + C') r := by
  simp only [subRate_eq_exp, ← Real.exp_add, add_mul]

theorem subRate_pow (C : ℝ) (m : ℕ) (r : ℕ) : subRate C r ^ m = subRate (m * C) r := by
  simp only [subRate_eq_exp, ← Real.exp_nat_mul, mul_assoc]

/-- `H_C(r) ≥ e^C` for `C ≥ 0`, since `s(r) ≥ 1`. -/
theorem exp_le_subRate {C : ℝ} (hC : 0 ≤ C) (r : ℕ) : Real.exp C ≤ subRate C r :=
  Real.exp_le_exp.2 (le_mul_of_one_le_right hC (one_le_sqrtLogLog r))

theorem one_le_subRate {C : ℝ} (hC : 0 ≤ C) (r : ℕ) : 1 ≤ subRate C r :=
  (Real.one_le_exp_iff.2 hC).trans (exp_le_subRate hC r)

/-- A constant factor `K ≥ 1` is absorbed: `K H_C(r) ≤ H_{C + ln K}(r)`. -/
theorem mul_subRate_le {K : ℝ} (hK : 1 ≤ K) (C : ℝ) (r : ℕ) :
    K * subRate C r ≤ subRate (C + Real.log K) r := by
  have hlog : 0 ≤ Real.log K := Real.log_nonneg hK
  have hs := one_le_sqrtLogLog r
  rw [subRate_eq_exp, subRate_eq_exp]
  calc K * Real.exp (C * sqrtLogLog r)
      = Real.exp (Real.log K + C * sqrtLogLog r) := by
        rw [Real.exp_add, Real.exp_log (by linarith)]
    _ ≤ Real.exp ((C + Real.log K) * sqrtLogLog r) := Real.exp_le_exp.2 (by nlinarith)

theorem subRate_one (C : ℝ) : subRate C 1 = Real.exp C := by
  simp [subRate, logOne]

/-- `H_C(r + 1) ≤ H_{2C}(r)` for `C ≥ 0`. -/
theorem subRate_succ_le {C : ℝ} (hC : 0 ≤ C) (r : ℕ) : subRate C (r + 1) ≤ subRate (2 * C) r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [zero_add, subRate_one]
    exact (Real.exp_le_exp.2 (by linarith)).trans (exp_le_subRate (by linarith) 0)
  · have h := (sqrtLogLog_le_sqrtLogLog (by omega) (by omega : r + 1 ≤ 2 * r)).trans
      (sqrtLogLog_two_mul_le hr)
    refine Real.exp_le_exp.2 ?_
    calc C * sqrtLogLog (r + 1) ≤ C * (2 * sqrtLogLog r) := mul_le_mul_of_nonneg_left h hC
      _ = 2 * C * sqrtLogLog r := by ring

/-- `ln(r + 2) ≤ 3 H_1(r)` for `r ≥ 1`. -/
theorem log_add_two_le_subRate {r : ℕ} (hr : 1 ≤ r) :
    Real.log ((r : ℝ) + 2) ≤ 3 * subRate 1 r := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have h1 : Real.log ((r : ℝ) + 2) ≤ Real.log 3 + Real.log r := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have h2 := (log_le_logOne (r : ℝ)).trans (logOne_le_subRate_one r)
  have h4 := (one_le_logOne (r : ℝ)).trans (logOne_le_subRate_one r)
  linarith

/-! ### The parameter `k` -/

/-- `s(r) = √(J ln J)` with `J = ln r`, once `r ≥ e^e`. -/
theorem sqrtLogLog_eq {r : ℕ} (h : Real.exp (Real.exp 1) ≤ r) :
    sqrtLogLog r = Real.sqrt (Real.log r * Real.log (Real.log r)) := by
  have hJ : Real.exp 1 ≤ Real.log r := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_le_log (Real.exp_pos _) h
  have hr : Real.exp 1 ≤ (r : ℝ) :=
    (Real.exp_le_exp.2 (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans h
  unfold sqrtLogLog
  rw [logOne_eq_log hr, logOne_eq_log hJ]

/-- The threshold `r₁(c_*) = ⌈exp(max(e, 64/c_*⁴))⌉` for the parameter `k`. -/
noncomputable def kThreshold (cs : ℝ) : ℕ := ⌈Real.exp (max (Real.exp 1) (64 / cs ^ 4))⌉₊

/-- Above the threshold, `J = ln r ≥ e` and `J ≥ 64/c_*⁴`, and `r ≥ e^e`. -/
theorem le_log_of_kThreshold_le {cs : ℝ} {r : ℕ} (hr : kThreshold cs ≤ r) :
    Real.exp 1 ≤ Real.log r ∧ 64 / cs ^ 4 ≤ Real.log r ∧ Real.exp (Real.exp 1) ≤ (r : ℝ) := by
  set T := max (Real.exp 1) (64 / cs ^ 4) with hT
  have hrT : Real.exp T ≤ (r : ℝ) := Nat.ceil_le.1 hr
  have hJT : T ≤ Real.log r := by
    rw [← Real.log_exp T]
    exact Real.log_le_log (Real.exp_pos _) hrT
  exact ⟨(le_max_left _ _).trans hJT, (le_max_right _ _).trans hJT,
    (Real.exp_le_exp.2 (le_max_left _ _)).trans hrT⟩

/-- `c_* √(J / ln J) ≥ 2` for `J ≥ max(e, 64/c_*⁴)`: `ln J ≤ 2 √J` gives
`J / ln J ≥ √J / 2 ≥ 4 / c_*²`. -/
theorem two_le_mul_sqrt_div_log {cs J : ℝ} (hcs : 0 < cs) (he : Real.exp 1 ≤ J)
    (hJ64 : 64 / cs ^ 4 ≤ J) : 2 ≤ cs * Real.sqrt (J / Real.log J) := by
  have hJ0 : 0 < J := lt_of_lt_of_le (Real.exp_pos 1) he
  have hlnJ : 1 ≤ Real.log J := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he
  have hsqrtJ : 8 / cs ^ 2 ≤ Real.sqrt J := by
    rw [Real.le_sqrt (by positivity) hJ0.le]
    calc (8 / cs ^ 2) ^ 2 = 64 / cs ^ 4 := by ring
      _ ≤ J := hJ64
  have hratio : 4 / cs ^ 2 ≤ J / Real.log J := by
    rw [le_div_iff₀ (by linarith)]
    have h1 := log_le_two_mul_sqrt hJ0
    have h2 : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt hJ0.le
    have h3 : 4 / cs ^ 2 * Real.log J ≤ 4 / cs ^ 2 * (2 * Real.sqrt J) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 4 / cs ^ 2 * (2 * Real.sqrt J) ≤ Real.sqrt J * Real.sqrt J := by
      have : 4 / cs ^ 2 * (2 * Real.sqrt J) = (8 / cs ^ 2) * Real.sqrt J := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hsqrtJ (Real.sqrt_nonneg _)
    linarith
  have h1 : Real.sqrt (4 / cs ^ 2) = 2 / cs := by
    rw [show (4 : ℝ) / cs ^ 2 = (2 / cs) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h2 : 2 / cs ≤ Real.sqrt (J / Real.log J) := h1 ▸ Real.sqrt_le_sqrt hratio
  have h3 := mul_le_mul_of_nonneg_left h2 hcs.le
  rwa [mul_div_cancel₀ _ hcs.ne'] at h3

/-- **`E ≥ 2` above the threshold.** For `r ≥ kThreshold c_*`, the denominator
`E = ⌊c_* √(J / ln J)⌋` of `kParam` is at least two; so `kParam` is a genuine `exp(J/E)` there,
not Lean's `J / 0 = 0`. -/
theorem two_le_kFloor {cs : ℝ} (hcs : 0 < cs) {r : ℕ} (hr : kThreshold cs ≤ r) :
    2 ≤ ⌊cs * Real.sqrt (Real.log r / Real.log (Real.log r))⌋₊ := by
  obtain ⟨he, hJ64, -⟩ := le_log_of_kThreshold_le hr
  exact Nat.le_floor (by exact_mod_cast two_le_mul_sqrt_div_log hcs he hJ64)

/-- **The parameter `k` of Proposition 2.2 is at most `H_{2/c_*}(r)`** for `r ≥ kThreshold c_*`.
With `J = ln r ≥ max(e, 64/c_*⁴)`: `y = c_* √(J/ln J) ≥ 2`, so `E = ⌊y⌋ ≥ y/2 > 0` and
`J/E ≤ (2/c_*) √(J ln J) = (2/c_*) s(r)`. -/
theorem kParam_le_subRate {cs : ℝ} (hcs : 0 < cs) {r : ℕ} (hr : kThreshold cs ≤ r) :
    kParam cs r ≤ subRate (2 / cs) r := by
  obtain ⟨he, hJ64, hree⟩ := le_log_of_kThreshold_le hr
  set J := Real.log (r : ℝ) with hJdef
  have hJ0 : 0 < J := lt_of_lt_of_le (Real.exp_pos 1) he
  have hlnJ : 1 ≤ Real.log J := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he
  set y := cs * Real.sqrt (J / Real.log J) with hy
  have hy2 : 2 ≤ y := two_le_mul_sqrt_div_log hcs he hJ64
  set E : ℕ := ⌊y⌋₊ with hE
  have hEy : y / 2 ≤ (E : ℝ) := by
    have := Nat.lt_floor_add_one y
    linarith
  have hE0 : (0 : ℝ) < E := by linarith
  -- `J / E ≤ (2 / c_*) s(r)`
  have hs : sqrtLogLog r = Real.sqrt (J * Real.log J) := sqrtLogLog_eq hree
  have hkey : J / E ≤ 2 / cs * sqrtLogLog r := by
    rw [div_le_iff₀ hE0, hs]
    have h1 : Real.sqrt (J * Real.log J) * Real.sqrt (J / Real.log J) = J := by
      rw [← Real.sqrt_mul (by positivity)]
      have : J * Real.log J * (J / Real.log J) = J * J := by
        field_simp [(by linarith : Real.log J ≠ 0)]
      rw [this, Real.sqrt_mul_self hJ0.le]
    have h2 : 2 / cs * Real.sqrt (J * Real.log J) * (y / 2) = J := by
      rw [hy]
      calc 2 / cs * Real.sqrt (J * Real.log J) * (cs * Real.sqrt (J / Real.log J) / 2)
          = Real.sqrt (J * Real.log J) * Real.sqrt (J / Real.log J) := by field_simp
        _ = J := h1
    calc J = 2 / cs * Real.sqrt (J * Real.log J) * (y / 2) := h2.symm
      _ ≤ 2 / cs * Real.sqrt (J * Real.log J) * E :=
          mul_le_mul_of_nonneg_left hEy (by positivity)
  rw [kParam_def, subRate_eq_exp]
  exact Real.exp_le_exp.2 hkey

/-! ### Rectangles for large ranks -/

/-- **Averaging** (proof of Theorem 1.1). If every row `x` has a column set `E x` of `ν`-mass at
least `c`, the pairs `(x, y)` with `y ∈ E x` have `μ × ν`-mass at least `c`. -/
theorem le_sum_pairs_of_rows {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (μ : FinDist X) (ν : FinDist Y) (E : X → Finset Y) {c : ℝ}
    (h : ∀ x, c ≤ ∑ y ∈ E x, ν.prob y) :
    c ≤ ∑ q ∈ Finset.univ.filter (fun q : X × Y => q.2 ∈ E q.1), μ.prob q.1 * ν.prob q.2 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  calc c = ∑ x, μ.prob x * c := by rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
    _ ≤ ∑ x, μ.prob x * ∑ y ∈ E x, ν.prob y :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)
    _ = ∑ x, ∑ y, if y ∈ E x then μ.prob x * ν.prob y else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        congr 1
        ext y
        simp

/-- **Lemma 2.1 at the parameters of Proposition 2.2.** For every matrix of sign-matrix rank at
least `r₀` and every product law, a rectangle whose cost is the bound of Lemma 2.1 at the parameters
of Proposition 2.2, which are at most `k^{C₃}`: the per-row column sets are averaged over `μ`. -/
theorem exists_rectParams_of_local_common (h21 : LocalInterpBound.{u, v})
    (h22 : CommonRowRepr.{u, v}) :
    ∃ (C₂ cs C₃ : ℝ) (r₀ : ℕ), 0 < C₂ ∧ 0 < cs ∧ 0 < C₃ ∧
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        r₀ ≤ (signMatrix f).rank → ∀ (μ : FinDist X) (ν : FinDist Y),
          ∃ (n : ℕ) (a M c : ℝ), 1 ≤ n ∧ 1 ≤ a ∧ 0 ≤ M ∧ 0 < c ∧ c ≤ 1 ∧
            a ≤ kParam cs (signMatrix f).rank ^ C₃ ∧ M ≤ kParam cs (signMatrix f).rank ^ C₃ ∧
            Real.log n ≤ kParam cs (signMatrix f).rank ^ C₃ ∧
            Real.log (1 / c) ≤ kParam cs (signMatrix f).rank ^ C₃ ∧
            let ℓ := Real.logb 2 (16 + ((signMatrix f).rank : ℝ) ^ 2 + n)
            HasWeightedMonoRect f μ ν
              (Real.exp (-(C₂ * ((1 + a) * ℓ ^ 4 + (1 + M ^ 2) * ℓ ^ 3 +
                ℓ * Real.log (1 / c))))) := by
  classical
  obtain ⟨C₂, hC₂, h21⟩ := h21
  obtain ⟨cs, C₃, r₀, hcs, hC₃, h22⟩ := h22
  refine ⟨C₂, cs, C₃, r₀, hC₂, hcs, hC₃, ?_⟩
  intro X Y _ _ f hr μ ν
  obtain ⟨n, p, a, M, c, hn, hp, ha, hM, hc, hc1, haB, hMB, hnB, hcB, hfit⟩ := h22 X Y f hr ν
  choose E hE hEfit using hfit
  refine ⟨n, a, M, c, hn, ha, hM, hc, hc1, haB, hMB, hnB, hcB, ?_⟩
  refine h21 X Y f μ ν n p a M c (Finset.univ.filter fun q : X × Y => q.2 ∈ E q.1) hp ha hM hc
    (le_sum_pairs_of_rows μ ν E hE) ?_
  intro q hq
  rw [Finset.mem_filter] at hq
  exact hEfit q.1 q.2 hq.2

/-- **The cost of Lemma 2.1, crudely.** If `a, M, ln n, ln(1/c), ln r ≤ H` with `H ≥ 1` (and
`r, n ≥ 1`, `M ≥ 0`, `0 < c ≤ 1`), then `(1+a) ℓ⁴ + (1+M²) ℓ³ + ℓ ln(1/c) ≤ 6·10⁶ H⁵` for
`ℓ = log₂(16 + r² + n)`. The proof uses `16 + r² + n ≤ 18 r² n`, hence `ℓ ≤ 40 H`. -/
theorem cost_le {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) {a M c H : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hc1 : c ≤ 1) (hH : 1 ≤ H) (haH : a ≤ H) (hMH : M ≤ H)
    (hnH : Real.log n ≤ H) (hcH : Real.log (1 / c) ≤ H) (hrH : Real.log r ≤ H) :
    (1 + a) * Real.logb 2 (16 + (r : ℝ) ^ 2 + n) ^ 4 +
        (1 + M ^ 2) * Real.logb 2 (16 + (r : ℝ) ^ 2 + n) ^ 3 +
        Real.logb 2 (16 + (r : ℝ) ^ 2 + n) * Real.log (1 / c) ≤ 6000000 * H ^ 5 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set ℓ := Real.logb 2 (16 + (r : ℝ) ^ 2 + n) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.logb_nonneg one_lt_two (by nlinarith)
  have hc0 : 0 ≤ Real.log (1 / c) := by
    rw [one_div, Real.log_inv]
    linarith [Real.log_nonpos hc.le hc1]
  -- `ℓ ≤ 40 H`
  have hlog : Real.log (16 + (r : ℝ) ^ 2 + n) ≤ 20 * H := by
    have h1 : 16 + (r : ℝ) ^ 2 + n ≤ 18 * ((r : ℝ) ^ 2 * n) := by
      have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr'
      have ha : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 * n := le_mul_of_one_le_right (by positivity) hn'
      have hb : (n : ℝ) ≤ (r : ℝ) ^ 2 * n := le_mul_of_one_le_left (by positivity) hr2
      linarith
    have h2 : Real.log (18 * ((r : ℝ) ^ 2 * n)) = Real.log 18 + 2 * Real.log r + Real.log n := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      push_cast
      ring
    have h3 : Real.log 18 ≤ 17 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 18)
      linarith
    have h4 := Real.log_le_log (by positivity) h1
    linarith
  have hlog0 : 0 ≤ Real.log (16 + (r : ℝ) ^ 2 + n) := Real.log_nonneg (by nlinarith)
  have hℓH : ℓ ≤ 40 * H := by
    rw [hℓ, Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
    nlinarith [Real.log_two_gt_d9]
  -- the three terms
  have hH0 : 0 ≤ H := by linarith
  have hH2 : H ^ 2 ≤ H ^ 5 := pow_le_pow_right₀ hH (by norm_num)
  have hH1 : H ≤ H ^ 5 := by simpa using pow_le_pow_right₀ hH (by norm_num : 1 ≤ 5)
  have t1 : (1 + a) * ℓ ^ 4 ≤ (2 * H) * (40 * H) ^ 4 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ hℓ0 hℓH 4) (by positivity) (by linarith)
  have t2 : (1 + M ^ 2) * ℓ ^ 3 ≤ (2 * H ^ 2) * (40 * H) ^ 3 := by
    have hM2 : M ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ hM hMH 2
    have h1H : 1 ≤ H ^ 2 := one_le_pow₀ hH
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ hℓ0 hℓH 3) (by positivity) (by positivity)
  have t3 : ℓ * Real.log (1 / c) ≤ (40 * H) * H := mul_le_mul hℓH hcH hc0 (by positivity)
  have e1 : (2 * H) * (40 * H) ^ 4 = 5120000 * H ^ 5 := by ring
  have e2 : (2 * H ^ 2) * (40 * H) ^ 3 = 128000 * H ^ 5 := by ring
  have e3 : (40 * H) * H = 40 * H ^ 2 := by ring
  nlinarith

/-- **Theorem 1.1 for large ranks, the rectangle.** From Lemma 2.1 and Proposition 2.2: one
constant `C > 0` and one threshold `r₁ ≥ 1` such that every `f` of sign-matrix rank `r ≥ r₁` has,
under every product law, a monochromatic rectangle of mass at least `exp(-H_C(r))`. In the proof,
the parameters satisfy `a, M, ln n₀, ln(1/c) ≤ k^{C₃} ≤ H_{2C₃/c_*}(r)` (`kParam_le_subRate`), so
the cost of Lemma 2.1 is at most `6·10⁶ C₂ H_{C₄}(r)⁵` with `C₄ = max(1, 2C₃/c_*)` (`cost_le`). -/
theorem exists_rect_of_large_rank (h21 : LocalInterpBound.{u, v}) (h22 : CommonRowRepr.{u, v}) :
    ∃ (C : ℝ) (r₁ : ℕ), 0 < C ∧ 1 ≤ r₁ ∧
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        r₁ ≤ (signMatrix f).rank → ∀ (μ : FinDist X) (ν : FinDist Y),
          HasWeightedMonoRect f μ ν (Real.exp (-(subRate C (signMatrix f).rank))) := by
  obtain ⟨C₂, cs, C₃, r₀, hC₂, hcs, hC₃, H⟩ := exists_rectParams_of_local_common h21 h22
  set r₂ := kThreshold cs with hr₂def
  set C₄ := max 1 (C₃ * (2 / cs)) with hC₄
  set K := max 1 (6000000 * C₂) with hK
  have hC₄1 : 1 ≤ C₄ := le_max_left _ _
  have hK1 : 1 ≤ K := le_max_left _ _
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  refine ⟨5 * C₄ + Real.log K, max (max r₀ r₂) 1, by linarith, le_max_right _ _, ?_⟩
  intro X Y _ _ f hr μ ν
  set r := (signMatrix f).rank with hrdef
  have hr0 : r₀ ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hr)
  have hr2 : r₂ ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hr)
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
  obtain ⟨n, a, M, c, hn, ha, hM, hc, hc1, haB, hMB, hnB, hcB, hrect⟩ := H X Y f hr0 μ ν
  -- `k^{C₃} ≤ H_{C₄}(r)`
  set G := subRate C₄ r with hG
  have hG1 : 1 ≤ G := one_le_subRate (by linarith) r
  have hkG : kParam cs r ^ C₃ ≤ G := by
    have hk0 : 0 ≤ kParam cs r := (Real.exp_pos _).le
    have h1 : kParam cs r ^ C₃ ≤ subRate (2 / cs) r ^ C₃ :=
      Real.rpow_le_rpow hk0 (kParam_le_subRate hcs hr2) hC₃.le
    have h2 : subRate (2 / cs) r ^ C₃ = subRate (C₃ * (2 / cs)) r := by
      rw [subRate_eq_exp, subRate_eq_exp, ← Real.exp_mul]
      ring_nf
    rw [h2] at h1
    exact h1.trans (subRate_le_subRate_of_le (le_max_right _ _) r)
  have hrG : Real.log r ≤ G :=
    ((log_le_logOne _).trans (logOne_le_subRate_one r)).trans
      (subRate_le_subRate_of_le hC₄1 r)
  have hcost := cost_le hr1 hn hM hc hc1 hG1 (haB.trans hkG) (hMB.trans hkG)
    (hnB.trans hkG) (hcB.trans hkG) hrG
  have hG5 : G ^ 5 = subRate (5 * C₄) r := by
    rw [hG, subRate_pow]
    norm_num
  refine hrect.mono (Real.exp_le_exp.2 (neg_le_neg ?_))
  calc C₂ * ((1 + a) * Real.logb 2 (16 + (r : ℝ) ^ 2 + n) ^ 4 +
        (1 + M ^ 2) * Real.logb 2 (16 + (r : ℝ) ^ 2 + n) ^ 3 +
        Real.logb 2 (16 + (r : ℝ) ^ 2 + n) * Real.log (1 / c))
      ≤ C₂ * (6000000 * G ^ 5) := mul_le_mul_of_nonneg_left hcost hC₂.le
    _ = 6000000 * C₂ * subRate (5 * C₄) r := by rw [hG5]; ring
    _ ≤ K * subRate (5 * C₄) r :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (subRate_pos _ _).le
    _ ≤ subRate (5 * C₄ + Real.log K) r := mul_subRate_le hK1 _ r

/-- **Theorem 1.1, the rectangle, at all ranks.** From Lemma 2.1 and Proposition 2.2: one
constant `C > 0` such that every `f` on nonempty types, of sign-matrix rank `r`, has under every
product law a monochromatic rectangle of mass at least `exp(-H_C(r))`. Ranks below the threshold
`r₁` of `exists_rect_of_large_rank` use `CubeRootRank.hasWeightedMonoRect_of_rank`: the `0/1` rank
is at most `r + 1 ≤ r₁`, so the mass is at least `2^{-(r₁+1)} ≥ e^{-(r₁+1)} ≥ e^{-H_C(r)}` for
`C ≥ r₁ + 1`. -/
theorem exists_forall_rect (h21 : LocalInterpBound.{u, v}) (h22 : CommonRowRepr.{u, v}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
        (f : X → Y → Bool) (μ : FinDist X) (ν : FinDist Y),
        HasWeightedMonoRect f μ ν (Real.exp (-(subRate C (signMatrix f).rank))) := by
  obtain ⟨C, r₁, hC, hr₁, H⟩ := exists_rect_of_large_rank h21 h22
  refine ⟨max C ((r₁ : ℝ) + 1), lt_max_of_lt_left hC, ?_⟩
  intro X Y _ _ _ _ f μ ν
  set r := (signMatrix f).rank with hrdef
  rcases le_or_gt r₁ r with hle | hlt
  · exact (H X Y f hle μ ν).mono (Real.exp_le_exp.2 (neg_le_neg
      (subRate_le_subRate_of_le (le_max_left _ _) r)))
  · refine (hasWeightedMonoRect_of_rank f μ ν).mono ?_
    have hbool : (boolMatrix ℝ f).rank + 1 ≤ r₁ + 1 := by
      have := rank_boolMatrix_le_rank_signMatrix_add_one f
      omega
    have hexp : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hCr : (r₁ : ℝ) + 1 ≤ subRate (max C ((r₁ : ℝ) + 1)) r := by
      have h1 := exp_le_subRate (lt_max_of_lt_left hC : 0 < max C ((r₁ : ℝ) + 1)).le r
      have h2 := Real.add_one_le_exp (max C ((r₁ : ℝ) + 1))
      have h3 : (r₁ : ℝ) + 1 ≤ max C ((r₁ : ℝ) + 1) := le_max_right _ _
      linarith
    calc Real.exp (-subRate (max C ((r₁ : ℝ) + 1)) r)
        ≤ Real.exp (-((r₁ + 1 : ℕ) : ℝ)) := Real.exp_le_exp.2 (by push_cast; linarith)
      _ = Real.exp (-1) ^ (r₁ + 1) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ (1 / 2 : ℝ) ^ (r₁ + 1) := pow_le_pow_left₀ (Real.exp_pos _).le hexp _
      _ ≤ (1 / 2 : ℝ) ^ ((boolMatrix ℝ f).rank + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hbool

/-! ### The protocol for a monotone rate -/

/-- The rectangle exponent `q(k) = ⌈ρ(k) / ln 2⌉` of a rate `ρ`. -/
noncomputable def rateExponent (ρ : ℕ → ℝ) (k : ℕ) : ℕ :=
  ⌈ρ k / Real.log 2⌉₊

/-- **The exponent expected by the protocol theorem.** If every `f` on nonempty types, of sign
rank `s`, has under every product law a monochromatic rectangle of mass at least `exp(-ρ(s))`,
with `ρ` monotone on `s ≥ 1`, then `⌈ρ(r)/ln 2⌉` is a rectangle exponent: a sign-matrix rank
`1 ≤ s ≤ r` has `ρ(s) ≤ ρ(r)`, and the uniform marginals turn mass into relative area. -/
theorem isMonoRectExponent_rateExponent {ρ : ℕ → ℝ}
    (hρ : ∀ m n : ℕ, 1 ≤ m → m ≤ n → ρ m ≤ ρ n)
    (H : ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      (f : X → Y → Bool) (μ : FinDist X) (ν : FinDist Y),
      HasWeightedMonoRect f μ ν (Real.exp (-ρ (signMatrix f).rank))) :
    IsMonoRectExponent.{u, v} (rateExponent ρ) := by
  intro X Y _ _ f r _ hrank
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨∅, ∅, true, IsMonoRect.empty_left _ _ _, by simp⟩
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨∅, ∅, true, IsMonoRect.empty_left _ _ _, by simp⟩
  classical
  obtain ⟨A, B, b, hmono, hmass⟩ := H X Y f
    (FinDist.uniform Finset.univ Finset.univ_nonempty)
    (FinDist.uniform Finset.univ Finset.univ_nonempty)
  rw [lowRank_eventMass_uniform_univ, lowRank_eventMass_uniform_univ] at hmass
  refine ⟨A, B, b, hmono, ?_⟩
  have hs : ρ (signMatrix f).rank ≤ ρ r := hρ _ _ (one_le_rank_signMatrix f) hrank
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2 : Real.exp (ρ (signMatrix f).rank) ≤ (2 : ℝ) ^ rateExponent ρ r := by
    have hq : ρ r / Real.log 2 ≤ (rateExponent ρ r : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hlog] at hq
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
    exact Real.exp_le_exp.2 (by linarith)
  have hx : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hy : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have h3 : Real.exp (-ρ (signMatrix f).rank) * ((Fintype.card X : ℝ) * Fintype.card Y) ≤
      (A.ncard : ℝ) * B.ncard := by
    rwa [div_mul_div_comm, le_div_iff₀ (by positivity)] at hmass
  have key : (Fintype.card X : ℝ) * Fintype.card Y ≤
      (2 : ℝ) ^ rateExponent ρ r * ((A.ncard : ℝ) * B.ncard) :=
    calc (Fintype.card X : ℝ) * Fintype.card Y
        = Real.exp (ρ (signMatrix f).rank) *
            (Real.exp (-ρ (signMatrix f).rank) * ((Fintype.card X : ℝ) * Fintype.card Y)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ (2 : ℝ) ^ rateExponent ρ r * ((A.ncard : ℝ) * B.ncard) :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
  exact_mod_cast key

/-- The depth `D(k) = ⌈150 (ρ(k+1) + ln(k+2)) ln(k+2)⌉` for sign-matrix rank at most `k`. The factor
`ln(k+2)` counts the phases: it drops by at least `1/6` from `k` to `⌊3k/4⌋`. -/
noncomputable def logDepth (ρ : ℕ → ℝ) (k : ℕ) : ℕ :=
  ⌈150 * (ρ (k + 1) + Real.log ((k : ℝ) + 2)) * Real.log ((k : ℝ) + 2)⌉₊

/-- `1 ≤ ln(k + 2)` for `k ≥ 1`, since `e < 3`. -/
theorem one_le_log_add_two {k : ℕ} (hk : 1 ≤ k) : 1 ≤ Real.log ((k : ℝ) + 2) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

/-- **The phase recurrence** of `SqrtRank.NisanWigdersonBound` for `q = rateExponent ρ` and
`D = logDepth ρ`, for a rate `ρ ≥ 0` monotone on `k ≥ 1`. With `g = ρ(k+1) + ln(k+2) ≥ 1` and
`λ = ln(k+2)`: `D(⌊3k/4⌋) ≤ 150 g (λ - 1/6) + 1`, because `6 (⌊3k/4⌋ + 2) ≤ 5 (k + 2)` and
`ln(6/5) ≥ 1/6`; and the phase costs at most `4 g + 21 ≤ 25 g`. -/
theorem logDepth_recurrence {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k)
    (hρ : ∀ m n : ℕ, 1 ≤ m → m ≤ n → ρ m ≤ ρ n) {k : ℕ} (hk : 2 ≤ k) :
    logDepth ρ (3 * k / 4) + 2 * rateExponent ρ k + 2 * Nat.clog 2 (k + 1) + 16 ≤
      logDepth ρ k := by
  set k' := 3 * k / 4 with hk'def
  have hk'k : k' + 1 ≤ k + 1 := by omega
  have h65 : 6 * (k' + 2) ≤ 5 * (k + 2) := by omega
  have h65' : 6 * ((k' : ℝ) + 2) ≤ 5 * ((k : ℝ) + 2) := by exact_mod_cast h65
  have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk'pos : (0 : ℝ) < (k' : ℝ) + 2 := by positivity
  set lam := Real.log ((k : ℝ) + 2) with hlam
  set lam' := Real.log ((k' : ℝ) + 2) with hlam'
  -- the decrease of the logarithm
  have hdec : lam' ≤ lam - 1 / 6 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hk'pos hkpos)
    rw [Real.log_div hk'pos.ne' hkpos.ne'] at h1
    have h2 : ((k' : ℝ) + 2) / ((k : ℝ) + 2) ≤ 5 / 6 := by
      rw [div_le_iff₀ hkpos]
      linarith
    linarith
  have hlam1 : 1 ≤ lam := one_le_log_add_two (by omega)
  have hlam'0 : 0 ≤ lam' := Real.log_nonneg (by linarith [(Nat.cast_nonneg k' : (0 : ℝ) ≤ k')])
  set g := ρ (k + 1) + lam with hg
  set g' := ρ (k' + 1) + lam' with hg'
  have hgg' : g' ≤ g := add_le_add (hρ _ _ (by omega) hk'k) (by linarith)
  have hg'0 : 0 ≤ g' := add_nonneg (hρ0 _) hlam'0
  have hg1 : 1 ≤ g := by linarith [hρ0 (k + 1)]
  -- the depth after one phase
  have hD' : (logDepth ρ k' : ℝ) ≤ 150 * g * lam - 25 * g + 1 := by
    have h1 : (logDepth ρ k' : ℝ) < 150 * g' * lam' + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) hg'0) hlam'0)
    have h2 : 150 * g' * lam' ≤ 150 * g * lam' :=
      mul_le_mul_of_nonneg_right (by linarith) hlam'0
    have h3 : 150 * g * lam' ≤ 150 * g * (lam - 1 / 6) :=
      mul_le_mul_of_nonneg_left hdec (by linarith)
    linarith
  -- the cost of the phase
  have hlog2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hq : (rateExponent ρ k : ℝ) ≤ 2 * ρ (k + 1) + 1 := by
    have h1 : (rateExponent ρ k : ℝ) < ρ k / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (hρ0 k) (by linarith))
    have h2 : ρ k / Real.log 2 ≤ 2 * ρ k := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hρ0 k]
    have h3 : ρ k ≤ ρ (k + 1) := hρ _ _ (by omega) (by omega)
    linarith
  have hclog : (Nat.clog 2 (k + 1) : ℝ) ≤ 2 * lam + 1 := by
    have h1 := lowRank_natClog_two_le_logb_add_one (n := k + 1) (by omega)
    have h2 : Real.logb 2 ((k + 1 : ℕ) : ℝ) ≤ 2 * lam := by
      unfold Real.logb
      rw [div_le_iff₀ (by linarith)]
      have h3 : Real.log ((k + 1 : ℕ) : ℝ) ≤ lam :=
        Real.log_le_log (by positivity) (by push_cast; linarith)
      have h4 : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
      nlinarith
    linarith
  have key : ((logDepth ρ k' + 2 * rateExponent ρ k + 2 * Nat.clog 2 (k + 1) + 16 : ℕ) : ℝ) ≤
      150 * g * lam := by
    push_cast
    nlinarith [hρ0 (k + 1)]
  exact_mod_cast key.trans (Nat.le_ceil _)

theorem two_le_logDepth_one {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k) : 2 ≤ logDepth ρ 1 := by
  have h1 : 1 ≤ Real.log (((1 : ℕ) : ℝ) + 2) := one_le_log_add_two le_rfl
  have h2 := hρ0 (1 + 1)
  refine Nat.lt_ceil.2 ?_
  push_cast
  push_cast at h1
  nlinarith

/-- **The protocol for a monotone rate.** If every `f` on nonempty types, of sign-matrix rank `s`,
has under every product law a monochromatic rectangle of mass at least `exp(-ρ(s))`, for a rate
`ρ ≥ 0` monotone on `s ≥ 1`, then every `f` has a protocol of depth `logDepth ρ r`, where `r` is
its sign-matrix rank: `SqrtRank.nisanWigdersonBound` with `q = rateExponent ρ`. -/
theorem hasProtocol_logDepth {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k)
    (hρ : ∀ m n : ℕ, 1 ≤ m → m ≤ n → ρ m ≤ ρ n)
    (H : ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      (f : X → Y → Bool) (μ : FinDist X) (ν : FinDist Y),
      HasWeightedMonoRect f μ ν (Real.exp (-ρ (signMatrix f).rank)))
    {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    HasProtocol (Problem.total f) (logDepth ρ (signMatrix f).rank) :=
  nisanWigdersonBound.{u, v} (rateExponent ρ) (logDepth ρ)
    (isMonoRectExponent_rateExponent hρ H) (two_le_logDepth_one hρ0)
    (fun _ hk => logDepth_recurrence hρ0 hρ hk) X Y f _ le_rfl

theorem logDepth_le {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k) (k : ℕ) :
    (logDepth ρ k : ℝ) ≤
      150 * (ρ (k + 1) + Real.log ((k : ℝ) + 2)) * Real.log ((k : ℝ) + 2) + 1 := by
  have h0 : 0 ≤ Real.log ((k : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  exact (Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (hρ0 _) h0))
    h0)).le

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1 from rectangles at all ranks.** If every `f` on nonempty types has under every
product law a monochromatic rectangle of mass at least `exp(-H_C(r))`, `r` its sign-matrix rank,
then `MainBound` holds. The protocol has depth
`logDepth H_C r ≤ 150 (H_C(r+1) + ln(r+2)) ln(r+2) + 1 ≤ 1801 H_{C₅}(r)²` with
`C₅ = max(2C, 1)`, using `H_C(r+1) ≤ H_{2C}(r)` and `ln(r+2) ≤ 3 H_1(r)`. -/
theorem mainBound_of_forall_rect {C : ℝ} (hC : 0 < C)
    (H : ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      (f : X → Y → Bool) (μ : FinDist X) (ν : FinDist Y),
      HasWeightedMonoRect f μ ν (Real.exp (-(subRate C (signMatrix f).rank)))) :
    MainBound.{u, v} := by
  set C₅ := max (2 * C) 1 with hC₅
  have hC₅1 : 1 ≤ C₅ := le_max_right _ _
  have hlog : 0 ≤ Real.log 1801 := Real.log_nonneg (by norm_num)
  refine ⟨max C (2 * C₅ + Real.log 1801), lt_max_of_lt_left hC, ?_⟩
  intro X Y _ _ _ _ f
  have hr1 : 1 ≤ (signMatrix f).rank := one_le_rank_signMatrix f
  refine ⟨?_, ?_⟩
  · set r := (signMatrix f).rank with hrdef
    have hρ0 : ∀ k, 0 ≤ subRate C k := fun k => (subRate_pos C k).le
    have hproto := hasProtocol_logDepth hρ0 (fun m n hm hmn => subRate_le_subRate hC.le hm hmn)
      H f
    have h1 : (detComplexity (Problem.total f) : ℝ) ≤ logDepth (subRate C) r := by
      exact_mod_cast detComplexity_le hproto
    have h2 := logDepth_le hρ0 r
    set G := subRate C₅ r with hG
    have hG1 : 1 ≤ G := one_le_subRate (by linarith) r
    have h3 : subRate C (r + 1) ≤ G :=
      (subRate_succ_le hC.le r).trans (subRate_le_subRate_of_le (le_max_left _ _) r)
    have h4 : Real.log ((r : ℝ) + 2) ≤ 3 * G := by
      have := log_add_two_le_subRate hr1
      have h5 := subRate_le_subRate_of_le hC₅1 r
      linarith
    have h0 : 0 ≤ Real.log ((r : ℝ) + 2) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    have h6 : 150 * (subRate C (r + 1) + Real.log ((r : ℝ) + 2)) * Real.log ((r : ℝ) + 2) ≤
        150 * (G + 3 * G) * (3 * G) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) h4 h0 (by positivity)
    have hG2 : G ^ 2 = subRate (2 * C₅) r := by
      rw [hG, subRate_pow]
      norm_num
    have h7 : 1801 * subRate (2 * C₅) r ≤ subRate (max C (2 * C₅ + Real.log 1801)) r :=
      (mul_subRate_le (by norm_num) _ r).trans (subRate_le_subRate_of_le (le_max_right _ _) r)
    nlinarith
  · intro μ ν
    exact (H X Y f μ ν).mono (Real.exp_le_exp.2 (neg_le_neg
      (subRate_le_subRate_of_le (le_max_left _ _) _)))

/-- **Theorem 1.1** (Luo), from Lemma 2.1 and Proposition 2.2. The pinned statements
`LocalInterpBound` and `CommonRowRepr` imply `MainBound`: one absolute `C > 0` such that every
total `f` on nonempty finite types whose sign matrix has rank `r` has a deterministic protocol of
cost at most `H_C(r) = exp(C √(ℓ(r) ℓ(ℓ(r))))` and, under every product law, a monochromatic
rectangle of mass at least `exp(-H_C(r))`. -/
theorem mainBound_of_local_common (h21 : LocalInterpBound.{u, v}) (h22 : CommonRowRepr.{u, v}) :
    MainBound.{u, v} :=
  let ⟨_, hC, H⟩ := exists_forall_rect h21 h22
  mainBound_of_forall_rect hC H

/-! ### Companions -/

/-- **`H_C(r) = r^{o(1)}`.** For every `C` and every `ε > 0`, `H_C(r) ≤ r^ε` for all large `r`:
for `J = ln r ≥ max(e, 4C⁴/ε⁴)`, `C² J ln J ≤ ε² J²` since `ln J ≤ 2 √J`. -/
theorem subRate_le_rpow (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in Filter.atTop, subRate C r ≤ (r : ℝ) ^ ε := by
  set T := max (Real.exp 1) (4 * C ^ 4 / ε ^ 4) with hT
  refine Filter.eventually_atTop.2 ⟨⌈Real.exp T⌉₊, fun r hr => ?_⟩
  have hrT : Real.exp T ≤ (r : ℝ) := Nat.ceil_le.1 hr
  have hr0 : (0 : ℝ) < r := lt_of_lt_of_le (Real.exp_pos _) hrT
  set J := Real.log (r : ℝ) with hJdef
  have hJT : T ≤ J := by
    rw [hJdef, ← Real.log_exp T]
    exact Real.log_le_log (Real.exp_pos _) hrT
  have he : Real.exp 1 ≤ J := (le_max_left _ _).trans hJT
  have hJC : 4 * C ^ 4 / ε ^ 4 ≤ J := (le_max_right _ _).trans hJT
  have hJ0 : 0 < J := by linarith [Real.exp_pos 1]
  have hlnJ : 1 ≤ Real.log J := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he
  have hree : Real.exp (Real.exp 1) ≤ (r : ℝ) :=
    (Real.exp_le_exp.2 (le_max_left _ _)).trans hrT
  have hs : sqrtLogLog r = Real.sqrt (J * Real.log J) := sqrtLogLog_eq hree
  -- `C² ln J ≤ ε² J`
  have hsqrtJ : 2 * C ^ 2 / ε ^ 2 ≤ Real.sqrt J := by
    rw [Real.le_sqrt (by positivity) hJ0.le]
    calc (2 * C ^ 2 / ε ^ 2) ^ 2 = 4 * C ^ 4 / ε ^ 4 := by ring
      _ ≤ J := hJC
  have hCJ : C ^ 2 * Real.log J ≤ ε ^ 2 * J := by
    have h1 := log_le_two_mul_sqrt hJ0
    have h2 : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt hJ0.le
    have h3 : C ^ 2 * Real.log J ≤ C ^ 2 * (2 * Real.sqrt J) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : C ^ 2 * (2 * Real.sqrt J) ≤ ε ^ 2 * (Real.sqrt J * Real.sqrt J) := by
      have h5 : ε ^ 2 * (2 * C ^ 2 / ε ^ 2) = 2 * C ^ 2 := by field_simp
      have h6 := mul_le_mul_of_nonneg_left hsqrtJ (by positivity : (0 : ℝ) ≤ ε ^ 2)
      rw [h5] at h6
      nlinarith [Real.sqrt_nonneg J]
    rw [h2] at h4
    linarith
  -- `C s(r) ≤ ε J`
  have hkey : C * sqrtLogLog r ≤ ε * J := by
    rw [hs]
    calc C * Real.sqrt (J * Real.log J) ≤ |C| * Real.sqrt (J * Real.log J) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
      _ = Real.sqrt (C ^ 2 * (J * Real.log J)) := by
          rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt ((ε * J) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          have := mul_le_mul_of_nonneg_left hCJ hJ0.le
          nlinarith
      _ = ε * J := Real.sqrt_sq (by positivity)
  rw [subRate_eq_exp, Real.rpow_def_of_pos hr0, mul_comm (Real.log _) ε]
  exact Real.exp_le_exp.2 hkey

/-- **The new bound implies the cube-root bound for large ranks**: `H_C(r) ≤ r^{1/3} ln⁷(2r)`
(`CubeRootRank.rate`) for all large `r`. -/
theorem subRate_le_rate (C : ℝ) :
    ∀ᶠ r : ℕ in Filter.atTop, subRate C r ≤ CubeRootRank.rate r := by
  filter_upwards [subRate_le_rpow C (1 / 3) (by norm_num), Filter.eventually_ge_atTop 2]
    with r h hr
  have hlog := (one_le_log_and_log_le_rate hr).1
  have h7 : 1 ≤ Real.log (2 * (r : ℝ)) ^ 7 := one_le_pow₀ hlog
  rw [rate_def]
  calc subRate C r ≤ (r : ℝ) ^ (1 / 3 : ℝ) := h
    _ ≤ (r : ℝ) ^ (1 / 3 : ℝ) * Real.log (2 * (r : ℝ)) ^ 7 :=
        le_mul_of_one_le_right (Real.rpow_nonneg (Nat.cast_nonneg r) _) h7

/-- **Theorem 1.1 for the `0/1` rank.** `MainBound` with the rank of the `0/1` matrix
`boolMatrix ℝ f` in place of the sign-matrix rank, for another constant `2C`: the sign-matrix
rank is at most the `0/1` rank plus one, and `H_C(r + 1) ≤ H_{2C}(r)`. When `f` is constantly
`false` the `0/1` rank is `0`; the bound there is `H_{2C}(0) = e^{2C}`, by the convention `ℓ ≥ 1`
(`logOne 0 = 1`; any value of `ℓ(0) ≥ 1` would give a bound at least as large). -/
theorem mainBound_boolRank (h : MainBound.{u, v}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y]
        [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
        let r := (boolMatrix ℝ f).rank
        (detComplexity (Problem.total f) : ℝ) ≤ subRate C r ∧
        ∀ (μ : FinDist X) (ν : FinDist Y),
          ∃ (A : Set X) (B : Set Y) (b : Bool),
            IsMonoRect (Problem.total f) b A B ∧
            Real.exp (-(subRate C r)) ≤ μ.eventMass A * ν.eventMass B := by
  obtain ⟨C, hC, H⟩ := h
  refine ⟨2 * C, by linarith, ?_⟩
  intro X Y _ _ _ _ f
  obtain ⟨hdet, hrect⟩ := H X Y f
  have hle : subRate C (signMatrix f).rank ≤ subRate (2 * C) (boolMatrix ℝ f).rank :=
    (subRate_le_subRate hC.le (one_le_rank_signMatrix f)
      (rank_signMatrix_le_rank_boolMatrix_add_one f)).trans (subRate_succ_le hC.le _)
  refine ⟨hdet.trans hle, fun μ ν => ?_⟩
  obtain ⟨A, B, b, hmono, hmass⟩ := hrect μ ν
  exact ⟨A, B, b, hmono, (Real.exp_le_exp.2 (neg_le_neg hle)).trans hmass⟩

end CommunicationComplexity.SubpolyRank
