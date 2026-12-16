import CommunicationComplexity.Bounds.SubpolyRank.Construct.ParamBounds

/-!
# The regime facts of the coordinate count (§4.7)

Luo, *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon 2612.02635v1), §4.7, lines
851–854: "All remaining indices, including the covariance position, cost at most
`r L^{31} = r^{O(1)}`. As `D = o(J)`, the exponent `C` grows by at most an absolute constant per
round." The count of `Names/Count.lean` needs, at `E = pE cs r`, `D = 20E`:

* `r ≥ 2`;
* `(D + 1)² (gridN + 1) 9^{D+1} ≤ r³` (`names_regime`).

Both hold for `0 < c_* ≤ 10⁻⁷` and `r ≥ Param.rThr c_* 0 0` (the threshold of `ParamBounds`):
`D + 1 ≤ L`, `gridN + 1 ≤ L^{21}` (`Param.dD_succ_le`, `Param.gridN_succ_le`) and
`9^{D+1} ≤ D^{D+1} ≤ D^{10⁶ D} = L` (`nine_pow_le_lL`), so the left side is at most `L^{24}`, and
`24 ln L ≤ 10⁷ E ln L ≤ ln r` (`Param.Good.core`). Nothing is evaluated numerically.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append.Names

open Heat

/-- `9^{D+1} ≤ D^{D+1} ≤ D^{10⁶ D} = L`. -/
theorem nine_pow_le_lL {E : ℕ} (hE : 1 ≤ E) : (9 : ℝ) ^ (dD E + 1) ≤ lL E := by
  have hD : (20 : ℝ) ≤ dD E := Param.twenty_le_D hE
  have hD1 : 1 ≤ dD E := by unfold dD; omega
  unfold lL rR
  rw [← pow_mul]
  calc (9 : ℝ) ^ (dD E + 1) ≤ (dD E : ℝ) ^ (dD E + 1) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) _
    _ ≤ (dD E : ℝ) ^ (10 ^ 6 * dD E) := pow_le_pow_right₀ (by linarith) (by omega)

/-- `L^{24} ≤ r` once `24 ln L ≤ 10⁷ E ln L ≤ ln r`. -/
theorem lL_pow_le {cs : ℝ} {r : ℕ} (h : Param.Good cs r) : lL (pE cs r) ^ 24 ≤ (r : ℝ) := by
  have hE := h.one_le_E
  have hL0 := Param.lL_pos hE
  have hx := h.one_le_x
  have hcore := h.core
  have hE1 : (1 : ℝ) ≤ pE cs r := by exact_mod_cast hE
  rw [← Real.log_le_log_iff (pow_pos hL0 _) h.r_pos, Real.log_pow]
  push_cast
  nlinarith

/-- **The regime of the coordinate count**: `r ≥ 2` and `(D + 1)² (gridN + 1) 9^{D+1} ≤ r³` at
`E = pE cs r`, for `0 < c_* ≤ 10⁻⁷` and all large `r`. -/
theorem names_regime :
    Regime fun cs r => (2 : ℝ) ≤ r ∧
      ((dD (pE cs r) : ℝ) + 1) ^ 2 * ((gridN (pE cs r) : ℝ) + 1) * 9 ^ (dD (pE cs r) + 1) ≤
        (r : ℝ) ^ 3 := by
  refine ⟨1 / 10 ^ 7, by norm_num, fun cs hcs hle => ⟨Param.rThr cs 0 0, fun r hr => ?_⟩⟩
  obtain ⟨h, -, -⟩ := Param.good_of_le hcs hle hr
  have hE := h.one_le_E
  set E := pE cs r with hEdef
  have hr2 : (2 : ℝ) ≤ r := by
    have h1 : (r : ℝ) = Real.exp (Real.log r) := (Real.exp_log h.r_pos).symm
    have h2 := Real.add_one_le_exp (Real.log r)
    have h3 := h.one_le_J
    linarith
  refine ⟨hr2, ?_⟩
  have hL0 := Param.lL_pos hE
  have h1 := Param.dD_succ_le hE
  have h2 := Param.gridN_succ_le hE
  have h3 := nine_pow_le_lL hE
  have h4 := lL_pow_le h
  have hD0 : (0 : ℝ) ≤ (dD E : ℝ) + 1 := by positivity
  have hG0 : (0 : ℝ) ≤ (gridN E : ℝ) + 1 := by positivity
  calc ((dD E : ℝ) + 1) ^ 2 * ((gridN E : ℝ) + 1) * 9 ^ (dD E + 1)
      ≤ lL E ^ 2 * lL E ^ 21 * lL E := by gcongr
    _ = lL E ^ 24 := by ring
    _ ≤ (r : ℝ) := h4
    _ ≤ (r : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)

end CommunicationComplexity.SubpolyRank.Construct.Append.Names
