import CommunicationComplexity.Bounds.SubpolyRank.Construct.ParamScales

/-!
# Common facts about the parameters of §4

Elementary facts about the parameters of `Construct/Params.lean` (Luo §4.1, display (4.1), and
§4.3, lines 582, 615 and 635), shared by the files of the construction; each was proved more than
once before the consolidation pass of milestone 6. The bounds on the scales `D, R, L` of (3.1)
are those of `Construct/ParamScales.lean` (namespace `Param`), which this file imports.

* `pk_pos`, `log_pk`: `k = exp(J / E) > 0` and `ln k = J / E`;
* `pG_succ`: `G_{j+1} = D^{10} G_j`;
* `mw_pos`: `β_u = 1/(10⁶ u²) > 0` for `u ≥ 1`;
* `pbu_anti`: `b_u` is antitone in `u`;
* `peu_le_pemax`: `e_u ≤ e_max`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct

open Heat

theorem pk_pos (cs : ℝ) (r : ℕ) : 0 < pk cs r := by
  rw [pk_eq]
  exact Real.exp_pos _

theorem log_pk (cs : ℝ) (r : ℕ) : Real.log (pk cs r) = Real.log r / pE cs r := by
  rw [pk_eq, Real.log_exp]

theorem pG_succ (cs : ℝ) (r j : ℕ) : pG cs r (j + 1) = dD (pE cs r) ^ 10 * pG cs r j := by
  unfold pG
  ring

/-- `β_u > 0` for `u ≥ 1`. -/
theorem mw_pos {u : ℕ} (hu : 1 ≤ u) : 0 < mw u := by
  have : (1 : ℝ) ≤ u := by exact_mod_cast hu
  unfold mw
  positivity

theorem pbu_anti {E G a u : ℕ} (h : a ≤ u) : pbu E G u ≤ pbu E G a := by
  unfold pbu
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)) _

theorem peu_le_pemax (E u : ℕ) : peu E u ≤ pemax E := by
  unfold peu pemax
  omega

end CommunicationComplexity.SubpolyRank.Construct
