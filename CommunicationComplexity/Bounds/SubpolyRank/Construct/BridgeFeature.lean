import CommunicationComplexity.Bounds.SubpolyRank.Construct.Poly
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The exponential feature map in symmetric coordinates (§4.7)

Luo §4.7 (lines 863–865): "Taking `a = hG_m` in (2.1) multiplies degree `l` coefficients by
`√(l!)/G_m^{l/2} ≤ 1`." This file supplies the feature space behind that sentence.

* `FockS n = ⊕_l ℝ^{Deg n l}` (Hilbert sum), `Deg n l` the monomials of degree `l` in `n`
  variables; `featQ a z` has degree-`l` coordinates `√(a^l/l!) p_ν(z)`, `|ν| = l`, with
  `p_ν(z) = √(l!/ν!) z^ν` (`pmon`). Its kernel is `⟨q_a(z), q_a(w)⟩ = exp(a ⟨z, w⟩)`
  (`inner_featQ`), by the multinomial theorem `∑_{|ν| = l} p_ν(z) p_ν(w) = ⟨z, w⟩^l`
  (`sum_pmon_mul_pmon`) and the exponential series.
* `vecV gr G w`: the coefficients `w_ν` (`ν ∈ Mon gr univ G`) multiplied by `√(|ν|!/G^{|ν|})`.
  For `gr ≥ 1` every such `ν` has `|ν| ≤ G`, so `‖vecV gr G w‖ ≤ ‖w‖` (`norm_vecV_le`), and for
  `a = hG`, `h > 0`, `⟨vecV gr G w, q_a(z)⟩ = ⟨w, evalV gr univ G (√h z)⟩`
  (`inner_vecV_featQ`): the polynomial with coefficients `w` evaluated at `√h z`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Bridge

open scoped InnerProductSpace

variable {n : ℕ}

/-! ### The multinomial identity for `p_ν` -/

/-- Monomials of degree `l` in `n` variables. -/
abbrev Deg (n l : ℕ) : Type := {ν : Fin n → ℕ // ν ∈ Finset.piAntidiag Finset.univ l}

theorem mdeg_of_deg {l : ℕ} (ν : Deg n l) : mdeg ν.1 = l :=
  (Finset.mem_piAntidiag.1 ν.2).1

theorem pmon_mul_pmon (ν : Fin n → ℕ) (z w : EuclideanSpace ℝ (Fin n)) :
    pmon ν z * pmon ν w = (mdeg ν).factorial / mfact ν * ∏ t, (z t * w t) ^ ν t := by
  unfold pmon
  have h : 0 ≤ ((mdeg ν).factorial : ℝ) / mfact ν := by positivity
  rw [mul_mul_mul_comm, Real.mul_self_sqrt h, ← Finset.prod_mul_distrib]
  simp only [mul_pow]

/-- **The multinomial identity**: `∑_{|ν| = l} p_ν(z) p_ν(w) = ⟨z, w⟩^l`. -/
theorem sum_pmon_mul_pmon (l : ℕ) (z w : EuclideanSpace ℝ (Fin n)) :
    ∑ ν : Deg n l, pmon ν.1 z * pmon ν.1 w = ⟪z, w⟫_ℝ ^ l := by
  have hin : ⟪z, w⟫_ℝ = ∑ t, z t * w t := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [hin, Finset.sum_pow_eq_sum_piAntidiag,
    ← Finset.sum_coe_sort (Finset.piAntidiag Finset.univ l)]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [pmon_mul_pmon]
  congr 1
  have hspec := Nat.multinomial_spec (s := Finset.univ) (f := ν.1)
  have hpos : (0 : ℝ) < mfact ν.1 := by
    exact_mod_cast Finset.prod_pos fun _ _ => Nat.factorial_pos _
  rw [div_eq_iff hpos.ne']
  have : (mfact ν.1 : ℝ) * (Nat.multinomial Finset.univ ν.1 : ℝ) = (mdeg ν.1).factorial := by
    exact_mod_cast hspec
  linarith

/-! ### The feature space and the feature map -/

/-- The graded feature space `⊕_l ℝ^{Deg n l}` (Hilbert sum). -/
abbrev FockS (n : ℕ) : Type := lp (fun l : ℕ => EuclideanSpace ℝ (Deg n l)) 2

/-- The degree-`l` part of `q_a(z)`: `(√(a^l/l!) p_ν(z))_{|ν| = l}`. -/
noncomputable def featC (a : ℝ) (z : EuclideanSpace ℝ (Fin n)) (l : ℕ) :
    EuclideanSpace ℝ (Deg n l) :=
  WithLp.toLp 2 fun ν => Real.sqrt (a ^ l / l.factorial) * pmon ν.1 z

theorem inner_featC {a : ℝ} (ha : 0 ≤ a) (z w : EuclideanSpace ℝ (Fin n)) (l : ℕ) :
    ⟪featC a z l, featC a w l⟫_ℝ = (a * ⟪z, w⟫_ℝ) ^ l / l.factorial := by
  unfold featC
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial]
  have hs : Real.sqrt (a ^ l / l.factorial) * Real.sqrt (a ^ l / l.factorial) =
      a ^ l / l.factorial := Real.mul_self_sqrt (by positivity)
  have e : ∀ ν : Deg n l, Real.sqrt (a ^ l / l.factorial) * pmon ν.1 w *
      (Real.sqrt (a ^ l / l.factorial) * pmon ν.1 z) =
      a ^ l / l.factorial * (pmon ν.1 z * pmon ν.1 w) := by
    intro ν
    calc Real.sqrt (a ^ l / l.factorial) * pmon ν.1 w *
          (Real.sqrt (a ^ l / l.factorial) * pmon ν.1 z)
        = (Real.sqrt (a ^ l / l.factorial) * Real.sqrt (a ^ l / l.factorial)) *
            (pmon ν.1 z * pmon ν.1 w) := by ring
      _ = a ^ l / l.factorial * (pmon ν.1 z * pmon ν.1 w) := by rw [hs]
  simp only [e]
  rw [← Finset.mul_sum, sum_pmon_mul_pmon, mul_pow]
  ring

theorem hasSum_inner_featC {a : ℝ} (ha : 0 ≤ a) (z w : EuclideanSpace ℝ (Fin n)) :
    HasSum (fun l => ⟪featC a z l, featC a w l⟫_ℝ) (Real.exp (a * ⟪z, w⟫_ℝ)) := by
  simp only [inner_featC ha]
  have := NormedSpace.expSeries_div_hasSum_exp (a * ⟪z, w⟫_ℝ)
  rwa [← Real.exp_eq_exp_ℝ] at this

theorem memℓp_featC {a : ℝ} (ha : 0 ≤ a) (z : EuclideanSpace ℝ (Fin n)) :
    Memℓp (fun l => featC a z l) 2 := by
  refine memℓp_gen ?_
  have h : ∀ l : ℕ, ‖featC a z l‖ ^ (2 : ENNReal).toReal = ⟪featC a z l, featC a z l⟫_ℝ := by
    intro l
    rw [real_inner_self_eq_norm_sq]
    norm_num
  simp only [h]
  exact (hasSum_inner_featC ha z z).summable

/-- The exponential feature map `q_a(z) = ⊕_l (√(a^l/l!) p_ν(z))_{|ν| = l}` (for `a ≥ 0`). -/
noncomputable def featQ {a : ℝ} (ha : 0 ≤ a) (z : EuclideanSpace ℝ (Fin n)) : FockS n :=
  ⟨fun l => featC a z l, memℓp_featC ha z⟩

/-- **The exponential kernel**: `⟨q_a(z), q_a(w)⟩ = exp(a ⟨z, w⟩)`. -/
theorem inner_featQ {a : ℝ} (ha : 0 ≤ a) (z w : EuclideanSpace ℝ (Fin n)) :
    ⟪featQ ha z, featQ ha w⟫_ℝ = Real.exp (a * ⟪z, w⟫_ℝ) := by
  rw [lp.inner_eq_tsum]
  exact (hasSum_inner_featC ha z w).tsum_eq

/-! ### The coefficient vector -/

variable (gr : Fin n → ℕ) (G : ℕ)

theorem mdeg_le_of_mem {gr : Fin n → ℕ} (hgr : ∀ v, 1 ≤ gr v) {ν : Fin n → ℕ}
    (hν : ν ∈ monSet gr Finset.univ G) : mdeg ν ≤ G := by
  have hg := (Finset.mem_filter.1 hν).2.2
  refine le_trans ?_ hg
  unfold mdeg mgrade
  exact Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (hgr i)

/-- Sorting the monomials of `Mon gr univ G` by degree. -/
theorem sum_mon_eq {gr : Fin n → ℕ} (hgr : ∀ v, 1 ≤ gr v) (f : (Fin n → ℕ) → ℝ) :
    ∑ ν : Mon gr Finset.univ G, f ν.1 =
      ∑ l ∈ Finset.range (G + 1),
        ∑ ν : Deg n l, if ν.1 ∈ monSet gr Finset.univ G then f ν.1 else 0 := by
  classical
  rw [Finset.sum_coe_sort (monSet gr Finset.univ G) f]
  have hmaps : ∀ ν ∈ monSet gr Finset.univ G, mdeg ν ∈ Finset.range (G + 1) := fun ν hν =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (mdeg_le_of_mem G hgr hν))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_coe_sort (Finset.piAntidiag Finset.univ l)
      (fun ν => if ν ∈ monSet gr Finset.univ G then f ν else 0), ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ν
  simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- `w` extended by zero to all monomials. -/
noncomputable def wext (w : EuclideanSpace ℝ (Mon gr Finset.univ G)) (ν : Fin n → ℕ) : ℝ :=
  if h : ν ∈ monSet gr Finset.univ G then w ⟨ν, h⟩ else 0

/-- The degree-`l` part of `vecV`: `(w_ν √(l!/G^l))_{|ν| = l}`. -/
noncomputable def vecC (w : EuclideanSpace ℝ (Mon gr Finset.univ G)) (l : ℕ) :
    EuclideanSpace ℝ (Deg n l) :=
  WithLp.toLp 2 fun ν => wext gr G w ν.1 * Real.sqrt (l.factorial / (G : ℝ) ^ l)

/-- The coefficients `w_ν √(|ν|!/G^{|ν|})` as a vector of the feature space. -/
noncomputable def vecV (w : EuclideanSpace ℝ (Mon gr Finset.univ G)) : FockS n :=
  ∑ l ∈ Finset.range (G + 1), lp.single 2 l (vecC gr G w l)

variable {gr G}

theorem pmon_smul (ν : Fin n → ℕ) (s : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    pmon ν (s • z) = s ^ mdeg ν * pmon ν z := by
  unfold pmon mdeg
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

/-- **The fit in the feature space**: for `a = hG`,
`⟨vecV w, q_a(z)⟩ = ⟨w, evalV gr univ G (√h z)⟩`. -/
theorem inner_vecV_featQ (hgr : ∀ v, 1 ≤ gr v) (hG : 1 ≤ G) {h : ℝ} (hh : 0 < h)
    (w : EuclideanSpace ℝ (Mon gr Finset.univ G)) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪vecV gr G w, featQ (mul_nonneg hh.le (Nat.cast_nonneg G)) z⟫_ℝ =
      ⟪w, evalV gr Finset.univ G (Real.sqrt h • z)⟫_ℝ := by
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  have hcoef : ∀ l : ℕ, Real.sqrt (l.factorial / (G : ℝ) ^ l) *
      Real.sqrt ((h * G) ^ l / l.factorial) = Real.sqrt h ^ l := by
    intro l
    have hf : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
    have e : (l.factorial : ℝ) / (G : ℝ) ^ l * ((h * G) ^ l / l.factorial) =
        (Real.sqrt h ^ l) ^ 2 := by
      rw [← pow_mul, mul_comm l 2, pow_mul, Real.sq_sqrt hh.le]
      field_simp
      ring
    rw [← Real.sqrt_mul (by positivity), e, Real.sqrt_sq (by positivity)]
  rw [vecV, sum_inner]
  simp only [lp.inner_single_left]
  have hl : ∀ l ∈ Finset.range (G + 1),
      ⟪vecC gr G w l, (featQ (mul_nonneg hh.le (Nat.cast_nonneg G)) z) l⟫_ℝ =
        ∑ ν : Deg n l, if ν.1 ∈ monSet gr Finset.univ G then
          wext gr G w ν.1 * pmon ν.1 (Real.sqrt h • z) else 0 := by
    intro l _
    change ⟪vecC gr G w l, featC (h * G) z l⟫_ℝ = _
    unfold vecC featC
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [pmon_smul, mdeg_of_deg, ← hcoef l]
    by_cases hν : ν.1 ∈ monSet gr Finset.univ G
    · rw [ite_eq_left hν]
      ring
    · rw [ite_eq_right hν]
      simp [wext, hν]
  have hm := sum_mon_eq G hgr (fun ν => wext gr G w ν * pmon ν (Real.sqrt h • z))
  rw [Finset.sum_congr rfl hl, ← hm]
  rw [evalV, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [wext, ν.2, ↓reduceDIte]
  ring

theorem norm_vecV_le (hgr : ∀ v, 1 ≤ gr v) (hG : 1 ≤ G)
    (w : EuclideanSpace ℝ (Mon gr Finset.univ G)) : ‖vecV gr G w‖ ≤ ‖w‖ := by
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  have hsq : ‖vecV gr G w‖ ^ 2 = ∑ l ∈ Finset.range (G + 1), ‖vecC gr G w l‖ ^ 2 := by
    have := lp.norm_sum_single (E := fun l : ℕ => EuclideanSpace ℝ (Deg n l)) (p := 2)
      (by norm_num) (fun l => vecC gr G w l) (Finset.range (G + 1))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at this
    exact this
  have hC : ∀ l ∈ Finset.range (G + 1), ‖vecC gr G w l‖ ^ 2 ≤
      ∑ ν : Deg n l, if ν.1 ∈ monSet gr Finset.univ G then wext gr G w ν.1 ^ 2 else 0 := by
    intro l _
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun ν _ => ?_
    unfold vecC
    by_cases hν : ν.1 ∈ monSet gr Finset.univ G
    · rw [ite_eq_left hν, mul_pow, Real.sq_sqrt (by positivity)]
      have hl : l ≤ G := mdeg_of_deg ν ▸ mdeg_le_of_mem G hgr hν
      have hfac : (l.factorial : ℝ) ≤ (G : ℝ) ^ l := by
        exact_mod_cast (Nat.factorial_le_pow l).trans (Nat.pow_le_pow_left hl l)
      have h1 : (l.factorial : ℝ) / (G : ℝ) ^ l ≤ 1 :=
        (div_le_one (by positivity)).2 hfac
      nlinarith [sq_nonneg (wext gr G w ν.1)]
    · rw [ite_eq_right hν]
      simp [wext, hν]
  have hw : ‖w‖ ^ 2 = ∑ ν : Mon gr Finset.univ G, wext gr G w ν.1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp [wext, ν.2]
  have h2 : ‖vecV gr G w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hm := sum_mon_eq G hgr (fun ν => wext gr G w ν ^ 2)
    rw [hsq, hw, hm]
    exact Finset.sum_le_sum hC
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

end CommunicationComplexity.SubpolyRank.Construct.Bridge
