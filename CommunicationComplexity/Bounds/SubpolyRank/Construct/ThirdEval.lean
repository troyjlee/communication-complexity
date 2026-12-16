import CommunicationComplexity.Bounds.SubpolyRank.Construct.ThirdComb

/-!
# The polynomial `W` of a qualified column (§4.3, §4.6)

`W(z) = U_{j-1}(t_j z)/(a t_j^E)` (line 544) has coefficients `wPoly` in the basis `p_ν`. This file
proves:

* `monSet_add_mem`: products of two base monomials of grade at most `G_{j-1}` are moments of the
  local variables of grade at most `b ≥ 2 G_{j-1}` (line 830: "`W² + 2θW` … supported on base
  monomials of grade at most `2G_{j-1} ≤ b_s`");
* `sum_wPoly_pmon`: at a base difference `z_i` of the limiting points `p + q` at scale `t_j`,
  `W(z_i) = R^E c_i / a`, where `c_i` is the value of `U_{j-1}` at the stage-`(j-1)` point; the
  appended coordinates `q` vanish on the base, and `t_{j-1} = R t_j`;
* `wPoly_div`, `sum_wh_sq_le`: the weighted coefficients `W_ν / β^{|ν|} = R^E (Rβ)^{-|ν|} ŵ_ν`
  with `∑ ŵ_ν² = (a_{j-1}/a)² ≤ 4` for a qualified column (line 831).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Third

open Finset Heat
open scoped InnerProductSpace

variable {τ : Type} [Fintype τ]

/-! ### Monomials -/

theorem pmon_congr {ν : τ → ℕ} {z z' : EuclideanSpace ℝ τ} (h : ∀ i, ν i ≠ 0 → z i = z' i) :
    pmon ν z = pmon ν z' := by
  rw [pmon_eq, pmon_eq]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : ν i = 0
  · rw [hi, pow_zero, pow_zero]
  · rw [h i hi]

theorem pmon_smul (ν : τ → ℕ) (c : ℝ) (z : EuclideanSpace ℝ τ) :
    pmon ν (c • z) = c ^ mdeg ν * pmon ν z := by
  rw [pmon_eq, pmon_eq]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, mdeg]
  ring

variable [DecidableEq τ]

theorem mem_monSet {gr : τ → ℕ} {S : Finset τ} {b : ℕ} {ν : τ → ℕ} :
    ν ∈ monSet gr S b ↔
      (∀ i, ν i ∈ (if i ∈ S then range (b + 1) else {0})) ∧ 0 < mdeg ν ∧ mgrade gr ν ≤ b := by
  unfold monSet
  rw [mem_filter, Fintype.mem_piFinset]

theorem monSet_eq_zero {gr : τ → ℕ} {S : Finset τ} {b : ℕ} {ν : τ → ℕ}
    (h : ν ∈ monSet gr S b) {i : τ} (hi : i ∉ S) : ν i = 0 := by
  have := (mem_monSet.1 h).1 i
  rw [ite_eq_right hi] at this
  exact mem_singleton.1 this

theorem mem_monSet_of {gr : τ → ℕ} (hgr : ∀ v, 1 ≤ gr v) {S : Finset τ} {b : ℕ} {ν : τ → ℕ}
    (hS : ∀ i, i ∉ S → ν i = 0) (hd : 0 < mdeg ν) (hg : mgrade gr ν ≤ b) :
    ν ∈ monSet gr S b := by
  refine mem_monSet.2 ⟨fun i => ?_, hd, hg⟩
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, mem_range]
    have h1 : gr i * ν i ≤ mgrade gr ν :=
      single_le_sum (f := fun j => gr j * ν j) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h2 : ν i ≤ gr i * ν i := Nat.le_mul_of_pos_left _ (hgr i)
    omega
  · rw [ite_eq_right hi, hS i hi]
    exact mem_singleton_self 0

/-- Products of two base monomials of grade at most `G'` are moments of grade at most `b` in any
`S ⊇ base`, for `2 G' ≤ b`. -/
theorem monSet_add_mem {gr : τ → ℕ} (hgr : ∀ v, 1 ≤ gr v) {base S : Finset τ} (hS : base ⊆ S)
    {G' b : ℕ} (hb : 2 * G' ≤ b) {ν μ : τ → ℕ} (hν : ν ∈ monSet gr base G')
    (hμ : μ ∈ monSet gr base G') : ν + μ ∈ monSet gr S b := by
  refine mem_monSet_of hgr (fun i hi => ?_) ?_ ?_
  · have hib : i ∉ base := fun h => hi (hS h)
    simp [monSet_eq_zero hν hib, monSet_eq_zero hμ hib]
  · rw [mdeg_add]
    have := (mem_monSet.1 hν).2.1
    omega
  · rw [mgrade_add]
    have := (mem_monSet.1 hν).2.2
    have := (mem_monSet.1 hμ).2.2
    omega

theorem monSet_mono {gr : τ → ℕ} (hgr : ∀ v, 1 ≤ gr v) {base S : Finset τ} (hS : base ⊆ S)
    {G' b : ℕ} (hb : G' ≤ b) {ν : τ → ℕ} (hν : ν ∈ monSet gr base G') : ν ∈ monSet gr S b := by
  refine mem_monSet_of hgr (fun i hi => monSet_eq_zero hν fun h => hi (hS h))
    (mem_monSet.1 hν).2.1 ?_
  exact le_trans (mem_monSet.1 hν).2.2 hb

theorem inner_evalV (gr : τ → ℕ) (S : Finset τ) (b : ℕ) (w : EuclideanSpace ℝ (Mon gr S b))
    (z : EuclideanSpace ℝ τ) : ⟪w, evalV gr S b z⟫_ℝ = ∑ ν, w ν * pmon ν.1 z := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, evalV]
  exact sum_congr rfl fun ν _ => mul_comm _ _

/-! ### The polynomial `W` -/

section W

variable (gr : τ → ℕ) (base : Finset τ) (cs : ℝ) (r jp : ℕ)

theorem wPoly_zero (w : EuclideanSpace ℝ (Mon gr base (pG cs r jp))) (a : ℝ) :
    wPoly gr base cs r jp w a 0 = 0 := by
  unfold wPoly
  rw [dite_eq_right_iff]
  intro h
  exact absurd (mem_monSet.1 h).2.1 (by rw [mdeg_zero]; exact lt_irrefl 0)

theorem wPoly_support (w : EuclideanSpace ℝ (Mon gr base (pG cs r jp))) (a : ℝ) (ν : τ → ℕ)
    (h : wPoly gr base cs r jp w a ν ≠ 0) : ν ∈ monSet gr base (pG cs r jp) := by
  unfold wPoly at h
  by_contra hν
  exact h (dite_eq_right_iff.2 fun h' => absurd h' hν)

theorem wPoly_mem (w : EuclideanSpace ℝ (Mon gr base (pG cs r jp))) (a : ℝ)
    (ν : Mon gr base (pG cs r jp)) :
    wPoly gr base cs r jp w a ν.1 = rR (pE cs r) ^ ((pE cs r : ℤ) - mdeg ν.1) * w ν / a := by
  unfold wPoly
  rw [dite_eq_left ν.2]

/-- The normalized coefficients `ŵ_ν = wprev_ν / a`, zero off the monomials of `wprev`. -/
noncomputable def wh (w : EuclideanSpace ℝ (Mon gr base (pG cs r jp))) (a : ℝ) :
    (τ → ℕ) → ℝ :=
  fun ν => if h : ν ∈ monSet gr base (pG cs r jp) then w ⟨ν, h⟩ / a else 0

theorem wh_support (w : EuclideanSpace ℝ (Mon gr base (pG cs r jp))) (a : ℝ) (ν : τ → ℕ)
    (h : wh gr base cs r jp w a ν ≠ 0) : ν ∈ monSet gr base (pG cs r jp) := by
  unfold wh at h
  by_contra hν
  exact h (dite_eq_right_iff.2 fun h' => absurd h' hν)

theorem rR_ne_zero {E : ℕ} (hE : 1 ≤ E) : rR E ≠ 0 := by
  unfold rR dD
  have : (0 : ℝ) < ((20 * E : ℕ) : ℝ) := by
    have : 0 < 20 * E := by omega
    exact_mod_cast this
  exact (pow_pos this _).ne'

/-- `W_ν / β^{|ν|} = R^E (Rβ)^{-|ν|} ŵ_ν`. -/
theorem wPoly_div (hE : 1 ≤ pE cs r) (w : EuclideanSpace ℝ (Mon gr base (pG cs r jp))) (a β : ℝ)
    (hβ : β ≠ 0) (ν : τ → ℕ) :
    wPoly gr base cs r jp w a ν / β ^ mdeg ν =
      rR (pE cs r) ^ pE cs r * (1 / (rR (pE cs r) * β)) ^ mdeg ν * wh gr base cs r jp w a ν := by
  have hR := rR_ne_zero hE
  unfold wPoly wh
  by_cases hν : ν ∈ monSet gr base (pG cs r jp)
  · rw [dite_eq_left hν, dite_eq_left hν, zpow_sub₀ hR, zpow_natCast, zpow_natCast]
    rw [div_pow, mul_pow, one_pow]
    field_simp
  · rw [dite_eq_right hν, dite_eq_right hν]
    simp

/-- `∑ ŵ_ν² = (a_{j-1}/a)² ≤ 4` when `‖wprev‖ ≤ 2a`. -/
theorem sum_wh_sq_le (w : EuclideanSpace ℝ (Mon gr base (pG cs r jp))) {a : ℝ} (ha : 0 < a)
    (h2 : ‖w‖ ≤ 2 * a) :
    ∑ ν ∈ monSet gr base (pG cs r jp), wh gr base cs r jp w a ν ^ 2 ≤ 2 ^ 2 := by
  have hsum : ∑ ν ∈ monSet gr base (pG cs r jp), wh gr base cs r jp w a ν ^ 2 =
      ‖w‖ ^ 2 / a ^ 2 := by
    rw [← sum_coe_sort (monSet gr base (pG cs r jp)), EuclideanSpace.norm_sq_eq, sum_div]
    refine sum_congr rfl fun ν _ => ?_
    unfold wh
    rw [dite_eq_left ν.2, Real.norm_eq_abs, sq_abs, div_pow]
  rw [hsum, div_le_iff₀ (by positivity)]
  have h0 := norm_nonneg w
  nlinarith

/-- **`W(z_i) = R^E c_i / a`** at a base difference of the limiting points `p + q` at scale `t_j`:
`c_i` is the value of `U_{j-1}` at the difference of `p` at scale `t_{j-1} = R t_j`. -/
theorem sum_wPoly_pmon (hE : 1 ≤ pE cs r) {X : Type*} (p q : X → EuclideanSpace ℝ τ) (x i : X)
    (hq : ∀ v ∈ base, q i v = 0 ∧ q x v = 0) (w : EuclideanSpace ℝ (Mon gr base (pG cs r jp)))
    (a : ℝ) :
    ∑ ν ∈ monSet gr base (pG cs r jp),
        wPoly gr base cs r jp w a ν * pmon ν (stageZ (ph cs r) (pt cs r (jp + 1)) (p + q) x i) =
      rR (pE cs r) ^ pE cs r / a *
        ⟪w, evalV gr base (pG cs r jp) (stageZ (ph cs r) (pt cs r jp) p x i)⟫_ℝ := by
  have hR := rR_ne_zero hE
  rw [inner_evalV, mul_sum, ← sum_coe_sort (monSet gr base (pG cs r jp))]
  refine sum_congr rfl fun ν _ => ?_
  have hz : pmon ν.1 (stageZ (ph cs r) (pt cs r (jp + 1)) (p + q) x i) =
      pmon ν.1 (rR (pE cs r) • stageZ (ph cs r) (pt cs r jp) p x i) := by
    refine pmon_congr fun v hv => ?_
    have hvb : v ∈ base := by
      by_contra h
      exact hv (monSet_eq_zero ν.2 h)
    obtain ⟨hqi, hqx⟩ := hq v hvb
    have hpi : (p + q) i v = p i v := by
      rw [Pi.add_apply, PiLp.add_apply, hqi, add_zero]
    have hpx : (p + q) x v = p x v := by
      rw [Pi.add_apply, PiLp.add_apply, hqx, add_zero]
    simp only [stageZ, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hpi, hpx]
    unfold pt
    rw [pow_succ]
    have : (0 : ℝ) < pT cs r := pow_pos (by
      unfold rR dD
      have : 0 < 20 * pE cs r := by omega
      positivity) _
    field_simp
  rw [hz, pmon_smul, wPoly_mem]
  rw [zpow_sub₀ hR, zpow_natCast, zpow_natCast]
  have : rR (pE cs r) ^ mdeg ν.1 ≠ 0 := pow_ne_zero _ hR
  field_simp

end W

end CommunicationComplexity.SubpolyRank.Construct.Third
