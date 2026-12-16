import CommunicationComplexity.Bounds.SubpolyRank.Construct.GridFlow

/-!
# The exceptional set is small

The first step of "Verifying the heat hypotheses" (Luo, §4.6, lines 796–804 of the source; the
part `ExcMass` of `Construct/Pins.lean`, cited there as lines 796–806): if a law `π` has the
conclusion of Lemma 4.1 (`SampleProp`) for `u_y = (T_1, …, T_D)(y)/c₀` and every test of (iv) has
the independent bound (4.7) at every grid time, then the exceptional set `heatExc` (the columns at
which some grid value of some test exceeds `L^{-11}`) has mass at most `1/4`.

Proof (the paper's, milestone-0 report F29–F31):

* each test is a contraction on the tensor square of the `u_y` space
  (`Exc.testQ`, `Exc.norm_testQ_le`):
  `Q = Q_{a,b} ∘ (e^{-tA_{a+s'}} π_{a+s'} ⊗ e^{-tA_{b+l'}} π_{b+l'})` with `π_s` the component
  selection (`Exc.uProj`), and
  `Q(u_y ⊗ u_{y'}) = testT F (c₀⁻¹ Z_{a+s'}(y)) (c₀⁻¹ Z_{b+l'}(y'))` (`Exc.testQ_tens_uVec`), so
  its independent mean is the left side of the hypothesis (4.7);
* `SampleProp` bounds its repeated mean by `k^{-1/1024}`, so the unnormalized test has repeated
  second moment at most `c₀⁴ k^{-1/1024}` (`Exc.repeated_le`);
* Markov's inequality at `L^{-22}` (`Exc.eventMass_lt_le`) bounds the mass of one test's set by
  `c₀⁴ L^{22} k^{-1/1024}`, and a union bound (`Exc.eventMass_biUnion_le`) over the
  `(N + 1)(D + 1)⁴` tuples `(a, s', b, l', g)` with entries at most `D` and `g ≤ N` (a superset
  of the tests) bounds the exceptional mass by `(N + 1)(D + 1)⁴ c₀⁴ L^{22} k^{-1/1024}`, which
  is at most `1/4` by the hypothesis of `ExcMass`.

The theorem is universe-polymorphic in the column type, as pinned.
-/

namespace CommunicationComplexity.SubpolyRank.Construct

universe v

open Heat Finset
open scoped InnerProductSpace

namespace Exc

/-! ### Markov's inequality and the union bound -/

section Mass

variable {Y : Type*} [Fintype Y]

/-- The union bound for a finite family of events. -/
theorem eventMass_biUnion_le (π : FinDist Y) {ι : Type*} (s : Finset ι) (S : ι → Set Y) :
    π.eventMass (⋃ i ∈ s, S i) ≤ ∑ i ∈ s, π.eventMass (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (π.eventMass_union_le _ _).trans (add_le_add le_rfl ih)

/-- **Markov's inequality**: for `f ≥ 0` and `c > 0`, `π{f > c} ≤ E_π f / c`. -/
theorem eventMass_lt_le (π : FinDist Y) (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y) {c : ℝ} (hc : 0 < c) :
    π.eventMass {y | c < f y} ≤ (∑ y, π.prob y * f y) / c := by
  classical
  rw [FinDist.eventMass_eq_sum_ite, Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with h
  · rw [le_div_iff₀ hc]
    exact mul_le_mul_of_nonneg_left (le_of_lt h) (π.nonneg y)
  · exact div_nonneg (mul_nonneg (π.nonneg y) (hf y)) hc.le

end Mass

/-! ### Component selection -/

section Proj

variable {n : ℕ}

/-- The index of `u` at the entry `κ` of its component `s` (`1 ≤ s ≤ D`). -/
def uKey (D s : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ D) (κ : Fin s → Fin n) : uIdx n D :=
  ⟨⟨s - 1, by omega⟩, fun j => κ (Fin.cast (Nat.sub_add_cancel h1) j)⟩

theorem uKey_injective (D s : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ D) :
    Function.Injective (uKey (n := n) D s h1 h2) := by
  intro κ κ' h
  simp only [uKey, Sigma.mk.injEq, heq_eq_eq, true_and] at h
  funext i
  have := congrFun h (Fin.cast (Nat.sub_add_cancel h1).symm i)
  simpa using this

/-- The component selection `π_s : u ↦ u_s`. -/
noncomputable def uProj (D s : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ D) :
    EuclideanSpace ℝ (uIdx n D) →L[ℝ] VT n s :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun κ => u (uKey D s h1 h2 κ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem uProj_apply (D s : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ D) (u : EuclideanSpace ℝ (uIdx n D))
    (κ : Fin s → Fin n) : uProj D s h1 h2 u κ = u (uKey D s h1 h2 κ) := rfl

/-- `‖π_s‖ ≤ 1`. -/
theorem norm_uProj_le (D s : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ D) :
    ‖(uProj D s h1 h2 : EuclideanSpace ℝ (uIdx n D) →L[ℝ] VT n s)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  have h : ‖uProj D s h1 h2 u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    calc ∑ κ, (uProj D s h1 h2 u κ) ^ 2 = ∑ κ, (u (uKey D s h1 h2 κ)) ^ 2 := rfl
      _ = ∑ x ∈ univ.image (uKey D s h1 h2), u x ^ 2 :=
          (Finset.sum_image (f := fun x => u x ^ 2) (s := univ)
            fun κ _ κ' _ h => uKey_injective D s h1 h2 h).symm
      _ ≤ ∑ x, u x ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
  rw [one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- Reading a tensor through a cast of its slots. -/
theorem apply_cast {m s : ℕ} (h : m = s) (T : ∀ s, VT n s) (κ : Fin s → Fin n) :
    T m (fun j => κ (Fin.cast h j)) = T s κ := by
  subst h
  rfl

/-- `π_s u = T_s / c₀` for `u = uVec E T`. -/
theorem uProj_uVec (E s : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ dD E) (T : ∀ s, VT n s) :
    uProj (dD E) s h1 h2 (uVec E T) = (c0 E)⁻¹ • T s := by
  ext κ
  rw [uProj_apply, PiLp.smul_apply, smul_eq_mul]
  exact congrArg (fun x => (c0 E)⁻¹ * x) (apply_cast (Nat.sub_add_cancel h1) T κ)

end Proj

/-! ### Each test is a contraction on the tensor square -/

section Test

variable {n : ℕ} {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- The heat semigroup `e^{-tA_s}` as a map. -/
noncomputable def flow (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (s : ℕ) (t : ℝ) :
    VT n s →L[ℝ] VT n s :=
  NormedSpace.exp (-(t • heatOp E Φ s))

theorem norm_flow_le (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (s : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : ‖flow E Φ s t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact Grid.norm_expFlow_le _ (Initial.heatOp_nonneg E Φ) ht x

/-- The test `(a, s', b, l')` at time `t` as a map on the tensor square of the `u_y` space:
`Q(u ⊗ u') = testT F (e^{-tA} π_{a+s'} u) (e^{-tA} π_{b+l'} u')` (milestone-0 report F29). -/
noncomputable def testQ (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {a b : ℕ}
    (F : Factor μ Φ a b) (s' l' : ℕ) (h1 : 1 ≤ a + s') (h2 : a + s' ≤ dD E) (h3 : 1 ≤ b + l')
    (h4 : b + l' ≤ dD E) (t : ℝ) :
    EuclideanSpace ℝ (uIdx n (dD E) × uIdx n (dD E)) →L[ℝ]
      EuclideanSpace ℝ
        ((μ (a + b) × (Fin (a + b) → Option (Fin n))) × ((Fin s' → Fin n) × (Fin l' → Fin n))) :=
  (Grid.testLin (s' := s') (l' := l') (Grid.testK F)).comp
    (Grid.kronCLM (flow E Φ (a + s') t ∘L uProj (dD E) (a + s') h1 h2)
      (flow E Φ (b + l') t ∘L uProj (dD E) (b + l') h3 h4))

/-- Each test is a contraction for `t ≥ 0`. -/
theorem norm_testQ_le (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {a b : ℕ}
    (F : Factor μ Φ a b) (s' l' : ℕ) (h1 : 1 ≤ a + s') (h2 : a + s' ≤ dD E) (h3 : 1 ≤ b + l')
    (h4 : b + l' ≤ dD E) {t : ℝ} (ht : 0 ≤ t) :
    ‖testQ E Φ F s' l' h1 h2 h3 h4 t‖ ≤ 1 := by
  have hM : ∀ (s : ℕ) (k1 : 1 ≤ s) (k2 : s ≤ dD E),
      ‖flow E Φ s t ∘L uProj (dD E) s k1 k2‖ ≤ 1 := by
    intro s k1 k2
    have hp := norm_uProj_le (n := n) (dD E) s k1 k2
    have hf := norm_flow_le E Φ s ht
    calc ‖flow E Φ s t ∘L uProj (dD E) s k1 k2‖
        ≤ ‖flow E Φ s t‖ * ‖(uProj (dD E) s k1 k2 : EuclideanSpace ℝ (uIdx n (dD E)) →L[ℝ] _)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul hf hp (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc ‖testQ E Φ F s' l' h1 h2 h3 h4 t‖
      ≤ ‖(Grid.testLin (s' := s') (l' := l') (Grid.testK F))‖ *
          ‖Grid.kronCLM (flow E Φ (a + s') t ∘L uProj (dD E) (a + s') h1 h2)
            (flow E Φ (b + l') t ∘L uProj (dD E) (b + l') h3 h4)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (1 * 1) := by
        gcongr
        · exact (Grid.norm_testLin_le _).trans (Grid.norm_testK_le F)
        · exact (Grid.norm_kronCLM_le _ _).trans
            (mul_le_mul (hM _ h1 h2) (hM _ h3 h4) (norm_nonneg _) zero_le_one)
    _ = 1 := by ring

/-- `Q(u_y ⊗ u_{y'}) = testT F (c₀⁻¹ Z_{a+s'}(y)) (c₀⁻¹ Z_{b+l'}(y'))`. -/
theorem testQ_tens_uVec (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {a b : ℕ}
    (F : Factor μ Φ a b) (s' l' : ℕ) (h1 : 1 ≤ a + s') (h2 : a + s' ≤ dD E) (h3 : 1 ≤ b + l')
    (h4 : b + l' ≤ dD E) (t : ℝ) (T T' : ∀ s, VT n s) :
    testQ E Φ F s' l' h1 h2 h3 h4 t (tens (uVec E T) (uVec E T')) =
      testT F ((c0 E)⁻¹ • heatZ E Φ T (a + s') t) ((c0 E)⁻¹ • heatZ E Φ T' (b + l') t) := by
  rw [testQ, ContinuousLinearMap.comp_apply, Grid.kronCLM_apply, Grid.tens_eq_tens2,
    Grid.kron_tens2, ← Grid.testT_eq_testLin]
  simp only [ContinuousLinearMap.comp_apply, uProj_uVec, map_smul]
  rfl

/-- `c₀ > 0`. -/
theorem c0_pos (E : ℕ) : 0 < c0 E := by
  unfold c0 bB rR
  positivity

/-- **The repeated bound for one test**: under `SampleProp`, the independent bound (4.7) for the
test `(a, s', b, l')` at a time `t ≥ 0` gives `E_y ‖testT F Z_{a+s'}(y) Z_{b+l'}(y)‖² ≤
c₀⁴ k^{-1/1024}`. -/
theorem repeated_le {Y : Type*} [Fintype Y] (π : FinDist Y) (E : ℕ) (k : ℝ)
    (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : Y → ∀ s, VT n s)
    (hS : SampleProp π (fun y => uVec E (T y)) k) {a b : ℕ} (F : Factor μ Φ a b) (s' l' : ℕ)
    (h1 : 1 ≤ a + s') (h2 : a + s' ≤ dD E) (h3 : 1 ≤ b + l') (h4 : b + l' ≤ dD E) {t : ℝ}
    (ht : 0 ≤ t)
    (hind : ∑ y, ∑ y', π.prob y * π.prob y' *
      ‖testT F ((c0 E)⁻¹ • heatZ E Φ (T y) (a + s') t)
        ((c0 E)⁻¹ • heatZ E Φ (T y') (b + l') t)‖ ^ 2 ≤ k⁻¹) :
    ∑ y, π.prob y * ‖testT F (heatZ E Φ (T y) (a + s') t) (heatZ E Φ (T y) (b + l') t)‖ ^ 2 ≤
      c0 E ^ 4 * k ^ (-(1 / 1024 : ℝ)) := by
  have hQ := hS _ (testQ E Φ F s' l' h1 h2 h3 h4 t) (norm_testQ_le E Φ F s' l' h1 h2 h3 h4 ht)
    (by simpa only [testQ_tens_uVec] using hind)
  simp only [testQ_tens_uVec, Grid.testT_smul, norm_smul] at hQ
  have hc := c0_pos E
  have e : ∀ y, ‖testT F (heatZ E Φ (T y) (a + s') t) (heatZ E Φ (T y) (b + l') t)‖ ^ 2 =
      c0 E ^ 4 * (‖(c0 E)⁻¹ * (c0 E)⁻¹‖ *
        ‖testT F (heatZ E Φ (T y) (a + s') t) (heatZ E Φ (T y) (b + l') t)‖) ^ 2 := by
    intro y
    rw [Real.norm_of_nonneg (by positivity)]
    field_simp
  simp_rw [e, ← mul_assoc, mul_comm _ (c0 E ^ 4), mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hQ (by positivity)

end Test

/-! ### The union bound over the tests -/

section Union

variable {n : ℕ} {μ : ℕ → Type} [∀ u, Fintype (μ u)] [∀ u, DecidableEq (μ u)] {Y : Type*}

/-- The columns at which the grid value `g / N` of the test `(a, s', b, l')` exceeds `L^{-11}`
(empty unless `1 ≤ a`, `1 ≤ b`, `a + s' ≤ D`, `b + l' ≤ D` and `g ≤ N`). -/
def excSet (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (F : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → Factor μ Φ a b) (T : Y → ∀ s, VT n s)
    (a s' b l' g : ℕ) : Set Y :=
  {y | ∃ (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : a + s' ≤ dD E) (hl : b + l' ≤ dD E), g ≤ gridN E ∧
    (lL E ^ 11)⁻¹ < ‖testT (F a b ha hb (by omega))
      (heatZ E Φ (T y) (a + s') ((g : ℝ) / gridN E))
      (heatZ E Φ (T y) (b + l') ((g : ℝ) / gridN E))‖}

/-- The exceptional set is the union of the sets of the tests. -/
theorem heatExc_subset (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (F : ∀ a b, 1 ≤ a → 1 ≤ b → a + b ≤ 2 * dD E → Factor μ Φ a b) (T : Y → ∀ s, VT n s) :
    heatExc E Φ F T ⊆ ⋃ i ∈ range (dD E + 1) ×ˢ range (dD E + 1) ×ˢ range (dD E + 1) ×ˢ
      range (dD E + 1) ×ˢ range (gridN E + 1),
      excSet E Φ F T i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 := by
  rintro y ⟨a, s', b, l', ha, hb, hs, hl, g, hg, hlt⟩
  simp only [Set.mem_iUnion]
  refine ⟨(a, s', b, l', g), ?_, ha, hb, hs, hl, hg, hlt⟩
  simp only [Finset.mem_product, Finset.mem_range]
  omega

end Union

end Exc

/-- **The exceptional set is small** (§4.6, lines 796–804): if a law has the conclusion of
Lemma 4.1 for `u_y = (T_1, …, T_D)(y)/c₀` and the independent bound (4.7) holds for every test at
every grid time, then the exceptional set has mass at most `1/4`. -/
theorem excMass : ExcMass.{v} := by
  intro E hE k hk hcount n μ _ _ Φ F Y _ π T hS hind
  classical
  set I := range (dD E + 1) ×ˢ range (dD E + 1) ×ˢ range (dD E + 1) ×ˢ range (dD E + 1) ×ˢ
    range (gridN E + 1) with hI
  have hbound : ∀ i ∈ I, π.eventMass (Exc.excSet E Φ F T i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) ≤
      c0 E ^ 4 * lL E ^ 22 * k ^ (-(1 / 1024 : ℝ)) := by
    rintro ⟨a, s', b, l', g⟩ _
    have hL : 0 < lL E := by have := one_le_lL hE; linarith
    have hpos : 0 ≤ c0 E ^ 4 * lL E ^ 22 * k ^ (-(1 / 1024 : ℝ)) := by
      have := Exc.c0_pos E
      have := Real.rpow_nonneg hk.le (-(1 / 1024 : ℝ))
      positivity
    by_cases h : 1 ≤ a ∧ 1 ≤ b ∧ a + s' ≤ dD E ∧ b + l' ≤ dD E ∧ g ≤ gridN E
    · obtain ⟨ha, hb, hs, hl, hg⟩ := h
      set t : ℝ := (g : ℝ) / gridN E with ht
      have ht0 : 0 ≤ t := by positivity
      set f : Y → ℝ := fun y => ‖testT (F a b ha hb (by omega))
        (heatZ E Φ (T y) (a + s') t) (heatZ E Φ (T y) (b + l') t)‖ ^ 2 with hf
      have hsub : Exc.excSet E Φ F T a s' b l' g ⊆ {y | (lL E ^ 22)⁻¹ < f y} := by
        rintro y ⟨_, _, _, _, _, hlt⟩
        have h0 : 0 ≤ (lL E ^ 11)⁻¹ := by positivity
        show (lL E ^ 22)⁻¹ < f y
        calc (lL E ^ 22)⁻¹ = ((lL E ^ 11)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul]
          _ < f y := pow_lt_pow_left₀ hlt h0 two_ne_zero
      have hrep := Exc.repeated_le π E k Φ T hS (F a b ha hb (by omega)) s' l' (by omega) hs
        (by omega) hl ht0 (hind a s' b l' ha hb hs hl g hg)
      calc π.eventMass (Exc.excSet E Φ F T a s' b l' g)
          ≤ π.eventMass {y | (lL E ^ 22)⁻¹ < f y} := π.eventMass_mono hsub
        _ ≤ (∑ y, π.prob y * f y) / (lL E ^ 22)⁻¹ :=
            Exc.eventMass_lt_le π f (fun y => sq_nonneg _) (by positivity)
        _ = lL E ^ 22 * ∑ y, π.prob y * f y := by rw [div_inv_eq_mul, mul_comm]
        _ ≤ lL E ^ 22 * (c0 E ^ 4 * k ^ (-(1 / 1024 : ℝ))) :=
            mul_le_mul_of_nonneg_left hrep (by positivity)
        _ = c0 E ^ 4 * lL E ^ 22 * k ^ (-(1 / 1024 : ℝ)) := by ring
    · have he : Exc.excSet E Φ F T a s' b l' g = ∅ := by
        ext y
        constructor
        · rintro ⟨ha, hb, hs, hl, hg, -⟩
          exact absurd ⟨ha, hb, hs, hl, hg⟩ h
        · intro hy
          exact hy.elim
      rw [he, FinDist.eventMass_empty]
      exact hpos
  calc π.eventMass (heatExc E Φ F T)
      ≤ π.eventMass (⋃ i ∈ I, Exc.excSet E Φ F T i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) :=
        π.eventMass_mono (Exc.heatExc_subset E Φ F T)
    _ ≤ ∑ i ∈ I, π.eventMass (Exc.excSet E Φ F T i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) :=
        Exc.eventMass_biUnion_le π I _
    _ ≤ ∑ _i ∈ I, c0 E ^ 4 * lL E ^ 22 * k ^ (-(1 / 1024 : ℝ)) := Finset.sum_le_sum hbound
    _ = (gridN E + 1 : ℝ) * (dD E + 1) ^ 4 * c0 E ^ 4 * lL E ^ 22 * k ^ (-(1 / 1024 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hI]
        simp only [Finset.card_product, Finset.card_range]
        push_cast
        ring
    _ ≤ 1 / 4 := hcount

end CommunicationComplexity.SubpolyRank.Construct
