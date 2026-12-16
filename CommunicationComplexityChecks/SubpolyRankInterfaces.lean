import CommunicationComplexity

/-!
# Checks for the pinned statements of Luo's subpolynomial log-rank bound

These test `CommunicationComplexity/Bounds/SubpolyRank/Interfaces.lean`:

* a fit (2.1) in Gram form with nonzero targets: two rows at distance one, scale `a = 1`, the
  targets of a column on which the two rows differ, norm `M = 2`;
* the hypotheses of `LocalInterpBound` can all be met at once, with `c > 0` and nonzero targets;
* the hypotheses of `TwoSamples` can be met for every `k ≥ exp(2·10⁴)`, by a list spanning a line;
* `CommonRowRepr` and `LocalInterpBound` compose: averaging the per-row column sets over any row
  law gives the set of pairs that Lemma 2.1 needs, as in the proof of Theorem 1.1.
-/

namespace CommunicationComplexityChecks.SubpolyRankInterfaces

open Matrix CommunicationComplexity CommunicationComplexity.SubpolyRank
open scoped InnerProductSpace

/-! ### A fit in Gram form -/

/-- Two rows: `p true = e₀`, `p false = 0`. -/
noncomputable def twoPts (b : Bool) : EuclideanSpace ℝ (Fin 1) :=
  if b then EuclideanSpace.single 0 1 else 0

/-- The row function `f b () = b`; its sign matrix has entries `±1`. -/
def rowFun (b : Bool) (_ : Unit) : Bool := b

theorem expGram_twoPts (i j : Bool) :
    expGram 1 twoPts false i j = if i && j then Real.exp 1 else 1 := by
  cases i <;> cases j <;> simp [expGram, twoPts]

/-- The targets `F_{iy} - F_{xy}` at the anchor `x = false`: `0` at `false`, `2` at `true`. -/
theorem targets_eq (i : Bool) :
    signMatrix rowFun i () - signMatrix rowFun false () = if i then 2 else 0 := by
  cases i <;> norm_num [signMatrix, rowFun]

/-- A fit of norm at most two to nonzero targets: `β = (-2, 2)/(e - 1)`. -/
theorem hasExpFit_twoPts :
    HasExpFit 1 twoPts false (fun i => signMatrix rowFun i () - signMatrix rowFun false ()) 2 := by
  have he : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hpos : 0 < Real.exp 1 - 1 := by linarith
  refine ⟨fun b => if b then 2 / (Real.exp 1 - 1) else -2 / (Real.exp 1 - 1), ?_, ?_⟩
  · funext i
    rw [targets_eq]
    cases i <;> simp [mulVec, dotProduct, expGram_twoPts] <;> field_simp <;> ring
  · simp only [dotProduct, mulVec, expGram_twoPts, Fintype.sum_bool, Bool.and_self,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_true, ite_false]
    calc _ = 4 / (Real.exp 1 - 1) := by field_simp; ring
      _ ≤ 2 ^ 2 := by rw [div_le_iff₀ hpos]; nlinarith

/-! ### The hypotheses of Lemma 2.1 can be met -/

/-- All hypotheses of `LocalInterpBound` hold at once, with mass `c = 1/2 > 0` and nonzero
targets: rows `Bool` under the uniform law, one column, the pair `(false, ())`. -/
theorem localInterp_hyps :
    let μ := FinDist.uniform (Finset.univ : Finset Bool) Finset.univ_nonempty
    let ν := FinDist.uniform (Finset.univ : Finset Unit) Finset.univ_nonempty
    let G : Finset (Bool × Unit) := {(false, ())}
    (∀ i, ‖twoPts i‖ ≤ 2) ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 / 2 ∧
      (1 / 2 : ℝ) ≤ ∑ q ∈ G, μ.prob q.1 * ν.prob q.2 ∧
      ∀ q ∈ G, HasExpFit 1 twoPts q.1
        (fun i => signMatrix rowFun i q.2 - signMatrix rowFun q.1 q.2) 2 := by
  intro μ ν G
  refine ⟨fun i => ?_, le_rfl, by norm_num, by norm_num, ?_, ?_⟩
  · cases i <;> simp [twoPts]
  · simp [G, μ, ν, FinDist.uniform_prob]
  · intro q hq
    rw [Finset.mem_singleton] at hq
    subst hq
    exact hasExpFit_twoPts

/-! ### The hypotheses of Lemma 4.1 can be met -/

/-- The list with one vector `e₀`: its span is a line. -/
noncomputable def lineList (_ : Unit) : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

theorem finrank_span_lineList :
    Module.finrank ℝ (Submodule.span ℝ (Set.range lineList)) = 1 := by
  have h : Set.range lineList = {EuclideanSpace.single 0 1} := by
    ext v
    simp [lineList, eq_comm]
  rw [h, finrank_span_singleton]
  simp

/-- For every `k ≥ exp(2·10⁴)` the list spanning a line meets the hypotheses of `TwoSamples`:
unit norm, `d₀ = 1`, and `ln(2 + 2 d₀) ≤ 10⁻⁸ (ln k)²`. -/
theorem twoSamples_hyps (k : ℝ) (hk : Real.exp (2 * 10 ^ 4) ≤ k) :
    (∀ y, ‖lineList y‖ ≤ 1) ∧
      Real.log (2 + 2 * (Module.finrank ℝ (Submodule.span ℝ (Set.range lineList)) : ℝ)) ≤
        1e-8 * Real.log k ^ 2 := by
  refine ⟨fun y => by simp [lineList], ?_⟩
  rw [finrank_span_lineList]
  have hk0 : 0 < k := lt_of_lt_of_le (Real.exp_pos _) hk
  have hlog : 2 * 10 ^ 4 ≤ Real.log k := by
    rw [← Real.log_exp (2 * 10 ^ 4)]
    exact Real.log_le_log (Real.exp_pos _) hk
  have h4 : Real.log (2 + 2 * ((1 : ℕ) : ℝ)) ≤ 4 := by
    norm_num
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hsq : (2 * 10 ^ 4 : ℝ) ^ 2 ≤ Real.log k ^ 2 := pow_le_pow_left₀ (by norm_num) hlog 2
  have h8 : (4 : ℝ) ≤ 1e-8 * Real.log k ^ 2 := by
    have e : (1e-8 : ℝ) * (2 * 10 ^ 4) ^ 2 = 4 := by norm_num
    have := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1e-8)
    linarith
  exact h4.trans h8

/-! ### Lemma 2.1 and Proposition 2.2 compose -/

/-- The averaging in the proof of Theorem 1.1: if every row `x` has a column set `E x` of
`ν`-mass at least `c`, the pairs `(x, y)` with `y ∈ E x` have `μ × ν`-mass at least `c`. -/
theorem le_mass_of_rows {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (μ : FinDist X)
    (ν : FinDist Y) (E : X → Finset Y) {c : ℝ} (h : ∀ x, c ≤ ∑ y ∈ E x, ν.prob y) :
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

/-- `CommonRowRepr` and `LocalInterpBound` give, for every matrix of rank at least `r₀` and every
product law, a rectangle whose cost is the bound of Lemma 2.1 at the parameters of
Proposition 2.2, and those parameters are at most `k^C`. `Bounds/SubpolyRank/Reduction.lean`
restates this with `1 ≤ n` (`exists_rectParams_of_local_common`) and bounds the cost by `H_{C'}(r)`
(`exists_rect_of_large_rank`). -/
theorem rect_of_local_common.{u, v} (h21 : LocalInterpBound.{u, v})
    (h22 : CommonRowRepr.{u, v}) :
    ∃ (C₂ cs C₃ : ℝ) (r₀ : ℕ), 0 < C₂ ∧ 0 < cs ∧ 0 < C₃ ∧
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        r₀ ≤ (signMatrix f).rank → ∀ (μ : FinDist X) (ν : FinDist Y),
          ∃ (n : ℕ) (a M c : ℝ), 1 ≤ a ∧ 0 ≤ M ∧ 0 < c ∧ c ≤ 1 ∧
            a ≤ kParam cs (signMatrix f).rank ^ C₃ ∧ M ≤ kParam cs (signMatrix f).rank ^ C₃ ∧
            Real.log n ≤ kParam cs (signMatrix f).rank ^ C₃ ∧
            Real.log (1 / c) ≤ kParam cs (signMatrix f).rank ^ C₃ ∧
            let ℓ := Real.logb 2 (16 + ((signMatrix f).rank : ℝ) ^ 2 + n)
            CubeRootRank.HasWeightedMonoRect f μ ν
              (Real.exp (-(C₂ * ((1 + a) * ℓ ^ 4 + (1 + M ^ 2) * ℓ ^ 3 +
                ℓ * Real.log (1 / c))))) := by
  classical
  obtain ⟨C₂, hC₂, h21⟩ := h21
  obtain ⟨cs, C₃, r₀, hcs, hC₃, h22⟩ := h22
  refine ⟨C₂, cs, C₃, r₀, hC₂, hcs, hC₃, ?_⟩
  intro X Y _ _ f hr μ ν
  obtain ⟨n, p, a, M, c, -, hp, ha, hM, hc, hc1, haB, hMB, hnB, hcB, hfit⟩ := h22 X Y f hr ν
  choose E hE hEfit using hfit
  refine ⟨n, a, M, c, ha, hM, hc, hc1, haB, hMB, hnB, hcB, ?_⟩
  refine h21 X Y f μ ν n p a M c (Finset.univ.filter fun q : X × Y => q.2 ∈ E q.1) hp ha hM hc
    (le_mass_of_rows μ ν E hE) ?_
  intro q hq
  rw [Finset.mem_filter] at hq
  exact hEfit q.1 q.2 hq.2


/-! ### The hypotheses of Proposition 3.1 -/

namespace HeatCheck

open CommunicationComplexity.SubpolyRank.Heat

/-- The algebra `ℝ[ε]/(ε²)` on `ℝ^{Option (Fin 1)}`: unit `none`, `ε = some 0`, `ε² = 0`. -/
def dualC : Option (Fin 1) → Option (Fin 1) → Option (Fin 1) → ℝ
  | none, j, k => if j = k then 1 else 0
  | some i, none, k => if some i = k then 1 else 0
  | some _, some _, _ => 0

theorem dualC_assoc (i j k l : Option (Fin 1)) :
    ∑ m, dualC i j m * dualC m k l = ∑ m, dualC j k m * dualC i m l := by
  rcases i with _ | i <;> rcases j with _ | j <;> rcases k with _ | k <;> rcases l with _ | l <;>
    simp [dualC, Subsingleton.elim (α := Fin 1) _ 0]

theorem dualC_norm (x : EuclideanSpace ℝ (Option (Fin 1) × Option (Fin 1))) :
    ‖(WithLp.toLp 2 (fun k => ∑ p, x p * dualC p.1 p.2 k) :
        EuclideanSpace ℝ (Option (Fin 1)))‖ ≤ 4 * ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have h16 : (4 : ℝ) = Real.sqrt 16 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h16, ← Real.sqrt_mul (by norm_num)]
  apply Real.sqrt_le_sqrt
  simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_option, Fintype.sum_prod_type, dualC,
    Fin.sum_univ_one, Subsingleton.elim (α := Fin 1) _ 0]
  simp
  nlinarith [sq_nonneg (x (none, some 0) - x (some 0, none)), sq_nonneg (x (some 0, some 0)),
    sq_nonneg (x (none, none))]

/-- `ℝ[ε]/(ε²)` as a `HeatAlg`: commutative, associative, unital, `V = ℝε` an ideal, and
multiplication of norm at most `√2 ≤ 4`. -/
def dualAlg : HeatAlg 1 where
  c := dualC
  unit_mul j k := rfl
  comm i j k := by
    rcases i with _ | i <;> rcases j with _ | j <;> simp [dualC, Subsingleton.elim (α := Fin 1) _ 0]
  assoc := dualC_assoc
  ideal i j := by rcases j with _ | j <;> simp [dualC]
  norm_mul_le := dualC_norm

/-- `Φ_u = 0`, with `𝓜_u = ℝ`. -/
noncomputable def zeroPhi : ∀ u, VT 1 u →L[ℝ] Cod 1 ((fun _ => Unit) u) u := fun _ => 0

/-- The split data of (3.3) with all maps zero. -/
noncomputable def zeroFactor (a b : ℕ) : Factor (fun _ => Unit) zeroPhi a b where
  ι₁ := Unit
  ι₂ := Unit
  U₁ := 0
  V₁ := 0
  U₂ := 0
  V₂ := 0
  Lab := 0
  norm_Lab := by simp
  norm_U₁ := by simp
  norm_U₂ := by simp
  norm_V₁ := by simp
  norm_V₂ := by simp
  norm_UV₁ := by simp
  norm_UV₂ := by simp
  factor x := by simp [zeroPhi]
  dom₁ x := by simp [zeroPhi]
  dom₂ y := by simp [zeroPhi]

/-- `T_1 = e`, the unit coordinate vector of `V = ℝ`, and `T_s = 0` for `s ≠ 1`. -/
noncomputable def oneT1 (s : ℕ) : VT 1 s :=
  EuclideanSpace.single (fun _ => 0) (if s = 1 then 1 else 0)

theorem permT_eq {s : ℕ} (σ : Equiv.Perm (Fin s)) (x : VT 1 s) : permT σ x = x := by
  ext κ
  simp only [permT]
  rw [Subsingleton.elim (κ ∘ σ) κ]

theorem norm_oneT1 (s : ℕ) : ‖oneT1 s‖ = if s = 1 then 1 else 0 := by
  simp only [oneT1]
  split_ifs <;> simp

theorem one_le_bB {E : ℕ} (hE : 1 ≤ E) : 1 ≤ bB E := by
  have hD : (1 : ℝ) ≤ dD E := by
    simp only [dD]
    push_cast
    have : (1 : ℝ) ≤ E := by exact_mod_cast hE
    linarith
  have hR : 1 ≤ rR E := one_le_pow₀ hD
  have := one_le_pow₀ (n := E) hR
  simp only [bB]
  linarith

/-- The structural hypotheses of `HeatEstimate` and its conditions (i), (ii) and (iv) hold
together, at every scale `E ≥ 1`, for `V⁺ = ℝ[ε]/(ε²)`, `Φ = 0` and `T = (e, 0, 0, …)`. So the
proposition is not vacuous: in this instance only condition (iii) fails. -/
theorem heat_hyps_i_ii_iv (E : ℕ) (hE : 1 ≤ E) :
    (∀ u, 1 ≤ u → u ≤ 2 * dD E → ‖zeroPhi u‖ ≤ 1) ∧
    (∀ u, 1 ≤ u → u ≤ 2 * dD E → ∀ σ x, zeroPhi u (permT σ x) = permCod σ (zeroPhi u x)) ∧
    (∀ u, 1 ≤ u → u ≤ 2 * dD E → ∀ m w,
      incl (ContinuousLinearMap.adjoint (zeroPhi u) (tensM m w)) =
        slotMul dualAlg (incl (ContinuousLinearMap.adjoint (zeroPhi u) (tensM m (oneT 1 u)))) w) ∧
    (∀ s, 1 ≤ s → s ≤ 2 * dD E → ∀ σ, permT σ (oneT1 s) = oneT1 s) ∧
    -- (i)
    (∀ s, 1 ≤ s → s ≤ 2 * dD E → ‖oneT1 s‖ ≤ bB E ∧
      (dD E < s → ‖oneT1 s‖ ≤ bB E * rR E ^ (-(9 * (s : ℝ) / 10)))) ∧
    -- (ii)
    (∃ v : VT 1 1, ‖v‖ ≤ 1 ∧ ⟪v, oneT1 1⟫_ℝ = 1 ∧ ‖zeroPhi 1 v‖ ≤ 3 * eta E) ∧
    -- (iv)
    (∀ a s' b l' (_ha : 1 ≤ a) (_hb : 1 ≤ b) (_hs : a + s' ≤ dD E) (_hl : b + l' ≤ dD E),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖testT (zeroFactor a b) (heatZ E zeroPhi oneT1 (a + s') t)
            (heatZ E zeroPhi oneT1 (b + l') t)‖ ≤ (lL E ^ 10)⁻¹) := by
  have hD : 20 ≤ dD E := by simp only [dD]; omega
  have hR0 : 0 ≤ rR E := by simp only [rR]; positivity
  have hL0 : 0 ≤ lL E := by simp only [lL]; positivity
  refine ⟨fun u _ _ => by simp [zeroPhi], ?_, ?_, fun s _ _ σ => permT_eq σ _, ?_, ?_, ?_⟩
  · intro u _ _ σ x
    ext p
    simp [zeroPhi, permCod]
  · intro u _ _ m w
    ext κ
    simp [zeroPhi, incl, slotMul]
  · intro s hs1 _
    have hB := one_le_bB hE
    refine ⟨?_, fun hDs => ?_⟩
    · rw [norm_oneT1]
      split_ifs <;> linarith
    · have hs : s ≠ 1 := by omega
      rw [norm_oneT1]
      simp only [hs, ↓reduceIte]
      exact mul_nonneg (by linarith) (Real.rpow_nonneg hR0 _)
  · refine ⟨oneT1 1, ?_, ?_, ?_⟩
    · rw [norm_oneT1]; simp
    · rw [real_inner_self_eq_norm_sq, norm_oneT1]; simp
    · simp only [zeroPhi, _root_.zero_apply, norm_zero, eta]
      positivity
  · intro a s' b l' _ _ _ _ t _
    have : testT (zeroFactor a b) (heatZ E zeroPhi oneT1 (a + s') t)
        (heatZ E zeroPhi oneT1 (b + l') t) = 0 := by
      have hLab : ∀ y, (zeroFactor a b).Lab y = 0 := fun _ => rfl
      ext q
      simp [testT, hLab]
    rw [this, norm_zero]
    positivity

/-- Condition (iii) alone can be met, by `T = 0`, `θ = 0`, `m = 0`. -/
theorem heat_iii (E : ℕ) :
    ∃ θ : ℝ, |θ| ≤ (lL E ^ 10)⁻¹ ∧ ∃ m : ∀ s, EuclideanSpace ℝ ((fun _ => Unit) s),
      ∀ s, 1 ≤ s → s ≤ 2 * dD E →
        ‖m s‖ ≤ bB E ^ 2 + 2 * |θ| * bB E ∧
        coverSum dualAlg (fun s => (0 : VT 1 s)) s + (2 * θ) • (0 : VT 1 s) =
          ContinuousLinearMap.adjoint (zeroPhi s) (tensM (m s) (oneT 1 s)) := by
  refine ⟨0, by simp; positivity, fun _ => 0, fun s _ _ => ⟨by simp; positivity, ?_⟩⟩
  ext κ
  simp [coverSum, coverT, zeroPhi]

end HeatCheck

end CommunicationComplexityChecks.SubpolyRankInterfaces
