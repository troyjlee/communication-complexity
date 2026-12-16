import CommunicationComplexity.Bounds.SubpolyRank.Samples.Klein
import CommunicationComplexity.Bounds.SubpolyRank.Samples.Pins

/-!
# §5.1: a restriction chosen by entropy, and (5.1)

Luo's §5.1 (*A Subpolynomial Bound for the Log-Rank Problem*, Hexagon 2612.02635v1, lines
875–906). For a list `v_y` in the unit ball, pad each vector with one coordinate to a unit vector
`w_y = (v_y, √(1 - ‖v_y‖²))` (`pad`), so that every conditional second moment
`C_q = E_q[w w^T]` (`padMom`) is a density matrix. Among the events `T` of positive mass minimize
`S(C_{p(·|T)}) - ln p(T) / K`, `S` the von Neumann entropy (`ent`, the sum of `-b ln b` over the
eigenvalues). The events form a finite set, so a minimizer exists (no compactness).

## Results

* `exists_regular` (and `entropyRestriction : EntropyRestriction`): the minimizer `S` has
  `p(S) ≥ e^{-K ln(1 + d)}`, `d = dim span{v_y}`, and the conditioned law satisfies (5.1):
  `Regular (p.cond S hS) v K`.
* `regular_of_isMin`: (5.1) for any minimizer. In the eigenbasis `C = U diag(b) U^T` put
  `a_y = -⟨w_y, (log C) w_y⟩ = ∑_l ⟨u_l, w_y⟩² (-ln b_l)` (`crossEnt`). Then
  * `S(C) = E[a_y]`;
  * `klein_package`: for a law `q` supported in the support of `C`'s law there is
    `D = ‖√C_q - √C‖_HS² ≥ 0` with `D ≤ E_q[a_y] - S(C_q)` (Klein's inequality) and
    `E_q[v^T M v] ≤ 2 E[v^T M v] + 2 D` for every `0 ⪯ M ⪯ I`;
  * `a_y ≤ S(C) + 1/K` for every atom (the paper's atom deletion: the left inequality is the
    optimality of `S` against `S \ {y}`, the right one is Gibbs' inequality, and the deduction
    uses `-(1 - p) ln(1 - p) ≤ p`; a sole atom has `a_y = S(C)`);
  * optimality against `B ∩ S` gives `S(C_B) ≥ S(C) - b/K`, so `D ≤ (1 + b)/K`.

## Differences from the paper

The paper works "on the support of `C`" with `log C`. Here `ln b_l` appears only multiplied by
`⟨u_l, w_y⟩²` for atoms `y` of positive mass, which vanishes when `b_l = 0`; the value of
`ln 0` is never used. The minimization runs over all events `T ⊆ Y` of positive mass (sets of
indices, as in the paper), and `K > 0` suffices.
-/

namespace CommunicationComplexity.SubpolyRank.Samples

open Matrix Real CubeRootRank

/-! ### Conditioning twice -/

/-- Conditioning `μ(· | E)` on `F` is conditioning `μ` on `F ∩ E`, as laws. -/
theorem cond_cond_eq {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) {E F : Set Ω}
    (hE : 0 < μ.eventMass E) (hF : 0 < (μ.cond E hE).eventMass F) :
    (μ.cond E hE).cond F hF = μ.cond (F ∩ E) ((μ.eventMass_cond_pos_iff hE F).1 hF) := by
  apply FinDist.ext
  funext ω
  have hFE := (μ.eventMass_cond_pos_iff hE F).1 hF
  rw [FinDist.cond_prob, FinDist.cond_prob, FinDist.eventMass_cond μ hE F]
  by_cases hω : ω ∈ F ∩ E
  · rw [Set.indicator_of_mem hω.1, Set.indicator_of_mem hω, FinDist.cond_prob_of_mem μ hE hω.2]
    field_simp
  · rw [Set.indicator_of_notMem hω]
    by_cases hωF : ω ∈ F
    · rw [Set.indicator_of_mem hωF, FinDist.cond_prob_of_notMem μ hE fun h => hω ⟨hωF, h⟩]
      simp
    · rw [Set.indicator_of_notMem hωF]
      simp

/-! ### Padding -/

section Pad

variable {κ : Type*} [Fintype κ]

/-- The padded vector `w = (x, √(1 - ‖x‖²))`, indexed by `Option κ` (`none` is the new
coordinate). -/
noncomputable def pad (x : κ → ℝ) : Option κ → ℝ := fun o => o.elim (√(1 - x ⬝ᵥ x)) x

theorem pad_none (x : κ → ℝ) : pad x none = √(1 - x ⬝ᵥ x) := rfl

theorem pad_some (x : κ → ℝ) (a : κ) : pad x (some a) = x a := rfl

/-- A padded vector of the unit ball is a unit vector. -/
theorem pad_dotProduct {x : κ → ℝ} (hx : x ⬝ᵥ x ≤ 1) : pad x ⬝ᵥ pad x = 1 := by
  rw [dotProduct, Fintype.sum_option]
  simp only [pad_none, pad_some]
  rw [Real.mul_self_sqrt (by linarith), dotProduct]
  ring

/-- `M ⊕ 0`: `M` on the old coordinates, zero on the padding coordinate. -/
def padM (M : Matrix κ κ ℝ) : Matrix (Option κ) (Option κ) ℝ :=
  Matrix.of fun o o' => o.elim 0 fun a => o'.elim 0 fun b => M a b

theorem quad_padM (M : Matrix κ κ ℝ) (x : Option κ → ℝ) :
    quad (padM M) x = quad M (fun a => x (some a)) := by
  simp [quad, dotProduct, mulVec, Fintype.sum_option, padM]

theorem quad_padM_pad (M : Matrix κ κ ℝ) (x : κ → ℝ) : quad (padM M) (pad x) = quad M x :=
  quad_padM M (pad x)

theorem isContr_padM [DecidableEq κ] {M : Matrix κ κ ℝ} (hM : IsContr M) : IsContr (padM M) := by
  have hsym : (padM M).IsHermitian := by
    ext o o'
    cases o <;> cases o' <;> simp [padM, conjTranspose_apply]
    exact hM.1.1.apply _ _
  have hsym1 : (1 - padM M).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hsym.eq]
  refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x => ?_,
    PosSemidef.of_dotProduct_mulVec_nonneg hsym1 fun x => ?_⟩
  · have := hM.1.dotProduct_mulVec_nonneg (fun a => x (some a))
    rw [star_trivial] at this ⊢
    rw [← quad_def, quad_padM]
    exact this
  · have := hM.2.dotProduct_mulVec_nonneg (fun a => x (some a))
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at this
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, ← quad_def, quad_padM, quad_def]
    have hx : x ⬝ᵥ x = x none * x none + (fun a => x (some a)) ⬝ᵥ (fun a => x (some a)) := by
      rw [dotProduct, Fintype.sum_option, dotProduct]
    rw [hx]
    nlinarith [mul_self_nonneg (x none)]

/-- `ℝ^κ → ℝ^{Option κ}`, `x ↦ (x, 0)`. -/
def embO : (κ → ℝ) →ₗ[ℝ] (Option κ → ℝ) where
  toFun x o := o.elim 0 x
  map_add' x y := by
    funext o
    cases o <;> simp
  map_smul' c x := by
    funext o
    cases o <;> simp

/-- Padding adds at most one dimension to the span. -/
theorem finrank_span_pad_le {Y : Type*} (v : Y → κ → ℝ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun y => pad (v y))) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range v)) + 1 := by
  classical
  set e₀ : Option κ → ℝ := fun o => o.elim 1 fun _ => 0 with he₀
  have hle : Submodule.span ℝ (Set.range fun y => pad (v y)) ≤
      (Submodule.span ℝ (Set.range v)).map embO ⊔ Submodule.span ℝ {e₀} := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    refine Submodule.mem_sup.2 ⟨embO (v y), Submodule.mem_map_of_mem
      (Submodule.subset_span (Set.mem_range_self y)), √(1 - v y ⬝ᵥ v y) • e₀,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₀), ?_⟩
    funext o
    cases o <;> simp [embO, he₀, pad_none, pad_some]
  calc Module.finrank ℝ (Submodule.span ℝ (Set.range fun y => pad (v y)))
      ≤ Module.finrank ℝ ↥((Submodule.span ℝ (Set.range v)).map embO ⊔
          Submodule.span ℝ {e₀}) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ ↥((Submodule.span ℝ (Set.range v)).map embO) +
          Module.finrank ℝ ↥(Submodule.span ℝ {e₀}) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v)) + 1 := by
        refine Nat.add_le_add (Submodule.finrank_map_le _ _) ?_
        calc Module.finrank ℝ ↥(Submodule.span ℝ {e₀}) ≤ ({e₀} : Set _).toFinset.card :=
              finrank_span_le_card _
          _ = 1 := by simp

end Pad

/-! ### Moments of the padded list and their entropy -/

section Event

variable {Y κ : Type*} [Fintype Y] [Fintype κ] [DecidableEq κ]

/-- `C_q = E_q[w_y w_y^T]` for the padded list `w_y = pad (v y)`. -/
noncomputable def padMom (q : FinDist Y) (v : Y → κ → ℝ) : Matrix (Option κ) (Option κ) ℝ :=
  moment q.prob fun y => pad (v y)

omit [DecidableEq κ] in
theorem padMom_isHermitian (q : FinDist Y) (v : Y → κ → ℝ) : (padMom q v).IsHermitian :=
  isHermitian_moment _ _

omit [DecidableEq κ] in
theorem padMom_posSemidef (q : FinDist Y) (v : Y → κ → ℝ) : (padMom q v).PosSemidef :=
  posSemidef_moment q.nonneg _

/-- The von Neumann entropy `S(C_q) = ∑_l -b_l ln b_l` over the eigenvalues `b_l` of `C_q`. -/
noncomputable def ent (q : FinDist Y) (v : Y → κ → ℝ) : ℝ :=
  ∑ l, negMulLog ((padMom_isHermitian q v).eigenvalues l)

theorem ent_def (q : FinDist Y) (v : Y → κ → ℝ) :
    ent q v = ∑ l, negMulLog ((padMom_isHermitian q v).eigenvalues l) := rfl

/-- `a_y = ∑_l ⟨u_l, x⟩² (-ln b_l)` for the eigenbasis `U` (columns `u_l`) and eigenvalues `b`:
the paper's `-⟨w, (log C) w⟩` (the value of `ln 0` never matters where this is used, see
`crossEnt` in `klein_package`). -/
noncomputable def crossEnt {n : Type*} [Fintype n] (U : Matrix n n ℝ) (b : n → ℝ) (x : n → ℝ) :
    ℝ :=
  ∑ l, (Uᵀ *ᵥ x) l ^ 2 * (-log (b l))

theorem eigenvalues_padMom_nonneg (q : FinDist Y) (v : Y → κ → ℝ) (l : Option κ) :
    0 ≤ (padMom_isHermitian q v).eigenvalues l :=
  (padMom_posSemidef q v).eigenvalues_nonneg l

theorem trace_padMom (q : FinDist Y) {v : Y → κ → ℝ} (hv : ∀ y, v y ⬝ᵥ v y ≤ 1) :
    (padMom q v).trace = 1 := by
  have h := trace_mul_moment (1 : Matrix (Option κ) (Option κ) ℝ) q.prob fun y => pad (v y)
  rw [Matrix.one_mul] at h
  rw [padMom, h]
  simp only [one_mulVec, pad_dotProduct (hv _), mul_one]
  exact q.sum_eq_one

theorem sum_eigenvalues_padMom (q : FinDist Y) {v : Y → κ → ℝ} (hv : ∀ y, v y ⬝ᵥ v y ≤ 1) :
    ∑ l, (padMom_isHermitian q v).eigenvalues l = 1 := by
  obtain ⟨U, hU1, -, hC⟩ := exists_orthogonal_diag (padMom_isHermitian q v)
  rw [← trace_conjDiag hU1, ← hC, trace_padMom q hv]

theorem eigenvalues_padMom_le_one (q : FinDist Y) {v : Y → κ → ℝ} (hv : ∀ y, v y ⬝ᵥ v y ≤ 1)
    (l : Option κ) : (padMom_isHermitian q v).eigenvalues l ≤ 1 := by
  rw [← sum_eigenvalues_padMom q hv]
  exact Finset.single_le_sum (fun k _ => eigenvalues_padMom_nonneg q v k) (Finset.mem_univ l)

theorem ent_nonneg (q : FinDist Y) {v : Y → κ → ℝ} (hv : ∀ y, v y ⬝ᵥ v y ≤ 1) : 0 ≤ ent q v :=
  Finset.sum_nonneg fun l _ =>
    negMulLog_nonneg (eigenvalues_padMom_nonneg q v l) (eigenvalues_padMom_le_one q hv l)

/-- `S(C_q) ≤ ln(1 + dim span{v_y})`: the entropy is at most the log of the rank, and the padded
vectors span at most one more dimension. -/
theorem ent_le_log (q : FinDist Y) {v : Y → κ → ℝ} (hv : ∀ y, v y ⬝ᵥ v y ≤ 1) :
    ent q v ≤ log (1 + (Module.finrank ℝ (Submodule.span ℝ (Set.range v)) : ℝ)) := by
  have h1 := sum_negMulLog_le_log_rank (padMom_isHermitian q v) (eigenvalues_padMom_nonneg q v)
    (sum_eigenvalues_padMom q hv)
  have hrank : (padMom q v).rank ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v)) + 1 :=
    (rank_moment_le _ _).trans (finrank_span_pad_le v)
  have hpos : 0 < (padMom q v).rank := by
    rw [(padMom_isHermitian q v).rank_eq_card_non_zero_eigs, Fintype.card_pos_iff]
    by_contra h
    rw [not_nonempty_iff] at h
    have : ∑ l, (padMom_isHermitian q v).eigenvalues l = 0 :=
      Finset.sum_eq_zero fun l _ => by
        by_contra hl
        exact h.false ⟨l, hl⟩
    rw [sum_eigenvalues_padMom q hv] at this
    exact one_ne_zero this
  refine h1.trans (log_le_log (by exact_mod_cast hpos) ?_)
  have : ((padMom q v).rank : ℝ) ≤ (Module.finrank ℝ (Submodule.span ℝ (Set.range v)) + 1 : ℕ) := by
    exact_mod_cast hrank
  push_cast at this
  linarith

omit [DecidableEq κ] in
/-- The diagonal of `U^T C_q U` in coordinates: `(U^T C_q U)_{ll} = E_q[⟨u_l, w_y⟩²]`. -/
theorem conj_padMom_apply (q : FinDist Y) (v : Y → κ → ℝ) (U : Matrix (Option κ) (Option κ) ℝ)
    (l : Option κ) :
    (Uᵀ * padMom q v * U) l l = ∑ y, q.prob y * (Uᵀ *ᵥ pad (v y)) l ^ 2 := by
  have h := mul_moment_mul_transpose Uᵀ q.prob fun y => pad (v y)
  rw [transpose_transpose] at h
  rw [padMom, h, moment_apply_self]

/-- **Klein's inequality, packaged for §5.1.** Let `C = U diag(b) U^T` be the second moment of
the padded list under `q₀`, and `q` a law supported in the support of `q₀`. Then some `D`
(in the proof, `‖√C_q - √C‖_HS²`) satisfies `0 ≤ D ≤ E_q[a_y] - S(C_q)` with
`a_y = crossEnt U b (w_y)`, and `E_q[v^T M v] ≤ 2 E_{q₀}[v^T M v] + 2 D` for every
`0 ⪯ M ⪯ I`. -/
theorem klein_package (q₀ q : FinDist Y) {v : Y → κ → ℝ} (hv : ∀ y, v y ⬝ᵥ v y ≤ 1)
    {U : Matrix (Option κ) (Option κ) ℝ} (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hC : padMom q₀ v = U * diagonal (padMom_isHermitian q₀ v).eigenvalues * Uᵀ)
    (hsupp : ∀ y, 0 < q.prob y → 0 < q₀.prob y) :
    ∃ D : ℝ, 0 ≤ D ∧
      D ≤ ∑ y, q.prob y * crossEnt U (padMom_isHermitian q₀ v).eigenvalues (pad (v y)) -
        ent q v ∧
      ∀ M : Matrix κ κ ℝ, IsContr M →
        ∑ y, q.prob y * quad M (v y) ≤ 2 * ∑ y, q₀.prob y * quad M (v y) + 2 * D := by
  set b := (padMom_isHermitian q₀ v).eigenvalues with hb
  obtain ⟨V, hV1, hV2, hCq⟩ := exists_orthogonal_diag (padMom_isHermitian q v)
  set a := (padMom_isHermitian q v).eigenvalues with ha
  have hb0 : ∀ l, 0 ≤ b l := eigenvalues_padMom_nonneg q₀ v
  have ha0 : ∀ k, 0 ≤ a k := eigenvalues_padMom_nonneg q v
  set X := V * diagonal (fun k => √(a k)) * Vᵀ with hX
  set Yr := U * diagonal (fun l => √(b l)) * Uᵀ with hYr
  set W := Vᵀ * U with hW
  have hXX : X * X = padMom q v := by
    have e : (fun k => √(a k) * √(a k)) = a := funext fun k => Real.mul_self_sqrt (ha0 k)
    rw [hX, conjDiag_mul hV1, e, hCq]
  have hYY : Yr * Yr = padMom q₀ v := by
    have e : (fun l => √(b l) * √(b l)) = b := funext fun l => Real.mul_self_sqrt (hb0 l)
    rw [hYr, conjDiag_mul hU1, e, hC]
  have hD := trace_sub_conjDiag_sq hU1 hU2 hV1 hV2 (fun k => √(a k)) (fun l => √(b l))
  refine ⟨((X - Yr) * (X - Yr)).trace, ?_, ?_, fun M hM => ?_⟩
  · rw [hD]
    exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · -- Klein's inequality in the two eigenbases
    have hW1 : Wᵀ * W = 1 := by
      rw [hW, transpose_mul, transpose_transpose]
      calc Uᵀ * V * (Vᵀ * U) = Uᵀ * (V * Vᵀ) * U := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hV2, Matrix.mul_one, hU1]
    have hW2 : W * Wᵀ = 1 := by
      rw [hW, transpose_mul, transpose_transpose]
      calc Vᵀ * U * (Uᵀ * V) = Vᵀ * (U * Uᵀ) * V := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU2, Matrix.mul_one, hV1]
    -- the column sums `∑_k W_{kl}² a_k = E_q[⟨u_l, w⟩²]`
    have hcol : ∀ l, ∑ k, W k l ^ 2 * a k = ∑ y, q.prob y * (Uᵀ *ᵥ pad (v y)) l ^ 2 := by
      intro l
      rw [← conj_padMom_apply, hCq]
      have : Uᵀ * (V * diagonal a * Vᵀ) * U = Wᵀ * diagonal a * W := by
        rw [hW, transpose_mul, transpose_transpose]
        simp only [Matrix.mul_assoc]
      rw [this, mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_diagonal, transpose_apply]
      ring
    -- `b_l = E_{q₀}[⟨u_l, w⟩²]`
    have hbl : ∀ l, b l = ∑ y, q₀.prob y * (Uᵀ *ᵥ pad (v y)) l ^ 2 := by
      intro l
      rw [← conj_padMom_apply, transpose_mul_mul_eq_diagonal hU1 hC, diagonal_apply_eq]
    have hsupp' : ∀ l, b l = 0 → ∀ k, a k * W k l ^ 2 = 0 := by
      intro l hl
      have hzero : ∑ k, W k l ^ 2 * a k = 0 := by
        rw [hcol]
        refine Finset.sum_eq_zero fun y _ => ?_
        rcases (q.nonneg y).eq_or_lt with h | h
        · rw [← h, zero_mul]
        · have h0 := hsupp y h
          have hterm : q₀.prob y * (Uᵀ *ᵥ pad (v y)) l ^ 2 = 0 := by
            rw [hbl] at hl
            exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
              mul_nonneg (q₀.nonneg y) (sq_nonneg _)).1 hl y (Finset.mem_univ y)
          have : (Uᵀ *ᵥ pad (v y)) l ^ 2 = 0 := by
            rcases mul_eq_zero.1 hterm with h' | h'
            · exact absurd h' h0.ne'
            · exact h'
          rw [this, mul_zero]
      intro k
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (sq_nonneg (W k l)) (ha0 k)).1 hzero k (Finset.mem_univ k)
      rw [mul_comm]
      exact this
    have hK := klein_coords hW1 hW2 ha0 hb0 (sum_eigenvalues_padMom q hv)
      (sum_eigenvalues_padMom q₀ hv) hsupp'
    rw [hD]
    refine hK.trans (le_of_eq ?_)
    rw [ent_def]
    congr 1
    simp only [hcol, crossEnt, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · -- the squared triangle inequality
    have hXt : Xᵀ = X := conjDiag_transpose _ _
    have hYt : Yrᵀ = Yr := conjDiag_transpose _ _
    have hM' := isContr_padM hM
    have h := trace_mul_sq_le_two hM'.1 hM'.2 hXt hYt
    rw [hXX, hYY, padMom, padMom, trace_mul_moment, trace_mul_moment] at h
    simp only [← quad_def, quad_padM_pad] at h
    exact h

end Event

/-! ### The minimizer -/

section Minimizer

variable {Y κ : Type*} [Fintype Y] [Fintype κ] [DecidableEq κ]

/-- **(5.1) for a minimizer.** If `S` minimizes `S(C_{p(·|T)}) - ln p(T) / K` over the events of
positive mass, then the conditioned law `p(·|S)` satisfies (5.1) at `K`. -/
theorem regular_of_isMin (p : FinDist Y) {v : Y → κ → ℝ} (hv : ∀ y, v y ⬝ᵥ v y ≤ 1) {K : ℝ}
    (hK : 0 < K) {S : Set Y} (hS : 0 < p.eventMass S)
    (hmin : ∀ (T : Set Y) (hT : 0 < p.eventMass T),
      ent (p.cond S hS) v - log (p.eventMass S) / K ≤
        ent (p.cond T hT) v - log (p.eventMass T) / K) :
    Regular (p.cond S hS) v K := by
  classical
  set q₀ := p.cond S hS with hq₀
  obtain ⟨U, hU1, hU2, hC⟩ := exists_orthogonal_diag (padMom_isHermitian q₀ v)
  set b := (padMom_isHermitian q₀ v).eigenvalues with hb
  set a : Y → ℝ := fun y => crossEnt U b (pad (v y)) with ha
  set E := ent q₀ v with hE
  -- `b_l = E_{q₀}[⟨u_l, w⟩²]`, hence `S(C) = E_{q₀}[a_y]`
  have hbl : ∀ l, b l = ∑ y, q₀.prob y * (Uᵀ *ᵥ pad (v y)) l ^ 2 := by
    intro l
    rw [← conj_padMom_apply, transpose_mul_mul_eq_diagonal hU1 hC, diagonal_apply_eq]
  have hEa : E = ∑ y, q₀.prob y * a y := by
    rw [hE, ent_def]
    simp only [ha, crossEnt, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [negMulLog]
    calc -b l * log (b l) =
        (∑ y, q₀.prob y * (Uᵀ *ᵥ pad (v y)) l ^ 2) * -log (b l) := by rw [← hbl l]; ring
      _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
  -- optimality against a further event `B`
  have hopt : ∀ (B : Set Y) (hB : 0 < q₀.eventMass B),
      E + log (q₀.eventMass B) / K ≤ ent (q₀.cond B hB) v := by
    intro B hB
    have hBS := (p.eventMass_cond_pos_iff hS B).1 hB
    have h1 := hmin (B ∩ S) hBS
    have heq : q₀.cond B hB = p.cond (B ∩ S) hBS := cond_cond_eq p hS hB
    rw [heq]
    have hmass : p.eventMass (B ∩ S) = q₀.eventMass B * p.eventMass S :=
      (p.eventMass_cond_mul hS B).symm
    rw [hmass, log_mul hB.ne' hS.ne'] at h1
    have : (log (q₀.eventMass B) + log (p.eventMass S)) / K =
        log (q₀.eventMass B) / K + log (p.eventMass S) / K := add_div _ _ _
    rw [this] at h1
    rw [hE]
    linarith
  -- laws obtained by conditioning `q₀` are supported in its support
  have hsuppB : ∀ (B : Set Y) (hB : 0 < q₀.eventMass B) y, 0 < (q₀.cond B hB).prob y →
      0 < q₀.prob y := by
    intro B hB y hy
    by_contra h
    have h0 : q₀.prob y = 0 := le_antisymm (not_lt.1 h) (q₀.nonneg y)
    rw [FinDist.cond_prob, Set.indicator_apply] at hy
    split_ifs at hy
    · rw [h0, zero_div] at hy
      exact lt_irrefl 0 hy
    · rw [zero_div] at hy
      exact lt_irrefl 0 hy
  -- the atom bound `a_y ≤ S(C) + 1/K`
  have hatom : ∀ y₀, 0 < q₀.prob y₀ → a y₀ ≤ E + 1 / K := by
    intro y₀ hy₀
    obtain ⟨P, hP⟩ : ∃ P, q₀.prob y₀ = P := ⟨_, rfl⟩
    rw [hP] at hy₀
    have hPle : P ≤ 1 := hP ▸ q₀.prob_le_one y₀
    rcases hPle.eq_or_lt with h1 | h1
    · -- a sole atom
      have hrest : ∀ y ∈ Finset.univ.erase y₀, q₀.prob y = 0 := by
        have hsum := q₀.sum_eq_one
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₀), hP, h1] at hsum
        have h0 : ∑ y ∈ Finset.univ.erase y₀, q₀.prob y = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => q₀.nonneg y).1 h0
      have : E = a y₀ := by
        rw [hEa, ← Finset.add_sum_erase _ _ (Finset.mem_univ y₀),
          Finset.sum_eq_zero fun y hy => by rw [hrest y hy, zero_mul], add_zero, hP, h1, one_mul]
      rw [this]
      have : 0 < 1 / K := by positivity
      linarith
    · -- delete the atom
      have hne : (1 : ℝ) - P ≠ 0 := (by linarith : (0 : ℝ) < 1 - P).ne'
      set B : Set Y := {y₀}ᶜ with hBdef
      have hmassB : q₀.eventMass B = 1 - P := by
        rw [hBdef, FinDist.eventMass_compl, ← Finset.coe_singleton, FinDist.eventMass_coe_finset,
          Finset.sum_singleton, hP]
      have hB : 0 < q₀.eventMass B := by rw [hmassB]; linarith
      set q := q₀.cond B hB with hq
      obtain ⟨D, hD0, hDle, -⟩ := klein_package q₀ q hv hU1 hU2 hC (hsuppB B hB)
      set A := ∑ y, q.prob y * a y with hA
      have hgibbs : ent q v ≤ A := by linarith
      have hopt' := hopt B hB
      rw [hmassB] at hopt'
      -- `S(C) = (1 - P) E_q[a] + P a_{y₀}`
      have hdec : E = (1 - P) * A + P * a y₀ := by
        rw [hEa, hA, Finset.mul_sum]
        have : ∀ y, q₀.prob y * a y = (1 - P) * (q.prob y * a y) +
            if y = y₀ then P * a y₀ else 0 := by
          intro y
          by_cases hy : y = y₀
          · rw [hy]
            have hq0 : q.prob y₀ = 0 := by
              rw [hq]
              exact FinDist.cond_prob_of_notMem _ _ (by simp [hBdef])
            simp [hq0, hP]
          · have hq1 : q.prob y = q₀.prob y / (1 - P) := by
              rw [hq, FinDist.cond_prob_of_mem _ _ (by simpa [hBdef] using hy), hmassB]
            simp only [hq1, hy, ite_false]
            field_simp
            ring
        simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hlogle := neg_one_sub_mul_log_le h1
      have hPA : (1 - P) * (E + log (1 - P) / K) ≤ (1 - P) * A :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hkey : P * a y₀ ≤ P * (E + 1 / K) := by
        have e2 : -((1 - P) * log (1 - P)) / K ≤ P / K :=
          div_le_div_of_nonneg_right hlogle hK.le
        have e3 : -((1 - P) * log (1 - P)) / K = -(((1 - P) * log (1 - P)) / K) := by ring
        have h5 : (1 - P) * (E + log (1 - P) / K) =
            (1 - P) * E + ((1 - P) * log (1 - P)) / K := by ring
        have hdec' : P * a y₀ = E - (1 - P) * A := by linarith [hdec]
        have h7 : E - (1 - P) * E = P * E := by ring
        have h8 : P * (E + 1 / K) = P * E + P / K := by ring
        rw [h5] at hPA
        linarith
      exact le_of_mul_le_mul_left hkey hy₀
  -- (5.1)
  intro B hB M hM
  obtain ⟨D, -, hDle, hquad⟩ := klein_package q₀ (q₀.cond B hB) hv hU1 hU2 hC (hsuppB B hB)
  have hcross : ∑ y, (q₀.cond B hB).prob y * a y ≤ E + 1 / K := by
    calc ∑ y, (q₀.cond B hB).prob y * a y ≤ ∑ y, (q₀.cond B hB).prob y * (E + 1 / K) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rcases ((q₀.cond B hB).nonneg y).eq_or_lt with h | h
          · rw [← h, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hatom y (hsuppB B hB y h)) h.le
      _ = E + 1 / K := by rw [← Finset.sum_mul, (q₀.cond B hB).sum_eq_one, one_mul]
  have hopt' := hopt B hB
  have hD : D ≤ (1 - log (q₀.eventMass B)) / K := by
    have : (1 - log (q₀.eventMass B)) / K = 1 / K - log (q₀.eventMass B) / K := sub_div _ _ _
    rw [this]
    linarith
  have := hquad M hM
  have e : 2 * ((1 - log (q₀.eventMass B)) / K) = 2 * (1 - log (q₀.eventMass B)) / K :=
    (mul_div_assoc _ _ _).symm
  linarith

/-- **§5.1, the entropy restriction.** For a list `v` in the unit ball and `K > 0`, some event
`S` has `p(S) ≥ e^{-K ln(1 + d)}`, `d = dim span{v_y}`, and the conditioned law satisfies (5.1)
at `K`. The event is a minimizer of `S(C_{p(·|T)}) - ln p(T) / K`. -/
theorem exists_regular (p : FinDist Y) {v : Y → κ → ℝ} (hv : ∀ y, v y ⬝ᵥ v y ≤ 1) {K : ℝ}
    (hK : 0 < K) :
    ∃ (S : Set Y) (hS : 0 < p.eventMass S),
      Real.exp (-(K * Real.log (1 + (Module.finrank ℝ (Submodule.span ℝ (Set.range v)) : ℝ)))) ≤
        p.eventMass S ∧
      Regular (p.cond S hS) v K := by
  classical
  let Φ : {T : Set Y // 0 < p.eventMass T} → ℝ := fun T =>
    ent (p.cond T.1 T.2) v - log (p.eventMass T.1) / K
  have huniv : 0 < p.eventMass Set.univ := by
    rw [FinDist.eventMass_univ]
    exact one_pos
  obtain ⟨⟨S, hS⟩, -, hSmin⟩ :=
    Finset.univ.exists_min_image Φ ⟨⟨Set.univ, huniv⟩, Finset.mem_univ _⟩
  refine ⟨S, hS, ?_, regular_of_isMin p hv hK hS fun T hT => hSmin ⟨T, hT⟩ (Finset.mem_univ _)⟩
  have h1 := hSmin ⟨Set.univ, huniv⟩ (Finset.mem_univ _)
  have h2 := ent_le_log (p.cond Set.univ huniv) hv
  have h3 := ent_nonneg (p.cond S hS) hv
  simp only [Φ, FinDist.eventMass_univ, Real.log_one, zero_div, sub_zero] at h1
  set d := (Module.finrank ℝ (Submodule.span ℝ (Set.range v)) : ℝ)
  have h4 : -(K * log (1 + d)) ≤ log (p.eventMass S) := by
    have h5 : -log (p.eventMass S) / K ≤ log (1 + d) := by
      have : -log (p.eventMass S) / K = -(log (p.eventMass S) / K) := neg_div _ _
      linarith
    rw [div_le_iff₀ hK] at h5
    linarith
  calc Real.exp (-(K * log (1 + d))) ≤ Real.exp (log (p.eventMass S)) := Real.exp_le_exp.2 h4
    _ = p.eventMass S := Real.exp_log hS

/-- **§5.1, the entropy restriction**, as pinned. -/
theorem entropyRestriction : EntropyRestriction :=
  fun _ _ p _ _ _ _ hv _ hK => exists_regular p hv hK

end Minimizer

end CommunicationComplexity.SubpolyRank.Samples
