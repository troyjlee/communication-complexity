import CommunicationComplexity.Bounds.CubeRootRank.JointObservation
import CommunicationComplexity.Bounds.CubeRootRank.OverlapScale

/-!
# The posterior covariance, the trace bound and the choice of one posterior

The middle part of the terminal stage of Song–Zhang's lemma "From local predictions to a
rectangle" (Lemma 3.11, analytic milestone 6 of `docs/plans/CUBE_ROOT_RANK_PLAN.md`): the
averaged posterior covariance `C_* = E[Cov(v_Y ∣ Z)]` of the joint observation, the paper's
trace bound `tr[D C_*] ≤ d + 1` (Eq. (posterior trace bound)), the row bound
`s_i^* C_* s_i ≤ ‖U^T s_i‖² tr[D C_*]` (the paper's `‖U s_i‖` for its symmetric
`U = D^{-1/2}`), and the choice of a single posterior `ρ` with
`KL(ρ ‖ μ_Y) ≤ 4 I(Y; Z) + 1` and small averaged sign error.

## Setting

As in `Prediction.lean` and `JointObservation.lean`: finite types, joint weights
`π : Y → Z → ℝ`, `V : Y → ι → ℝ` are the vectors `v_y ∈ ℝ^d` (`d = |ι|`), `S : Matrix X ι ℝ`
has the vectors `s_i` as rows, and `S_iy = s_i ⬝ v_y`.

* `posteriorMean π V z = E[v_Y ∣ Z = z]` and
  `posteriorCov π V = ∑_z ∑_y π(y,z) (v_y - E[v ∣ z]) (v_y - E[v ∣ z])^T`, the paper's
  `E[Cov(v_Y ∣ Z)]`. For `z` of zero mass the mean is `0⁻¹ • 0 = 0`; with nonnegative weights
  all `π(y, z)` then vanish and `z` contributes nothing (no statement depends on that value).
* `posteriorLaw π z y = π(y,z) / Pr[Z = z]`, the posterior `p_{Y ∣ Z = z}`; it is used only for
  `z` of positive mass.
* `termMisMass ρ f σ = ρ{y : f(y) ≠ σ}` and `termSignErr ρ f = min_{σ = ±1} ρ{f ≠ σ}`, the
  paper's `e_i(ρ)` for `f = S_i`.

## Results

* `condVar_dotProduct_eq`: `u^T C_* u = E[Var(⟨u, v_Y⟩ ∣ Z)]`;
  `trace_mul_posteriorCov_mul_transpose`: `tr[M C_* M^T] = ∑_r E[Var((M v_Y)_r ∣ Z)]`
  (`= ‖M C_*^{1/2}‖_HS²`).
* `trace_posteriorCov_le`: `E[v v^T] = I` gives `tr C_* ≤ d` (the trace form of `C_* ⪯ I`).
* `trace_mul_posteriorCov_jointObs_le`: the joint observation refines each observation,
  `tr[M C_* M^T] ≤ tr[M C_x M^T]` (the trace form of `C_* ⪯ C_x`).
* `dotProduct_posteriorCov_le`: `s^T C_* s ≤ ‖U^T s‖² tr[D C_*]` whenever `U^T D U = I` and
  `D` is symmetric.
* `trace_termD_mul_posteriorCov_jointObs_le`: **the trace bound** `tr[D C_*] ≤ d + 1` for
  `D = I + c ∑_k J_k^T J_k`, `c ≥ 0`, when `c ∑_k tr[J_k C_k J_k^T] ≤ 1`;
  `dotProduct_posteriorCov_jointObs_le`: then `s^T C_* s ≤ r² (d + 1)` whenever
  `U^T D U = I` and `‖U^T s‖ ≤ r` (`r = 1/(16d)` gives the paper's `(d+1)/(16d)²`);
  `Terminal.inv_sq_scaleLam_mul_le` checks this numeric condition for `c = λ_L^{-2}` and
  `tr[J_k C_k J_k^T] ≤ 16 d n^{-10}` when `2^30 m d^9 ≤ n^10`.
* `sum_mul_klSum_posteriorLaw`: `E_Z[KL(p_{Y∣Z} ‖ μ_Y)] = I(Y; Z)`; `mutualInfo_nonneg_of`.
* `sum_mul_termSignErr_le_condVar`: `E_Z[e(p_{Y∣Z})] ≤ E[Var(f(Y) ∣ Z)]` for `±1`-valued `f`.
* `exists_posterior_good`: **one posterior** `ρ = p_{Y ∣ Z = z}` (`Pr[Z = z] > 0`) with
  `KL(ρ ‖ μ_Y) ≤ 4 I(Y; Z) + 1` and `∑_{i ∈ G} μ_X(i) e_i(ρ) ≤ 4 B`, whenever
  `∑_{i ∈ G} μ_X(i) E[Var(S_i ∣ Z)] ≤ B`.

## Differences from the paper

* `C_* ⪯ I` and `C_* ⪯ C_x` are used only through traces against `I` and against
  `J_x^T J_x`; they are proved in that form (`trace_posteriorCov_le`,
  `trace_mul_posteriorCov_jointObs_le`). The paper's `‖J C^{1/2}‖_HS²` is `tr[J C J^T]`.
* The bound `s^T C_* s ≤ ‖U^T s‖² tr[D C_*]` is proved for any square `U` with `U^T D U = I`
  (for the paper's symmetric `U = D^{-1/2}`, `‖U^T s‖ = ‖U s‖`; for a nonsymmetric `U` the
  norm `‖U s‖` would be wrong), by Cauchy–Schwarz
  in the sum defining `C_*`, not through the largest eigenvalue of `D^{1/2} C_* D^{1/2}`.
* "`n` sufficiently large" in the last step of Eq. (posterior trace bound) is the explicit
  hypothesis `2^30 m d^9 ≤ n^10` (`Terminal.inv_sq_scaleLam_mul_le`); the paper derives it
  from `m = O(log³ n)` and `d ≤ n + 1`.
* `E_Z[e_i(p_{Y∣Z})] ≤ s_i^* C_* s_i` is proved as `E_Z[e(p_{Y∣Z})] ≤ E[Var(f(Y) ∣ Z)]` for any
  `±1`-valued `f`; `condVar_dotProduct_eq` identifies the right side with `s_i^T C_* s_i` for
  `f = S_i`.
* Markov's inequality applied twice is replaced by one averaging argument on
  `KL/(4I + 1) + err/(4B)`, whose mean is at most `1/2`
  (`Terminal.exists_pos_le_of_sum_mul_le`; when `B = 0` the error vanishes on the support and
  only the relative entropy is averaged). This gives the paper's two bounds.
* The averaged error bound is stated with unnormalized row weights `μ_X` on `G` and any upper
  bound `B` (for `μ_X^G` the paper's `(d+1)/(16d)²` corresponds to
  `B = μ_X(G) (d+1)/(16d)²`).

## Not proved

Nothing of this step is missing.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix

namespace Terminal

variable {ι : Type*} [Fintype ι]

/-- `(e e^T) w = (e ⬝ w) e`. -/
theorem vecMulVec_self_mulVec (e w : ι → ℝ) : vecMulVec e e *ᵥ w = (e ⬝ᵥ w) • e := by
  ext k
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- `(M C M^T)_{rr} = M_r ⬝ C M_r`. -/
theorem mul_mul_transpose_apply_self {R : Type*} (M : Matrix R ι ℝ) (C : Matrix ι ι ℝ) (r : R) :
    (M * C * Mᵀ) r r = M r ⬝ᵥ (C *ᵥ M r) := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

end Terminal

/-! ### The averaged posterior covariance -/

section Covariance

variable {Y Z ι : Type*} [Fintype Y] [Fintype Z] [Fintype ι]

/-- The posterior mean `E[v_Y ∣ Z = z] = Pr[Z = z]⁻¹ ∑_y π(y,z) v_y` (only meaningful when
`Pr[Z = z] > 0`; otherwise it is `0`, and nonnegative weights at `z` all vanish). -/
noncomputable def posteriorMean (π : Y → Z → ℝ) (V : Y → ι → ℝ) (z : Z) : ι → ℝ :=
  (∑ y, π y z)⁻¹ • ∑ y, π y z • V y

/-- **The averaged posterior covariance** `C_* = E[Cov(v_Y ∣ Z)]
= ∑_z ∑_y π(y,z) (v_y - E[v ∣ z]) (v_y - E[v ∣ z])^T`. -/
noncomputable def posteriorCov (π : Y → Z → ℝ) (V : Y → ι → ℝ) : Matrix ι ι ℝ :=
  ∑ z, ∑ y, π y z • vecMulVec (V y - posteriorMean π V z) (V y - posteriorMean π V z)

/-- The bilinear form of the averaged posterior covariance. -/
theorem dotProduct_posteriorCov_mulVec (π : Y → Z → ℝ) (V : Y → ι → ℝ) (u w : ι → ℝ) :
    u ⬝ᵥ posteriorCov π V *ᵥ w = ∑ z, ∑ y, π y z *
      ((u ⬝ᵥ (V y - posteriorMean π V z)) * (w ⬝ᵥ (V y - posteriorMean π V z))) := by
  simp only [posteriorCov, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul,
    Terminal.vecMulVec_self_mulVec, smul_eq_mul]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  rw [dotProduct_comm (V y - posteriorMean π V z) w]
  ring

/-- **The quadratic form of `C_*`** is the averaged conditional variance of the linear test:
`u^T C_* u = E[Var(⟨u, v_Y⟩ ∣ Z)]`. -/
theorem condVar_dotProduct_eq (π : Y → Z → ℝ) (V : Y → ι → ℝ) (u : ι → ℝ) :
    condVar π (fun y => u ⬝ᵥ V y) = u ⬝ᵥ posteriorCov π V *ᵥ u := by
  rw [dotProduct_posteriorCov_mulVec, condVar]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  have h : (∑ y', π y' z * (u ⬝ᵥ V y')) / ∑ y', π y' z = u ⬝ᵥ posteriorMean π V z := by
    simp only [posteriorMean, dotProduct_smul, dotProduct_sum, smul_eq_mul]
    rw [div_eq_inv_mul]
  rw [h, dotProduct_sub, sq]

/-- **`tr[M C_* M^T] = ∑_r E[Var((M v_Y)_r ∣ Z)]`**; this is `‖M C_*^{1/2}‖_HS²`. -/
theorem trace_mul_posteriorCov_mul_transpose {R : Type*} [Fintype R] (π : Y → Z → ℝ)
    (V : Y → ι → ℝ) (M : Matrix R ι ℝ) :
    (M * posteriorCov π V * Mᵀ).trace = ∑ r, condVar π (fun y => (M *ᵥ V y) r) := by
  simp only [Matrix.trace, Matrix.diag, Terminal.mul_mul_transpose_apply_self]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← condVar_dotProduct_eq]
  rfl

/-- The same trace as a sum over the joint law. -/
theorem trace_mul_posteriorCov_mul_transpose_eq_sum {R : Type*} [Fintype R] (π : Y → Z → ℝ)
    (V : Y → ι → ℝ) (M : Matrix R ι ℝ) :
    (M * posteriorCov π V * Mᵀ).trace = ∑ z, ∑ y, π y z *
      ((M *ᵥ (V y - posteriorMean π V z)) ⬝ᵥ (M *ᵥ (V y - posteriorMean π V z))) := by
  simp only [Matrix.trace, Matrix.diag, Terminal.mul_mul_transpose_apply_self,
    dotProduct_posteriorCov_mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum]
  rfl

/-- The second moment bounds the conditional variance: `E[Var(f(Y) ∣ Z)] ≤ E[f(Y)²]`. -/
theorem condVar_le_sum_sq {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z) {μ : Y → ℝ}
    (hμ : ∀ y, ∑ z, π y z = μ y) (f : Y → ℝ) : condVar π f ≤ ∑ y, μ y * f y ^ 2 := by
  refine (condVar_le hπ f fun _ => 0).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hμ y, Finset.sum_mul]
  simp

/-- **`C_* ⪯ I` in trace form.** If `E[v v^T] = I` then `tr C_* ≤ d`. -/
theorem trace_posteriorCov_le [DecidableEq ι] {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z)
    {μ : Y → ℝ} (hμ : ∀ y, ∑ z, π y z = μ y) {V : Y → ι → ℝ} (hV : moment μ V = 1) :
    (posteriorCov π V).trace ≤ Fintype.card ι := by
  have h1 : (posteriorCov π V).trace = ((1 : Matrix ι ι ℝ) * posteriorCov π V * 1ᵀ).trace := by
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [h1, trace_mul_posteriorCov_mul_transpose]
  simp only [one_mulVec]
  calc ∑ r, condVar π (fun y => V y r) ≤ ∑ r : ι, ∑ y, μ y * V y r ^ 2 :=
        Finset.sum_le_sum fun r _ => condVar_le_sum_sq hπ hμ _
    _ = ∑ _r : ι, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have h := congrFun (congrFun hV r) r
        simp only [moment, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
          one_apply_eq] at h
        rw [← h]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = Fintype.card ι := by simp

/-- **`s^T C_* s ≤ ‖U^T s‖² tr[D C_*]`** for every square `U` with `U^T D U = I` and symmetric
`D` (the paper's `U = D^{-1/2}`). -/
theorem dotProduct_posteriorCov_le [DecidableEq ι] {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z)
    (V : Y → ι → ℝ) {D U : Matrix ι ι ℝ} (hD : Dᵀ = D) (hUD : Uᵀ * D * U = 1) (s : ι → ℝ) :
    s ⬝ᵥ posteriorCov π V *ᵥ s ≤ ((Uᵀ *ᵥ s) ⬝ᵥ (Uᵀ *ᵥ s)) * (D * posteriorCov π V).trace := by
  set A := Uᵀ * D with hA
  set w := Uᵀ *ᵥ s with hw
  have hAU : A * U = 1 := by rw [hA, hUD]
  have hUA : U * A = 1 := mul_eq_one_comm.1 hAU
  have hAtA : Aᵀ * A = D := by
    rw [hA, transpose_mul, transpose_transpose, hD, Matrix.mul_assoc, ← hA, hUA,
      Matrix.mul_one]
  have hs : Aᵀ *ᵥ w = s := by
    rw [hw, mulVec_mulVec, ← transpose_mul, hUA, transpose_one, one_mulVec]
  have htr : (D * posteriorCov π V).trace = (A * posteriorCov π V * Aᵀ).trace := by
    rw [← hAtA, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [htr, trace_mul_posteriorCov_mul_transpose_eq_sum, dotProduct_posteriorCov_mulVec,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  set e := V y - posteriorMean π V z
  have h1 : s ⬝ᵥ e = w ⬝ᵥ (A *ᵥ e) := by
    rw [← hs, mulVec_transpose, dotProduct_mulVec]
  have h2 : (w ⬝ᵥ (A *ᵥ e)) * (w ⬝ᵥ (A *ᵥ e)) ≤ (w ⬝ᵥ w) * ((A *ᵥ e) ⬝ᵥ (A *ᵥ e)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (A *ᵥ e)
    simp only [dotProduct, ← sq]
    exact h
  rw [h1]
  calc π y z * ((w ⬝ᵥ (A *ᵥ e)) * (w ⬝ᵥ (A *ᵥ e)))
      ≤ π y z * ((w ⬝ᵥ w) * ((A *ᵥ e) ⬝ᵥ (A *ᵥ e))) := mul_le_mul_of_nonneg_left h2 (hπ y z)
    _ = (w ⬝ᵥ w) * (π y z * ((A *ᵥ e) ⬝ᵥ (A *ᵥ e))) := by ring

end Covariance

/-! ### The joint observation: refinement and the trace bound -/

section JointTrace

variable {Y ι R K : Type*} [Fintype Y] [Fintype ι] [Fintype R] [Fintype K] [DecidableEq K]
  {Z : K → Type*} [∀ k, Fintype (Z k)]

/-- **`C_* ⪯ C_k` in trace form**: `tr[M C_* M^T] ≤ tr[M C_k M^T]` for the joint observation
and each of its observations. -/
theorem trace_mul_posteriorCov_jointObs_le {μ : Y → ℝ} (hμ : ∀ y, 0 < μ y)
    {π : (k : K) → Y → Z k → ℝ} (hπ0 : ∀ k y u, 0 ≤ π k y u) (hπ : ∀ k y, ∑ u, π k y u = μ y)
    (V : Y → ι → ℝ) (M : Matrix R ι ℝ) (k : K) :
    (M * posteriorCov (jointObs μ π) V * Mᵀ).trace ≤ (M * posteriorCov (π k) V * Mᵀ).trace := by
  rw [trace_mul_posteriorCov_mul_transpose, trace_mul_posteriorCov_mul_transpose]
  exact Finset.sum_le_sum fun r _ => condVar_jointObs_le hμ hπ0 hπ k _

omit [Fintype Y] [DecidableEq K] [∀ k, Fintype (Z k)] in
/-- `tr[(I + c ∑_k J_k^T J_k) C] = tr C + c ∑_k tr[J_k C J_k^T]`. -/
theorem trace_termD_mul [DecidableEq ι] (c : ℝ) (J : K → Matrix R ι ℝ) (C : Matrix ι ι ℝ) :
    ((1 + c • ∑ k, (J k)ᵀ * J k) * C).trace = C.trace + c * ∑ k, (J k * C * (J k)ᵀ).trace := by
  rw [Matrix.add_mul, Matrix.one_mul, trace_add, Matrix.smul_mul, trace_smul, Finset.sum_mul,
    trace_sum, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]

/-- **The trace bound** (the paper's Eq. (posterior trace bound)): for the averaged posterior
covariance `C_*` of the joint observation and `D = I + c ∑_k J_k^T J_k` with `c ≥ 0`,
if `E[v v^T] = I` and `c ∑_k tr[J_k C_k J_k^T] ≤ 1` then `tr[D C_*] ≤ d + 1`. -/
theorem trace_termD_mul_posteriorCov_jointObs_le [DecidableEq ι] {μ : Y → ℝ} (hμ : ∀ y, 0 < μ y)
    {π : (k : K) → Y → Z k → ℝ} (hπ0 : ∀ k y u, 0 ≤ π k y u) (hπ : ∀ k y, ∑ u, π k y u = μ y)
    {V : Y → ι → ℝ} (hV : moment μ V = 1) {c : ℝ} (hc : 0 ≤ c) (J : K → Matrix R ι ℝ)
    (hJ : c * ∑ k, (J k * posteriorCov (π k) V * (J k)ᵀ).trace ≤ 1) :
    ((1 + c • ∑ k, (J k)ᵀ * J k) * posteriorCov (jointObs μ π) V).trace ≤
      Fintype.card ι + 1 := by
  rw [trace_termD_mul]
  have h1 := trace_posteriorCov_le (jointObs_nonneg (fun y => (hμ y).le) hπ0)
    (fun y => sum_jointObs (hμ y).ne' (fun k => hπ k y)) hV
  have h2 : c * ∑ k, (J k * posteriorCov (jointObs μ π) V * (J k)ᵀ).trace ≤
      c * ∑ k, (J k * posteriorCov (π k) V * (J k)ᵀ).trace :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
      trace_mul_posteriorCov_jointObs_le hμ hπ0 hπ V (J k) k) hc
  linarith

/-- **The row bound** (the paper's `s_i^* C_* s_i ≤ ‖U s_i‖² tr[D C_*] ≤ (d+1)/(16d)²` for its
symmetric `U = D^{-1/2}`; here with `‖U^T s‖`): under
the hypotheses of the trace bound, for `D = I + c ∑_k J_k^T J_k`, any square `U` with
`U^T D U = I` and any `s` with `‖U^T s‖ ≤ r`: `s^T C_* s ≤ r² (d + 1)`. -/
theorem dotProduct_posteriorCov_jointObs_le [DecidableEq ι] {μ : Y → ℝ} (hμ : ∀ y, 0 < μ y)
    {π : (k : K) → Y → Z k → ℝ} (hπ0 : ∀ k y u, 0 ≤ π k y u) (hπ : ∀ k y, ∑ u, π k y u = μ y)
    {V : Y → ι → ℝ} (hV : moment μ V = 1) {c : ℝ} (hc : 0 ≤ c) (J : K → Matrix R ι ℝ)
    (hJ : c * ∑ k, (J k * posteriorCov (π k) V * (J k)ᵀ).trace ≤ 1) {U : Matrix ι ι ℝ}
    (hU : Uᵀ * (1 + c • ∑ k, (J k)ᵀ * J k) * U = 1) {s : ι → ℝ} {r : ℝ}
    (hs : (Uᵀ *ᵥ s) ⬝ᵥ (Uᵀ *ᵥ s) ≤ r ^ 2) :
    s ⬝ᵥ posteriorCov (jointObs μ π) V *ᵥ s ≤ r ^ 2 * (Fintype.card ι + 1) := by
  have hDt : (1 + c • ∑ k, (J k)ᵀ * J k)ᵀ = 1 + c • ∑ k, (J k)ᵀ * J k := by
    rw [transpose_add, transpose_one, transpose_smul, transpose_sum]
    simp only [transpose_mul, transpose_transpose]
  have hw0 : 0 ≤ (Uᵀ *ᵥ s) ⬝ᵥ (Uᵀ *ᵥ s) := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  calc s ⬝ᵥ posteriorCov (jointObs μ π) V *ᵥ s
      ≤ ((Uᵀ *ᵥ s) ⬝ᵥ (Uᵀ *ᵥ s)) *
          ((1 + c • ∑ k, (J k)ᵀ * J k) * posteriorCov (jointObs μ π) V).trace :=
        dotProduct_posteriorCov_le (jointObs_nonneg (fun y => (hμ y).le) hπ0) V hDt hU s
    _ ≤ ((Uᵀ *ᵥ s) ⬝ᵥ (Uᵀ *ᵥ s)) * (Fintype.card ι + 1) :=
        mul_le_mul_of_nonneg_left
          (trace_termD_mul_posteriorCov_jointObs_le hμ hπ0 hπ hV hc J hJ) hw0
    _ ≤ r ^ 2 * (Fintype.card ι + 1) := mul_le_mul_of_nonneg_right hs (by positivity)

end JointTrace

namespace Terminal

/-- **"`n` sufficiently large", made explicit.** With `λ_L = scaleLam d (scaleL d)`, `d ≥ 1`,
`n > 0` and `2^30 m d^9 ≤ n^10`: `λ_L^{-2} · m · 16 d n^{-10} ≤ 1`
(the paper's `16 m λ_L^{-2} d n^{-10} ≤ 2^30 m d^9 n^{-10} ≤ 1`). -/
theorem inv_sq_scaleLam_mul_le {d m : ℕ} (hd : 1 ≤ d) {n : ℝ} (hn : 0 < n)
    (hm : 2 ^ 30 * (m : ℝ) * (d : ℝ) ^ 9 ≤ n ^ 10) :
    (scaleLam d (scaleL d) ^ 2)⁻¹ * (m * (16 * d / n ^ 10)) ≤ 1 := by
  have hlam := inv_scaleLam_le hd
  have hpos : 0 ≤ (scaleLam d (scaleL d))⁻¹ := by
    unfold scaleLam
    positivity
  have h1 : (scaleLam d (scaleL d) ^ 2)⁻¹ ≤ (2 ^ 13 * (d : ℝ) ^ 4) ^ 2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ hpos hlam 2
  have hn10 : 0 < n ^ 10 := by positivity
  have h2 : 0 ≤ (m : ℝ) * (16 * d / n ^ 10) := by positivity
  calc (scaleLam d (scaleL d) ^ 2)⁻¹ * (m * (16 * d / n ^ 10))
      ≤ (2 ^ 13 * (d : ℝ) ^ 4) ^ 2 * (m * (16 * d / n ^ 10)) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = 2 ^ 30 * (m : ℝ) * (d : ℝ) ^ 9 / n ^ 10 := by
        field_simp
        ring
    _ ≤ 1 := by rwa [div_le_one hn10]

end Terminal

/-! ### Posteriors: relative entropy and sign errors -/

section Posterior

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

/-- The posterior law `p_{Y ∣ Z = z}(y) = π(y,z) / Pr[Z = z]`, used only for `z` of positive
mass. -/
noncomputable def posteriorLaw (π : Y → Z → ℝ) (z : Z) (y : Y) : ℝ :=
  π y z / ∑ y', π y' z

omit [Fintype Z] in
theorem isLaw_posteriorLaw {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z) {z : Z}
    (hz : 0 < ∑ y, π y z) : IsLaw (posteriorLaw π z) :=
  ⟨fun y => div_nonneg (hπ y z) hz.le, by
    simp only [posteriorLaw]
    rw [← Finset.sum_div, div_self hz.ne']⟩

/-- **`E_Z[KL(p_{Y ∣ Z} ‖ μ)] = I(Y; Z)`** for joint weights with first marginal `μ`. -/
theorem sum_mul_klSum_posteriorLaw {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z) {μ : Y → ℝ}
    (hμ : ∀ y, ∑ z, π y z = μ y) :
    ∑ z, (∑ y, π y z) * klSum (posteriorLaw π z) μ = mutualInfo π := by
  rw [mutualInfo, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases (Finset.sum_nonneg fun y _ => hπ y z : 0 ≤ ∑ y, π y z).eq_or_lt with h0 | hpos
  · have hz : ∀ y, π y z = 0 := fun y =>
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hπ y z).1 h0.symm y (Finset.mem_univ y)
    simp [hz]
  · rw [klSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [posteriorLaw, hμ y]
    rw [← mul_assoc, mul_div_cancel₀ _ hpos.ne', div_div, mul_comm (∑ y', π y' z) (μ y)]

omit [Fintype Z] in
/-- Gibbs' inequality for a posterior against a positive law. -/
theorem klSum_posteriorLaw_nonneg {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z) {μ : Y → ℝ}
    (hμ : IsLaw μ) (hμpos : ∀ y, 0 < μ y) {z : Z} (hz : 0 < ∑ y, π y z) :
    0 ≤ klSum (posteriorLaw π z) μ :=
  Terminal.klSum_nonneg (isLaw_posteriorLaw hπ hz).1 hμ.1 (fun y _ => hμpos y)
    (by rw [hμ.2, (isLaw_posteriorLaw hπ hz).2])

/-- The mutual information of joint weights whose first marginal is a positive law is
nonnegative. -/
theorem mutualInfo_nonneg_of {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z) {μ : Y → ℝ}
    (hμ : IsLaw μ) (hμpos : ∀ y, 0 < μ y) (hπμ : ∀ y, ∑ z, π y z = μ y) :
    0 ≤ mutualInfo π := by
  rw [← sum_mul_klSum_posteriorLaw hπ hπμ]
  refine Finset.sum_nonneg fun z _ => ?_
  rcases (Finset.sum_nonneg fun y _ => hπ y z : 0 ≤ ∑ y, π y z).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
  · exact mul_nonneg hpos.le (klSum_posteriorLaw_nonneg hπ hμ hμpos hpos)

/-- `ρ{y : f(y) ≠ σ}` for weights `ρ`. -/
noncomputable def termMisMass (ρ : Y → ℝ) (f : Y → ℝ) (σ : ℝ) : ℝ :=
  ∑ y, if f y = σ then 0 else ρ y

/-- **The sign error** `e(ρ) = min_{σ ∈ {±1}} ρ{y : f(y) ≠ σ}` (the paper's `e_i(ρ)` for
`f = S_i`). -/
noncomputable def termSignErr (ρ : Y → ℝ) (f : Y → ℝ) : ℝ :=
  min (termMisMass ρ f 1) (termMisMass ρ f (-1))

theorem termMisMass_nonneg {ρ : Y → ℝ} (hρ : ∀ y, 0 ≤ ρ y) (f : Y → ℝ) (σ : ℝ) :
    0 ≤ termMisMass ρ f σ :=
  Finset.sum_nonneg fun y _ => by split_ifs <;> simp [hρ y]

theorem termSignErr_nonneg {ρ : Y → ℝ} (hρ : ∀ y, 0 ≤ ρ y) (f : Y → ℝ) :
    0 ≤ termSignErr ρ f :=
  le_min (termMisMass_nonneg hρ f 1) (termMisMass_nonneg hρ f (-1))

/-- For `±1`-valued `f`, nonnegative weights `w` and every real `m`,
`e(w) ≤ ∑_y w(y) (f(y) - m)²`: the sign of `m` is a prediction with error at most the mean
squared deviation. -/
theorem termSignErr_le_sum_sq {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) {f : Y → ℝ}
    (hf : ∀ y, f y = 1 ∨ f y = -1) (m : ℝ) : termSignErr w f ≤ ∑ y, w y * (f y - m) ^ 2 := by
  by_cases hm : 0 ≤ m
  · refine (min_le_left _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    split_ifs with h
    · exact mul_nonneg (hw y) (sq_nonneg _)
    · have hy : f y = -1 := (hf y).resolve_left h
      rw [hy]
      nlinarith [mul_nonneg (hw y) hm, mul_nonneg (hw y) (sq_nonneg m)]
  · refine (min_le_right _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    split_ifs with h
    · exact mul_nonneg (hw y) (sq_nonneg _)
    · have hy : f y = 1 := (hf y).resolve_right h
      rw [hy]
      nlinarith [mul_nonneg (hw y) (neg_nonneg.2 (not_le.1 hm).le),
        mul_nonneg (hw y) (sq_nonneg m)]

/-- **`E_Z[e(p_{Y ∣ Z})] ≤ E[Var(f(Y) ∣ Z)]`** for `±1`-valued `f`. -/
theorem sum_mul_termSignErr_le_condVar {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z) {f : Y → ℝ}
    (hf : ∀ y, f y = 1 ∨ f y = -1) :
    ∑ z, (∑ y, π y z) * termSignErr (posteriorLaw π z) f ≤ condVar π f := by
  refine Finset.sum_le_sum fun z _ => ?_
  rcases (Finset.sum_nonneg fun y _ => hπ y z : 0 ≤ ∑ y, π y z).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hπ y z) (sq_nonneg _)
  · have hmis : ∀ σ, termMisMass (posteriorLaw π z) f σ =
        termMisMass (fun y => π y z) f σ / ∑ y, π y z := by
      intro σ
      simp only [termMisMass, posteriorLaw, Finset.sum_div, ite_div, zero_div]
    have h1 : (∑ y, π y z) * termSignErr (posteriorLaw π z) f =
        termSignErr (fun y => π y z) f := by
      rw [termSignErr, hmis, hmis, min_div_div_right hpos.le, mul_div_cancel₀ _ hpos.ne',
        termSignErr]
    rw [h1]
    exact termSignErr_le_sum_sq (fun y => hπ y z) hf _

end Posterior

/-! ### One good posterior -/

namespace Terminal

variable {Z : Type*} [Fintype Z]

/-- **Averaging (Markov twice).** If `q` is a probability law, `F, G ≥ 0` on its support,
`E_q F ≤ a` and `E_q G ≤ b`, then some `z` with `q z > 0` has `F z ≤ 4a + 1` and `G z ≤ 4b`.
(`a ≥ 0` and `b ≥ 0` follow from the hypotheses.) -/
theorem exists_pos_le_of_sum_mul_le {q F G : Z → ℝ} (hq : ∀ z, 0 ≤ q z) (hq1 : ∑ z, q z = 1)
    (hF : ∀ z, 0 < q z → 0 ≤ F z) (hG : ∀ z, 0 < q z → 0 ≤ G z) {a b : ℝ}
    (hFa : ∑ z, q z * F z ≤ a) (hGb : ∑ z, q z * G z ≤ b) :
    ∃ z, 0 < q z ∧ F z ≤ 4 * a + 1 ∧ G z ≤ 4 * b := by
  classical
  have hterm : ∀ g : Z → ℝ, (∀ z, 0 < q z → 0 ≤ g z) → ∀ z, 0 ≤ q z * g z := by
    intro g hg z
    rcases (hq z).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · exact mul_nonneg hpos.le (hg z hpos)
  have ha : 0 ≤ a := (Finset.sum_nonneg fun z _ => hterm F hF z).trans hFa
  have hb : 0 ≤ b := (Finset.sum_nonneg fun z _ => hterm G hG z).trans hGb
  have ha1 : 0 < 4 * a + 1 := by linarith
  set s := Finset.univ.filter fun z => 0 < q z with hs
  have hsum : ∀ g : Z → ℝ, ∑ z ∈ s, q z * g z = ∑ z, q z * g z := by
    intro g
    rw [hs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with h
    · rfl
    · rw [le_antisymm (not_lt.1 h) (hq z), zero_mul]
  have hne : s.Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have := hsum fun _ => 1
    rw [hcon, Finset.sum_empty] at this
    simp only [mul_one, hq1] at this
    exact zero_ne_one this
  rcases hb.eq_or_lt with hb0 | hbpos
  · -- `b = 0`: `G` vanishes on the support of `q`
    obtain ⟨z, hz, hle⟩ := Finset.exists_le_of_sum_le hne
      (f := fun z => q z * F z) (g := fun z => q z * a) (by
        rw [hsum, hsum, ← Finset.sum_mul, hq1, one_mul]
        exact hFa)
    have hqz : 0 < q z := (Finset.mem_filter.1 hz).2
    have hFz : F z ≤ a := le_of_mul_le_mul_left hle hqz
    have hGz : q z * G z = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hterm G hG z).1
        (le_antisymm (hGb.trans hb0.symm.le) (Finset.sum_nonneg fun z _ => hterm G hG z)) z
        (Finset.mem_univ z)
    have hG0 : G z = 0 := (mul_eq_zero.1 hGz).resolve_left hqz.ne'
    exact ⟨z, hqz, by linarith, by rw [hG0, ← hb0]; norm_num⟩
  · -- `b > 0`: average `F/(4a+1) + G/(4b)`, whose mean is at most `1/2`
    set Φ : Z → ℝ := fun z => F z / (4 * a + 1) + G z / (4 * b) with hΦ
    have hb4 : 0 < 4 * b := by linarith
    have hmean : ∑ z, q z * Φ z ≤ 1 / 2 := by
      have h1 : ∑ z, q z * Φ z =
          (∑ z, q z * F z) / (4 * a + 1) + (∑ z, q z * G z) / (4 * b) := by
        simp only [hΦ, mul_add, Finset.sum_add_distrib, Finset.sum_div, mul_div_assoc]
      rw [h1]
      have h2 : (∑ z, q z * F z) / (4 * a + 1) ≤ 1 / 4 := by
        rw [div_le_iff₀ ha1]
        linarith
      have h3 : (∑ z, q z * G z) / (4 * b) ≤ 1 / 4 := by
        rw [div_le_iff₀ hb4]
        linarith
      linarith
    obtain ⟨z, hz, hle⟩ := Finset.exists_le_of_sum_le hne
      (f := fun z => q z * Φ z) (g := fun z => q z * (1 / 2)) (by
        rw [hsum, hsum, ← Finset.sum_mul, hq1, one_mul]
        exact hmean)
    have hqz : 0 < q z := (Finset.mem_filter.1 hz).2
    have hΦz : Φ z ≤ 1 / 2 := le_of_mul_le_mul_left hle hqz
    have hFz : 0 ≤ F z / (4 * a + 1) := div_nonneg (hF z hqz) ha1.le
    have hGz : 0 ≤ G z / (4 * b) := div_nonneg (hG z hqz) hb4.le
    refine ⟨z, hqz, ?_, ?_⟩
    · have : F z / (4 * a + 1) ≤ 1 := by simp only [hΦ] at hΦz; linarith
      rwa [div_le_one ha1] at this
    · have : G z / (4 * b) ≤ 1 := by simp only [hΦ] at hΦz; linarith
      rwa [div_le_one hb4] at this

end Terminal

section Selection

variable {Y Z X : Type*} [Fintype Y] [Fintype Z]

/-- **One good posterior.** Let `p` be joint weights of `(Y, Z)` whose first marginal is a
positive probability law `μ`, let `μ_X ≥ 0` be row weights, `G` a finite set of rows and
`f i : Y → {±1}` for each row. If `∑_{i ∈ G} μ_X(i) E[Var(f_i(Y) ∣ Z)] ≤ B`, then some value
`z` of positive mass has a posterior `ρ = p_{Y ∣ Z = z}` with
`KL(ρ ‖ μ) ≤ 4 I(Y; Z) + 1` and `∑_{i ∈ G} μ_X(i) e_i(ρ) ≤ 4 B`. -/
theorem exists_posterior_good {μ : Y → ℝ} (hμ : IsLaw μ) (hμpos : ∀ y, 0 < μ y)
    {p : Y → Z → ℝ} (hp0 : ∀ y z, 0 ≤ p y z) (hp : ∀ y, ∑ z, p y z = μ y)
    (μX : X → ℝ) (hμX : ∀ i, 0 ≤ μX i) (G : Finset X) (f : X → Y → ℝ)
    (hf : ∀ i y, f i y = 1 ∨ f i y = -1) {B : ℝ}
    (hvar : ∑ i ∈ G, μX i * condVar p (f i) ≤ B) :
    ∃ z, 0 < ∑ y, p y z ∧ klSum (posteriorLaw p z) μ ≤ 4 * mutualInfo p + 1 ∧
      ∑ i ∈ G, μX i * termSignErr (posteriorLaw p z) (f i) ≤ 4 * B := by
  have hq1 : ∑ z, ∑ y, p y z = 1 := by
    rw [Finset.sum_comm]
    simp only [hp]
    exact hμ.2
  refine Terminal.exists_pos_le_of_sum_mul_le (fun z => Finset.sum_nonneg fun y _ => hp0 y z) hq1
    (fun z hz => klSum_posteriorLaw_nonneg hp0 hμ hμpos hz)
    (fun z hz => Finset.sum_nonneg fun i _ =>
      mul_nonneg (hμX i) (termSignErr_nonneg (isLaw_posteriorLaw hp0 hz).1 _))
    (le_of_eq (sum_mul_klSum_posteriorLaw hp0 hp)) ?_
  calc ∑ z, (∑ y, p y z) * ∑ i ∈ G, μX i * termSignErr (posteriorLaw p z) (f i)
      = ∑ i ∈ G, μX i * ∑ z, (∑ y, p y z) * termSignErr (posteriorLaw p z) (f i) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => by ring
    _ ≤ ∑ i ∈ G, μX i * condVar p (f i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (sum_mul_termSignErr_le_condVar hp0 (hf i)) (hμX i)
    _ ≤ B := hvar

end Selection

end CommunicationComplexity.CubeRootRank
