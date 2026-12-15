import CommunicationComplexity.Bounds.CubeRootRank.PredictionInformation

/-!
# Composing observations on fibers

The probability part of Song–Zhang's lemma "Recursive prediction at one anchor" (analytic
milestone 3 of `docs/plans/CUBE_ROOT_RANK_PLAN.md`): a further observation applied on each fiber
of a previous one, the chain rule, one step of the recursion and its iteration. The matrices
`F_i` of the lemma and the lemma itself are in `RecursivePrediction.lean`.

## Setting

As in `Prediction.lean`: finite index types, a joint law of `(Y, Z)` is a function
`π : Y → Z → ℝ` of nonnegative weights.

* `fiberCompose ρ y (z, u) = ρ z y u` is the joint law of `Y` and the pair `(Z, U)`, given for
  each value `z` the joint weights `ρ z` of `(Y, U)` on the event `Z = z` (not normalized: their
  total mass is `Pr[Z = z]`).
* `refineObs bin π w L` is the paper's `Z_{i+1} = (Z_i, U_i)`: on each fiber `Z = z` the
  observation with bins `binCoupling` is applied to the weights `π(·, z)`. By `binCoupling_smul`
  this is `Pr[Z = z]` times the observation built from the conditional law of `Y` given `Z = z`.
* `RecObs r Y n` is the alphabet of the observation after `n` steps and `recObs r μ w L n` its
  joint law with `Y`: the constant observation for `n = 0`, and at step `n` the observation with
  the dyadic bins is applied to the points `w n`.
* `cubicNormSq c g = ∑_{j,j'} c_j c_j' ⟨g_j, g_j'⟩³` is `‖X‖_HS²` for `X = ∑_j c_j g_j^{⊗3}`
  (`cubicNormSq_eq_sum_sq`).

## Results

* `mutualInfo_fiberCompose`: the chain rule
  `I(Y; Z, U) = I(Y; Z) + ∑_z Pr[Z = z] I(Y; U ∣ Z = z)` as an identity for nonnegative weights
  (the interpretation as mutual informations needs total mass one).
* `condVar_fiberCompose_le`: refining the observation does not increase the averaged conditional
  variance.
* `condVar_le_two_mul_add`: `E[Var(f' ∣ Z)] ≤ 2 E[(f' - f)²] + 2 E[Var(f ∣ Z)]`.
* `condVar_refineObs_le`: if the averaged posterior covariance of `w` given `Z` is at most
  `E · I`, then `E[Var(⟨b, w⟩ ∣ Z, U)] ≤ 4 L² E ‖X‖_HS²`, for binary tests `g_j`, `b = ∑ c_j g_j`,
  `X = ∑ c_j g_j^{⊗3}`.
* `mutualInfo_refineObs_le`: with the dyadic bins,
  `I(Y; Z, U) ≤ I(Y; Z) + 28 (1 + E[‖w‖²] / L) log²(2r)`.
* `sum_recObs`, `mutualInfo_recObs_le`, `condVar_recObs_le`: the iteration. If the second
  moments of all `w_i` are at most `D`, then `I(Y; Z_n) ≤ n · 28 (1 + D / L) log²(2r)`. If
  `E_0, κ, δ ≥ 0`, the second moment of `w_0` is at most `E_0 I` and for
  every `i` and `h` there are coefficients `c` with `‖X‖_HS² ≤ κ ‖h‖²` and
  `E[(⟨h, w_{i+1}⟩ - ⟨b, w_i⟩)²] ≤ δ ‖h‖²`, then the averaged posterior covariance of `w_n` given
  `Z_n` is at most `(qⁿ E_0 + 2 δ ∑_{i<n} qⁱ) I` with `q = 8 L² κ`.

## Differences from the paper

* The averaged posterior covariance `E[Cov(w ∣ Z)] ≤ E · I` is stated through its quadratic
  form: `condVar π ⟨u, w⟩ ≤ E ‖u‖²` for every vector `u`.
* The observation on a fiber is defined with the weights `π(·, z)`, not with the conditional
  law, and on every fiber (on a fiber of mass zero all weights vanish).
* The conditional mutual information is not defined; the chain rule is stated with the mutual
  information of the normalized weights on each fiber.
* The steps are numbered from `0`: `recObs r μ w L n` is the paper's `Z_{n+1}` when `w n` is the
  paper's `w_{n+1}`.
* The paper's `≲` is the constant `28` of `mutualInfo_dyadic_le`.

## Not proved

Nothing of the probability part is missing. Data processing and the general (three-variable)
conditional mutual information are not formalized.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder InnerProductSpace

/-! ### An observation on each fiber of a previous one -/

section Compose

variable {Y Z U : Type*} [Fintype Y] [Fintype Z] [Fintype U]

/-- The joint weights of `Y` and the pair `(Z, U)`, where `ρ z y u = Pr[Y = y, Z = z, U = u]`:
for each value `z`, `ρ z` are joint weights of `(Y, U)` of total mass `Pr[Z = z]`. -/
def fiberCompose (ρ : Z → Y → U → ℝ) (y : Y) (p : Z × U) : ℝ :=
  ρ p.1 y p.2

omit [Fintype Y] [Fintype Z] [Fintype U] in
theorem fiberCompose_apply (ρ : Z → Y → U → ℝ) (y : Y) (z : Z) (u : U) :
    fiberCompose ρ y (z, u) = ρ z y u := rfl

omit [Fintype Y] in
/-- The marginal of `Y` under the composite: the sum eliminates both `Z` and `U`. -/
theorem sum_fiberCompose (ρ : Z → Y → U → ℝ) (y : Y) :
    ∑ p, fiberCompose ρ y p = ∑ z, ∑ u, ρ z y u := by
  rw [Fintype.sum_prod_type]
  rfl

/-- The averaged conditional variance given `(Z, U)` is the sum over the fibers. -/
theorem condVar_fiberCompose (ρ : Z → Y → U → ℝ) (f : Y → ℝ) :
    condVar (fiberCompose ρ) f = ∑ z, condVar (ρ z) f := by
  rw [condVar, Fintype.sum_prod_type]
  rfl

/-- **Refining the observation does not increase the averaged conditional variance**:
`E[Var(f(Y) ∣ Z, U)] ≤ E[Var(f(Y) ∣ Z)]`, where `Pr[Y = y, Z = z] = ∑_u ρ z y u`. -/
theorem condVar_fiberCompose_le {ρ : Z → Y → U → ℝ} (hρ : ∀ z y u, 0 ≤ ρ z y u) (f : Y → ℝ) :
    condVar (fiberCompose ρ) f ≤ condVar (fun y z => ∑ u, ρ z y u) f := by
  refine (condVar_le (fun y p => hρ p.1 y p.2) f fun p : Z × U =>
    (∑ y', (∑ u, ρ p.1 y' u) * f y') / ∑ y', ∑ u, ρ p.1 y' u).trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type, condVar]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]

/-- `E[Var(f'(Y) ∣ Z)] ≤ 2 E[(f'(Y) - f(Y))²] + 2 E[Var(f(Y) ∣ Z)]`: predict `f'` by the
conditional mean of `f`. -/
theorem condVar_le_two_mul_add {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z) (f' f : Y → ℝ) :
    condVar π f' ≤ 2 * ∑ y, (∑ z, π y z) * (f' y - f y) ^ 2 + 2 * condVar π f := by
  refine (condVar_le hπ f' fun z => (∑ y', π y' z * f y') / ∑ y', π y' z).trans ?_
  have h : ∀ z y, π y z * (f' y - (∑ y', π y' z * f y') / ∑ y', π y' z) ^ 2 ≤
      2 * (π y z * (f' y - f y) ^ 2) +
        2 * (π y z * (f y - (∑ y', π y' z * f y') / ∑ y', π y' z) ^ 2) := by
    intro z y
    generalize (∑ y', π y' z * f y') / ∑ y', π y' z = m
    have h1 : (f' y - m) ^ 2 ≤ 2 * (f' y - f y) ^ 2 + 2 * (f y - m) ^ 2 := by
      nlinarith [sq_nonneg (f' y - f y - (f y - m))]
    nlinarith [mul_le_mul_of_nonneg_left h1 (hπ y z)]
  refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun y _ => h z y).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, condVar]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm

/-- **The chain rule for an observation on fibers**:
`I(Y; Z, U) = I(Y; Z) + ∑_z Pr[Z = z] I(Y; U ∣ Z = z)`, where `Pr[Y = y, Z = z] = ∑_u ρ z y u`
and the last information is that of the normalized weights `ρ z / Pr[Z = z]`. This is an
identity for nonnegative weights; its reading as mutual informations needs total mass one. -/
theorem mutualInfo_fiberCompose {ρ : Z → Y → U → ℝ} (hρ : ∀ z y u, 0 ≤ ρ z y u) :
    mutualInfo (fiberCompose ρ) = mutualInfo (fun y z => ∑ u, ρ z y u) +
      ∑ z, (∑ y, ∑ u, ρ z y u) *
        mutualInfo (fun y u => (∑ y', ∑ u', ρ z y' u')⁻¹ * ρ z y u) := by
  set π : Y → Z → ℝ := fun y z => ∑ u, ρ z y u with hπ
  set m : Z → ℝ := fun z => ∑ y, ∑ u, ρ z y u with hm
  set μ : Y → ℝ := fun y => ∑ z, π y z with hμ
  set ν : Z → U → ℝ := fun z u => ∑ y, ρ z y u with hν
  have hπ0 : ∀ y z, 0 ≤ π y z := fun y z => Finset.sum_nonneg fun u _ => hρ z y u
  have hρπ : ∀ z y u, ρ z y u ≤ π y z := fun z y u =>
    Finset.single_le_sum (fun u _ => hρ z y u) (Finset.mem_univ u)
  have hρν : ∀ z y u, ρ z y u ≤ ν z u := fun z y u =>
    Finset.single_le_sum (fun y _ => hρ z y u) (Finset.mem_univ y)
  have hπμ : ∀ y z, π y z ≤ μ y := fun y z =>
    Finset.single_le_sum (fun z _ => hπ0 y z) (Finset.mem_univ z)
  have hπm : ∀ y z, π y z ≤ m z := fun y z =>
    Finset.single_le_sum (f := fun y => π y z) (fun y _ => hπ0 y z) (Finset.mem_univ y)
  have hL : mutualInfo (fiberCompose ρ) =
      ∑ z, ∑ y, ∑ u, ρ z y u * Real.log (ρ z y u / (μ y * ν z u)) := by
    simp only [mutualInfo, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rfl
  have h1 : mutualInfo π = ∑ z, ∑ y, ∑ u, ρ z y u * Real.log (π y z / (μ y * m z)) := by
    rw [mutualInfo, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
  have h2 : ∀ z, m z * mutualInfo (fun y u => (m z)⁻¹ * ρ z y u) =
      ∑ y, ∑ u, ρ z y u * Real.log (ρ z y u * m z / (π y z * ν z u)) := by
    intro z
    have hm0 : 0 ≤ m z := Finset.sum_nonneg fun y _ => hπ0 y z
    generalize hmz : m z = mz at hm0
    rcases hm0.eq_or_lt with h0 | hpos
    · have hz : ∀ y u, ρ z y u = 0 := fun y u =>
        le_antisymm (((hρπ z y u).trans (hπm y z)).trans (hmz.trans h0.symm).le) (hρ z y u)
      simp [hz, ← h0]
    · rw [mutualInfo, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel_left₀ hpos.ne']
      congr 2
      rw [mul_mul_mul_comm, mul_assoc, mul_div_mul_left _ _ (inv_ne_zero hpos.ne'),
        inv_mul_eq_div, div_div_eq_mul_div]
  rw [hL, h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [h2 z, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rcases (hρ z y u).eq_or_lt with h0 | hp
  · rw [← h0]
    simp
  · have hπp : 0 < π y z := hp.trans_le (hρπ z y u)
    have hνp : 0 < ν z u := hp.trans_le (hρν z y u)
    have hμp : 0 < μ y := hπp.trans_le (hπμ y z)
    have hmp : 0 < m z := hπp.trans_le (hπm y z)
    rw [← mul_add, ← Real.log_mul (by positivity) (by positivity)]
    congr 2
    field_simp

end Compose

/-! ### The norm of the cubic tensor -/

section Cubic

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- `‖X‖_HS²` for the tensor `X = ∑_j c_j g_j^{⊗3}`, written through the Gram matrix:
`∑_{j,j'} c_j c_j' ⟨g_j, g_j'⟩³` (see `cubicNormSq_eq_sum_sq`). -/
noncomputable def cubicNormSq (c : J → ℝ) (g : J → EuclideanSpace ℝ ι) : ℝ :=
  ∑ j, ∑ j', c j * c j' * ⟪g j, g j'⟫_ℝ ^ 3

theorem sum_comm₄ {A B : Type*} [Fintype A] [Fintype B] (f : A → A → B → B → ℝ) :
    ∑ k, ∑ l, ∑ j, ∑ j', f k l j j' = ∑ j, ∑ j', ∑ k, ∑ l, f k l j j' := by
  calc ∑ k, ∑ l, ∑ j, ∑ j', f k l j j' = ∑ k, ∑ j, ∑ j', ∑ l, f k l j j' :=
        Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ j', ∑ k, ∑ l, f k l j j' := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-- The slices of `X` in the last two indices are the vectors `∑_j c_j (g_j)_k (g_j)_l g_j`;
their squared norms add up to `‖X‖_HS²`. -/
theorem sum_norm_sq_slice (c : J → ℝ) (g : J → EuclideanSpace ℝ ι) :
    ∑ k, ∑ l, ‖∑ j, (c j * (g j k * g j l)) • g j‖ ^ 2 = cubicNormSq c g := by
  have h : ∀ k l, ‖∑ j, (c j * (g j k * g j l)) • g j‖ ^ 2 =
      ∑ j, ∑ j', c j * c j' * ⟪g j, g j'⟫_ℝ * ((g j k * g j' k) * (g j l * g j' l)) := by
    intro k l
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  simp only [h]
  rw [sum_comm₄, cubicNormSq]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [euclideanSpace_inner_eq_sum (g j) (g j')]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- `cubicNormSq` is the sum of the squared entries of `X = ∑_j c_j g_j^{⊗3}`. -/
theorem cubicNormSq_eq_sum_sq (c : J → ℝ) (g : J → EuclideanSpace ℝ ι) :
    cubicNormSq c g = ∑ k, ∑ l, ∑ m, (∑ j, c j * (g j k * g j l * g j m)) ^ 2 := by
  rw [← sum_norm_sq_slice]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  congr 1
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem cubicNormSq_nonneg (c : J → ℝ) (g : J → EuclideanSpace ℝ ι) : 0 ≤ cubicNormSq c g := by
  rw [← sum_norm_sq_slice]
  positivity

end Cubic

/-! ### One step: the observation with bins on each fiber -/

section Refine

variable {Y Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] {β : Type*} [DecidableEq β]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Multiplying the weights by `s ≥ 0` multiplies the observation with bins by `s`. -/
theorem binCoupling_smul {s : ℝ} (hs : 0 ≤ s) (bin : Y → β) (μ : Y → ℝ) (w : Y → E) {L : ℝ}
    (hL : 0 < L) (x : Y) (p : β × Y) :
    binCoupling bin (fun y => s * μ y) w L x p = s * binCoupling bin μ w L x p := by
  have h : binWeight bin (fun y => s * μ y) p.1 = fun y => s * binWeight bin μ p.1 y := by
    funext y
    unfold binWeight
    split_ifs <;> simp
  rw [binCoupling, h, obsCoupling_smul hs _ w hL]
  rfl

/-- **The refined observation** `(Z, U)`: on each fiber `Z = z` the observation with bins of
`Prediction.lean` is applied to the weights `π(·, z) = Pr[Y = ·, Z = z]`. By `binCoupling_smul`
this is `Pr[Z = z]` times the observation built from the conditional law of `Y` given `Z = z`.
-/
noncomputable def refineObs (bin : Y → β) (π : Y → Z → ℝ) (w : Y → E) (L : ℝ) :
    Y → Z × (β × Y) → ℝ :=
  fiberCompose fun z => binCoupling bin (fun y => π y z) w L

omit [Fintype Z] [InnerProductSpace ℝ E] in
theorem refineObs_nonneg (bin : Y → β) (π : Y → Z → ℝ) (w : Y → E) (L : ℝ) (y : Y)
    (q : Z × (β × Y)) : 0 ≤ refineObs bin π w L y q :=
  binCoupling_nonneg _ _ w L y q.2

variable [Fintype β]

omit [Fintype Z] in
/-- The refined observation has the same joint law with `Z`: `∑_u Pr[y, z, u] = π(y, z)`. -/
theorem sum_refineObs_snd (bin : Y → β) {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z) (w : Y → E)
    {L : ℝ} (hL : 0 < L) (y : Y) (z : Z) :
    ∑ p, refineObs bin π w L y (z, p) = π y z :=
  sum_binCoupling bin (μ := fun y => π y z) w hL (hπ y z)

/-- The marginal of `Y` is unchanged. -/
theorem sum_refineObs (bin : Y → β) {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z) (w : Y → E)
    {L : ℝ} (hL : 0 < L) (y : Y) : ∑ q, refineObs bin π w L y q = ∑ z, π y z := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun z _ => sum_refineObs_snd bin hπ w hL y z

/-- Refining does not increase the averaged conditional variance. -/
theorem condVar_refineObs_le_condVar (bin : Y → β) {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z)
    (w : Y → E) {L : ℝ} (hL : 0 < L) (f : Y → ℝ) :
    condVar (refineObs bin π w L) f ≤ condVar π f := by
  refine (condVar_fiberCompose_le (fun z y p => binCoupling_nonneg _ _ w L y p) f).trans
    (le_of_eq ?_)
  congr 1
  funext y z
  exact sum_refineObs_snd bin hπ w hL y z

/-- **The chain rule for the refined observation**:
`I(Y; Z, U) = I(Y; Z) + ∑_z Pr[Z = z] I(Y; U ∣ Z = z)`, the last information being that of the
observation with bins built from the normalized weights `π(·, z) / Pr[Z = z]`. This is an
identity for nonnegative weights; the interpretation of the terms as mutual informations needs
total mass one, as for `mutualInfo_fiberCompose` (for the single weight `2` on a one-point `Y`
and `Z` the left side is `-2 log 2`). -/
theorem mutualInfo_refineObs (bin : Y → β) {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z) (w : Y → E)
    {L : ℝ} (hL : 0 < L) :
    mutualInfo (refineObs bin π w L) = mutualInfo π +
      ∑ z, (∑ y, π y z) *
        mutualInfo (binCoupling bin (fun y => (∑ y', π y' z)⁻¹ * π y z) w L) := by
  rw [refineObs, mutualInfo_fiberCompose fun z y p => binCoupling_nonneg _ _ w L y p]
  have e1 : (fun y z => ∑ u, binCoupling bin (fun y => π y z) w L y u) = π := by
    funext y z
    exact sum_refineObs_snd bin hπ w hL y z
  have e2 : ∀ z, ∑ y, ∑ u, binCoupling bin (fun y => π y z) w L y u = ∑ y, π y z := fun z =>
    Finset.sum_congr rfl fun y _ => sum_refineObs_snd bin hπ w hL y z
  rw [e1]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [e2 z]
  congr 2
  funext y p
  exact (binCoupling_smul (inv_nonneg.2 (Finset.sum_nonneg fun y _ => hπ y z)) bin _ w hL y
    p).symm

end Refine

section RefineBounds

variable {Y Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] {ι J : Type*} [Fintype ι]
  [Fintype J]

/-- **One step of the recursion: the conditional variance.** Let `π` be nonnegative joint
weights of `(Y, Z)` such that the averaged posterior covariance of `w_Y` given `Z` is at most
`E · I` (`E[Var(⟨u, w_Y⟩ ∣ Z)] ≤ E ‖u‖²` for all `u`). For the refined observation `(Z, U)`, any
partition into bins, every finite family `g_j` with `⟨g_j, w_y⟩ ∈ {0, 1}` and all scalars `c_j`,
with `b = ∑_j c_j g_j` and `X = ∑_j c_j g_j^{⊗3}`:
`E[Var(⟨b, w_Y⟩ ∣ Z, U)] ≤ 4 L² E ‖X‖_HS²`. -/
theorem condVar_refineObs_le {β : Type*} [DecidableEq β] [Fintype β] (bin : Y → β)
    {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z) (w : Y → EuclideanSpace ℝ ι) {L : ℝ} (hL : 0 < L)
    (g : J → EuclideanSpace ℝ ι) (c : J → ℝ)
    (hg : ∀ j y, ⟪g j, w y⟫_ℝ = 0 ∨ ⟪g j, w y⟫_ℝ = 1) {E : ℝ}
    (hE : ∀ u : EuclideanSpace ℝ ι, condVar π (fun y => ⟪u, w y⟫_ℝ) ≤ E * ‖u‖ ^ 2) :
    condVar (refineObs bin π w L) (fun y => ⟪∑ j, c j • g j, w y⟫_ℝ) ≤
      4 * L ^ 2 * (E * cubicNormSq c g) := by
  set m : Z → EuclideanSpace ℝ ι := fun z => (∑ y, π y z)⁻¹ • ∑ y, π y z • w y with hm
  set x : ι → ι → EuclideanSpace ℝ ι := fun k l => ∑ j, (c j * (g j k * g j l)) • g j with hx
  rw [refineObs, condVar_fiberCompose]
  have h1 : ∀ z, condVar (binCoupling bin (fun y => π y z) w L)
      (fun y => ⟪∑ j, c j • g j, w y⟫_ℝ) ≤
      4 * L ^ 2 * ∑ y, π y z * ∑ k, ∑ l, cubicContract c g (w y - m z) k l ^ 2 := fun z =>
    condVar_binCoupling_le bin (fun y => hπ y z) w hL g c hg (m z)
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 : ∀ z y k l, cubicContract c g (w y - m z) k l =
      ⟪x k l, w y⟫_ℝ - (∑ y', π y' z * ⟪x k l, w y'⟫_ℝ) / ∑ y', π y' z := by
    intro z y k l
    have h3 : ∀ u : EuclideanSpace ℝ ι, cubicContract c g u k l = ⟪x k l, u⟫_ℝ := fun u => by
      rw [cubicContract_apply, hx, sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left]
      simp only [conj_trivial]
      ring
    rw [h3, inner_sub_right, hm, inner_smul_right, inner_sum, inv_mul_eq_div]
    simp only [inner_smul_right]
  have h4 : ∑ z, ∑ y, π y z * ∑ k, ∑ l, cubicContract c g (w y - m z) k l ^ 2 =
      ∑ k, ∑ l, condVar π (fun y => ⟪x k l, w y⟫_ℝ) := by
    simp only [h2, condVar, Finset.mul_sum]
    calc ∑ z, ∑ y, ∑ k, ∑ l, π y z *
          (⟪x k l, w y⟫_ℝ - (∑ y', π y' z * ⟪x k l, w y'⟫_ℝ) / ∑ y', π y' z) ^ 2
        = ∑ z, ∑ k, ∑ l, ∑ y, π y z *
          (⟪x k l, w y⟫_ℝ - (∑ y', π y' z * ⟪x k l, w y'⟫_ℝ) / ∑ y', π y' z) ^ 2 :=
          Finset.sum_congr rfl fun z _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [h4, ← sum_norm_sq_slice, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => hE (x k l)

/-- **One step of the recursion: prediction of the next vector.** In the setting of
`condVar_refineObs_le`, let `f'` be a function of `Y` with `E[(f'(Y) - ⟨b, w_Y⟩)²] ≤ δ` under the
marginal `∑_z π(·, z)` of `Y`. Then
`E[Var(f'(Y) ∣ Z, U)] ≤ 8 L² E ‖X‖_HS² + 2 δ`. -/
theorem condVar_refineObs_next_le {β : Type*} [DecidableEq β] [Fintype β] (bin : Y → β)
    {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z) (w : Y → EuclideanSpace ℝ ι) {L : ℝ} (hL : 0 < L)
    (g : J → EuclideanSpace ℝ ι) (c : J → ℝ)
    (hg : ∀ j y, ⟪g j, w y⟫_ℝ = 0 ∨ ⟪g j, w y⟫_ℝ = 1) {E : ℝ}
    (hE : ∀ u : EuclideanSpace ℝ ι, condVar π (fun y => ⟪u, w y⟫_ℝ) ≤ E * ‖u‖ ^ 2)
    (f' : Y → ℝ) {δ : ℝ}
    (hf : ∑ y, (∑ z, π y z) * (f' y - ⟪∑ j, c j • g j, w y⟫_ℝ) ^ 2 ≤ δ) :
    condVar (refineObs bin π w L) f' ≤ 8 * L ^ 2 * (E * cubicNormSq c g) + 2 * δ := by
  have h1 := condVar_le_two_mul_add (refineObs_nonneg bin π w L) f'
    (fun y => ⟪∑ j, c j • g j, w y⟫_ℝ)
  simp only [sum_refineObs bin hπ w hL] at h1
  have h2 := condVar_refineObs_le bin hπ w hL g c hg hE
  linarith

/-- **One step of the recursion: the information.** Let `r ≥ 2`, let `π` be a joint law of
`(Y, Z)` with `Y` on at most `2^r` points, `w_y` vectors in dimension at most `r + 1` with
`‖w_y‖ ≤ r^{10}`, and `L ≥ 1`. For the refined observation with the dyadic bins,
`I(Y; Z, U) ≤ I(Y; Z) + 28 (1 + E[‖w_Y‖²] / L) log²(2r)`. -/
theorem mutualInfo_refineObs_le {r : ℕ} (hr : 2 ≤ r) {π : Y → Z → ℝ} (hπ : ∀ y z, 0 ≤ π y z)
    (hπ1 : ∑ y, ∑ z, π y z = 1) (hY : Fintype.card Y ≤ 2 ^ r) (hι : Fintype.card ι ≤ r + 1)
    (w : Y → EuclideanSpace ℝ ι) (hw : ∀ y, ‖w y‖ ≤ (r : ℝ) ^ 10) {L : ℝ} (hL : 1 ≤ L) :
    mutualInfo (refineObs (dyadicBin r w L) π w L) ≤ mutualInfo π +
      28 * (1 + (∑ y, (∑ z, π y z) * ‖w y‖ ^ 2) / L) * Real.log (2 * r) ^ 2 := by
  have hL0 : 0 < L := by linarith
  rw [mutualInfo_refineObs _ hπ w hL0]
  refine add_le_add le_rfl ?_
  set l := Real.log (2 * r) with hl
  have hstep : ∀ z, (∑ y, π y z) *
      mutualInfo (binCoupling (dyadicBin r w L) (fun y => (∑ y', π y' z)⁻¹ * π y z) w L) ≤
      28 * (∑ y, π y z + (∑ y, π y z * ‖w y‖ ^ 2) / L) * l ^ 2 := by
    intro z
    set m := ∑ y, π y z with hm
    have hm0 : 0 ≤ m := Finset.sum_nonneg fun y _ => hπ y z
    have hs0 : 0 ≤ ∑ y, π y z * ‖w y‖ ^ 2 :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hπ y z) (sq_nonneg _)
    rcases hm0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      positivity
    · have hlaw : IsLaw fun y => m⁻¹ * π y z :=
        ⟨fun y => mul_nonneg (inv_nonneg.2 hm0) (hπ y z), by
          rw [← Finset.mul_sum, ← hm, inv_mul_cancel₀ hpos.ne']⟩
      have h := mutualInfo_dyadic_le hr hlaw hY hι w hw hL
      have h' := mul_le_mul_of_nonneg_left h hm0
      refine h'.trans (le_of_eq ?_)
      have e : ∑ y, m⁻¹ * π y z * ‖w y‖ ^ 2 = m⁻¹ * ∑ y, π y z * ‖w y‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [e, hl]
      field_simp
  refine (Finset.sum_le_sum fun z _ => hstep z).trans (le_of_eq ?_)
  have e1 : ∑ z, ∑ y, π y z = 1 := by rw [Finset.sum_comm]; exact hπ1
  have e2 : ∑ z, ∑ y, π y z * ‖w y‖ ^ 2 = ∑ y, (∑ z, π y z) * ‖w y‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, e1, e2]

end RefineBounds

/-! ### The iteration -/

section Iterate

universe u

/-- The alphabet of the observation after `n` steps: a point for `n = 0`, and at each step a
pair (dyadic bin, point of `Y`) is appended. -/
def RecObs (r : ℕ) (Y : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => RecObs r Y n × (Fin (20 * r + 1) × Y)

instance RecObs.instFintype (r : ℕ) (Y : Type u) [Fintype Y] : ∀ n, Fintype (RecObs r Y n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => @instFintypeProd _ _ (RecObs.instFintype r Y n) inferInstance

variable {Y : Type u} [Fintype Y] [DecidableEq Y] {ι : Type*} [Fintype ι]

/-- **The iterated observation.** `recObs r μ w L n y q = Pr[Y = y, Z_n = q]`: `Z_0` is constant,
and `Z_{n+1} = (Z_n, U_n)` where `U_n` is the observation with the dyadic bins at scale `L`
applied to the points `w n` on each fiber of `Z_n`. -/
noncomputable def recObs (r : ℕ) (μ : Y → ℝ) (w : ℕ → Y → EuclideanSpace ℝ ι) (L : ℝ) :
    (n : ℕ) → Y → RecObs r Y n → ℝ
  | 0 => fun y _ => μ y
  | n + 1 => refineObs (dyadicBin r (w n) L) (recObs r μ w L n) (w n) L

theorem recObs_nonneg {r : ℕ} {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y)
    (w : ℕ → Y → EuclideanSpace ℝ ι) (L : ℝ) (n : ℕ) (y : Y) (q : RecObs r Y n) :
    0 ≤ recObs r μ w L n y q := by
  cases n with
  | zero => exact hμ y
  | succ n => exact refineObs_nonneg _ _ _ L y q

/-- The marginal of `Y` under the iterated observation is `μ`. -/
theorem sum_recObs {r : ℕ} {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y) (w : ℕ → Y → EuclideanSpace ℝ ι)
    {L : ℝ} (hL : 0 < L) (n : ℕ) (y : Y) : ∑ q, recObs r μ w L n y q = μ y := by
  induction n with
  | zero =>
    show ∑ _q : PUnit, μ y = μ y
    simp
  | succ n ih =>
    exact (sum_refineObs _ (recObs_nonneg hμ w L n) (w n) hL y).trans ih

/-- **The information of the iterated observation.** Let `r ≥ 2`, `μ` a probability law on at
most `2^r` points, the vectors `w_i(y)` in dimension at most `r + 1` with `‖w_i(y)‖ ≤ r^{10}` and
`E[‖w_i‖²] ≤ D` for every `i`, and `L ≥ 1`. Then
`I(Y; Z_n) ≤ n · 28 (1 + D / L) log²(2r)`. -/
theorem mutualInfo_recObs_le {r : ℕ} (hr : 2 ≤ r) {μ : Y → ℝ} (hμ : IsLaw μ)
    (hY : Fintype.card Y ≤ 2 ^ r) (hι : Fintype.card ι ≤ r + 1)
    (w : ℕ → Y → EuclideanSpace ℝ ι) (hw : ∀ i y, ‖w i y‖ ≤ (r : ℝ) ^ 10) {L : ℝ} (hL : 1 ≤ L)
    {D : ℝ} (hD : ∀ i, ∑ y, μ y * ‖w i y‖ ^ 2 ≤ D) (n : ℕ) :
    mutualInfo (recObs r μ w L n) ≤ n * (28 * (1 + D / L) * Real.log (2 * r) ^ 2) := by
  have hL0 : 0 < L := by linarith
  induction n with
  | zero =>
    have h : mutualInfo (recObs r μ w L 0) = 0 := by
      show mutualInfo (fun (y : Y) (_ : PUnit) => μ y) = 0
      simp only [mutualInfo, Finset.univ_unique, Finset.sum_singleton, hμ.2, mul_one]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : μ y = 0
      · simp [hy]
      · simp [div_self hy]
    simp [h]
  | succ n ih =>
    have h1 := mutualInfo_refineObs_le hr (recObs_nonneg (r := r) hμ.1 w L n)
      (by simp only [sum_recObs hμ.1 w hL0]; exact hμ.2) hY hι (w n) (hw n) hL
    simp only [sum_recObs hμ.1 w hL0] at h1
    have h2 : 28 * (1 + (∑ y, μ y * ‖w n y‖ ^ 2) / L) * Real.log (2 * r) ^ 2 ≤
        28 * (1 + D / L) * Real.log (2 * r) ^ 2 := by
      have := div_le_div_of_nonneg_right (hD n) hL0.le
      gcongr
    push_cast
    have h3 : mutualInfo (recObs r μ w L (n + 1)) ≤ mutualInfo (recObs r μ w L n) +
        28 * (1 + (∑ y, μ y * ‖w n y‖ ^ 2) / L) * Real.log (2 * r) ^ 2 := h1
    linarith

/-- **The averaged posterior covariance along the iteration.** Let `μ` be nonnegative weights,
`L > 0`, and for each step `i` let `g_{i,j}` be vectors with `⟨g_{i,j}, w_i(y)⟩ ∈ {0, 1}`. Suppose
the second moment of `w_0` is at most `E_0 I`, and that for every `i` and every vector `h` there
are coefficients `c` (for constants `E_0, κ, δ ≥ 0`) with `‖∑_j c_j g_{i,j}^{⊗3}‖_HS² ≤ κ ‖h‖²` and
`E[(⟨h, w_{i+1}⟩ - ⟨∑_j c_j g_{i,j}, w_i⟩)²] ≤ δ ‖h‖²`. Then for every `n` and `u`,
`E[Var(⟨u, w_n⟩ ∣ Z_n)] ≤ (qⁿ E_0 + 2 δ ∑_{i<n} qⁱ) ‖u‖²`, `q = 8 L² κ`. -/
theorem condVar_recObs_le {J : Type*} [Fintype J] {r : ℕ} {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y)
    (w : ℕ → Y → EuclideanSpace ℝ ι) {L : ℝ} (hL : 0 < L) (g : ℕ → J → EuclideanSpace ℝ ι)
    (hg : ∀ i j y, ⟪g i j, w i y⟫_ℝ = 0 ∨ ⟪g i j, w i y⟫_ℝ = 1) {E₀ κ δ : ℝ} (hE₀ : 0 ≤ E₀)
    (hκ : 0 ≤ κ) (hδ : 0 ≤ δ)
    (h0 : ∀ u : EuclideanSpace ℝ ι, ∑ y, μ y * ⟪u, w 0 y⟫_ℝ ^ 2 ≤ E₀ * ‖u‖ ^ 2)
    (hstep : ∀ (i : ℕ) (h : EuclideanSpace ℝ ι), ∃ c : J → ℝ,
      cubicNormSq c (g i) ≤ κ * ‖h‖ ^ 2 ∧
      ∑ y, μ y * (⟪h, w (i + 1) y⟫_ℝ - ⟪∑ j, c j • g i j, w i y⟫_ℝ) ^ 2 ≤ δ * ‖h‖ ^ 2)
    (n : ℕ) (u : EuclideanSpace ℝ ι) :
    condVar (recObs r μ w L n) (fun y => ⟪u, w n y⟫_ℝ) ≤
      ((8 * L ^ 2 * κ) ^ n * E₀ + 2 * δ * ∑ i ∈ Finset.range n, (8 * L ^ 2 * κ) ^ i) *
        ‖u‖ ^ 2 := by
  set q := 8 * L ^ 2 * κ with hq
  have hq0 : 0 ≤ q := by positivity
  induction n generalizing u with
  | zero =>
    refine (condVar_le (recObs_nonneg hμ w L 0) _ fun _ => 0).trans ?_
    have h : ∑ z : RecObs r Y 0, ∑ y, recObs r μ w L 0 y z * (⟪u, w 0 y⟫_ℝ - 0) ^ 2 =
        ∑ y, μ y * ⟪u, w 0 y⟫_ℝ ^ 2 := by
      show ∑ _z : PUnit, ∑ y, μ y * (⟪u, w 0 y⟫_ℝ - 0) ^ 2 = _
      simp
    rw [h]
    simpa using h0 u
  | succ n ih =>
    obtain ⟨c, hc1, hc2⟩ := hstep n u
    set e := q ^ n * E₀ + 2 * δ * ∑ i ∈ Finset.range n, q ^ i with he
    have he0 : 0 ≤ e := by
      have : 0 ≤ ∑ i ∈ Finset.range n, q ^ i := Finset.sum_nonneg fun i _ => pow_nonneg hq0 i
      positivity
    have h1 : condVar (recObs r μ w L (n + 1)) (fun y => ⟪u, w (n + 1) y⟫_ℝ) ≤
        8 * L ^ 2 * (e * cubicNormSq c (g n)) + 2 * (δ * ‖u‖ ^ 2) :=
      condVar_refineObs_next_le (dyadicBin r (w n) L) (recObs_nonneg hμ w L n) (w n) hL (g n) c
        (hg n) ih (fun y => ⟪u, w (n + 1) y⟫_ℝ) (by simpa only [sum_recObs hμ w hL] using hc2)
    have h2 : e * cubicNormSq c (g n) ≤ e * (κ * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hc1 he0
    have h3 : q ^ (n + 1) * E₀ + 2 * δ * ∑ i ∈ Finset.range (n + 1), q ^ i = q * e + 2 * δ := by
      have hs : ∑ i ∈ Finset.range (n + 1), q ^ i = q * ∑ i ∈ Finset.range n, q ^ i + 1 := by
        rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
        congr 1
        exact Finset.sum_congr rfl fun i _ => pow_succ' q i
      rw [hs, he, pow_succ]
      ring
    rw [h3]
    have h4 : 8 * L ^ 2 * (e * (κ * ‖u‖ ^ 2)) = q * e * ‖u‖ ^ 2 := by rw [hq]; ring
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 8 * L ^ 2)]

end Iterate

end CommunicationComplexity.CubeRootRank
