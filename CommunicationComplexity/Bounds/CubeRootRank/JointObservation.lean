import CommunicationComplexity.Bounds.CubeRootRank.ObservationCompose

/-!
# Several observations, conditionally independent given `Y`

The first step of the terminal stage of Song–Zhang's lemma "From local predictions to a
rectangle" (Lemma 3.11, analytic milestone 6 of `docs/plans/CUBE_ROOT_RANK_PLAN.md`): the
observations of the selected anchors are taken conditionally independent given `Y`, and their
joint output `Z = (Z_k)_k` satisfies `I(Y; Z) ≤ ∑_k I(Y; Z_k)` (the paper's
Eqs. (conditional entropy), (entropy deficit) and (joint information)) and refines each
`Z_k` for the averaged conditional variance.

## Setting

As in `Prediction.lean`: finite index types, a joint law of `(Y, Z)` is a function
`π : Y → Z → ℝ` of nonnegative weights, and `mutualInfo` (`PredictionInformation.lean`) is the
mutual information in nats. `μ : Y → ℝ` is a **positive** probability law (`IsLaw μ` and
`0 < μ y`), as in the paper. The channels are indexed by a finite type `K` (the paper's
`j = 1, …, m`, with repetitions allowed); channel `k` has the finite output type `Z k` and joint
weights `π k : Y → Z k → ℝ` with first marginal `μ` (`∑_u π k y u = μ y`).

* `jointObs μ π y z = μ y ∏_k (π k y (z k) / μ y)` is the joint law of `Y` and
  `Z = (Z_k)_k ∈ ∏_k Z k`: given `Y = y` the outputs are independent with the conditional laws
  `π k y · / μ y`. The information and variance results below assume `μ y > 0` for every `y`,
  so the division is by a positive number there; `jointObs_nonneg` needs only `μ ≥ 0` (a row
  with `μ y = 0` has weight `0`).

## Results

* `sum_jointObs`: the first marginal of the joint law is `μ`.
* `sum_jointObs_mul`: the marginal of `(Y, Z_j)`: `∑_z p(y, z) g(z_j) = ∑_u π_j(y, u) g(u)`.
* `pos_of_jointObs_pos`: on the support of the joint law every channel weight is positive.
* `condVar_jointObs_le`: `Z` refines each `Z_j`:
  `E[Var(f(Y) ∣ Z)] ≤ E[Var(f(Y) ∣ Z_j)]`.
* `Terminal.klSum_nonneg`: Gibbs' inequality for weights.
* `mutualInfo_jointObs_le`: **`I(Y; Z) ≤ ∑_k I(Y; Z_k)`**.

## Differences from the paper

* The paper proves `I(Y; Z) ≤ ∑_j I(Y; Z_j)` through entropies: `H(Z ∣ Y) = ∑_j H(Z_j ∣ Y)` and
  `∑_j H(Z_j) - H(Z) = KL(p_Z ‖ ⊗_j p_{Z_j}) ≥ 0`. Here the same identity is proved directly on
  the sums defining the mutual informations (no entropy is defined): the proof of
  `mutualInfo_jointObs_le` shows `∑_k I(Y; Z_k) = I(Y; Z) + KL(p_Z ‖ ⊗_k p_{Z_k})`, termwise on
  the support of the joint law, and the relative entropy is nonnegative by Gibbs' inequality
  (`Terminal.klSum_nonneg`, proved from `log x ≥ 1 - 1/x`).
* The refinement `C_* ⪯ C_x` of the paper is stated for one test function at a time
  (`condVar_jointObs_le`); its matrix form is in `PosteriorSelection.lean`.
* The channels may have different output types `Z k` and the index set `K` is any finite type
  (the paper's `x_1, …, x_m` with repetitions is `K = Fin m`).

## Not proved

Nothing of this step is missing. Entropy and conditional entropy are not defined here.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix

namespace Terminal

variable {ι : Type*} [Fintype ι]

/-- **Gibbs' inequality for weights.** If `q, Q ≥ 0`, `Q` is positive wherever `q` is, and
`∑ Q ≤ ∑ q`, then `KL(q ‖ Q) = ∑ q log(q / Q) ≥ 0`. -/
theorem klSum_nonneg {q Q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hQ : ∀ i, 0 ≤ Q i)
    (hpos : ∀ i, 0 < q i → 0 < Q i) (hsum : ∑ i, Q i ≤ ∑ i, q i) : 0 ≤ klSum q Q := by
  have h : ∀ i, q i - Q i ≤ q i * Real.log (q i / Q i) := by
    intro i
    rcases (hq i).eq_or_lt with h0 | hp
    · rw [← h0]
      simp [hQ i]
    · have hQp := hpos i hp
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hp hQp)
      rw [inv_div] at h1
      have h2 : q i * (1 - Q i / q i) = q i - Q i := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]
  calc (0 : ℝ) ≤ ∑ i, (q i - Q i) := by rw [Finset.sum_sub_distrib]; linarith
    _ ≤ klSum q Q := Finset.sum_le_sum fun i _ => h i

end Terminal

section Joint

variable {Y K : Type*} [Fintype Y] [Fintype K] [DecidableEq K] {Z : K → Type*}
  [∀ k, Fintype (Z k)]

/-- **The joint observation.** The joint weights of `Y` and `Z = (Z_k)_k`, where the outputs
`Z_k` are conditionally independent given `Y` with the conditional laws `π k y · / μ y`:
`Pr[Y = y, Z = z] = μ y ∏_k (π k y (z k) / μ y)`. The information and variance results assume
`μ y > 0` for every `y`; `jointObs_nonneg` needs only `μ ≥ 0`. -/
noncomputable def jointObs (μ : Y → ℝ) (π : (k : K) → Y → Z k → ℝ) (y : Y)
    (z : (k : K) → Z k) : ℝ :=
  μ y * ∏ k, (π k y (z k) / μ y)

omit [Fintype Y] [DecidableEq K] [∀ k, Fintype (Z k)] in
theorem jointObs_nonneg {μ : Y → ℝ} (hμ : ∀ y, 0 ≤ μ y) {π : (k : K) → Y → Z k → ℝ}
    (hπ0 : ∀ k y u, 0 ≤ π k y u) (y : Y) (z : (k : K) → Z k) : 0 ≤ jointObs μ π y z :=
  mul_nonneg (hμ y) (Finset.prod_nonneg fun k _ => div_nonneg (hπ0 k y (z k)) (hμ y))

omit [Fintype Y] in
/-- The first marginal of the joint observation is `μ`. -/
theorem sum_jointObs {μ : Y → ℝ} {π : (k : K) → Y → Z k → ℝ} {y : Y} (hμ : μ y ≠ 0)
    (hπ : ∀ k, ∑ u, π k y u = μ y) : ∑ z, jointObs μ π y z = μ y := by
  simp only [jointObs]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun k u => π k y u / μ y)]
  have h : ∀ k, ∑ u, π k y u / μ y = 1 := fun k => by
    rw [← Finset.sum_div, hπ k, div_self hμ]
  simp [h]

omit [Fintype Y] in
/-- **The marginal of `(Y, Z_j)`.** For every function `g` of the `j`-th output,
`∑_z Pr[Y = y, Z = z] g(z_j) = ∑_u π_j(y, u) g(u)`. -/
theorem sum_jointObs_mul {μ : Y → ℝ} {π : (k : K) → Y → Z k → ℝ} {y : Y} (hμ : μ y ≠ 0)
    (hπ : ∀ k, ∑ u, π k y u = μ y) (j : K) (g : Z j → ℝ) :
    ∑ z, jointObs μ π y z * g (z j) = ∑ u, π j y u * g u := by
  set G : (k : K) → Z k → ℝ := Function.update (fun _ _ => (1 : ℝ)) j g with hG
  have hGprod : ∀ z : (k : K) → Z k, ∏ k, G k (z k) = g (z j) := by
    intro z
    rw [Finset.prod_eq_single j (fun k _ hk => by simp [hG, Function.update_of_ne hk])
      (by simp)]
    simp [hG]
  have h1 : ∀ z : (k : K) → Z k, jointObs μ π y z * g (z j) =
      μ y * ∏ k, (π k y (z k) / μ y * G k (z k)) := by
    intro z
    rw [Finset.prod_mul_distrib, hGprod, jointObs, mul_assoc]
  simp_rw [h1]
  rw [← Finset.mul_sum, ← Fintype.prod_sum (fun k u => π k y u / μ y * G k u)]
  rw [Finset.prod_eq_single j (fun k _ hk => ?_) (by simp)]
  · simp only [hG, Function.update_self]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    field_simp
  · simp only [hG, Function.update_of_ne hk, mul_one]
    rw [← Finset.sum_div, hπ k, div_self hμ]

omit [Fintype Y] [DecidableEq K] [∀ k, Fintype (Z k)] in
/-- On the support of the joint law every channel weight is positive. -/
theorem pos_of_jointObs_pos {μ : Y → ℝ} {π : (k : K) → Y → Z k → ℝ}
    (hπ0 : ∀ k y u, 0 ≤ π k y u) {y : Y} {z : (k : K) → Z k} (h : 0 < jointObs μ π y z)
    (k : K) : 0 < π k y (z k) := by
  rcases (hπ0 k y (z k)).eq_or_lt with h0 | hp
  · exfalso
    have h2 : ∏ k, (π k y (z k) / μ y) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by rw [← h0, zero_div])
    rw [jointObs, h2, mul_zero] at h
    exact lt_irrefl _ h
  · exact hp

/-- **The joint observation refines each observation**: `E[Var(f(Y) ∣ Z)] ≤ E[Var(f(Y) ∣ Z_j)]`.
The proof predicts `f(Y)` from `Z` by the conditional mean of `f(Y)` given `Z_j = z_j`. -/
theorem condVar_jointObs_le {μ : Y → ℝ} (hμ : ∀ y, 0 < μ y) {π : (k : K) → Y → Z k → ℝ}
    (hπ0 : ∀ k y u, 0 ≤ π k y u) (hπ : ∀ k y, ∑ u, π k y u = μ y) (j : K) (f : Y → ℝ) :
    condVar (jointObs μ π) f ≤ condVar (π j) f := by
  set mj : Z j → ℝ := fun u => (∑ y', π j y' u * f y') / ∑ y', π j y' u with hmj
  refine (condVar_le (jointObs_nonneg (fun y => (hμ y).le) hπ0) f
    fun z => mj (z j)).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  have h : ∀ y, ∑ z, jointObs μ π y z * (f y - mj (z j)) ^ 2 =
      ∑ u, π j y u * (f y - mj u) ^ 2 :=
    fun y => sum_jointObs_mul (hμ y).ne' (fun k => hπ k y) j (fun u => (f y - mj u) ^ 2)
  simp_rw [h]
  rw [condVar, Finset.sum_comm]

/-- **Subadditivity of the information of conditionally independent observations**:
`I(Y; Z) ≤ ∑_k I(Y; Z_k)` for the joint observation `Z = (Z_k)_k` of the channels `π k`,
under a positive probability law `μ` of `Y`. -/
theorem mutualInfo_jointObs_le {μ : Y → ℝ} (hμ : IsLaw μ) (hμpos : ∀ y, 0 < μ y)
    {π : (k : K) → Y → Z k → ℝ} (hπ0 : ∀ k y u, 0 ≤ π k y u)
    (hπ : ∀ k y, ∑ u, π k y u = μ y) :
    mutualInfo (jointObs μ π) ≤ ∑ k, mutualInfo (π k) := by
  set p := jointObs μ π with hp
  set q : ((k : K) → Z k) → ℝ := fun z => ∑ y, p y z with hq
  set qk : (k : K) → Z k → ℝ := fun k u => ∑ y, π k y u with hqk
  set Q : ((k : K) → Z k) → ℝ := fun z => ∏ k, qk k (z k) with hQ
  have hp0 : ∀ y z, 0 ≤ p y z := jointObs_nonneg (fun y => (hμpos y).le) hπ0
  have hpμ : ∀ y, ∑ z, p y z = μ y := fun y => sum_jointObs (hμpos y).ne' (fun k => hπ k y)
  have hqk0 : ∀ k u, 0 ≤ qk k u := fun k u => Finset.sum_nonneg fun y _ => hπ0 k y u
  -- positivity on the support
  have hsupp : ∀ y z, 0 < p y z → 0 < q z ∧ 0 < Q z ∧ ∀ k, 0 < qk k (z k) := by
    intro y z hpos
    have hk : ∀ k, 0 < qk k (z k) := fun k =>
      (pos_of_jointObs_pos hπ0 hpos k).trans_le
        (Finset.single_le_sum (fun y _ => hπ0 k y (z k)) (Finset.mem_univ y))
    exact ⟨hpos.trans_le (Finset.single_le_sum (fun y' _ => hp0 y' z) (Finset.mem_univ y)),
      Finset.prod_pos fun k _ => hk k, hk⟩
  -- the joint information
  have hI : mutualInfo p = ∑ y, ∑ z, p y z * Real.log (p y z / (μ y * q z)) := by
    simp only [mutualInfo, hpμ, hq]
  -- each channel information as a sum over the joint law
  have hIk : ∀ k, mutualInfo (π k) =
      ∑ y, ∑ z, p y z * Real.log (π k y (z k) / (μ y * qk k (z k))) := by
    intro k
    simp only [mutualInfo, hπ k]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact (sum_jointObs_mul (hμpos y).ne' (fun k => hπ k y) k
      (fun u => Real.log (π k y u / (μ y * qk k u)))).symm
  -- the termwise identity
  have hterm : ∀ y z, ∑ k, p y z * Real.log (π k y (z k) / (μ y * qk k (z k))) =
      p y z * Real.log (p y z / (μ y * q z)) + p y z * Real.log (q z / Q z) := by
    intro y z
    rcases (hp0 y z).eq_or_lt with h0 | hpos
    · simp [← h0]
    · obtain ⟨hqz, hQz, hk⟩ := hsupp y z hpos
      have hπk : ∀ k, 0 < π k y (z k) := pos_of_jointObs_pos hπ0 hpos
      have hμy := hμpos y
      rw [← Finset.mul_sum, ← mul_add]
      congr 1
      rw [← Real.log_prod (fun k _ => (div_pos (hπk k) (mul_pos hμy (hk k))).ne'),
        ← Real.log_mul (by positivity) (by positivity)]
      congr 1
      have h1 : ∏ k, π k y (z k) / (μ y * qk k (z k)) = (∏ k, (π k y (z k) / μ y)) / Q z := by
        rw [hQ, ← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun k _ => by rw [div_div]
      have h2 : p y z = μ y * ∏ k, (π k y (z k) / μ y) := rfl
      rw [h1, h2]
      field_simp
  -- the relative entropy of the output law from the product of its marginals
  have hsumq : ∑ z, q z = 1 := by
    rw [hq, Finset.sum_comm]
    simp only [hpμ]
    exact hμ.2
  have hsumQ : ∑ z, Q z = 1 := by
    rw [hQ, ← Fintype.prod_sum qk]
    have h : ∀ k, ∑ u, qk k u = 1 := fun k => by
      rw [hqk, Finset.sum_comm]
      simp only [hπ k]
      exact hμ.2
    simp [h]
  have hKL : 0 ≤ klSum q Q := by
    refine Terminal.klSum_nonneg (fun z => Finset.sum_nonneg fun y _ => hp0 y z)
      (fun z => Finset.prod_nonneg fun k _ => hqk0 k (z k)) (fun z hz => ?_)
      (by rw [hsumq, hsumQ])
    obtain ⟨y, -, hy⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
      (f := fun _ => (0 : ℝ)) (g := fun y => p y z) (by simpa using hz)
    exact (hsupp y z hy).2.1
  have hdef : ∑ y, ∑ z, p y z * Real.log (q z / Q z) = klSum q Q := by
    rw [klSum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul]
  have htotal : ∑ k, mutualInfo (π k) = mutualInfo p + klSum q Q := by
    simp only [hIk]
    rw [Finset.sum_comm]
    simp only [← hdef, hI]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => hterm y z
  linarith

end Joint

end CommunicationComplexity.CubeRootRank
