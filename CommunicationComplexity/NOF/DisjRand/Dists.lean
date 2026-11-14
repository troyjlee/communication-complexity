import CommunicationComplexity.NOF.DisjRand.Hist

/-!
# The distributions of [She13] §4.1 on histograms

Stage 5 of `NOF_DISJ_RAND_PLAN.md` (§1.3, §2.2.1). Source: [She13] A. Sherstov, *Communication
lower bounds using directional derivatives*, STOC 2013 (ECCC TR13-005), §2 (Fact 2.1) and §4.1,
pp. 33–38.

Distributions are nonnegative real functions on finite types; the support, `‖·‖₁` and conical
combinations are taken literally ([She13] §2: "distributions are real functions"). Every
distribution of §4.1 is built from uniform arrangements of histograms (`P1.arrW`,
`NOF/DisjRand/Hist.lean`).

## Finite distributions and the Hellinger distance

* `P1.IsDist f`, `P1.l1Norm f = Σ |f|`, `P1.piDist μ` (independent product), `P1.sum_piDist`.
* `P1.bhatt μ ν = Σ √(μ ν)` and `P1.hellSq μ ν = 1 − Σ √(μ ν)` ([She13] p. 12: `H(μ, ν)²`).
* [She13] Fact 2.1(ii), upper half, squared: `‖μ − ν‖₁² ≤ 8 H(μ, ν)²` (`P1.l1_sq_le_eight_hellSq`),
  i.e. `‖μ − ν‖₁ ≤ 2√2 H`, through `|μ − ν| = |√μ − √ν| (√μ + √ν)` and Cauchy–Schwarz.
  Lower half: `2 H(μ, ν)² ≤ ‖μ − ν‖₁` (`P1.two_hellSq_le_l1`), from `μ + ν − 2√(μν) ≤ |μ − ν|`.
* [She13] Fact 2.1(iii): `1 − H²(⊗μᵢ, ⊗νᵢ) = ∏ (1 − H²(μᵢ, νᵢ))` (`P1.one_sub_hellSq_piDist`)
  and `H²(⊗μᵢ, ⊗νᵢ) ≤ Σ H²(μᵢ, νᵢ)` (`P1.hellSq_piDist_le`).

## `μ_{k,m}` and `λ_{k,m}`

* `P1.MuSpace k m`: pairs `(A, B)` of `k`-row matrices of widths `gammaLen k (2m)` and `bLen k m`.
  `P1.mu k m`: choose `M ∈ {T_k, F_k}` (a fair bit `b`), then independent uniform arrangements of
  `hist A = gammaHist k (2m) b = 1_M + 2m · 1_{H'_k}` and `hist B = bHist k m b = 1_M + m · 1_{H_k}`
  ([She13] p. 34). `P1.sum_mu`: it is a distribution; `P1.sum_mu_fst`: its first marginal is
  `γ = π_{k,2m}` ([She13] p. 46).
* `P1.LamSpace k m`: pairs of `(k+1)`-row matrices of the same widths. Row `k − 1` is [She13]'s
  row `k` (`a`, `b`) and row `k` its row `k + 1` (`a'`, `b'`). `P1.view₁ X = [A; a]` (rows
  `0, …, k − 1`) and `P1.view₂ X = [A; a']` (row `k − 1` replaced by row `k`); `P1.TopEq` says two
  `k`-row matrices agree on their first `k − 1` rows, and `P1.muTop` is the marginal of `μ_{k,m}`
  on those rows. `P1.lam k m` ([She13] p. 35): the top `k − 1` rows from that marginal, then two
  conditionally independent completions, i.e. `μ(view₁) μ(view₂) / μ_top` where `μ_top > 0` and
  `0` elsewhere (the division is guarded by an explicit `if`).

## `ν^i_{k,m}`, `ν^i_{k,P}`, good pairs, `𝒢` (pp. 36–38)

* A column `v : Col (k + 1)` of a `(k+1)`-row matrix is `(z, ε, ε') = (topC v, rowA v, rowB v)`
  with `z : Col (k − 1)`; `colOf z ε ε'` rebuilds it (`colOf_topC`, `topC_colOf`, … for `k ≥ 1`).
* `P1.nu i k m` (Algorithm 3, on histograms): given the bits `f, f'`, Algorithm 3's output is a
  uniform arrangement of the column histogram of `[A_z]_z`, which is determined by the numbers of
  each pattern `(ε, ε')` in the rows `(a_z, a'_z)` (and `(b_z, b'_z)`). The random parts of
  `a_z, a'_z` are independent uniform arrangements of `0^{2m−1} 1^{2m−1}`, so their pattern counts
  are `(11, 10, 01, 00) = (J, 2m−1−J, 2m−1−J, J)` with `J` hypergeometric
  (`P1.hypW (2m−1) J = C(2m−1, J) C(2m−1, 2m−1−J) / C(4m−2, 2m−1)`); the fixed tails add
  `(1,1), (e_z, 0), (0, e'_z)`; the block `z = 1^{k−1}` is deterministic. Likewise for `b_z, b'_z`
  with `m − 1`. `P1.nuCountA`, `P1.nuCountB` are these histograms and `P1.eBit f z` is
  `e_z = f ⊕ z̄_1 ⊕ ⋯ ⊕ z̄_{k−1}`. (Only Stage 7 uses `ν^i_{k,m}`; Propositions 4.4–4.5 are its.)
* `P1.nuP i k m P` (Definition 4.6): `M_1, M_2 ∈ {T_{k−1}, F_{k−1}}` uniform (bits `b₁, b₂`), and
  uniform arrangements of the histograms `P1.nuHistA k P b₁ b₂` and `P1.nuHistB i k P b₁ b₂`: the
  block of bottom rows `10` holds `M_1 + P_1`, `01` holds `M_2 + P_2`, `00` holds
  `M̄_1 + M̄_2 + P_3` and `11` holds `P_4` (and for `B` with `i = 0` the same with `P_5, …, P_8`;
  with `i = 1`: `M̄_2 + P_5`, `M̄_1 + P_6`, `P_7`, `M_1 + M_2 + P_8`). `P : Fin 8 → Col (k−1) → ℕ`
  lists the histograms of `P_1, …, P_8` (index `j` is `P_{j+1}`).
* `P1.IsGoodM k m' x` (`(k, m, α)`-good with `m' = ⌈(1−α) m / 2⌉ = P1.mPrime α m`, `P1.IsGood`):
  `hist A ≥ P1.goodReqA k m'` (each `(z, 1, 0)`, `(z, 0, 1)` with `z ≠ 1^{k−1}` at least `2m'`
  times, each `(z, 0, 0)` at least `2m'` times) and every column of `B` at least `m'` times.
* `P1.InG i k m α P`: `ν^i_{k,P} ∈ 𝒢^i_{k,m,α}`, i.e. `ν^i_{k,P}` is a probability distribution on
  the sample space of `λ_{k,m}` (its histograms have the widths of `λ`'s matrices; then
  `P1.sum_nuP` gives total mass `1`) and is supported on good pairs.
* `P1.inG_iff` (**Proposition 4.7**, `k ≥ 2`): `ν^i_{k,P} ∈ 𝒢` iff the widths match and
  `H'_{k−1,2m'} ⊑ P_1, P_2`, `H_{k−1,2m'} ⊑ P_3`, `H_{k−1,m'} ⊑ P_5, …, P_8`. For "⟹" choose
  `M_1, M_2` avoiding a given column (`P1.exists_tfHist_eq_zero`).

Helpers live in `CommunicationComplexity.NOF.DisjRand.P1`.
-/

namespace CommunicationComplexity.NOF.DisjRand

open Finset

namespace P1

/-! ### Finite distributions -/

section Finite

variable {Ω : Type*} [Fintype Ω]

/-- A probability distribution on a finite type: nonnegative weights with total mass `1`. -/
def IsDist (f : Ω → ℝ) : Prop := (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1

theorem IsDist_def (f : Ω → ℝ) : IsDist f = ((∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1) :=
  rfl

/-- `‖f‖₁ = Σ |f|`. -/
def l1Norm (f : Ω → ℝ) : ℝ := ∑ x, |f x|

theorem l1Norm_def (f : Ω → ℝ) : l1Norm f = ∑ x, |f x| :=
  rfl

/-- The independent product of a family of distributions. -/
def piDist {ι : Type*} [Fintype ι] {Ω : ι → Type*} (μ : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) : ℝ :=
  ∏ i, μ i (x i)

theorem piDist_def {ι : Type*} [Fintype ι] {Ω : ι → Type*} (μ : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) :
    piDist μ x = ∏ i, μ i (x i) :=
  rfl

theorem sum_piDist {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (μ : ∀ i, Ω i → ℝ) : ∑ x, piDist μ x = ∏ i, ∑ y, μ i y :=
  (Fintype.prod_sum μ).symm

end Finite

/-! ### The Hellinger distance ([She13] §2, Fact 2.1) -/

section Hellinger

variable {Ω : Type*} [Fintype Ω]

/-- The Bhattacharyya coefficient `Σ √(μ ν)`. -/
noncomputable def bhatt (μ ν : Ω → ℝ) : ℝ := ∑ x, Real.sqrt (μ x * ν x)

theorem bhatt_def (μ ν : Ω → ℝ) : bhatt μ ν = ∑ x, Real.sqrt (μ x * ν x) :=
  rfl

/-- The squared Hellinger distance `H(μ, ν)² = 1 − Σ √(μ ν)` ([She13] p. 12). -/
noncomputable def hellSq (μ ν : Ω → ℝ) : ℝ := 1 - bhatt μ ν

theorem hellSq_def (μ ν : Ω → ℝ) : hellSq μ ν = 1 - bhatt μ ν :=
  rfl

theorem bhatt_nonneg (μ ν : Ω → ℝ) : 0 ≤ bhatt μ ν :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- `Σ √(μ ν) ≤ 1` for distributions (`√(ab) ≤ (a + b)/2`). -/
theorem bhatt_le_one {μ ν : Ω → ℝ} (hμ : IsDist μ) (hν : IsDist ν) : bhatt μ ν ≤ 1 := by
  have h : ∀ x, Real.sqrt (μ x * ν x) ≤ (μ x + ν x) / 2 := fun x => by
    rw [Real.sqrt_le_left (by linarith [hμ.1 x, hν.1 x])]
    nlinarith [sq_nonneg (μ x - ν x)]
  calc bhatt μ ν ≤ ∑ x, (μ x + ν x) / 2 := Finset.sum_le_sum fun x _ => h x
    _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, hμ.2, hν.2]; norm_num

theorem hellSq_nonneg {μ ν : Ω → ℝ} (hμ : IsDist μ) (hν : IsDist ν) : 0 ≤ hellSq μ ν := by
  unfold hellSq; linarith [bhatt_le_one hμ hν]

theorem hellSq_le_one (μ ν : Ω → ℝ) : hellSq μ ν ≤ 1 := by
  unfold hellSq; linarith [bhatt_nonneg μ ν]

/-- **[She13] Fact 2.1(ii)**, upper half, squared: `‖μ − ν‖₁² ≤ 8 H(μ, ν)²`, i.e.
`‖μ − ν‖₁ ≤ 2√2 H(μ, ν)`. -/
theorem l1_sq_le_eight_hellSq {μ ν : Ω → ℝ} (hμ : IsDist μ) (hν : IsDist ν) :
    (∑ x, |μ x - ν x|) ^ 2 ≤ 8 * hellSq μ ν := by
  set a : Ω → ℝ := fun x => Real.sqrt (μ x)
  set b : Ω → ℝ := fun x => Real.sqrt (ν x)
  have ha : ∀ x, a x ^ 2 = μ x := fun x => Real.sq_sqrt (hμ.1 x)
  have hb : ∀ x, b x ^ 2 = ν x := fun x => Real.sq_sqrt (hν.1 x)
  have hab : ∀ x, a x * b x = Real.sqrt (μ x * ν x) := fun x =>
    (Real.sqrt_mul (hμ.1 x) _).symm
  have h1 : ∀ x, |μ x - ν x| = |a x - b x| * (a x + b x) := fun x => by
    rw [← ha, ← hb, show a x ^ 2 - b x ^ 2 = (a x - b x) * (a x + b x) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun x => |a x - b x|) (fun x => a x + b x)
  have hB : bhatt μ ν = ∑ x, a x * b x := Finset.sum_congr rfl fun x _ => (hab x).symm
  have hsq1 : ∑ x, |a x - b x| ^ 2 = 2 - 2 * bhatt μ ν := by
    simp only [sq_abs, sub_sq, hB, Finset.sum_add_distrib, Finset.sum_sub_distrib, ha, hb, hμ.2,
      hν.2, Finset.mul_sum]
    ring_nf
  have hsq2 : ∑ x, (a x + b x) ^ 2 = 2 + 2 * bhatt μ ν := by
    simp only [add_sq, hB, Finset.sum_add_distrib, ha, hb, hμ.2, hν.2, Finset.mul_sum]
    ring_nf
  have hle := bhatt_le_one hμ hν
  have hge := bhatt_nonneg μ ν
  simp only [← h1] at hcs
  rw [hsq1, hsq2] at hcs
  unfold hellSq
  nlinarith

/-- `√(∏ aᵢ) = ∏ √aᵢ` for nonnegative `aᵢ`. -/
theorem sqrt_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  rw [Real.sqrt_eq_iff_mul_self_eq (Finset.prod_nonneg hf)
    (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => (Real.mul_self_sqrt (hf i hi)).symm

/-- **Tensorization** ([She13] Fact 2.1(iii), the identity behind it): the Bhattacharyya
coefficient of products is the product. -/
theorem bhatt_piDist {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] {μ ν : ∀ i, Ω i → ℝ} (hμ : ∀ i x, 0 ≤ μ i x) (hν : ∀ i x, 0 ≤ ν i x) :
    bhatt (piDist μ) (piDist ν) = ∏ i, bhatt (μ i) (ν i) := by
  unfold bhatt piDist
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.prod_mul_distrib, sqrt_prod _ _ fun i _ => mul_nonneg (hμ i _) (hν i _)]

/-- `1 − H²(⊗μᵢ, ⊗νᵢ) = ∏ (1 − H²(μᵢ, νᵢ))`. -/
theorem one_sub_hellSq_piDist {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] {μ ν : ∀ i, Ω i → ℝ} (hμ : ∀ i x, 0 ≤ μ i x) (hν : ∀ i x, 0 ≤ ν i x) :
    1 - hellSq (piDist μ) (piDist ν) = ∏ i, (1 - hellSq (μ i) (ν i)) := by
  simp only [hellSq, sub_sub_cancel, bhatt_piDist hμ hν]

/-- `1 − ∏ (1 − xᵢ) ≤ Σ xᵢ` for `xᵢ ∈ [0, 1]`. -/
theorem one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) : 1 - ∏ i ∈ s, (1 - x i) ≤ ∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - x i) :=
      Finset.prod_nonneg fun i hi => by linarith [h1 i (Finset.mem_insert_of_mem hi)]
    have hP1 : ∏ i ∈ s, (1 - x i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => by linarith [h1 i (Finset.mem_insert_of_mem hi)])
        fun i hi => by linarith [h0 i (Finset.mem_insert_of_mem hi)]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    nlinarith

/-- **[She13] Fact 2.1(iii)**: `H²(⊗μᵢ, ⊗νᵢ) ≤ Σ H²(μᵢ, νᵢ)` for distributions. -/
theorem hellSq_piDist_le {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] {μ ν : ∀ i, Ω i → ℝ} (hμ : ∀ i, IsDist (μ i)) (hν : ∀ i, IsDist (ν i)) :
    hellSq (piDist μ) (piDist ν) ≤ ∑ i, hellSq (μ i) (ν i) := by
  have h := one_sub_hellSq_piDist (fun i => (hμ i).1) (fun i => (hν i).1)
  have := one_sub_prod_le_sum univ (fun i => hellSq (μ i) (ν i))
    (fun i _ => hellSq_nonneg (hμ i) (hν i)) (fun i _ => hellSq_le_one _ _)
  linarith

end Hellinger

/-! ### `μ_{k,m}` -/

variable {k m : ℕ}

/-- The sample space of `μ_{k,m}`: pairs `(A, B)` of `k`-row matrices with
`2^{k−1} + 2m (2^k − 1)` and `2^{k−1} + m 2^k` columns. -/
abbrev MuSpace (k m : ℕ) :=
  (Fin k → Fin (gammaLen k (2 * m)) → Bool) × (Fin k → Fin (bLen k m) → Bool)

/-- **`μ_{k,m}`** ([She13] p. 34): choose `M ∈ {T_k, F_k}` uniformly (`M = T_k` iff `b = true`)
and output `([M H'_{k,2m}]^↻, [M H_{k,m}]^↻)`, i.e. independent uniform arrangements of
`gammaHist k (2m) b` and `bHist k m b`. -/
noncomputable def mu (k m : ℕ) (x : MuSpace k m) : ℝ :=
  ∑ b : Bool, arrW (gammaHist k (2 * m) b) x.1 * arrW (bHist k m b) x.2 / 2

theorem mu_def (k m : ℕ) (x : MuSpace k m) :
    mu k m x = ∑ b : Bool, arrW (gammaHist k (2 * m) b) x.1 * arrW (bHist k m b) x.2 / 2 :=
  rfl

theorem mu_nonneg (x : MuSpace k m) : 0 ≤ mu k m x :=
  Finset.sum_nonneg fun _ _ => div_nonneg (mul_nonneg (arrW_nonneg _ _) (arrW_nonneg _ _))
    zero_le_two

/-- The first marginal of `μ_{k,m}` is `γ = π_{k,2m}` ([She13] p. 46), for `k ≥ 1`. -/
theorem sum_mu_fst (hk : 1 ≤ k) (A : Fin k → Fin (gammaLen k (2 * m)) → Bool) :
    ∑ B, mu k m (A, B) = gamma k (2 * m) A := by
  simp only [mu]
  rw [Finset.sum_comm, gamma_eq_arrW, Fintype.sum_bool]
  simp only [← Finset.sum_div, ← Finset.mul_sum, sum_arrW, size_bHist hk, ite_true, mul_one]
  ring

/-- `μ_{k,m}` is a probability distribution (`k ≥ 1`). -/
theorem sum_mu (hk : 1 ≤ k) : ∑ x, mu k m x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [sum_mu_fst hk, gamma_eq_arrW, ← Finset.sum_div, Finset.sum_add_distrib, sum_arrW,
    size_gammaHist hk, ite_true]
  norm_num

/-! ### `λ_{k,m}` -/

/-- The sample space of `λ_{k,m}`, `ν^i_{k,m}` and `ν^i_{k,P}`: pairs of `(k+1)`-row matrices with
the widths of `μ_{k,m}`. -/
abbrev LamSpace (k m : ℕ) :=
  (Fin (k + 1) → Fin (gammaLen k (2 * m)) → Bool) × (Fin (k + 1) → Fin (bLen k m) → Bool)

/-- `[A; a]`: rows `0, …, k − 1` of a `(k+1)`-row matrix `[A; a; a']`. -/
def view₁ {N : ℕ} (X : Fin (k + 1) → Fin N → Bool) : Fin k → Fin N → Bool :=
  fun p => X p.castSucc

theorem view₁_def {N : ℕ} (X : Fin (k + 1) → Fin N → Bool) : view₁ X = fun p => X p.castSucc :=
  rfl

/-- `[A; a']`: rows `0, …, k − 2` and `k` of `[A; a; a']`. -/
def view₂ {N : ℕ} (X : Fin (k + 1) → Fin N → Bool) : Fin k → Fin N → Bool :=
  fun p => if p.val + 1 = k then X (Fin.last k) else X p.castSucc

theorem view₂_def {N : ℕ} (X : Fin (k + 1) → Fin N → Bool) :
    view₂ X = fun p => if p.val + 1 = k then X (Fin.last k) else X p.castSucc :=
  rfl

/-- Two `k`-row matrices agree on their first `k − 1` rows. -/
def TopEq {N : ℕ} (Y Y' : Fin k → Fin N → Bool) : Prop :=
  ∀ p : Fin k, p.val + 1 < k → Y p = Y' p

theorem TopEq_def {N : ℕ} (Y Y' : Fin k → Fin N → Bool) :
    TopEq Y Y' = ∀ p : Fin k, p.val + 1 < k → Y p = Y' p :=
  rfl

instance {N : ℕ} (Y Y' : Fin k → Fin N → Bool) : Decidable (TopEq Y Y') := by
  unfold TopEq; infer_instance

/-- The marginal of `μ_{k,m}` on the first `k − 1` rows, at the top rows of `y`. -/
noncomputable def muTop (k m : ℕ) (y : MuSpace k m) : ℝ :=
  ∑ y' : MuSpace k m, if TopEq y.1 y'.1 ∧ TopEq y.2 y'.2 then mu k m y' else 0

theorem muTop_def (k m : ℕ) (y : MuSpace k m) :
    muTop k m y = ∑ y' : MuSpace k m, if TopEq y.1 y'.1 ∧ TopEq y.2 y'.2 then mu k m y' else 0 :=
  rfl

/-- **`λ_{k,m}`** ([She13] p. 35): draw the first `k − 1` rows of `(A, B)` from the marginal of
`μ_{k,m}`, then two conditionally independent completions `([A; a], [B; b])` and
`([A; a'], [B; b'])` from `μ_{k,m}`, and output `([A; a; a'], [B; b; b'])`. Its weight is
`μ([A; a], [B; b]) μ([A; a'], [B; b']) / μ_top(A, B)` when `μ_top(A, B) > 0`, and `0` otherwise. -/
noncomputable def lam (k m : ℕ) (x : LamSpace k m) : ℝ :=
  if 0 < muTop k m (view₁ x.1, view₁ x.2) then
    mu k m (view₁ x.1, view₁ x.2) * mu k m (view₂ x.1, view₂ x.2) /
      muTop k m (view₁ x.1, view₁ x.2)
  else 0

theorem lam_def (k m : ℕ) (x : LamSpace k m) :
    lam k m x = if 0 < muTop k m (view₁ x.1, view₁ x.2) then
      mu k m (view₁ x.1, view₁ x.2) * mu k m (view₂ x.1, view₂ x.2) /
        muTop k m (view₁ x.1, view₁ x.2)
    else 0 :=
  rfl

theorem lam_nonneg (x : LamSpace k m) : 0 ≤ lam k m x := by
  unfold lam
  split_ifs with h
  · exact div_nonneg (mul_nonneg (mu_nonneg _) (mu_nonneg _)) h.le
  · exact le_rfl

/-! ### Columns of `(k+1)`-row matrices -/

/-- The top `k − 1` entries `z` of a column of a `(k+1)`-row matrix. -/
def topC (v : Col (k + 1)) : Col (k - 1) := fun p => v ⟨p.val, by have := p.isLt; omega⟩

theorem topC_def (v : Col (k + 1)) :
    topC v = fun p : Fin (k - 1) => v ⟨p.val, by have := p.isLt; omega⟩ :=
  rfl

/-- Row `k − 1` of a column ([She13]'s row `k`: `a` or `b`). -/
def rowA (v : Col (k + 1)) : Bool := v ⟨k - 1, by omega⟩

theorem rowA_def (v : Col (k + 1)) : rowA v = v ⟨k - 1, by omega⟩ :=
  rfl

/-- Row `k` of a column ([She13]'s row `k + 1`: `a'` or `b'`). -/
def rowB (v : Col (k + 1)) : Bool := v (Fin.last k)

theorem rowB_def (v : Col (k + 1)) : rowB v = v (Fin.last k) :=
  rfl

/-- The column `(z, ε, ε')` of a `(k+1)`-row matrix. -/
def colOf (z : Col (k - 1)) (e e' : Bool) : Col (k + 1) :=
  fun p => if h : p.val < k - 1 then z ⟨p.val, h⟩ else if p.val = k - 1 then e else e'

theorem colOf_def (z : Col (k - 1)) (e e' : Bool) :
    colOf z e e' =
      fun p => if h : p.val < k - 1 then z ⟨p.val, h⟩ else if p.val = k - 1 then e else e' :=
  rfl

theorem topC_colOf (z : Col (k - 1)) (e e' : Bool) : topC (colOf z e e') = z := by
  funext p; simp [topC, colOf, p.isLt]

theorem rowA_colOf (z : Col (k - 1)) (e e' : Bool) : rowA (colOf z e e') = e := by
  simp [rowA, colOf]

theorem rowB_colOf (hk : 1 ≤ k) (z : Col (k - 1)) (e e' : Bool) : rowB (colOf z e e') = e' := by
  have h1 : ¬ k < k - 1 := by omega
  have h2 : k ≠ k - 1 := by omega
  simp only [rowB, colOf, Fin.val_last, h1, h2, dite_false, ite_false]

theorem colOf_topC (hk : 1 ≤ k) (v : Col (k + 1)) : colOf (topC v) (rowA v) (rowB v) = v := by
  funext p
  simp only [colOf, topC, rowA, rowB]
  split_ifs with h1 h2
  · rfl
  · congr 1; ext; simp; omega
  · congr 1; ext; simp; omega

/-! ### `ν^i_{k,m}` (Algorithm 3, on histograms) -/

/-- `e_z = f ⊕ z̄_1 ⊕ ⋯ ⊕ z̄_{k−1}`: `f` xor the parity of the number of zeros of `z`. -/
def eBit {j : ℕ} (f : Bool) (z : Col j) : Bool :=
  xor f (decide ((univ.filter fun p => z p = false).card % 2 = 1))

theorem eBit_def {j : ℕ} (f : Bool) (z : Col j) :
    eBit f z = xor f (decide ((univ.filter fun p => z p = false).card % 2 = 1)) :=
  rfl

/-- The probability that two independent uniform arrangements of `0^r 1^r` share exactly `j`
ones: `C(r, j) C(r, r − j) / C(2r, r)` (hypergeometric; the denominator is positive). -/
noncomputable def hypW (r j : ℕ) : ℝ :=
  ((r.choose j : ℝ) * (r.choose (r - j) : ℝ)) / ((2 * r).choose r : ℝ)

theorem hypW_def (r j : ℕ) :
    hypW r j = ((r.choose j : ℝ) * (r.choose (r - j) : ℝ)) / ((2 * r).choose r : ℝ) :=
  rfl

/-- The column histogram of Algorithm 3's `[A_z]_z` given `f, f'` and the numbers `J z` of
patterns `11` in the random parts of `(a_z, a'_z)`: random part `(J, 2m−1−J, 2m−1−J, J)` for
`(11, 10, 01, 00)`, tail `(1,1), (e_z, 0), (0, e'_z)`; for `z = 1^{k−1}` the rows
`[0^{2m−1} f 0]`, `[0^{2m−1} 0 f']`. -/
def nuCountA (k m : ℕ) (f f' : Bool) (J : Col (k - 1) → ℕ) (v : Col (k + 1)) : ℕ :=
  if topC v = allOnes (k - 1) then
    (if rowA v = false ∧ rowB v = false then 2 * m - 1 else 0) +
      (if rowA v = f ∧ rowB v = false then 1 else 0) +
      (if rowA v = false ∧ rowB v = f' then 1 else 0)
  else
    (if rowA v = rowB v then J (topC v) else 2 * m - 1 - J (topC v)) +
      (if rowA v = true ∧ rowB v = true then 1 else 0) +
      (if rowA v = eBit f (topC v) ∧ rowB v = false then 1 else 0) +
      (if rowA v = false ∧ rowB v = eBit f' (topC v) then 1 else 0)

theorem nuCountA_def (k m : ℕ) (f f' : Bool) (J : Col (k - 1) → ℕ) (v : Col (k + 1)) :
    nuCountA k m f f' J v =
      if topC v = allOnes (k - 1) then
        (if rowA v = false ∧ rowB v = false then 2 * m - 1 else 0) +
          (if rowA v = f ∧ rowB v = false then 1 else 0) +
          (if rowA v = false ∧ rowB v = f' then 1 else 0)
      else
        (if rowA v = rowB v then J (topC v) else 2 * m - 1 - J (topC v)) +
          (if rowA v = true ∧ rowB v = true then 1 else 0) +
          (if rowA v = eBit f (topC v) ∧ rowB v = false then 1 else 0) +
          (if rowA v = false ∧ rowB v = eBit f' (topC v) then 1 else 0) :=
  rfl

/-- The column histogram of Algorithm 3's `[B_z]_z` given `f, f'` and the numbers `J' z` of
patterns `11` in the random parts of `(b_z, b'_z)`: random part `(J', m−1−J', m−1−J', J')`, tail
`(ī, ī), (e_z, i), (i, e'_z)`. -/
def nuCountB (i : Bool) (k m : ℕ) (f f' : Bool) (J' : Col (k - 1) → ℕ) (v : Col (k + 1)) : ℕ :=
  (if rowA v = rowB v then J' (topC v) else m - 1 - J' (topC v)) +
    (if rowA v = !i ∧ rowB v = !i then 1 else 0) +
    (if rowA v = eBit f (topC v) ∧ rowB v = i then 1 else 0) +
    (if rowA v = i ∧ rowB v = eBit f' (topC v) then 1 else 0)

theorem nuCountB_def (i : Bool) (k m : ℕ) (f f' : Bool) (J' : Col (k - 1) → ℕ)
    (v : Col (k + 1)) :
    nuCountB i k m f f' J' v =
      (if rowA v = rowB v then J' (topC v) else m - 1 - J' (topC v)) +
        (if rowA v = !i ∧ rowB v = !i then 1 else 0) +
        (if rowA v = eBit f (topC v) ∧ rowB v = i then 1 else 0) +
        (if rowA v = i ∧ rowB v = eBit f' (topC v) then 1 else 0) :=
  rfl

/-- **`ν^i_{k,m}`** ([She13] Algorithm 3, p. 36), on histograms: fair bits `f, f'`; independent
hypergeometric pattern counts `J z` (for `z ≠ 1^{k−1}`; `J (1^{k−1}) = 0`) and `J' z`; then
independent uniform arrangements of `nuCountA` and `nuCountB`. `i = false` is `ν⁰`, `i = true`
is `ν¹`. -/
noncomputable def nu (i : Bool) (k m : ℕ) (x : LamSpace k m) : ℝ :=
  ∑ f : Bool, ∑ f' : Bool, ∑ J : Col (k - 1) → Fin (2 * m), ∑ J' : Col (k - 1) → Fin m,
    (∏ z, if z = allOnes (k - 1) then (if (J z : ℕ) = 0 then (1 : ℝ) else 0)
      else hypW (2 * m - 1) (J z)) * (∏ z, hypW (m - 1) (J' z)) *
    (arrW (nuCountA k m f f' fun z => J z) x.1 * arrW (nuCountB i k m f f' fun z => J' z) x.2) / 4

theorem nu_def (i : Bool) (k m : ℕ) (x : LamSpace k m) :
    nu i k m x =
      ∑ f : Bool, ∑ f' : Bool, ∑ J : Col (k - 1) → Fin (2 * m), ∑ J' : Col (k - 1) → Fin m,
        (∏ z, if z = allOnes (k - 1) then (if (J z : ℕ) = 0 then (1 : ℝ) else 0)
          else hypW (2 * m - 1) (J z)) * (∏ z, hypW (m - 1) (J' z)) *
        (arrW (nuCountA k m f f' fun z => J z) x.1 *
          arrW (nuCountB i k m f f' fun z => J' z) x.2) / 4 :=
  rfl

/-! ### `ν^i_{k,P_1,…,P_8}` (Definition 4.6) -/

/-- The number of columns `(z, ε, ε')` of the `A` matrix of `ν^i_{k,P}` given `M_1, M_2` (bits
`b₁, b₂`): bottom rows `10`: `M_1 + P_1`; `01`: `M_2 + P_2`; `00`: `M̄_1 + M̄_2 + P_3`; `11`:
`P_4`. -/
def nuValA (k : ℕ) (P : Fin 8 → Col (k - 1) → ℕ) (b₁ b₂ : Bool) (z : Col (k - 1)) :
    Bool → Bool → ℕ
  | true, false => tfHist (k - 1) b₁ z + P 0 z
  | false, true => tfHist (k - 1) b₂ z + P 1 z
  | false, false => barH (tfHist (k - 1) b₁) z + barH (tfHist (k - 1) b₂) z + P 2 z
  | true, true => P 3 z

theorem nuValA_def (k : ℕ) (P : Fin 8 → Col (k - 1) → ℕ) (b₁ b₂ : Bool) (z : Col (k - 1))
    (e e' : Bool) : nuValA k P b₁ b₂ z e e' = match e, e' with
      | true, false => tfHist (k - 1) b₁ z + P 0 z
      | false, true => tfHist (k - 1) b₂ z + P 1 z
      | false, false => barH (tfHist (k - 1) b₁) z + barH (tfHist (k - 1) b₂) z + P 2 z
      | true, true => P 3 z :=
  rfl

/-- The number of columns `(z, ε, ε')` of the `B` matrix of `ν^i_{k,P}` given `M_1, M_2`; the
first Boolean is `i`. `i = false` (`ν⁰`): as for `A` with `P_5, …, P_8`; `i = true` (`ν¹`): `10`:
`M̄_2 + P_5`; `01`: `M̄_1 + P_6`; `00`: `P_7`; `11`: `M_1 + M_2 + P_8`. -/
def nuValB (k : ℕ) (P : Fin 8 → Col (k - 1) → ℕ) (b₁ b₂ : Bool) (z : Col (k - 1)) :
    Bool → Bool → Bool → ℕ
  | false, true, false => tfHist (k - 1) b₁ z + P 4 z
  | false, false, true => tfHist (k - 1) b₂ z + P 5 z
  | false, false, false => barH (tfHist (k - 1) b₁) z + barH (tfHist (k - 1) b₂) z + P 6 z
  | false, true, true => P 7 z
  | true, true, false => barH (tfHist (k - 1) b₂) z + P 4 z
  | true, false, true => barH (tfHist (k - 1) b₁) z + P 5 z
  | true, false, false => P 6 z
  | true, true, true => tfHist (k - 1) b₁ z + tfHist (k - 1) b₂ z + P 7 z

theorem nuValB_def (k : ℕ) (P : Fin 8 → Col (k - 1) → ℕ) (b₁ b₂ : Bool) (z : Col (k - 1))
    (i e e' : Bool) : nuValB k P b₁ b₂ z i e e' = match i, e, e' with
      | false, true, false => tfHist (k - 1) b₁ z + P 4 z
      | false, false, true => tfHist (k - 1) b₂ z + P 5 z
      | false, false, false =>
        barH (tfHist (k - 1) b₁) z + barH (tfHist (k - 1) b₂) z + P 6 z
      | false, true, true => P 7 z
      | true, true, false => barH (tfHist (k - 1) b₂) z + P 4 z
      | true, false, true => barH (tfHist (k - 1) b₁) z + P 5 z
      | true, false, false => P 6 z
      | true, true, true => tfHist (k - 1) b₁ z + tfHist (k - 1) b₂ z + P 7 z :=
  rfl

/-- The histogram of the `A` matrix of `ν^i_{k,P}` given `M_1, M_2`. -/
def nuHistA (k : ℕ) (P : Fin 8 → Col (k - 1) → ℕ) (b₁ b₂ : Bool) (v : Col (k + 1)) : ℕ :=
  nuValA k P b₁ b₂ (topC v) (rowA v) (rowB v)

theorem nuHistA_def (k : ℕ) (P : Fin 8 → Col (k - 1) → ℕ) (b₁ b₂ : Bool) (v : Col (k + 1)) :
    nuHistA k P b₁ b₂ v = nuValA k P b₁ b₂ (topC v) (rowA v) (rowB v) :=
  rfl

/-- The histogram of the `B` matrix of `ν^i_{k,P}` given `M_1, M_2`. -/
def nuHistB (i : Bool) (k : ℕ) (P : Fin 8 → Col (k - 1) → ℕ) (b₁ b₂ : Bool) (v : Col (k + 1)) :
    ℕ :=
  nuValB k P b₁ b₂ (topC v) i (rowA v) (rowB v)

theorem nuHistB_def (i : Bool) (k : ℕ) (P : Fin 8 → Col (k - 1) → ℕ) (b₁ b₂ : Bool)
    (v : Col (k + 1)) : nuHistB i k P b₁ b₂ v = nuValB k P b₁ b₂ (topC v) i (rowA v) (rowB v) :=
  rfl

/-- **`ν^i_{k,P_1,…,P_8}`** ([She13] Definition 4.6): `M_1, M_2 ∈ {T_{k−1}, F_{k−1}}` uniform and
independent, then independent uniform arrangements of `nuHistA k P b₁ b₂` and
`nuHistB i k P b₁ b₂`, on the sample space of `λ_{k,m}`. -/
noncomputable def nuP (i : Bool) (k m : ℕ) (P : Fin 8 → Col (k - 1) → ℕ) (x : LamSpace k m) :
    ℝ :=
  ∑ b₁ : Bool, ∑ b₂ : Bool, arrW (nuHistA k P b₁ b₂) x.1 * arrW (nuHistB i k P b₁ b₂) x.2 / 4

theorem nuP_def (i : Bool) (k m : ℕ) (P : Fin 8 → Col (k - 1) → ℕ) (x : LamSpace k m) :
    nuP i k m P x =
      ∑ b₁ : Bool, ∑ b₂ : Bool, arrW (nuHistA k P b₁ b₂) x.1 * arrW (nuHistB i k P b₁ b₂) x.2 / 4 :=
  rfl

theorem nuP_nonneg (i : Bool) (P : Fin 8 → Col (k - 1) → ℕ) (x : LamSpace k m) :
    0 ≤ nuP i k m P x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (mul_nonneg (arrW_nonneg _ _) (arrW_nonneg _ _)) (by norm_num)

/-- Independent uniform arrangements of two histograms have total weight `1` when the sizes
match the widths. -/
theorem sum_arrW_mul_arrW {r NA NB : ℕ} {h₁ h₂ : Col r → ℕ} (hs₁ : size h₁ = NA)
    (hs₂ : size h₂ = NB) :
    ∑ x : (Fin r → Fin NA → Bool) × (Fin r → Fin NB → Bool), arrW h₁ x.1 * arrW h₂ x.2 = 1 := by
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, sum_arrW, sum_arrW]
  simp [hs₁, hs₂]

/-- When its histograms have the widths of `λ_{k,m}`'s matrices, `ν^i_{k,P}` is a probability
distribution. -/
theorem sum_nuP {i : Bool} {P : Fin 8 → Col (k - 1) → ℕ}
    (hs : ∀ b₁ b₂, size (nuHistA k P b₁ b₂) = gammaLen k (2 * m) ∧
      size (nuHistB i k P b₁ b₂) = bLen k m) :
    ∑ x : LamSpace k m, nuP i k m P x = 1 := by
  unfold nuP
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, ← Finset.sum_div,
    sum_arrW_mul_arrW (hs _ _).1 (hs _ _).2]
  norm_num

/-! ### Good pairs and `𝒢^i_{k,m,α}` -/

/-- `m' = ⌈(1 − α) m / 2⌉`. -/
noncomputable def mPrime (α : ℝ) (m : ℕ) : ℕ := ⌈(1 - α) * m / 2⌉₊

theorem mPrime_def (α : ℝ) (m : ℕ) : mPrime α m = ⌈(1 - α) * m / 2⌉₊ :=
  rfl

/-- The number of columns `(z, ε, ε')` that a good pair's `A` must contain:
`[H'_{k−1,2m'} H'_{k−1,2m'} H_{k−1,2m'}]` over the bottom rows `10 | 01 | 00`. -/
def goodValA (k m' : ℕ) (z : Col (k - 1)) : Bool → Bool → ℕ
  | true, false => 2 * m' * hcube' (k - 1) z
  | false, true => 2 * m' * hcube' (k - 1) z
  | false, false => 2 * m'
  | true, true => 0

theorem goodValA_def (k m' : ℕ) (z : Col (k - 1)) (e e' : Bool) :
    goodValA k m' z e e' = match e, e' with
      | true, false => 2 * m' * hcube' (k - 1) z
      | false, true => 2 * m' * hcube' (k - 1) z
      | false, false => 2 * m'
      | true, true => 0 :=
  rfl

/-- The histogram `[H'_{k−1,2m'} H'_{k−1,2m'} H_{k−1,2m'}]` (bottom rows `10 | 01 | 00`). -/
def goodReqA (k m' : ℕ) (v : Col (k + 1)) : ℕ := goodValA k m' (topC v) (rowA v) (rowB v)

theorem goodReqA_def (k m' : ℕ) (v : Col (k + 1)) :
    goodReqA k m' v = goodValA k m' (topC v) (rowA v) (rowB v) :=
  rfl

/-- A pair `(A, B)` of `(k+1)`-row matrices is good for `m'`: `A ⊒ [H'_{k−1,2m'} H'_{k−1,2m'}
H_{k−1,2m'}]` (bottom rows `10 | 01 | 00`) and `B ⊒ H_{k+1,m'}`. -/
def IsGoodM (k m' : ℕ) {NA NB : ℕ}
    (x : (Fin (k + 1) → Fin NA → Bool) × (Fin (k + 1) → Fin NB → Bool)) : Prop :=
  goodReqA k m' ≤ hist x.1 ∧ m' • hcube (k + 1) ≤ hist x.2

theorem IsGoodM_def (k m' : ℕ) {NA NB : ℕ}
    (x : (Fin (k + 1) → Fin NA → Bool) × (Fin (k + 1) → Fin NB → Bool)) :
    IsGoodM k m' x = (goodReqA k m' ≤ hist x.1 ∧ m' • hcube (k + 1) ≤ hist x.2) :=
  rfl

/-- **`(k, m, α)`-good pairs** ([She13] p. 37): good for `m' = ⌈(1 − α) m / 2⌉`. -/
def IsGood (k m : ℕ) (α : ℝ) (x : LamSpace k m) : Prop :=
  IsGoodM k (mPrime α m) x

theorem IsGood_def (k m : ℕ) (α : ℝ) (x : LamSpace k m) :
    IsGood k m α x = IsGoodM k (mPrime α m) x :=
  rfl

/-- **`ν^i_{k,P} ∈ 𝒢^i_{k,m,α}`** ([She13] p. 38): `ν^i_{k,P}` is a probability distribution on
the sample space of `λ_{k,m}` (its histograms have the widths of `λ_{k,m}`'s matrices; see
`sum_nuP`) and is supported on `(k, m, α)`-good pairs. -/
def InG (i : Bool) (k m : ℕ) (α : ℝ) (P : Fin 8 → Col (k - 1) → ℕ) : Prop :=
  (∀ b₁ b₂, size (nuHistA k P b₁ b₂) = gammaLen k (2 * m) ∧
    size (nuHistB i k P b₁ b₂) = bLen k m) ∧
  ∀ x : LamSpace k m, nuP i k m P x ≠ 0 → IsGood k m α x

theorem InG_def (i : Bool) (k m : ℕ) (α : ℝ) (P : Fin 8 → Col (k - 1) → ℕ) :
    InG i k m α P =
      ((∀ b₁ b₂, size (nuHistA k P b₁ b₂) = gammaLen k (2 * m) ∧
        size (nuHistB i k P b₁ b₂) = bLen k m) ∧
      ∀ x : LamSpace k m, nuP i k m P x ≠ 0 → IsGood k m α x) :=
  rfl

/-! ### Proposition 4.7 -/

/-- Every column avoids one of `T_k`, `F_k`. -/
theorem exists_tfHist_eq_zero {j : ℕ} (z : Col j) : ∃ b, tfHist j b z = 0 := by
  have h := tfHist_add_not true z
  have h1 := tfHist_le_one true z
  by_cases h0 : tfHist j true z = 0
  · exact ⟨true, h0⟩
  · exact ⟨false, by simp only [Bool.not_true] at h; omega⟩

theorem exists_barH_tfHist_eq_zero {j : ℕ} (z : Col j) : ∃ b, barH (tfHist j b) z = 0 :=
  exists_tfHist_eq_zero (colBar z)

/-- The support of `ν^i_{k,P}`: the pairs whose histograms are those of some `(M_1, M_2)`. -/
theorem nuP_ne_zero_iff {i : Bool} {P : Fin 8 → Col (k - 1) → ℕ} {x : LamSpace k m} :
    nuP i k m P x ≠ 0 ↔
      ∃ b₁ b₂, hist x.1 = nuHistA k P b₁ b₂ ∧ hist x.2 = nuHistB i k P b₁ b₂ := by
  have hterm : ∀ b₁ b₂ : Bool,
      0 ≤ arrW (nuHistA k P b₁ b₂) x.1 * arrW (nuHistB i k P b₁ b₂) x.2 / 4 := fun _ _ =>
    div_nonneg (mul_nonneg (arrW_nonneg _ _) (arrW_nonneg _ _)) (by norm_num)
  have hpos : ∀ b₁ b₂ : Bool,
      arrW (nuHistA k P b₁ b₂) x.1 * arrW (nuHistB i k P b₁ b₂) x.2 / 4 ≠ 0 ↔
        hist x.1 = nuHistA k P b₁ b₂ ∧ hist x.2 = nuHistB i k P b₁ b₂ := by
    intro b₁ b₂
    constructor
    · intro h
      by_contra hc
      rw [not_and_or] at hc
      rcases hc with hc | hc
      · exact h (by rw [arrW_eq_zero hc]; ring)
      · exact h (by rw [arrW_eq_zero hc]; ring)
    · rintro ⟨h1, h2⟩
      have c1 : 0 < (arrSet (gammaLen k (2 * m)) (nuHistA k P b₁ b₂)).card :=
        Finset.card_pos.mpr ⟨x.1, mem_arrSet.mpr h1⟩
      have c2 : 0 < (arrSet (bLen k m) (nuHistB i k P b₁ b₂)).card :=
        Finset.card_pos.mpr ⟨x.2, mem_arrSet.mpr h2⟩
      simp only [arrW, h1, h2, ite_true]
      positivity
  unfold nuP
  constructor
  · intro h
    by_contra hc
    refine h (Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_)
    by_contra hne
    exact hc ⟨b₁, b₂, (hpos b₁ b₂).mp hne⟩
  · rintro ⟨b₁, b₂, h1, h2⟩
    refine (ne_of_gt ?_)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun b' _ =>
      hterm b b') (mem_univ b₁))
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun b' _ => hterm b₁ b') (mem_univ b₂))
    exact lt_of_le_of_ne (hterm b₁ b₂) (Ne.symm ((hpos b₁ b₂).mpr ⟨h1, h2⟩))

/-- `ν^i_{k,P}` with the right widths is supported on good pairs iff every pair of its histograms
dominates the requirements. -/
theorem supp_good_iff {i : Bool} {α : ℝ} {P : Fin 8 → Col (k - 1) → ℕ}
    (hs : ∀ b₁ b₂, size (nuHistA k P b₁ b₂) = gammaLen k (2 * m) ∧
      size (nuHistB i k P b₁ b₂) = bLen k m) :
    (∀ x : LamSpace k m, nuP i k m P x ≠ 0 → IsGood k m α x) ↔
      ∀ b₁ b₂, goodReqA k (mPrime α m) ≤ nuHistA k P b₁ b₂ ∧
        mPrime α m • hcube (k + 1) ≤ nuHistB i k P b₁ b₂ := by
  constructor
  · intro h b₁ b₂
    obtain ⟨y₁, hy₁⟩ := arrSet_nonempty (hs b₁ b₂).1
    obtain ⟨y₂, hy₂⟩ := arrSet_nonempty (hs b₁ b₂).2
    have := h (y₁, y₂) (nuP_ne_zero_iff.mpr ⟨b₁, b₂, mem_arrSet.mp hy₁, mem_arrSet.mp hy₂⟩)
    exact ⟨mem_arrSet.mp hy₁ ▸ this.1, mem_arrSet.mp hy₂ ▸ this.2⟩
  · intro h x hx
    obtain ⟨b₁, b₂, h1, h2⟩ := nuP_ne_zero_iff.mp hx
    exact ⟨h1 ▸ (h b₁ b₂).1, h2 ▸ (h b₁ b₂).2⟩

/-- `H_{j,c} ⊑ Q` iff every column occurs at least `c` times in `Q`. -/
theorem smul_hcube_le_iff {j : ℕ} (c : ℕ) (Q : Col j → ℕ) : c • hcube j ≤ Q ↔ ∀ z, c ≤ Q z :=
  ⟨fun h z => by simpa [hcube] using h z, fun h z => by simpa [hcube] using h z⟩

/-- Checking a pointwise inequality on `Col (k + 1)` through the patterns `(z, ε, ε')`. -/
theorem le_iff_colOf (hk : 1 ≤ k) (f g : Col (k + 1) → ℕ) :
    f ≤ g ↔ ∀ z e e', f (colOf z e e') ≤ g (colOf z e e') := by
  constructor
  · intro h z e e'; exact h _
  · intro h v; rw [← colOf_topC hk v]; exact h _ _ _

/-- **[She13] Proposition 4.7**: for `k ≥ 2`, `ν^i_{k,P} ∈ 𝒢^i_{k,m,α}` iff its histograms have
the widths of `λ_{k,m}`'s matrices and (i) `H'_{k−1,2m'} ⊑ P_1, P_2`, (ii) `H_{k−1,2m'} ⊑ P_3`,
(iii) `H_{k−1,m'} ⊑ P_5, P_6, P_7, P_8`, with `m' = ⌈(1 − α) m / 2⌉`. -/
theorem inG_iff (hk2 : 2 ≤ k) (i : Bool) (m : ℕ) (α : ℝ) (P : Fin 8 → Col (k - 1) → ℕ) :
    InG i k m α P ↔
      (∀ b₁ b₂, size (nuHistA k P b₁ b₂) = gammaLen k (2 * m) ∧
        size (nuHistB i k P b₁ b₂) = bLen k m) ∧
      (2 * mPrime α m) • hcube' (k - 1) ≤ P 0 ∧ (2 * mPrime α m) • hcube' (k - 1) ≤ P 1 ∧
      (2 * mPrime α m) • hcube (k - 1) ≤ P 2 ∧
      ∀ j : Fin 8, 4 ≤ j.val → mPrime α m • hcube (k - 1) ≤ P j := by
  have hk1 : 1 ≤ k := by omega
  unfold InG
  refine and_congr_right fun hs => ?_
  rw [supp_good_iff hs]
  simp only [le_iff_colOf hk1, nuHistA, nuHistB, goodReqA, topC_colOf, rowA_colOf,
    rowB_colOf hk1]
  simp only [smul_hcube_le_iff, Pi.smul_apply, smul_eq_mul, hcube, mul_one]
  constructor
  · intro h
    refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun j hj z => ?_⟩
    · obtain ⟨b, hb⟩ := exists_tfHist_eq_zero z
      have := (h b b).1 z true false
      simp only [goodValA, nuValA, hb, zero_add] at this
      exact this
    · obtain ⟨b, hb⟩ := exists_tfHist_eq_zero z
      have := (h b b).1 z false true
      simp only [goodValA, nuValA, hb, zero_add] at this
      exact this
    · obtain ⟨b, hb⟩ := exists_barH_tfHist_eq_zero z
      have := (h b b).1 z false false
      simp only [goodValA, nuValA, hb, zero_add] at this
      exact this
    · obtain ⟨b, hb⟩ := exists_tfHist_eq_zero z
      obtain ⟨b', hb'⟩ := exists_barH_tfHist_eq_zero z
      have hj' : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
        rcases j with ⟨j, hj8⟩
        simp only [Fin.ext_iff] at hj ⊢
        omega
      cases i
      · rcases hj' with rfl | rfl | rfl | rfl
        · have := (h b b).2 z true false
          simp only [nuValB, hb, zero_add] at this; exact this
        · have := (h b b).2 z false true
          simp only [nuValB, hb, zero_add] at this; exact this
        · have := (h b' b').2 z false false
          simp only [nuValB, hb', zero_add] at this; exact this
        · exact (h b b).2 z true true
      · rcases hj' with rfl | rfl | rfl | rfl
        · have := (h b' b').2 z true false
          simp only [nuValB, hb', zero_add] at this; exact this
        · have := (h b' b').2 z false true
          simp only [nuValB, hb', zero_add] at this; exact this
        · exact (h b b).2 z false false
        · have := (h b b).2 z true true
          simp only [nuValB, hb, zero_add] at this; exact this
  · rintro ⟨h0, h1, h2, h47⟩ b₁ b₂
    have h4 := h47 4 (by decide)
    have h5 := h47 5 (by decide)
    have h6 := h47 6 (by decide)
    have h7 := h47 7 (by decide)
    refine ⟨fun z e e' => ?_, fun z e e' => ?_⟩
    · cases e <;> cases e' <;> simp only [goodValA, nuValA]
      · exact (h2 z).trans (Nat.le_add_left _ _)
      · exact (h1 z).trans (Nat.le_add_left _ _)
      · exact (h0 z).trans (Nat.le_add_left _ _)
      · exact Nat.zero_le _
    · cases i <;> cases e <;> cases e' <;> simp only [nuValB]
      · exact (h6 z).trans (Nat.le_add_left _ _)
      · exact (h5 z).trans (Nat.le_add_left _ _)
      · exact (h4 z).trans (Nat.le_add_left _ _)
      · exact h7 z
      · exact h6 z
      · exact (h5 z).trans (Nat.le_add_left _ _)
      · exact (h4 z).trans (Nat.le_add_left _ _)
      · exact (h7 z).trans (Nat.le_add_left _ _)

/-- The lower half of [She13] Fact 2.1(ii) in this file's convention
`hellSq = 1 − Σ √(μ ν)`: `2 H² ≤ ‖μ − ν‖₁`. Termwise, `μ + ν − 2√(μν) ≤ |μ − ν|`. -/
theorem two_hellSq_le_l1 {Ω : Type*} [Fintype Ω] {μ ν : Ω → ℝ} (hμ : IsDist μ) (hν : IsDist ν) :
    2 * hellSq μ ν ≤ ∑ x, |μ x - ν x| := by
  have hterm : ∀ x, μ x + ν x - 2 * Real.sqrt (μ x * ν x) ≤ |μ x - ν x| := by
    intro x
    have hs := Real.sq_sqrt (mul_nonneg (hμ.1 x) (hν.1 x))
    have hn := Real.sqrt_nonneg (μ x * ν x)
    rcases le_total (μ x) (ν x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [mul_nonneg (hμ.1 x) (sub_nonneg.mpr h)]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [mul_nonneg (hν.1 x) (sub_nonneg.mpr h)]
  calc
    2 * hellSq μ ν = ∑ x, (μ x + ν x - 2 * Real.sqrt (μ x * ν x)) := by
      simp only [hellSq, bhatt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hμ.2, hν.2]
      ring
    _ ≤ ∑ x, |μ x - ν x| := Finset.sum_le_sum (fun x _ => hterm x)

end P1

end CommunicationComplexity.NOF.DisjRand
