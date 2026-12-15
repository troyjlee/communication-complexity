import CommunicationComplexity.Bounds.CubeRootRank.Evaluation

/-!
# The preparation lemma: a regular marginal law

This file assembles Song–Zhang's lemma "A regular marginal law on the rows or columns of a
sign matrix" into one existence statement, `exists_isRegularMarginal`.

## Statement

Let `X`, `Y` be finite, `S : X → Y → ℤ` with `|S x y| ≤ 1` (a sign matrix), of real rank at
most `N + 1`, `π` a probability law on `X` (zero weights allowed), `N ≥ 1000` and
`1 ≤ V ≤ N`. Then there is a law `lam` on `X` with `IsRegularMarginal S π V N lam`:

* `lam` vanishes where `π` vanishes;
* **Part (a)**: `KL(lam ‖ π) ≤ 117 (N + 1) log(2N + 2) / V`, and
  `log(lam_x / π_x) ≤ 118 (N + 1) log(2N + 2) / V` where `lam_x > 0`;
* for every `k` and every real `Y × k` matrix `C`, with the evaluation vectors
  `e(x) = C^T S_x = spanEval S C x` (the `j`-th component is `∑_y C_{y j} S(x, y)`, a real
  combination of the functions `x ↦ S(x, y)` obtained by fixing the opposite input), if
  `E_lam[e e^T] = I` then
  * **Part (b)**: `‖e(x)‖² ≤ N^{20}` where `lam_x > 0`;
  * **Part (c)**: `Var_lam(e^T A e) ≤ 4 V tr(A²)` for symmetric `A`;
  * **Part (d)**: `tr[Π (E_ρ[e e^T] - 2I)] ≤ 10 V KL(ρ ‖ lam)` for every law `ρ` on `X`
    vanishing where `lam` vanishes and every matrix `0 ≤ Π ≤ I`.

The lemma for the other margin is this statement for the transposed matrix `fun y x => S x y`.

## Proof

`exists_spanning_columns` chooses `d ≤ N + 1` columns of `S` of which every column is a real
combination; these are the paper's coordinates. The index set is restricted to the support of
`π`, a minimizing pair `(E, lam')` of `SupportMin.lean` is taken for the sign vectors in the
chosen coordinates, and `lam` is `lam'` extended by zero. An evaluation vector `C^T S_x` in all
columns equals `(D C)^T u_x` in the chosen ones, where `D` expresses the columns in the chosen
ones, so the results of `PotentialBounds.lean` and `Evaluation.lean` apply.

## Differences from the paper

* "`n` sufficiently large" is `N ≥ 1000`. The paper fixes `V = n / k` with
  `k = 10^4 n^{1/3}`; here `V` is any real with `1 ≤ V ≤ N`. The paper's `V` satisfies this
  for `n ≥ 10^6`.
* The paper's `O(k log 2n)` of Part (a) is `118 (N + 1) log(2N + 2) / V`.
* The evaluation functions are indexed by `Fin k`; the paper's `m ≥ 1` is `k`, and `k = 0` is
  allowed.
* Part (d) is stated with a test matrix `0 ≤ Π ≤ I` and the constant `10`. The paper's
  left-hand side `tr[(E_ρ[e e^*] - 2I)₊]` is the case of the positive spectral projection;
  that identification is not formalized.
* The law `lam` may have a support smaller than that of `π`; the conclusions of Parts (b) and
  the likelihood bound are for `x` with `lam_x > 0`, as in the paper, where `E = supp λ`.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
/-- **The choice of coordinates.** If the real matrix of `S` has rank at most `r`, there are
`d ≤ r` columns `g 0, …, g (d - 1)` of which every column is a real linear combination:
`S x y = ∑_a D a y · S x (g a)`. -/
theorem exists_spanning_columns (S : X → Y → ℤ) {r : ℕ}
    (hrank : (Matrix.of fun x y => (S x y : ℝ)).rank ≤ r) :
    ∃ (d : ℕ) (g : Fin d → Y) (D : Matrix (Fin d) Y ℝ), d ≤ r ∧
      ∀ x y, (S x y : ℝ) = ∑ a, D a y * (S x (g a) : ℝ) := by
  classical
  set c : Y → X → ℝ := fun y x => (S x y : ℝ) with hc
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range c)
  have hfin : b.Finite := (Set.finite_range c).subset hb
  have : Fintype b := hfin.fintype
  set d := Fintype.card b with hd
  let eqv : Fin d ≃ b := (Fintype.equivFin b).symm
  have hex : ∀ a : Fin d, ∃ y, c y = (eqv a : X → ℝ) := fun a => hb (eqv a).2
  choose g hg using hex
  have hrange : Set.range (fun a => c (g a)) = b := by
    ext v
    constructor
    · rintro ⟨a, rfl⟩
      show c (g a) ∈ b
      rw [hg a]; exact (eqv a).2
    · intro hv
      refine ⟨eqv.symm ⟨v, hv⟩, ?_⟩
      show c (g (eqv.symm ⟨v, hv⟩)) = v
      rw [hg, Equiv.apply_symm_apply]
  have hdr : d ≤ r := by
    have h1 := finrank_span_eq_card hli
    rw [Subtype.range_coe, hspan] at h1
    have h2 := Matrix.rank_eq_finrank_span_cols (Matrix.of fun x y => (S x y : ℝ))
    have h3 : Set.range (Matrix.of fun x y => (S x y : ℝ)).col = Set.range c := rfl
    rw [h3] at h2
    rw [hd, ← h1, ← h2]
    exact hrank
  have hmem : ∀ y, ∃ w : Fin d → ℝ, ∑ a, w a • c (g a) = c y := by
    intro y
    have hy : c y ∈ Submodule.span ℝ (Set.range fun a => c (g a)) := by
      rw [hrange, hspan]; exact Submodule.subset_span (Set.mem_range_self y)
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
  choose w hw using hmem
  refine ⟨d, g, Matrix.of fun a y => w y a, hdr, fun x y => ?_⟩
  have := congrFun (hw y) x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc] at this
  simpa using this.symm

/-- `lam` is a regular marginal law for the sign matrix `S` and the prior `π`: the conclusion
of the preparation lemma, with the scale `V` and the size parameter `N`. The evaluation
vectors are `spanEval S C x = C^T S_x` for real matrices `C` with `k` columns. -/
structure IsRegularMarginal (S : X → Y → ℤ) (π : X → ℝ) (V : ℝ) (N : ℕ) (lam : X → ℝ) :
    Prop where
  /-- `lam` is a probability law. -/
  isLaw : IsLaw lam
  /-- `lam` vanishes where the prior vanishes. -/
  eq_zero : ∀ x, π x = 0 → lam x = 0
  /-- Part (a): the divergence. -/
  klSum_le : klSum lam π ≤ 117 * (N + 1) * Real.log (2 * N + 2) / V
  /-- Part (a): the log-likelihood on the support of `lam`. -/
  log_div_le : ∀ x, 0 < lam x →
    Real.log (lam x / π x) ≤ 118 * (N + 1) * Real.log (2 * N + 2) / V
  /-- Part (b): `‖e(x)‖² ≤ N^20` on the support of `lam`. -/
  eval_le : ∀ (k : ℕ) (C : Matrix Y (Fin k) ℝ), moment lam (spanEval S C) = 1 →
    ∀ x, 0 < lam x → spanEval S C x ⬝ᵥ spanEval S C x ≤ (N : ℝ) ^ 20
  /-- Part (c): the variance of a quadratic form of the evaluation vector. -/
  variance_le : ∀ (k : ℕ) (C : Matrix Y (Fin k) ℝ), moment lam (spanEval S C) = 1 →
    ∀ A : Matrix (Fin k) (Fin k) ℝ, Aᵀ = A →
      ∑ x, lam x * (spanEval S C x ⬝ᵥ A *ᵥ spanEval S C x -
        ∑ x', lam x' * (spanEval S C x' ⬝ᵥ A *ᵥ spanEval S C x')) ^ 2 ≤
        4 * V * (A * A).trace
  /-- Part (d): second moments under another law, tested against `0 ≤ Π ≤ I`. -/
  trace_le : ∀ (k : ℕ) (C : Matrix Y (Fin k) ℝ), moment lam (spanEval S C) = 1 →
    ∀ rho : X → ℝ, IsLaw rho → (∀ x, lam x = 0 → rho x = 0) →
      ∀ Pi : Matrix (Fin k) (Fin k) ℝ, Pi.PosSemidef → (1 - Pi).PosSemidef →
        (Pi * (moment rho (spanEval S C) - (2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ))).trace ≤
          10 * V * klSum rho lam

omit [DecidableEq Y] in
/-- **The preparation lemma.** For a sign matrix `S` of real rank at most `N + 1`, `N ≥ 1000`,
a probability law `π` on the rows and `1 ≤ V ≤ N`, a regular marginal law exists. -/
theorem exists_isRegularMarginal {N : ℕ} (hN : 1000 ≤ N) {S : X → Y → ℤ}
    (hS : ∀ x y, |S x y| ≤ 1) (hrank : (Matrix.of fun x y => (S x y : ℝ)).rank ≤ N + 1)
    {π : X → ℝ} (hπ : IsLaw π) {V : ℝ} (hV : 1 ≤ V) (hVN : V ≤ N) :
    ∃ lam, IsRegularMarginal S π V N lam := by
  obtain ⟨d, gc, D, hd, hD⟩ := exists_spanning_columns S hrank
  -- the support of the prior
  set E₀ : Finset X := Finset.univ.filter fun x => 0 < π x with hE₀
  have hπ0 : ∀ x, x ∉ E₀ → π x = 0 := fun x hx =>
    le_antisymm (not_lt.1 fun h => hx (Finset.mem_filter.2 ⟨Finset.mem_univ x, h⟩)) (hπ.1 x)
  have hπ' : ∀ i : E₀, 0 < π i := fun i => (Finset.mem_filter.1 i.2).2
  have hπ'1 : ∑ i : E₀, π i = 1 := by rw [← sum_eq_sum_coe hπ0]; exact hπ.2
  have hne : Nonempty E₀ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hπ'1
    simp at this
  -- the sign vectors in the chosen coordinates, and a minimizing pair
  set u : E₀ → Fin d → ℤ := fun i a => S i (gc a) with hu
  let Fr : ∀ E : Finset E₀, E.Nonempty → SupportFrame u E := fun E hE =>
    (exists_supportFrame u hE).some
  have hNr : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨E, hE, lam', g⟩ := exists_isSupportMin Fr (π := fun i : E₀ => π i) hπ' (V := V)
    (by linarith) (ε := (N : ℝ)⁻¹ ^ 100)
    (by have : (0 : ℝ) < N := by linarith
        positivity) (Real.log (2 * N + 2))
  have hcard : Fintype.card (Fin d) ≤ N + 1 := by rw [Fintype.card_fin]; exact hd
  have hsign : ∀ i a, |u i a| ≤ 1 := fun i a => hS _ _
  set lam : X → ℝ := extendZero E₀ lam' with hlam
  have hl0 : ∀ x, x ∉ E₀ → lam x = 0 := fun x hx => extendZero_of_notMem _ hx
  have hlc : ∀ i : E₀, lam i = lam' i := fun i => extendZero_coe _ i
  have hlE : ∀ i : E₀, i ∉ E → lam i = 0 := fun i hi => by rw [hlc]; exact g.2.1 i hi
  have hlpos : ∀ x, 0 < lam x → ∃ hx : x ∈ E₀, (⟨x, hx⟩ : E₀) ∈ E := by
    intro x h
    by_cases hx : x ∈ E₀
    · refine ⟨hx, ?_⟩
      by_contra hi
      rw [hlE ⟨x, hx⟩ hi] at h
      exact lt_irrefl _ h
    · rw [hl0 x hx] at h
      exact absurd h (lt_irrefl _)
  -- evaluation vectors in all columns and in the chosen ones
  have hev : ∀ {k : ℕ} (C : Matrix Y (Fin k) ℝ) (i : E₀),
      spanEval S C i = spanEval u (D * C) i := by
    intro k C i
    funext j
    rw [spanEval_apply, spanEval_apply]
    calc ∑ y, C y j * (S i y : ℝ) = ∑ y, C y j * ∑ a, D a y * (S i (gc a) : ℝ) :=
          Finset.sum_congr rfl fun y _ => by rw [hD i y]
      _ = ∑ a, (D * C) a j * (u i a : ℝ) := by
          simp only [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => by
            rw [hu]; ring
  have hmom : ∀ {k : ℕ} (C : Matrix Y (Fin k) ℝ) (w : X → ℝ), (∀ x, x ∉ E₀ → w x = 0) →
      (∀ i : E₀, i ∉ E → w i = 0) →
      moment w (spanEval S C) =
        moment (fun j : E => w j) fun j : E => spanEval u (D * C) j := by
    intro k C w h1 h2
    rw [moment_restrict h1, moment_restrict (E := E) (lam := fun i : E₀ => w i) h2]
    simp only [hev]
  have hsum : ∀ f : X → ℝ, ∑ x, lam x * f x = ∑ j : E, lam' j * f j := by
    intro f
    rw [sum_eq_sum_coe (g := fun x => lam x * f x) fun x hx => by rw [hl0 x hx, zero_mul],
      sum_eq_sum_coe (g := fun i : E₀ => lam i * f i) fun i hi => by rw [hlE i hi, zero_mul]]
    simp only [hlc]
  have hC' : ∀ {k : ℕ} (C : Matrix Y (Fin k) ℝ), moment lam (spanEval S C) = 1 →
      moment (fun i : E => lam' i) (fun i : E => spanEval u (D * C) i) = 1 := by
    intro k C hC
    rw [← hC, hmom C lam hl0 hlE]
    simp only [hlc]
  refine ⟨lam, isLaw_extendZero g.1, fun x hx => hl0 x fun h => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (Finset.mem_filter.1 h).2
    rw [hx] at this
    exact lt_irrefl _ this
  · -- the divergence
    have h := g.klSum_le (by omega) hcard rfl rfl hπ' hπ'1 (by linarith) hsign
    rw [klSum_restrict hl0 π]
    simpa only [hlc] using h
  · -- the likelihood
    intro x hx
    obtain ⟨hx0, hxE⟩ := hlpos x hx
    have h := g.log_div_le (by omega) hcard rfl rfl hπ' hπ'1 (by linarith) hsign hxE
    rw [← hlc ⟨x, hx0⟩] at h
    exact h
  · -- Part (b)
    intro k C hC x hx
    obtain ⟨hx0, hxE⟩ := hlpos x hx
    have h := g.spanEval_dotProduct_le hN hcard rfl rfl hπ' hπ'1 hV hVN hsign (D * C)
      (hC' C hC) hxE
    rw [← hev C ⟨x, hx0⟩] at h
    exact h
  · -- Part (c)
    intro k C hC A hA
    have h := g.spanEval_variance_le hN hcard rfl rfl hπ' hπ'1 hV hVN hsign (D * C)
      (hC' C hC) A hA
    rw [hsum fun x => spanEval S C x ⬝ᵥ A *ᵥ spanEval S C x]
    rw [hsum fun x => (spanEval S C x ⬝ᵥ A *ᵥ spanEval S C x -
      ∑ j : E, lam' j * (spanEval S C j ⬝ᵥ A *ᵥ spanEval S C j)) ^ 2]
    simpa only [hev] using h
  · -- Part (d)
    intro k C hC rho hrho hρ Pi hP0 hP1
    have h1 : ∀ x, x ∉ E₀ → rho x = 0 := fun x hx => hρ x (hl0 x hx)
    have h2 : ∀ i : E₀, i ∉ E → rho i = 0 := fun i hi => hρ i (hlE i hi)
    have hρ' : IsLaw fun j : E => rho j :=
      isLaw_restrict (lam := fun i : E₀ => rho i) (isLaw_restrict hrho h1) h2
    have h := g.spanEval_trace_mul_sub_two_le hN hcard rfl rfl hπ' hπ'1 hV hVN hsign (D * C)
      (hC' C hC) hρ' Pi hP0 hP1
    rw [hmom C rho h1 h2, klSum_restrict h1 lam,
      klSum_restrict (E := E) (lam := fun i : E₀ => rho i) h2 fun i : E₀ => lam i]
    simpa only [hlc] using h

end CommunicationComplexity.CubeRootRank
