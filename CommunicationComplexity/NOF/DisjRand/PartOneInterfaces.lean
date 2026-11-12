import CommunicationComplexity.NOF.DisjRand.GammaDef
import CommunicationComplexity.NOF.DisjRand.Dists

/-!
# Pinned interfaces of part 1 ([She13] Lemma 4.15 and Theorem 4.12)

Stage 5 of `NOF_DISJ_RAND_PLAN.md` (§2.2, §4 Stage 5). Source: [She13] A. Sherstov,
*Communication lower bounds using directional derivatives*, STOC 2013 (ECCC TR13-005), §4.2–4.3.

* `GammaRecurrence` ([She13] Lemma 4.15): the recurrence for `Γ = DisjRand.Gamma`. Stage 9 proves
  it from `LambdaDecomposition` (`gammaRecurrence_of`), Stage 10 consumes it with Stage 6's
  `recurrence_bound` (Lemma 4.17), the monotonicity of `Γ` in `m` (Stage 8) and
  `abs_sum_le_Gamma` ((4.30)).
* `LambdaDecomposition` ([She13] Theorem 4.12): `λ_{k,m} = λ^i_1 + λ^i_2 + λ^i_3`. Stage 7 proves
  it; Stage 9 uses it, with the same constant `c` as `GammaRecurrence`.
* `Claim416` ([She13] Claim 4.16, standalone; see below): Stage 9b proves it, Stage 9a uses it.

## Design of part 1 (for Stages 7–10)

* **Histograms, not permutations** (plan §1.3). Every distribution of [She13] §4 is a uniform
  column permutation of a matrix whose column multiset depends on a few random bits. A column
  multiset is a histogram `Col k → ℕ` (`NOF/DisjRand/Hist.lean`), with `+` for concatenation, `≤`
  for `⊑`, `P1.barH` for the first-row complement, and `P1.arrW h` for the uniform arrangement
  (`1/|arrSet|` on the matrices with histogram `h`). Distributions are real functions on finite
  sample spaces of matrices, defined through `arrW`: `P1.mu k m` is "a fair bit, then uniform
  arrangements of `gammaHist k (2m) b` and `bHist k m b`", `P1.nuP i k m P` is Definition 4.6 on
  histograms, and `P1.lam k m` is [She13]'s conditional product (two conditionally independent
  completions of the top `k − 1` rows of a `μ_{k,m}` sample), on pairs of `(k+1)`-row matrices
  (`P1.LamSpace k m`). Propositions 4.3–4.5 become statements about histograms (Stage 7).
* **`Γ` on histograms** (`NOF/DisjRand/GammaDef.lean`). Given the bits of the pairs, `σ · enc` is
  a list of independent uniform arrangements of histograms determined by the bits, so `Γ` is a
  maximum over cylinder intersections of a finite sum over the bits (`P1.corr`). The list is one
  input `P1.LInp k w = Fin k → (Σ e, Fin (w e)) → Bool` over the entries `P1.EIdx Z`, so
  `IsCylIntersection` is used unchanged and the entry widths live in the index type.
  `P1.encH Z hA hB` builds the histograms of `enc` from those of the pairs for any number of rows
  (Stage 9 feeds it the `(k+1)`-row histograms of `λ` samples). `P1.listArrW h` is the law of
  `σ · enc`; `P1.sum_entry_prod` factorizes over entries.
* **Maxima as suprema over finite types.** `P1.gammaZ` and `Gamma` are `⨆` over finite nonempty
  index types; `P1.abs_corr_le_Gamma` and `P1.Gamma_le_of` are the two directions Stage 9 needs,
  and `Gamma` is `0` (explicitly) off the domain `ℓ_t ≤ 2^d`.
* **Row-wise maps** (`P1.isCylIntersection_preimage_rowwise`): precomposing a cylinder
  intersection with a map acting row by row gives a cylinder intersection; Stage 8 extends it to
  randomized row-local maps ([She13] Proposition 4.14).
* **Rows of `(k+1)`-row matrices.** For `λ` and `ν` the rows are `Fin (k + 1)`: rows `0, …, k−2`
  are the top `k − 1` rows, row `k − 1` is [She13]'s row `k` and row `k` its row `k + 1`.
  `P1.topC`, `P1.rowA`, `P1.rowB` split a column `Col (k + 1)` into `(z, ε, ε')` and `P1.colOf`
  rebuilds it (a bijection for `k ≥ 1`), so goodness and Definition 4.6 are stated on
  `Col (k − 1) × Bool × Bool` patterns without casts.

## `Claim416`

[She13] Claim 4.16 is pinned as `Claim416`, generalized in the two ways its proof allows: `χ''` is
any set of `(k+1)`-row encoded lists that is a `(k−1)`-dimensional cylinder intersection for every
fixed value of the last two rows (`P1.IsCylSlices`; the proof of Lemma 4.15 produces such a set by
Cauchy–Schwarz), and the factors `λ_a` are any functions with the properties of
`λ^{PARITY*(z)}_{ι(z)}` given by Theorem 4.12, with arbitrary bounds `s a` on their norms (the
paper uses `1`, `p`, `q`). `P1.phi` is [She13]'s `Φ` (p. 49): given the `(k+1)`-row pairs at the
`A` entries, `σ · enc` is a list of independent uniform arrangements of their entry histograms
(`P1.encH` with `k + 1` rows), times `∏ DISJ[A; a] DISJ[A; a']`. `P1.phiInner` is `⟨Φ, ⊗_a λ_a⟩`.
Stage 9a proves `GammaRecurrence` from `LambdaDecomposition` and `Claim416` (Cauchy–Schwarz to
`Γ² ≤ ⟨Φ, ⊗ λ_{k,m}⟩`, the multilinear expansion over `ι`, and the count of the `ι` with given
`i_t, j_t`); Stage 9b proves `Claim416` (the good vertices `Y_t`, convexity, Steps I–III).
-/

namespace CommunicationComplexity.NOF

open Finset

/-- **[She13] Lemma 4.15**: there is `c > 0` such that for `0 < α < 1`, `k ≥ 2` and `m ≥ 1`,
`Γ(k, m, d, ℓ)² ≤ Σ_{i,j} ∏_t C(ℓ_t, i_t) C(ℓ_t − i_t, j_t) p^{i_t} q^{j_t} · M i j`, with
`p = √(2^k / (c m)) + 2^k / 2^{c α² m}` and `q = 2^k / 2^{c α² m}`.

* The paper's factor `max_{ℓ'} Γ(k − 1, m', d + 1, ℓ')` is replaced by any `M i j` bounding all
  those values (`∀ M`, hypothesis on `M`); taking `M i j` equal to the maximum gives the paper's
  form, and the two are equivalent since the maximum is over a finite nonempty set.
* The range is `ℓ'_t ≥ 2 max{0, ℓ_t − i_t − (d + 1) j_t}`, written with truncated natural
  subtraction `ℓ t - i t - (d + 1) * j t`, which *is* `max{0, ·}` here (intended, not a junk
  value), and `ℓ'_t ≤ 2^{d+1}` (the domain of `Γ(·, ·, d + 1, ·)`; the set is nonempty because
  `2 (ℓ_t − ⋯) ≤ 2 ℓ_t ≤ 2^{d+1}`).
* `m' = ⌈(1 − α) m / 2⌉` (`Nat.ceil`).
* `i_t, j_t` range over `0, …, ℓ_t`; the binomial `C(ℓ_t − i_t, j_t)` vanishes when
  `j_t > ℓ_t − i_t`.
* The statement is for the domain `ℓ_t ≤ 2^d` of `Γ(k, m, d, ·)`.
* The base case `Γ(1, m, d, ℓ) = 0` for `ℓ ≠ 0` is `DisjRand.Gamma_one_eq_zero`. -/
def GammaRecurrence : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ α : ℝ, 0 < α → α < 1 → ∀ (k m d n : ℕ), 2 ≤ k → 1 ≤ m →
    ∀ ℓ : Fin n → ℕ, (∀ t, ℓ t ≤ 2 ^ d) →
    ∀ M : (Fin n → ℕ) → (Fin n → ℕ) → ℝ,
      (∀ i j ℓ' : Fin n → ℕ, (∀ t, 2 * (ℓ t - i t - (d + 1) * j t) ≤ ℓ' t) →
        (∀ t, ℓ' t ≤ 2 ^ (d + 1)) →
        DisjRand.Gamma (k - 1) ⌈(1 - α) * m / 2⌉₊ (d + 1) ℓ' ≤ M i j) →
      DisjRand.Gamma k m d ℓ ^ 2 ≤
        ∑ i ∈ Fintype.piFinset fun t => range (ℓ t + 1),
          ∑ j ∈ Fintype.piFinset fun t => range (ℓ t + 1),
            (∏ t, ((ℓ t).choose (i t) * (ℓ t - i t).choose (j t) : ℝ) *
              (Real.sqrt (2 ^ k / (c * m)) + 2 ^ k / (2 : ℝ) ^ (c * α ^ 2 * m)) ^ i t *
              (2 ^ k / (2 : ℝ) ^ (c * α ^ 2 * m)) ^ j t) * M i j

theorem gammaRecurrence_iff : GammaRecurrence ↔
    ∃ c : ℝ, 0 < c ∧ ∀ α : ℝ, 0 < α → α < 1 → ∀ (k m d n : ℕ), 2 ≤ k → 1 ≤ m →
      ∀ ℓ : Fin n → ℕ, (∀ t, ℓ t ≤ 2 ^ d) →
      ∀ M : (Fin n → ℕ) → (Fin n → ℕ) → ℝ,
        (∀ i j ℓ' : Fin n → ℕ, (∀ t, 2 * (ℓ t - i t - (d + 1) * j t) ≤ ℓ' t) →
          (∀ t, ℓ' t ≤ 2 ^ (d + 1)) →
          DisjRand.Gamma (k - 1) ⌈(1 - α) * m / 2⌉₊ (d + 1) ℓ' ≤ M i j) →
        DisjRand.Gamma k m d ℓ ^ 2 ≤
          ∑ i ∈ Fintype.piFinset fun t => range (ℓ t + 1),
            ∑ j ∈ Fintype.piFinset fun t => range (ℓ t + 1),
              (∏ t, ((ℓ t).choose (i t) * (ℓ t - i t).choose (j t) : ℝ) *
                (Real.sqrt (2 ^ k / (c * m)) + 2 ^ k / (2 : ℝ) ^ (c * α ^ 2 * m)) ^ i t *
                (2 ^ k / (2 : ℝ) ^ (c * α ^ 2 * m)) ^ j t) * M i j :=
  Iff.rfl

/-- **[She13] Theorem 4.12** (with the case split [She13] omits when `α² m` is small): there is
`c > 0` such that for `0 < α < 1`, `k ≥ 2`, `m ≥ 1` and `i ∈ {0, 1}` (`i = false` is `0`),
`λ_{k,m} = λ^i_1 + λ^i_2 + λ^i_3` on the sample space `P1.LamSpace k m` of pairs of `(k+1)`-row
matrices, where

* (i) `λ^i_1 = Σ_j w_j ν^i_{k,P_j}` is a conical combination (`w_j ≥ 0`, finitely many `j`) of
  distributions `ν^i_{k,P_j} ∈ 𝒢^i_{k,m,α}` (`P1.InG`) whose `P_1, P_2, P_4` (indices `0, 1, 3`)
  contain no all-ones column, and `‖λ^i_1‖₁ ≤ 1`, stated as `Σ_j w_j ≤ 1` (each `ν^i_{k,P_j}` is a
  probability distribution, so `‖λ^i_1‖₁ = Σ_j w_j`, `P1.l1Norm_conical`);
* (ii) `λ^i_2` is supported on `(k, m, α)`-good pairs, with
  `‖λ^i_2‖₁ ≤ √(2^k / (c m)) + 2^k / 2^{c α² m}`;
* (iii) `‖λ^i_3‖₁ ≤ 2^k / 2^{c α² m}`.

The constant `c` plays the same role as in `GammaRecurrence`, whose proof takes it from here. -/
def LambdaDecomposition : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ α : ℝ, 0 < α → α < 1 → ∀ (k m : ℕ), 2 ≤ k → 1 ≤ m → ∀ i : Bool,
    ∃ (N : ℕ) (w : Fin N → ℝ) (P : Fin N → Fin 8 → DisjRand.Col (k - 1) → ℕ)
      (lam₂ lam₃ : DisjRand.P1.LamSpace k m → ℝ),
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ 1 ∧
      (∀ j, DisjRand.P1.InG i k m α (P j) ∧ P j 0 (DisjRand.P1.allOnes (k - 1)) = 0 ∧
        P j 1 (DisjRand.P1.allOnes (k - 1)) = 0 ∧ P j 3 (DisjRand.P1.allOnes (k - 1)) = 0) ∧
      (∀ x, lam₂ x ≠ 0 → DisjRand.P1.IsGood k m α x) ∧
      ∑ x, |lam₂ x| ≤ Real.sqrt (2 ^ k / (c * m)) + 2 ^ k / (2 : ℝ) ^ (c * α ^ 2 * m) ∧
      ∑ x, |lam₃ x| ≤ 2 ^ k / (2 : ℝ) ^ (c * α ^ 2 * m) ∧
      ∀ x, DisjRand.P1.lam k m x =
        ∑ j, w j * DisjRand.P1.nuP i k m (P j) x + lam₂ x + lam₃ x

theorem lambdaDecomposition_iff : LambdaDecomposition ↔
    ∃ c : ℝ, 0 < c ∧ ∀ α : ℝ, 0 < α → α < 1 → ∀ (k m : ℕ), 2 ≤ k → 1 ≤ m → ∀ i : Bool,
      ∃ (N : ℕ) (w : Fin N → ℝ) (P : Fin N → Fin 8 → DisjRand.Col (k - 1) → ℕ)
        (lam₂ lam₃ : DisjRand.P1.LamSpace k m → ℝ),
        (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ 1 ∧
        (∀ j, DisjRand.P1.InG i k m α (P j) ∧ P j 0 (DisjRand.P1.allOnes (k - 1)) = 0 ∧
          P j 1 (DisjRand.P1.allOnes (k - 1)) = 0 ∧ P j 3 (DisjRand.P1.allOnes (k - 1)) = 0) ∧
        (∀ x, lam₂ x ≠ 0 → DisjRand.P1.IsGood k m α x) ∧
        ∑ x, |lam₂ x| ≤ Real.sqrt (2 ^ k / (c * m)) + 2 ^ k / (2 : ℝ) ^ (c * α ^ 2 * m) ∧
        ∑ x, |lam₃ x| ≤ 2 ^ k / (2 : ℝ) ^ (c * α ^ 2 * m) ∧
        ∀ x, DisjRand.P1.lam k m x =
          ∑ j, w j * DisjRand.P1.nuP i k m (P j) x + lam₂ x + lam₃ x :=
  Iff.rfl

namespace DisjRand.P1

/-- `‖Σ_j w_j ν^i_{k,P_j}‖₁ = Σ_j w_j` for a conical combination of members of `𝒢^i_{k,m,α}`:
the form (i) of `LambdaDecomposition` is [She13]'s `‖λ^i_1‖₁ ≤ 1`. -/
theorem l1Norm_conical {k m N : ℕ} {i : Bool} {α : ℝ} {w : Fin N → ℝ}
    {P : Fin N → Fin 8 → Col (k - 1) → ℕ} (hw : ∀ j, 0 ≤ w j) (hP : ∀ j, InG i k m α (P j)) :
    l1Norm (fun x : LamSpace k m => ∑ j, w j * nuP i k m (P j) x) = ∑ j, w j := by
  unfold l1Norm
  rw [Finset.sum_congr rfl fun x _ => abs_of_nonneg (Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw j) (nuP_nonneg i (P j) x)), Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, sum_nuP (hP j).1, mul_one]

end DisjRand.P1

namespace DisjRand.P1

/-- `PARITY*(z) = |z| mod 2` (`true` when `|z|` is odd); `ν^{PARITY*(z)}` is `ν⁰` for even `|z|`. -/
def parity {d : ℕ} (z : Fin d → Bool) : Bool :=
  decide ((univ.filter fun i => z i = true).card % 2 = 1)

theorem parity_def {d : ℕ} (z : Fin d → Bool) :
    parity z = decide ((univ.filter fun i => z i = true).card % 2 = 1) :=
  rfl

/-- The `(k+1)`-row input with top rows `y` (rows `0, …, k−2`) and bottom rows `r` (row `k − 1`,
[She13]'s row `k`) and `r'` (row `k`, [She13]'s row `k + 1`). -/
def glue {k : ℕ} {C : Type*} (y : Fin (k - 1) → C → Bool) (r r' : C → Bool) :
    Fin (k + 1) → C → Bool :=
  fun p => if h : p.val < k - 1 then y ⟨p.val, h⟩ else if p.val = k - 1 then r else r'

theorem glue_def {k : ℕ} {C : Type*} (y : Fin (k - 1) → C → Bool) (r r' : C → Bool) :
    glue y r r' =
      fun p => if h : p.val < k - 1 then y ⟨p.val, h⟩ else if p.val = k - 1 then r else r' :=
  rfl

/-- `χ''` is a `(k − 1)`-dimensional cylinder intersection with respect to the first `k − 1` rows
for every fixed value of the last two rows ([She13] (4.32)). -/
def IsCylSlices {k : ℕ} {C : Type*} (χ : Set (Fin (k + 1) → C → Bool)) : Prop :=
  ∀ r r' : C → Bool, IsCylIntersection {y : Fin (k - 1) → C → Bool | glue y r r' ∈ χ}

theorem IsCylSlices_def {k : ℕ} {C : Type*} (χ : Set (Fin (k + 1) → C → Bool)) :
    IsCylSlices χ =
      ∀ r r' : C → Bool, IsCylIntersection {y : Fin (k - 1) → C → Bool | glue y r r' ∈ χ} :=
  rfl

/-- **[She13]'s `Φ`** (p. 49) at the `(k+1)`-row pairs `x a = ([A; a; a'], [B; b; b'])`:
`𝔼_σ χ''(σ · enc(…)) ∏_a DISJ[A; a] DISJ[A; a']`. Each entry of `enc` is re-permuted, so `σ · enc`
is a list of independent uniform arrangements of the entries' histograms. -/
noncomputable def phi (k m d : ℕ) {n : ℕ} (Z : Fin n → Finset (Fin d → Bool))
    (χ : Set (LInp (k + 1) (encWidth k m Z))) (x : AIdx Z → LamSpace k m) : ℝ :=
  (∑ y, χ.indicator (listArrW (encH Z (fun a => hist (x a).1) (fun a => hist (x a).2))) y) *
    ∏ a, disjSign (view₁ (x a).1) * disjSign (view₂ (x a).1)

theorem phi_def (k m d : ℕ) {n : ℕ} (Z : Fin n → Finset (Fin d → Bool))
    (χ : Set (LInp (k + 1) (encWidth k m Z))) (x : AIdx Z → LamSpace k m) :
    phi k m d Z χ x =
      (∑ y, χ.indicator (listArrW (encH Z (fun a => hist (x a).1) (fun a => hist (x a).2))) y) *
        ∏ a, disjSign (view₁ (x a).1) * disjSign (view₂ (x a).1) :=
  rfl

/-- `⟨Φ, ⊗_a λ_a⟩`. -/
noncomputable def phiInner (k m d : ℕ) {n : ℕ} (Z : Fin n → Finset (Fin d → Bool))
    (χ : Set (LInp (k + 1) (encWidth k m Z))) (lams : AIdx Z → LamSpace k m → ℝ) : ℝ :=
  ∑ x : AIdx Z → LamSpace k m, phi k m d Z χ x * ∏ a, lams a (x a)

theorem phiInner_def (k m d : ℕ) {n : ℕ} (Z : Fin n → Finset (Fin d → Bool))
    (χ : Set (LInp (k + 1) (encWidth k m Z))) (lams : AIdx Z → LamSpace k m → ℝ) :
    phiInner k m d Z χ lams = ∑ x : AIdx Z → LamSpace k m, phi k m d Z χ x * ∏ a, lams a (x a) :=
  rfl

end DisjRand.P1

/-- **[She13] Claim 4.16** (in the proof of Lemma 4.15), standalone. Let `0 < α < 1`, `k ≥ 2`,
`m ≥ 1`, `Z_t ⊆ {0,1}^d`, and let `χ''` be a `(k−1)`-dimensional cylinder intersection for every
fixed value of the last two rows. Let `ι : {(t, z)} → {0, 1, 2}` ([She13]'s `1, 2, 3`: good,
neutral, bad) and functions `λ_a` on pairs of `(k+1)`-row matrices with bounds `s a`:

* `ι a = 0`: `λ_a = Σ_j w_j ν^{PARITY*(z)}_{k,P_j}` with `w_j ≥ 0`, `Σ_j w_j ≤ s a`, each
  `ν^{PARITY*(z)}_{k,P_j} ∈ 𝒢` with `P_1, P_2, P_4` free of all-ones columns;
* `ι a = 1`: `λ_a` is supported on `(k, m, α)`-good pairs and `‖λ_a‖₁ ≤ s a`;
* `ι a = 2`: `‖λ_a‖₁ ≤ s a`.

Then `⟨Φ, ⊗_a λ_a⟩ ≤ (∏_a s a) · M` for every `M` bounding `Γ(k − 1, m', d + 1, ℓ')` over
`2 max{0, ℓ_t − i_t − (d + 1) j_t} ≤ ℓ'_t ≤ 2^{d+1}`, where `ℓ_t = |Z_t|`, `i_t` and `j_t` count
the `z ∈ Z_t` with `ι = 1` and `ι = 2`, `m' = ⌈(1 − α) m / 2⌉`, and the natural subtraction is
the truncation `max{0, ·}` (intended). With `s a ∈ {1, p, q}` this is [She13]'s statement. -/
def Claim416 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → ∀ (k m d n : ℕ), 2 ≤ k → 1 ≤ m →
    ∀ (Z : Fin n → Finset (Fin d → Bool))
      (χ : Set (DisjRand.P1.LInp (k + 1) (DisjRand.P1.encWidth k m Z))),
      DisjRand.P1.IsCylSlices χ →
    ∀ (ι : DisjRand.P1.AIdx Z → Fin 3) (lams : DisjRand.P1.AIdx Z → DisjRand.P1.LamSpace k m → ℝ)
      (s : DisjRand.P1.AIdx Z → ℝ),
      (∀ a, ι a = 0 → ∃ (N : ℕ) (w : Fin N → ℝ) (P : Fin N → Fin 8 → DisjRand.Col (k - 1) → ℕ),
        (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ s a ∧
        (∀ j, DisjRand.P1.InG (DisjRand.P1.parity a.2.1) k m α (P j) ∧
          P j 0 (DisjRand.P1.allOnes (k - 1)) = 0 ∧ P j 1 (DisjRand.P1.allOnes (k - 1)) = 0 ∧
          P j 3 (DisjRand.P1.allOnes (k - 1)) = 0) ∧
        ∀ x, lams a x = ∑ j, w j * DisjRand.P1.nuP (DisjRand.P1.parity a.2.1) k m (P j) x) →
      (∀ a, ι a = 1 → (∀ x, lams a x ≠ 0 → DisjRand.P1.IsGood k m α x) ∧
        ∑ x, |lams a x| ≤ s a) →
      (∀ a, ι a = 2 → ∑ x, |lams a x| ≤ s a) →
    ∀ M : ℝ, (∀ ℓ' : Fin n → ℕ,
        (∀ t, 2 * ((Z t).card - (univ.filter fun a => a.1 = t ∧ ι a = 1).card -
          (d + 1) * (univ.filter fun a => a.1 = t ∧ ι a = 2).card) ≤ ℓ' t) →
        (∀ t, ℓ' t ≤ 2 ^ (d + 1)) →
        DisjRand.Gamma (k - 1) ⌈(1 - α) * m / 2⌉₊ (d + 1) ℓ' ≤ M) →
      DisjRand.P1.phiInner k m d Z χ lams ≤ (∏ a, s a) * M

theorem claim416_iff : Claim416 ↔
    ∀ α : ℝ, 0 < α → α < 1 → ∀ (k m d n : ℕ), 2 ≤ k → 1 ≤ m →
      ∀ (Z : Fin n → Finset (Fin d → Bool))
        (χ : Set (DisjRand.P1.LInp (k + 1) (DisjRand.P1.encWidth k m Z))),
        DisjRand.P1.IsCylSlices χ →
      ∀ (ι : DisjRand.P1.AIdx Z → Fin 3)
        (lams : DisjRand.P1.AIdx Z → DisjRand.P1.LamSpace k m → ℝ) (s : DisjRand.P1.AIdx Z → ℝ),
        (∀ a, ι a = 0 → ∃ (N : ℕ) (w : Fin N → ℝ)
          (P : Fin N → Fin 8 → DisjRand.Col (k - 1) → ℕ),
          (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ s a ∧
          (∀ j, DisjRand.P1.InG (DisjRand.P1.parity a.2.1) k m α (P j) ∧
            P j 0 (DisjRand.P1.allOnes (k - 1)) = 0 ∧ P j 1 (DisjRand.P1.allOnes (k - 1)) = 0 ∧
            P j 3 (DisjRand.P1.allOnes (k - 1)) = 0) ∧
          ∀ x, lams a x = ∑ j, w j * DisjRand.P1.nuP (DisjRand.P1.parity a.2.1) k m (P j) x) →
        (∀ a, ι a = 1 → (∀ x, lams a x ≠ 0 → DisjRand.P1.IsGood k m α x) ∧
          ∑ x, |lams a x| ≤ s a) →
        (∀ a, ι a = 2 → ∑ x, |lams a x| ≤ s a) →
      ∀ M : ℝ, (∀ ℓ' : Fin n → ℕ,
          (∀ t, 2 * ((Z t).card - (univ.filter fun a => a.1 = t ∧ ι a = 1).card -
            (d + 1) * (univ.filter fun a => a.1 = t ∧ ι a = 2).card) ≤ ℓ' t) →
          (∀ t, ℓ' t ≤ 2 ^ (d + 1)) →
          DisjRand.Gamma (k - 1) ⌈(1 - α) * m / 2⌉₊ (d + 1) ℓ' ≤ M) →
        DisjRand.P1.phiInner k m d Z χ lams ≤ (∏ a, s a) * M :=
  Iff.rfl

end CommunicationComplexity.NOF
