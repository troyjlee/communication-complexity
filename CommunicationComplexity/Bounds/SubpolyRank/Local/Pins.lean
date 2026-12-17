import CommunicationComplexity.Bounds.SubpolyRank.Local.Basic

/-!
# Lemma 2.1 (local interpolation): the parts of the proof, pinned

The proof of Luo's Lemma 2.1 (§6 of *A Subpolynomial Bound for the Log-Rank Problem*, Hexagon
2612.02635v1, l.1106–1318) splits into the statements below. Each is a `Prop`-valued definition
and each `*_iff` theorem restates its definition by `Iff.rfl`. `Local/Merge.lean` proves
`LocalInterpBound` from `SignBasis`, `FitBridge` and `MatrixRect`; `Local/Assembly.lean` proves
`MatrixRect` from `Selection`, `PotDrop` and `ClusterBound` (`matrixRect_of_parts`), and
`LocalInterpBound` from the leaves (`localInterpBound_of_leaves`). The objects (`locPts`,
`jmap`, `qmat`, `bmat`, `scale`, `pot`, `stateD`, `lg`) are defined in `Local/Basic.lean`.
Throughout, Luo's interpolation map `J_{x,a}` is `jmap a z S x`, the library's
`interp (a/2) z S x`, and Luo's coupling at the Gaussian scale `g_q = exp(-q‖·‖²/2)` is the library's `coupling p (q/2) z`.

## The top level

* `SignBasis` (l.1148–1150; referee 6.0): a sign factorization of a sign matrix,
  `F_{iy} = R_i^* v_y` with `R_i ∈ {±1}^r`, `|v_y| ≤ 1` entrywise and `r ≤ rank F`. The proof
  constructs it from a maximum-volume set of columns; the predicate asks only for the
  factorization (neither maximality nor that the basis consist of columns of `F`), which is all
  §6 uses.
* `FitBridge` (the third claim of (6.2), l.1158–1160; referee 6.2d, the one gap found in §6): a
  fit of Lemma 2.1 at the points `p_i` bounds the interpolant at the points `z_i = (p_i, ·)`:
  `‖J_{x,a} v‖² ≤ (R_x^* v)² + M²`.
* `MatrixRect`: Lemma 2.1 after the basis is chosen and equal rows are merged, with the fits in
  the form `‖J_{x,a} v_y‖ ≤ M + 1` and `ℓ = log₂(16 + r² + n₀)` for the basis size `r`. Proved
  from the parts below in `Local/Assembly.lean` (`matrixRect_of_parts`).

## The parts of `MatrixRect`

* `CouplingMass` ((6.1), l.1116–1146): coupling mass at least `1/100` gives product mass
  `1/(300000 (d+1)^s)` for points in `ℝ^d`. Proved in `Local/Coupling.lean`.
* `TraceIneq` ((6.5), l.1212–1238): `(tr BH)³ ≤ ‖BH‖_*² tr(B √H P √H)`.
* `LevelBound` (l.1259–1273): the estimate `(f_j - r/Λ)_+³ ≤ f_j f_{j+1} E_π tr(B_{ij} P_x)` at
  one level; `LevelStep : TraceIneq → LevelBound`.
* `PotDrop` (l.1274–1285): the expected potential after one anchor never increases, and
  `E_π F_i(D'_x) ≤ (47/48) E_p F_i(D)` when moreover `4r/Λ ≤ f` and `2·2^{-l} f_l ≤ f` (the
  cutoff and endpoint conditions of the statement below); `DropStep : LevelBound → PotDrop`. The
  eligibility probability bound (6.6) follows from it.
* `CommutatorBound` (l.1179–1190): `E_π (f_y - f_{y'})² ≤ d! L^d ‖X‖²` when
  `f_y - f_{y'} = ⟨X, (w_y - w_{y'})^{⊗d}⟩`.
* `TensorRep` (l.1169–1177): the scalar coordinates of `J_{x,dh}` are degree-`d` tensor
  functions of the differences of `J_{x,h} v_y`, for `d` odd and sign targets.
* `ClusterBound` ((6.3), l.1162–1196): a cluster of columns of conditional cost
  `O((1+M²)ℓ²)`; `ClusterStep : TensorRep → CommutatorBound → CouplingMass → ClusterBound`.
* `Selection` (l.1288–1304): the choice of `m` anchors keeping rows and common columns of
  product mass `(cρ)^{2m}`, from the one-step guarantee (6.6), for an abstract eligibility.

## Readings and choices

* The rows of `MatrixRect` are the distinct points: rows of `F` with the same point
  `z_i = (p_i, R_i/√r)` are equal and are merged in `Local/Merge.lean` before `MatrixRect` is
  applied, so that the library's finite realization (which needs distinct points) applies.
* The thresholds of §6.3 are, in `Local/Assembly.lean`, `H_u = 4N(95/96)^u + 1/(16N)` with
  `N = 16 + r² + n` in place of `8n(95/96)^u`, for a fixed `m = 140(⌈ℓ⌉ + 3)` in place of the first
  `m` with `h_m ≤ n^{-16}`: the step (6.6) then holds for every `u < m` (the paper's case
  `f < n^{-16}/2` uses `h_u > n^{-16}`).
* Eligibility is current (`F_i(D) ≤ h_u` for the current `D`), the first reading of the referee's
  finding 6.6j.
* `LevelStep`, `DropStep` and `ClusterStep` are implications between pinned statements, as
  `Samples.Comparison` is in milestone 3: each part is proved from the others' statements, so the
  parts can be proved in parallel.
-/

namespace CommunicationComplexity.SubpolyRank.Local

open Matrix CubeRootRank
open scoped InnerProductSpace MatrixOrder

universe u v w

/-! ### The basis and the bridge -/

/-- **A sign basis with bounded coefficients** (l.1148–1150; the referee's 6.0). Every sign
matrix `F = signMatrix f` factors as `F_{iy} = ∑_k R_{ik} v_{yk}` with `r ≤ rank F`,
`R_{ik} = ±1` and `|v_{yk}| ≤ 1`. The statement does not require the basis to have maximum
volume or to consist of columns of `F`; the maximum-volume basis is the construction of the
proof.

Proof sketch: let `k` be the largest size of a linearly independent set of columns of `F`
(`k ≤ rank F`), and among the `k`-sets of columns `C` choose one maximizing the Gram determinant
`det(F_C^T F_C)` (positive for an independent set). Put `R_i = (F_{i,c})_{c ∈ C}`. Every column
`y` lies in the span of `C` (else `C ∪ {y}` would be independent), say `F_y = F_C v_y`. Replacing
the column `c_k` of `C` by `y` multiplies the Gram determinant by `v_{yk}²` (`F_{C'} = F_C M` with
`M` the identity with column `k` replaced by `v_y`, `det M = v_{yk}`), so maximality gives
`|v_{yk}| ≤ 1`. Mathlib: `Matrix.rank`, `LinearIndependent`, `Matrix.det_mul`,
`Finset.exists_max_image`. -/
def SignBasis : Prop :=
  ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    ∃ (r : ℕ) (R : X → Fin r → ℝ) (w : Y → Fin r → ℝ), r ≤ (signMatrix f).rank ∧
      (∀ i k, R i k = 1 ∨ R i k = -1) ∧ (∀ y k, |w y k| ≤ 1) ∧
      ∀ i y, signMatrix f i y = ∑ k, R i k * w y k

theorem signBasis_iff :
    SignBasis.{u, v} ↔
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        ∃ (r : ℕ) (R : X → Fin r → ℝ) (w : Y → Fin r → ℝ), r ≤ (signMatrix f).rank ∧
          (∀ i k, R i k = 1 ∨ R i k = -1) ∧ (∀ y k, |w y k| ≤ 1) ∧
          ∀ i y, signMatrix f i y = ∑ k, R i k * w y k :=
  Iff.rfl

/-- **The bridge from the fits to the interpolation maps** (the third claim of (6.2),
l.1158–1160; the referee's 6.2d). Let the points `z_i = (p_i, S_i/√r)` be distinct, `a > 0`,
`M ≥ 0`. If the targets `(S v)_i - (S v)_x` have a fit of norm at most `M` at the anchor `x`
(`HasExpFit`, at the points `p_i`), then `‖J_{x,a} v‖² ≤ ((S v)_x)² + M²`.

Proof sketch (Gram form; only the first block `p` of `z` matters). Write `K^{(p)}`, `K^{(z)}` for
`exp(a⟨·_i - ·_x, ·_j - ·_x⟩)` at the two lists, and `c = S v = α 1 + c'` with `α = c_x`,
`c' = K^{(p)} β`, `βᵀ K^{(p)} β ≤ M²`. The exponential series gives `K^{(p)} = 11ᵀ + N` with
`N ⪰ 0` vanishing in row and column `x` (`GramExpansion.lean`); `c'_x = 0` forces `1ᵀβ = 0`, so
`c = α1 + Nβ` and Cauchy–Schwarz for the form `11ᵀ + N` gives `c cᵀ ⪯ (α² + M²) K^{(p)}`. The
Schur product theorem gives `K^{(p)} ⪯ K^{(z)} = K^{(p)} ∘ K^{(s)}` (as `K^{(s)} ⪰ 11ᵀ`,
`hadamard_nonneg`). Finally `K^{(z)} = D⁻¹ Γ D⁻¹` with `Γ = gaussGram (a/2) z` and
`D = diag(g(z_h, z_x))`, and `‖J_{x,a} v‖² = (Dc)ᵀ Γ⁻¹ (Dc)`: apply `dotProduct_inv_mulVec_le`
and `gaussGram_posDef` (`GaussianGram.lean`), as in `interp_le_of_affine`. -/
def FitBridge : Prop :=
  ∀ {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} {κ : Type} [Fintype κ]
    (p : P → EuclideanSpace ℝ (Fin n)) (S : Matrix P κ ℝ),
    Function.Injective (locPts p S) → ∀ (a M : ℝ), 0 < a → 0 ≤ M → ∀ (v : κ → ℝ) (x : P),
      HasExpFit a p x (fun i => (S *ᵥ v) i - (S *ᵥ v) x) M →
      (jmap a (locPts p S) S x *ᵥ v) ⬝ᵥ (jmap a (locPts p S) S x *ᵥ v) ≤ (S *ᵥ v) x ^ 2 + M ^ 2

theorem fitBridge_iff :
    FitBridge ↔
      ∀ {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} {κ : Type} [Fintype κ]
        (p : P → EuclideanSpace ℝ (Fin n)) (S : Matrix P κ ℝ),
        Function.Injective (locPts p S) → ∀ (a M : ℝ), 0 < a → 0 ≤ M → ∀ (v : κ → ℝ) (x : P),
          HasExpFit a p x (fun i => (S *ᵥ v) i - (S *ᵥ v) x) M →
          (jmap a (locPts p S) S x *ᵥ v) ⬝ᵥ (jmap a (locPts p S) S x *ᵥ v) ≤
            (S *ᵥ v) x ^ 2 + M ^ 2 :=
  Iff.rfl

/-- **Lemma 2.1 for distinct points and a chosen basis.** One absolute constant `C₀ > 0`: let the
rows `P` carry points `p_i ∈ ℝⁿ` of norm at most two such that the points
`z_i = (p_i, S_i/√r)` are distinct, let `S` be a `±1` matrix with `r` columns and `|w_{yk}| ≤ 1`
with `F = signMatrix f = S w`, let `a ≥ 1`, `M ≥ 0`, `c > 0`, and let every pair `(x, y)` of a
set `G` of `μ × ν`-mass at least `c` satisfy `‖J_{x,a} w_y‖ ≤ M + 1`. Then there is a
monochromatic rectangle of mass at least `exp(-C₀((1+a)ℓ⁴ + (1+M²)ℓ³ + ℓ ln(1/c)))` with
`ℓ = log₂(16 + r² + n)`.

This is l.1240–1316 (§6.3) with (6.2) and (6.3), from the parts below: the anchors come from
`Selection`, whose one-step hypothesis is (6.6) (`PotDrop`, Markov's inequality and
`CouplingMass` with `R² = 5`, `1/L = 2tl`); the clusters from `ClusterBound` at each anchor;
then constancy and the majority sign. -/
def MatrixRect : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {P : Type} [Fintype P] [DecidableEq P] {Y : Type v} [Fintype Y] [DecidableEq Y] (r n : ℕ)
      (f : P → Y → Bool) (μ : FinDist P) (ν : FinDist Y) (p : P → EuclideanSpace ℝ (Fin n))
      (S : Matrix P (Fin r) ℝ) (w : Y → Fin r → ℝ) (a M c : ℝ) (G : Finset (P × Y)),
      Function.Injective (locPts p S) → (∀ i, ‖p i‖ ≤ 2) →
      (∀ i k, S i k = 1 ∨ S i k = -1) → (∀ y k, |w y k| ≤ 1) →
      (∀ i y, signMatrix f i y = (S *ᵥ w y) i) →
      1 ≤ a → 0 ≤ M → 0 < c → c ≤ ∑ q ∈ G, μ.prob q.1 * ν.prob q.2 →
      (∀ q ∈ G, (jmap a (locPts p S) S q.1 *ᵥ w q.2) ⬝ᵥ (jmap a (locPts p S) S q.1 *ᵥ w q.2) ≤
        (M + 1) ^ 2) →
      HasWeightedMonoRect f μ ν
        (Real.exp (-(C₀ * ((1 + a) * lg r n ^ 4 + (1 + M ^ 2) * lg r n ^ 3 +
          lg r n * Real.log (1 / c)))))

theorem matrixRect_iff :
    MatrixRect.{v} ↔
      ∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ {P : Type} [Fintype P] [DecidableEq P] {Y : Type v} [Fintype Y] [DecidableEq Y]
          (r n : ℕ) (f : P → Y → Bool) (μ : FinDist P) (ν : FinDist Y)
          (p : P → EuclideanSpace ℝ (Fin n)) (S : Matrix P (Fin r) ℝ) (w : Y → Fin r → ℝ)
          (a M c : ℝ) (G : Finset (P × Y)),
          Function.Injective (locPts p S) → (∀ i, ‖p i‖ ≤ 2) →
          (∀ i k, S i k = 1 ∨ S i k = -1) → (∀ y k, |w y k| ≤ 1) →
          (∀ i y, signMatrix f i y = (S *ᵥ w y) i) →
          1 ≤ a → 0 ≤ M → 0 < c → c ≤ ∑ q ∈ G, μ.prob q.1 * ν.prob q.2 →
          (∀ q ∈ G, (jmap a (locPts p S) S q.1 *ᵥ w q.2) ⬝ᵥ
            (jmap a (locPts p S) S q.1 *ᵥ w q.2) ≤ (M + 1) ^ 2) →
          HasWeightedMonoRect f μ ν
            (Real.exp (-(C₀ * ((1 + a) * lg r n ^ 4 + (1 + M ^ 2) * lg r n ^ 3 +
              lg r n * Real.log (1 / c))))) :=
  Iff.rfl

/-! ### The coupling (6.1) -/

/-- **The coupling bound (6.1)** with explicit constants. Let `p` be a probability law on `Y`,
`c ≥ 0` (Luo's `1/(2L)`), `w_y ∈ ℝ^d` (`d = |ι|`) with `2c‖w_y‖² ≤ A`, and `s` an integer with
`(e - 1)A + ln 2000 ≤ s`. If the coupling `π = coupling p c w` gives an event `B ⊆ Y × Y` mass at
least `1/100`, then `(p × p)(B) ≥ 1/(300000 (d+1)^s)`.

Proof (the referee's §4, without Ky Fan): `trunc_proj_exists` gives a projection `E` with
`tr E ≤ (d+1)^s` and `‖K^{1/2}(1 - E)‖_HS² ≤ 1/2000`; split `B` into the pairs with
`π_{ix} > 4 p_i E_xx` (mass `≤ 1/500`, `truncExcMass_le`), those with `E_xx > T p_x` for
`T = 400 tr E` (mass `≤ 1/400`, `sum_trunc_threshold_le`), and the rest, where
`π_{ix} ≤ 4 T p_i p_x`. Proved in `Local/Coupling.lean`. -/
def CouplingMass : Prop :=
  ∀ {Y : Type w} [Fintype Y] [DecidableEq Y] {ι : Type} [Fintype ι] (p : Y → ℝ), IsLaw p →
    ∀ (c : ℝ), 0 ≤ c → ∀ (wp : Y → EuclideanSpace ℝ ι) (A : ℝ), (∀ y, 2 * c * ‖wp y‖ ^ 2 ≤ A) →
    ∀ s : ℕ, (Real.exp 1 - 1) * A + Real.log 2000 ≤ s →
    ∀ B : Finset (Y × Y), 1 / 100 ≤ ∑ q ∈ B, coupling p c wp q.1 q.2 →
      1 / (300000 * ((Fintype.card ι : ℝ) + 1) ^ s) ≤ ∑ q ∈ B, p q.1 * p q.2

theorem couplingMass_iff :
    CouplingMass.{w} ↔
      ∀ {Y : Type w} [Fintype Y] [DecidableEq Y] {ι : Type} [Fintype ι] (p : Y → ℝ), IsLaw p →
        ∀ (c : ℝ), 0 ≤ c → ∀ (wp : Y → EuclideanSpace ℝ ι) (A : ℝ),
          (∀ y, 2 * c * ‖wp y‖ ^ 2 ≤ A) →
        ∀ s : ℕ, (Real.exp 1 - 1) * A + Real.log 2000 ≤ s →
        ∀ B : Finset (Y × Y), 1 / 100 ≤ ∑ q ∈ B, coupling p c wp q.1 q.2 →
          1 / (300000 * ((Fintype.card ι : ℝ) + 1) ^ s) ≤ ∑ q ∈ B, p q.1 * p q.2 :=
  Iff.rfl

/-! ### The anchor step (6.6): trace inequality, level bound, potential drop -/

/-- **The trace inequality (6.5)** (l.1212–1238). For positive semidefinite `B`, `H` and an
orthogonal projection `P` with `P B = B` (the range of `B` lies in that of `P`),
`(tr BH)³ ≤ ‖BH‖_*² tr(B √H P √H)`, with the library's `nuclearNorm`.

Proof sketch (the paper's): on the range of `B` put `T = B^{-1/2}(B H² B)^{1/2} B^{-1/2}` and take
an orthonormal eigenbasis `e_j` of `T`; then `u_j = B^{1/2} e_j` has `∑ u_j u_jᵀ = B` and
`∑ ‖u_j‖ ‖H u_j‖ = tr(TB) = tr((B H² B)^{1/2}) = ‖BH‖_*` (`nuclearNorm_eq_trace_sqrt`). Hölder
in an eigenbasis of `H` gives `uᵀ H u ≤ (uᵀ √H u)^{2/3} ‖Hu‖^{2/3}` and `uᵀ √H u ≤ ‖u‖ ‖P √H u‖`;
sum with Hölder `(3/2, 3)` and cube. The referee checked it numerically and found it tight
(equality for `B = uuᵀ`, `u` an eigenvector of `H`). -/
def TraceIneq : Prop :=
  ∀ {m : Type} [Fintype m] [DecidableEq m] (B H P : Matrix m m ℝ),
    B.PosSemidef → H.PosSemidef → Pᵀ = P → P * P = P → P * B = B →
    (B * H).trace ^ 3 ≤ nuclearNorm (B * H) ^ 2 * (B * CFC.sqrt H * P * CFC.sqrt H).trace

theorem traceIneq_iff :
    TraceIneq ↔
      ∀ {m : Type} [Fintype m] [DecidableEq m] (B H P : Matrix m m ℝ),
        B.PosSemidef → H.PosSemidef → Pᵀ = P → P * P = P → P * B = B →
        (B * H).trace ^ 3 ≤ nuclearNorm (B * H) ^ 2 * (B * CFC.sqrt H * P * CFC.sqrt H).trace :=
  Iff.rfl

/-- **The estimate at one level** (l.1259–1273). For distinct points, scales `a > b > 0`, any
`U`, a probability law `p` on the points and `Λ > 0`, write `B_i = bmat a z S U i`
(`= Uᵀ J_{i,a}ᵀ J_{i,a} U`; the paper's `U J_{i,a}^* J_{i,a} U` for its symmetric `U`), `f_a = ∑_i p_i tr B_i`, `f_b` likewise at `b`, `P_x` the spectral
projection of `B_x` for the eigenvalues at least `1/Λ`, and `π` the coupling at Luo's scale
`q = ab/(a-b)`. Then `max(f_a - r/Λ, 0)³ ≤ f_a f_b E_π tr(B_i P_x)` with `r = |κ|`.

Proof sketch: with `B = diag_i B_i` and `H = K ⊗ I` (`K = couplingKernel p (q/2) z`), the
`(i,x)` block of `BH` is `(√p_i A_iᵀ J_{i,a} U)ᵀ (√p_x V_x J_{x,b} U)` by the transport
identity (6.4) (`smul_interp_eq_factor`, `interp_factor` in `GaussianGram.lean`: `V_x` isometries,
`A_i A_iᵀ = 1`), so `‖BH‖_* ≤ √(f_a f_b)` (`trace_transpose_mul_mul_sq_le` with `exists_polar`).
Apply `TraceIneq` to `PB`, `H`, `P = diag P_i`: `tr(PBH) ≥ f_a - r/Λ` (the eigenvalues of `B_i`
below `1/Λ`), `‖PBH‖_* ≤ ‖BH‖_*`, and with `√H = √K ⊗ I` the right side is
`∑_{i,x} π_{ix} tr(P_i B_i P_x) ≤ E_π tr(B_i P_x)` (`P_i B_i P_i ⪯ B_i`). Library: `blk`,
`bdiag`, `bkron`, `specProj`, `smul_specProj_le`, `compress_one_sub_specProj_le`. -/
def LevelBound : Prop :=
  ∀ {P : Type} [Fintype P] [DecidableEq P] {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
    [DecidableEq κ] (z : P → EuclideanSpace ℝ ι), Function.Injective z →
    ∀ (S : Matrix P κ ℝ) (U : Matrix κ κ ℝ) (p : P → ℝ), IsLaw p →
    ∀ (a b Λ : ℝ), 0 < b → b < a → 0 < Λ →
      max (∑ i, p i * (bmat a z S U i).trace - Fintype.card κ / Λ) 0 ^ 3 ≤
        (∑ i, p i * (bmat a z S U i).trace) * (∑ i, p i * (bmat b z S U i).trace) *
          ∑ i, ∑ x, coupling p (a * b / (a - b) / 2) z i x *
            (bmat a z S U i * specProj (bmat a z S U x) Λ⁻¹).trace

theorem levelBound_iff :
    LevelBound ↔
      ∀ {P : Type} [Fintype P] [DecidableEq P] {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
        [DecidableEq κ] (z : P → EuclideanSpace ℝ ι), Function.Injective z →
        ∀ (S : Matrix P κ ℝ) (U : Matrix κ κ ℝ) (p : P → ℝ), IsLaw p →
        ∀ (a b Λ : ℝ), 0 < b → b < a → 0 < Λ →
          max (∑ i, p i * (bmat a z S U i).trace - Fintype.card κ / Λ) 0 ^ 3 ≤
            (∑ i, p i * (bmat a z S U i).trace) * (∑ i, p i * (bmat b z S U i).trace) *
              ∑ i, ∑ x, coupling p (a * b / (a - b) / 2) z i x *
                (bmat a z S U i * specProj (bmat a z S U x) Λ⁻¹).trace :=
  Iff.rfl

/-- The level bound from the trace inequality. -/
def LevelStep : Prop := TraceIneq → LevelBound

theorem levelStep_iff : LevelStep ↔ (TraceIneq → LevelBound) := Iff.rfl

/-- **The drop of the potential** (l.1274–1285). For distinct points, `t > 0`, `l ≥ 1`, `Λ > 0`,
`D ⪰ 1` and a probability law `p` on the points, let `f = E_p F_i(D)` (`pot`), `π` the coupling
at Luo's scale `1/L = 2tl` (`coupling p (t l) z`) and `D'_x = D + Λ J_{x,t}^* J_{x,t}`. Then
`E_π F_i(D'_x) ≤ f`; and if `f ≥ 4r/Λ` (`r = |κ|`) and `2 · 2^{-l} f_l ≤ f` with
`f_l = E_p tr(J_{i,t}^* J_{i,t} D⁻¹)`, then `E_π F_i(D'_x) ≤ (47/48) f`.

Proof sketch: put `U = D^{-1/2}` (or any `U` with `U Uᵀ = D⁻¹`), `B_{ij} = bmat (a_j) z S U i`,
`f_j = E_p tr B_{ij}` (`a_l = scale t l l = t`). With `Θ_x = 1 - (1 + Λ B_{xl})⁻¹`,
`D'^{-1}_x = U (1 - Θ_x) Uᵀ` (`pot_mul_inv_mul_transpose_eq`), so
`F_i(D'_x) = F_i(D) - ∑_{j<l} 2^{-j} tr(B_{ij} Θ_x)` and `Δ = f - E_π F_i(D'_x) ≥ 0` (the
`i`-marginal of `π` is `p`, `sum_coupling_right`). Since `B_{xl} ⪰ B_{xj}`
(`interp_mul_gram_antitone`), `Θ_x ⪰ P_x/2` for the spectral projection `P_x` of `B_{xj}` at
`1/Λ` (`pot_inv_le_inv`, `pot_inv_one_add_proj`, `smul_specProj_le`). `LevelBound` at
`a = a_j > b = a_{j+1}` (Luo's `a_j a_{j+1}/(a_j - a_{j+1}) = 2tl`) gives
`(f_j - r/Λ)_+³ ≤ f_j f_{j+1} τ_j` with `τ_j ≤ 2 E_π tr(B_{ij} Θ_x)`. Then
`∑_{j<l} 2^{-j} f_{j+1} ≤ 2f + 2^{1-l} f_l ≤ 3f`, `∑ 2^{-j}(f_j - r/Λ)_+ ≥ f - 2r/Λ ≥ f/2`, and
Hölder with three exponents 3 gives `(f/2)³ ≤ f · 3f · 2Δ`, so `Δ ≥ f/48`. -/
def PotDrop : Prop :=
  ∀ {P : Type} [Fintype P] [DecidableEq P] {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
    [DecidableEq κ] (z : P → EuclideanSpace ℝ ι), Function.Injective z →
    ∀ (S : Matrix P κ ℝ) (t Λ : ℝ) (l : ℕ) (D : Matrix κ κ ℝ) (p : P → ℝ),
      0 < t → 1 ≤ l → 0 < Λ → 1 ≤ D → IsLaw p →
      (∑ i, ∑ x, coupling p (t * l) z i x * pot t l z S (D + Λ • qmat t z S x) i ≤
          ∑ i, p i * pot t l z S D i) ∧
      (4 * Fintype.card κ / Λ ≤ ∑ i, p i * pot t l z S D i →
        2 * (1 / 2 : ℝ) ^ l * ∑ i, p i * (qmat t z S i * D⁻¹).trace ≤
          ∑ i, p i * pot t l z S D i →
        ∑ i, ∑ x, coupling p (t * l) z i x * pot t l z S (D + Λ • qmat t z S x) i ≤
          47 / 48 * ∑ i, p i * pot t l z S D i)

theorem potDrop_iff :
    PotDrop ↔
      ∀ {P : Type} [Fintype P] [DecidableEq P] {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
        [DecidableEq κ] (z : P → EuclideanSpace ℝ ι), Function.Injective z →
        ∀ (S : Matrix P κ ℝ) (t Λ : ℝ) (l : ℕ) (D : Matrix κ κ ℝ) (p : P → ℝ),
          0 < t → 1 ≤ l → 0 < Λ → 1 ≤ D → IsLaw p →
          (∑ i, ∑ x, coupling p (t * l) z i x * pot t l z S (D + Λ • qmat t z S x) i ≤
              ∑ i, p i * pot t l z S D i) ∧
          (4 * Fintype.card κ / Λ ≤ ∑ i, p i * pot t l z S D i →
            2 * (1 / 2 : ℝ) ^ l * ∑ i, p i * (qmat t z S i * D⁻¹).trace ≤
              ∑ i, p i * pot t l z S D i →
            ∑ i, ∑ x, coupling p (t * l) z i x * pot t l z S (D + Λ • qmat t z S x) i ≤
              47 / 48 * ∑ i, p i * pot t l z S D i) :=
  Iff.rfl

/-- The potential drop from the level bound. -/
def DropStep : Prop := LevelBound → PotDrop

theorem dropStep_iff : DropStep ↔ (LevelBound → PotDrop) := Iff.rfl

/-! ### The cluster (6.3) -/

/-- **The commutator bound** (l.1179–1190). Let `p ≥ 0` be weights on `Y`, `w_y ∈ ℝ^ι`, `L > 0`,
`d ∈ ℕ`, `X` a tensor of degree `d` and `f : Y → ℝ` with `f_y - f_{y'} = ⟨X, (w_y - w_{y'})^{⊗d}⟩`.
For the coupling `π` of the kernel `K_{yy'} = √(p_y p_{y'}) exp(-‖w_y - w_{y'}‖²/(2L))`,
`E_π (f_y - f_{y'})² ≤ d! L^d ‖X‖² ∑ p`.

Proof sketch: with `C = K^{1/2}` and `D_f = diag(f)`, `E_π (f_y - f_{y'})² = ‖D_f C - C D_f‖_HS²`.
Column `y'` of `D_f K - K D_f` is `g_y = K_{yy'}(f_y - f_{y'})`, and
`g gᵀ ⪯ p_{y'} d! L^d ‖X‖² K`: by translation invariance `K_{yy''}` is
`√(p_y p_{y''})` times the Gram kernel of `ξ(w_y - w_{y'})`, `ξ(u) = e^{-‖u‖²/(2L)} q_{1/L}(u)`,
whose degree-`d` part has Gram matrix `⪯` the whole (the exponential series, `GramExpansion.lean`,
`inner_tpow`), and Cauchy–Schwarz against `X`. So `D_f K - K D_f = C E` with
`‖E e_{y'}‖² ≤ p_{y'} d! L^d ‖X‖²`. In an eigenbasis of `C` (eigenvalues `λ`) the entries of
`D_f C - C D_f` are those of `E` times `λ_i/(λ_i + λ_j)` (zero when both vanish), so
`‖D_f C - C D_f‖_HS ≤ ‖E‖_HS`. -/
def CommutatorBound : Prop :=
  ∀ {Y : Type w} [Fintype Y] [DecidableEq Y] {ι : Type} [Fintype ι] (p : Y → ℝ), (∀ y, 0 ≤ p y) →
    ∀ (wp : Y → EuclideanSpace ℝ ι) (L : ℝ), 0 < L → ∀ (d : ℕ) (X : TPow ι d) (f : Y → ℝ),
    (∀ y y', f y - f y' = ⟪X, tpow (wp y - wp y') d⟫_ℝ) →
    ∑ y, ∑ y', coupling p (1 / (2 * L)) wp y y' * (f y - f y') ^ 2 ≤
      (d.factorial : ℝ) * L ^ d * ‖X‖ ^ 2 * ∑ y, p y

theorem commutatorBound_iff :
    CommutatorBound.{w} ↔
      ∀ {Y : Type w} [Fintype Y] [DecidableEq Y] {ι : Type} [Fintype ι] (p : Y → ℝ),
        (∀ y, 0 ≤ p y) →
        ∀ (wp : Y → EuclideanSpace ℝ ι) (L : ℝ), 0 < L → ∀ (d : ℕ) (X : TPow ι d) (f : Y → ℝ),
        (∀ y y', f y - f y' = ⟪X, tpow (wp y - wp y') d⟫_ℝ) →
        ∑ y, ∑ y', coupling p (1 / (2 * L)) wp y y' * (f y - f y') ^ 2 ≤
          (d.factorial : ℝ) * L ^ d * ‖X‖ ^ 2 * ∑ y, p y :=
  Iff.rfl

/-- **The tensor representation** (l.1169–1177). For distinct points, an anchor `x`, `h > 0` and
`d` odd, every vector `e ∈ ℝ^P` of norm at most one (a coordinate of the feature space of scale
`t = dh`) has a tensor `X` of degree `d` over the feature space `ℝ^P` of scale `h`, of norm at most
one, with `⟨e, J_{x,dh} u⟩ = ⟨X, (J_{x,h} u)^{⊗d}⟩` for every `u` whose values `(S u)_i` lie in
`{0, ±2}` (in §6, `u = v_y - v_{y'}` and `S u` a difference of signs).

Proof sketch: `g_{dh} = g_h^d` (the library's `gaussKernel`), so the columns of
`Ψ_{(k), i} = ∏_m Φ_h(k_m, i)` (`Φ_h = gaussFeat (h/2) z`) have the Gram matrix of scale `dh`,
and `U = Ψ Φ_{dh}^{-1}` is an isometry `ℝ^P → (ℝ^P)^{⊗d}` (`inner_tpow`). Evaluating,
`Ψᵀ (J_{x,h} u)^{⊗d} = (g_h(z_i, z_x)(S u)_i)^d = g_{dh}(z_i, z_x) 2^{d-1} (S u)_i` since
`v = 2^{1-d} v^d` for `v ∈ {0, ±2}` and `d` odd, so `J_{x,dh} u = 2^{1-d} Uᵀ (J_{x,h} u)^{⊗d}`
(`gaussFeat_mul_interp`, `eq_interp_of_gaussFeat_mul`). Take `X = 2^{1-d} U e`. -/
def TensorRep : Prop :=
  ∀ {P : Type} [Fintype P] [DecidableEq P] {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
    (z : P → EuclideanSpace ℝ ι), Function.Injective z →
    ∀ (S : Matrix P κ ℝ) (x : P) (h : ℝ) (d : ℕ), 0 < h → Odd d → ∀ e : P → ℝ, e ⬝ᵥ e ≤ 1 →
    ∃ X : TPow P d, ‖X‖ ≤ 1 ∧ ∀ u : κ → ℝ,
      (∀ i, (S *ᵥ u) i = 0 ∨ (S *ᵥ u) i = 2 ∨ (S *ᵥ u) i = -2) →
      e ⬝ᵥ (jmap (d * h) z S x *ᵥ u) = ⟪X, tpow (WithLp.toLp 2 (jmap h z S x *ᵥ u)) d⟫_ℝ

theorem tensorRep_iff :
    TensorRep ↔
      ∀ {P : Type} [Fintype P] [DecidableEq P] {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
        (z : P → EuclideanSpace ℝ ι), Function.Injective z →
        ∀ (S : Matrix P κ ℝ) (x : P) (h : ℝ) (d : ℕ), 0 < h → Odd d → ∀ e : P → ℝ, e ⬝ᵥ e ≤ 1 →
        ∃ X : TPow P d, ‖X‖ ≤ 1 ∧ ∀ u : κ → ℝ,
          (∀ i, (S *ᵥ u) i = 0 ∨ (S *ᵥ u) i = 2 ∨ (S *ᵥ u) i = -2) →
          e ⬝ᵥ (jmap (d * h) z S x *ᵥ u) = ⟪X, tpow (WithLp.toLp 2 (jmap h z S x *ᵥ u)) d⟫_ℝ :=
  Iff.rfl

/-- **The cluster (6.3)** (l.1162–1196), with explicit constants. For distinct points, `±1` values
`(S v_y)_i`, an anchor `x`, `h > 0`, `d` odd, `δ > 0` with `8 r 16^{-d} ≤ δ²` (`r = |κ|`), `R` and
`s` with `(e - 1)·16 d R² + ln 2000 ≤ s`, and a probability law `q` on the columns with
`‖J_{x,h} v_y‖ ≤ |R|` on its support: some set `T` of columns in the support has
`q(T) ≥ 1/(300000 (r+1)^s)` and `‖J_{x,dh}(v_y - v_{y'})‖ ≤ δ` for all `y, y' ∈ T`.

In `Local/Assembly.lean`, `h = a`, `R = M + 1`, `d = 2⌈ℓ⌉ + 5` and `δ² = 8(r+1)16^{-d}`, so the
cost `s ln(r+1)` is `O((1+M²)ℓ²)`.

Proof sketch: with `L = 1/(16d)` and an orthonormal basis `e_k` (at most `r` vectors) of the range
of `J_{x,dh}`, `TensorRep` and `CommutatorBound` (with `w_y = J_{x,h} v_y`) give
`E_π ‖J_{x,dh}(v_y - v_{y'})‖² ≤ r d! L^d ≤ r 16^{-d}`, so by Markov the event
`B = {‖J_{x,dh}(v_y - v_{y'})‖ ≤ δ/2}` has `π(B) ≥ 1/2`. `CouplingMass` with `c = 8d`,
`A = 16 d R²`, applied to `w'_y = (J_{x,h}^* J_{x,h})^{1/2} v_y ∈ ℝ^κ` (same distances, hence
the same coupling; set to `0` off the support of `q`, which does not change the coupling) gives
`(q × q)(B) ≥ 1/(300000(r+1)^s)`; a heaviest row `y₀` of `B` gives `T`, of diameter `≤ δ`. -/
def ClusterBound : Prop :=
  ∀ {P : Type} [Fintype P] [DecidableEq P] {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
    [DecidableEq κ] {Y : Type w} [Fintype Y] [DecidableEq Y]
    (z : P → EuclideanSpace ℝ ι), Function.Injective z →
    ∀ (S : Matrix P κ ℝ) (v : Y → κ → ℝ), (∀ i y, (S *ᵥ v y) i = 1 ∨ (S *ᵥ v y) i = -1) →
    ∀ (x : P) (h : ℝ) (d : ℕ) (R δ : ℝ) (s : ℕ), 0 < h → Odd d → 0 < δ →
      8 * (Fintype.card κ : ℝ) * (1 / 16 : ℝ) ^ d ≤ δ ^ 2 →
      (Real.exp 1 - 1) * (16 * d * R ^ 2) + Real.log 2000 ≤ s →
      ∀ q : Y → ℝ, IsLaw q → (∀ y, q y ≠ 0 → v y ⬝ᵥ (qmat h z S x *ᵥ v y) ≤ R ^ 2) →
      ∃ T : Finset Y, (∀ y ∈ T, q y ≠ 0) ∧
        1 / (300000 * ((Fintype.card κ : ℝ) + 1) ^ s) ≤ ∑ y ∈ T, q y ∧
        ∀ y ∈ T, ∀ y' ∈ T, (v y - v y') ⬝ᵥ (qmat (d * h) z S x *ᵥ (v y - v y')) ≤ δ ^ 2

theorem clusterBound_iff :
    ClusterBound.{w} ↔
      ∀ {P : Type} [Fintype P] [DecidableEq P] {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
        [DecidableEq κ] {Y : Type w} [Fintype Y] [DecidableEq Y]
        (z : P → EuclideanSpace ℝ ι), Function.Injective z →
        ∀ (S : Matrix P κ ℝ) (v : Y → κ → ℝ), (∀ i y, (S *ᵥ v y) i = 1 ∨ (S *ᵥ v y) i = -1) →
        ∀ (x : P) (h : ℝ) (d : ℕ) (R δ : ℝ) (s : ℕ), 0 < h → Odd d → 0 < δ →
          8 * (Fintype.card κ : ℝ) * (1 / 16 : ℝ) ^ d ≤ δ ^ 2 →
          (Real.exp 1 - 1) * (16 * d * R ^ 2) + Real.log 2000 ≤ s →
          ∀ q : Y → ℝ, IsLaw q → (∀ y, q y ≠ 0 → v y ⬝ᵥ (qmat h z S x *ᵥ v y) ≤ R ^ 2) →
          ∃ T : Finset Y, (∀ y ∈ T, q y ≠ 0) ∧
            1 / (300000 * ((Fintype.card κ : ℝ) + 1) ^ s) ≤ ∑ y ∈ T, q y ∧
            ∀ y ∈ T, ∀ y' ∈ T, (v y - v y') ⬝ᵥ (qmat (d * h) z S x *ᵥ (v y - v y')) ≤ δ ^ 2 :=
  Iff.rfl

/-- The cluster bound from the tensor representation, the commutator bound and the coupling. -/
def ClusterStep : Prop :=
  TensorRep → CommutatorBound.{w} → CouplingMass.{w} → ClusterBound.{w}

theorem clusterStep_iff :
    ClusterStep.{w} ↔ (TensorRep → CommutatorBound.{w} → CouplingMass.{w} → ClusterBound.{w}) :=
  Iff.rfl

/-! ### The selection of anchors -/

/-- **The selection of anchors** (l.1288–1304), for an abstract eligibility. Let `μ`, `ν` be laws
on the rows and columns, `E_x` sets of columns with `∑_x μ_x ν(E_x) ≥ c > 0`, and
`good xs i` the eligibility of the row `i` after the anchors `xs` (most recent first). If every
row is eligible at the start and, for every `xs` of length `u < m` and every law `p` on rows
eligible after `xs`, independent `i, x ∼ p` give `Pr{i eligible after x :: xs} ≥ ρ > 0` (this is
(6.6)), then some `m` anchors leave rows eligible after all of them and columns in all their
`E_x` of product mass at least `(cρ)^{2m}`.

Proof sketch (the paper's potential `W_u`): for a tuple `𝐲 ∈ Y^m` let `A(xs, 𝐲)` be the rows
eligible after `xs` whose `E_i` contains every entry of `𝐲`, and
`W(xs) = ∑_{𝐲 ∈ Ω(xs)^m} ν^m(𝐲) μ(A(xs, 𝐲))^{2m - |xs|}` with `Ω(xs) = ⋂_{x ∈ xs} E_x`. Jensen
gives `W([]) ≥ c^{2m²}`. For a tuple with `a = μ(A) > 0` apply the hypothesis to `μ` conditioned
on `A` and count only anchors in `A` (they keep the tuple): Jensen gives
`∑_x μ_x W(x :: xs) ≥ ρ^{2m - u - 1} W(xs)`, so some anchor has `W(x :: xs) ≥ ρ^{2m-u-1} W(xs)`.
Finally `W(xs) ≤ (μ(eligible) ν(Ω))^m` for `|xs| = m`, and `∑_{u<m}(2m - u - 1) ≤ 2m²`. The case
`m = 0` is separate: the empty list works, and there the step hypothesis is vacuous, so `ρ` may
exceed one. For `m > 0`, `ρ ≤ 1` follows from the step hypothesis at `xs = []`, and `c ≤ 1`
from the hypotheses. Mathlib: `Fintype.piFinset`, `inner_le_nnorm_mul_nnorm`
or `pow_sum_div_card_le_sum_pow` for Jensen. -/
def Selection : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {Y : Type w} [Fintype Y] [DecidableEq Y]
    (μ : FinDist X) (ν : FinDist Y) (E : X → Finset Y) (c : ℝ), 0 < c →
    c ≤ ∑ x, μ.prob x * ∑ y ∈ E x, ν.prob y →
    ∀ (good : List X → X → Bool) (m : ℕ) (ρ : ℝ), 0 < ρ → (∀ i, good [] i) →
    (∀ xs : List X, xs.length < m → ∀ p : FinDist X, (∀ i, p.prob i ≠ 0 → good xs i) →
      ρ ≤ ∑ i, ∑ x, if good (x :: xs) i then p.prob i * p.prob x else 0) →
    ∃ xs : List X, xs.length = m ∧
      (c * ρ) ^ (2 * m) ≤ (∑ i ∈ Finset.univ.filter (fun i => good xs i), μ.prob i) *
        ∑ y ∈ Finset.univ.filter (fun y => ∀ x ∈ xs, y ∈ E x), ν.prob y

theorem selection_iff :
    Selection.{w} ↔
      ∀ {X : Type} [Fintype X] [DecidableEq X] {Y : Type w} [Fintype Y] [DecidableEq Y]
        (μ : FinDist X) (ν : FinDist Y) (E : X → Finset Y) (c : ℝ), 0 < c →
        c ≤ ∑ x, μ.prob x * ∑ y ∈ E x, ν.prob y →
        ∀ (good : List X → X → Bool) (m : ℕ) (ρ : ℝ), 0 < ρ → (∀ i, good [] i) →
        (∀ xs : List X, xs.length < m → ∀ p : FinDist X, (∀ i, p.prob i ≠ 0 → good xs i) →
          ρ ≤ ∑ i, ∑ x, if good (x :: xs) i then p.prob i * p.prob x else 0) →
        ∃ xs : List X, xs.length = m ∧
          (c * ρ) ^ (2 * m) ≤ (∑ i ∈ Finset.univ.filter (fun i => good xs i), μ.prob i) *
            ∑ y ∈ Finset.univ.filter (fun y => ∀ x ∈ xs, y ∈ E x), ν.prob y :=
  Iff.rfl

end CommunicationComplexity.SubpolyRank.Local
