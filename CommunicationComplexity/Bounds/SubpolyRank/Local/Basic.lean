import CommunicationComplexity.Bounds.SubpolyRank.Interfaces
import CommunicationComplexity.Bounds.CubeRootRank.TransportStep
import CommunicationComplexity.Bounds.CubeRootRank.TransportTruncation
import CommunicationComplexity.Bounds.CubeRootRank.NuclearNorm

/-!
# Lemma 2.1: the objects of §6

Luo, *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon 2612.02635v1), §6 proves Lemma 2.1
(`LocalInterpBound`). This file defines the objects that §6 builds from the data of the lemma,
in the finite realization of the library (`CubeRootRank/GaussianGram.lean`), where the feature
space of a list of distinct points `z : P → E` is `ℝ^P`.

* `locPts p S`: the points `z_i = (p_i, R_i/√r) ∈ ℝ^{n₀} ⊕ ℝ^r` of §6 (l.1148–1150), for the
  points `p_i` of the lemma and the rows `R_i` of a matrix `S` (in §6 the `±1` rows of a
  maximum-determinant basis).
* `jmap a z S x`: Luo's interpolation map `J_{x,a}` (l.1151–1153, realized as in §6.2,
  l.1198–1200). Luo's kernel `g_a(u, w) = exp(-a‖u - w‖²/2)` is the library's
  `gaussKernel (a/2)`, so `J_{x,a}` is the library's `interp (a/2) z S x`: for `v ∈ ℝ^r`,
  `J_{x,a} v ∈ ℝ^P` is the unique vector with `⟨ξ_a(z_h), J_{x,a} v⟩ = g_a(z_h, z_x) R_h^* v`.
  For distinct points its squared norm is `c^T K^{-1} c` with `c = S v` and
  `K_{ij} = exp(a ⟨z_i - z_x, z_j - z_x⟩)`, the Gram matrix of the undamped features
  `q_a(z_i - z_x)` of Lemma 2.1.
* `qmat a z S x = J_{x,a}^* J_{x,a}`, an `r × r` positive semidefinite matrix.
* `bmat a z S U x = (J_{x,a} U)^* (J_{x,a} U)`: the paper's `B_{x}` at scale `a` for
  `U = D^{-1/2}` (l.1245); it is the library's `levelGram (a/2) z S U x`.
* `scale t l j = 2tl/(l + j)`: the scales `a_j = 2t/(1 + j/l)` of §6.3 (l.1243).
* `pot t l z S D i = ∑_{j<l} 2^{-j} tr(J_{i,a_j}^* J_{i,a_j} D⁻¹)`: the potential `F_i(D)` of
  §6.3 (l.1246), written with `D⁻¹` in place of `U · U` for `U = D^{-1/2}`. It is used only for
  `D ⪰ 1`, where `D⁻¹` is a true inverse.
* `stateD Λ t z S xs = 1 + Λ ∑_{x ∈ xs} J_{x,t}^* J_{x,t}`: the matrix `D` after choosing the
  anchors `xs` (l.1241–1242, with `Λ = n^{40}`).
* `lg r n = log₂(16 + r² + n)`: the paper's `ℓ` for a basis of size `r` and points in `ℝⁿ`.
-/

namespace CommunicationComplexity.SubpolyRank.Local

open Matrix CubeRootRank
open scoped InnerProductSpace MatrixOrder

variable {P : Type*} {E : Type*} [NormedAddCommGroup E] {κ : Type*}

/-- The points `z_i = (p_i, R_i/√r)` of §6, in `ℝ^{n} ⊕ ℝ^κ` with `r = |κ|`. -/
noncomputable def locPts {n : ℕ} [Fintype κ] (p : P → EuclideanSpace ℝ (Fin n))
    (S : Matrix P κ ℝ) (i : P) : EuclideanSpace ℝ (Fin n ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim (fun k => p i k) fun k => S i k / Real.sqrt (Fintype.card κ))

theorem locPts_apply_inl {n : ℕ} [Fintype κ] (p : P → EuclideanSpace ℝ (Fin n))
    (S : Matrix P κ ℝ) (i : P) (k : Fin n) : locPts p S i (Sum.inl k) = p i k := rfl

theorem locPts_apply_inr {n : ℕ} [Fintype κ] (p : P → EuclideanSpace ℝ (Fin n))
    (S : Matrix P κ ℝ) (i : P) (k : κ) :
    locPts p S i (Sum.inr k) = S i k / Real.sqrt (Fintype.card κ) := rfl

section Maps

variable [Fintype P] [DecidableEq P]

/-- Luo's interpolation map `J_{x,a}`: the library's `interp` at the scale `a/2`, because Luo's
kernel `g_a = exp(-a‖·‖²/2)` is the library's `gaussKernel (a/2)`. -/
noncomputable def jmap (a : ℝ) (z : P → E) (S : Matrix P κ ℝ) (x : P) : Matrix P κ ℝ :=
  interp (a / 2) z S x

theorem jmap_def (a : ℝ) (z : P → E) (S : Matrix P κ ℝ) (x : P) :
    jmap a z S x = interp (a / 2) z S x := rfl

/-- `J_{x,a}^* J_{x,a}`. -/
noncomputable def qmat (a : ℝ) (z : P → E) (S : Matrix P κ ℝ) (x : P) : Matrix κ κ ℝ :=
  (jmap a z S x)ᵀ * jmap a z S x

theorem qmat_def (a : ℝ) (z : P → E) (S : Matrix P κ ℝ) (x : P) :
    qmat a z S x = (jmap a z S x)ᵀ * jmap a z S x := rfl

/-- `B_x(a) = (J_{x,a} U)ᵀ (J_{x,a} U) = Uᵀ J_{x,a}ᵀ J_{x,a} U`; for a symmetric `U` (the
paper's `U = D^{-1/2}`) this is the paper's `U J_{x,a}^* J_{x,a} U`. -/
noncomputable def bmat [Fintype κ] (a : ℝ) (z : P → E) (S : Matrix P κ ℝ) (U : Matrix κ κ ℝ)
    (x : P) :
    Matrix κ κ ℝ :=
  (jmap a z S x * U)ᵀ * (jmap a z S x * U)

theorem bmat_def [Fintype κ] (a : ℝ) (z : P → E) (S : Matrix P κ ℝ) (U : Matrix κ κ ℝ) (x : P) :
    bmat a z S U x = (jmap a z S x * U)ᵀ * (jmap a z S x * U) := rfl

/-- The scales `a_j = 2t/(1 + j/l) = 2tl/(l + j)` of §6.3. -/
noncomputable def scale (t : ℝ) (l j : ℕ) : ℝ := 2 * t * l / (l + j)

theorem scale_def (t : ℝ) (l j : ℕ) : scale t l j = 2 * t * l / (l + j) := rfl

/-- The matrix `D = I + Λ ∑_{x ∈ xs} J_{x,t}^* J_{x,t}` after choosing the anchors `xs`. -/
noncomputable def stateD [DecidableEq κ] (Λ t : ℝ) (z : P → E) (S : Matrix P κ ℝ) (xs : List P) :
    Matrix κ κ ℝ :=
  1 + Λ • (xs.map fun x => qmat t z S x).sum

theorem stateD_def [DecidableEq κ] (Λ t : ℝ) (z : P → E) (S : Matrix P κ ℝ) (xs : List P) :
    stateD Λ t z S xs = 1 + Λ • (xs.map fun x => qmat t z S x).sum := rfl

variable [Fintype κ] [DecidableEq κ]

/-- The potential `F_i(D) = ∑_{j<l} 2^{-j} tr(J_{i,a_j}^* J_{i,a_j} D⁻¹)` of §6.3. -/
noncomputable def pot (t : ℝ) (l : ℕ) (z : P → E) (S : Matrix P κ ℝ) (D : Matrix κ κ ℝ) (i : P) :
    ℝ :=
  ∑ j ∈ Finset.range l, (1 / 2 : ℝ) ^ j * (qmat (scale t l j) z S i * D⁻¹).trace

theorem pot_def (t : ℝ) (l : ℕ) (z : P → E) (S : Matrix P κ ℝ) (D : Matrix κ κ ℝ) (i : P) :
    pot t l z S D i =
      ∑ j ∈ Finset.range l, (1 / 2 : ℝ) ^ j * (qmat (scale t l j) z S i * D⁻¹).trace := rfl

end Maps

/-- `ℓ = log₂(16 + r² + n)`. -/
noncomputable def lg (r n : ℕ) : ℝ := Real.logb 2 (16 + (r : ℝ) ^ 2 + n)

theorem lg_def (r n : ℕ) : lg r n = Real.logb 2 (16 + (r : ℝ) ^ 2 + n) := rfl

end CommunicationComplexity.SubpolyRank.Local
