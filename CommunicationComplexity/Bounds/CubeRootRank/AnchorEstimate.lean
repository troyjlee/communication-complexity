import CommunicationComplexity.Bounds.CubeRootRank.AnchorFamily

/-!
# Simultaneous tensor estimates for row or column differences

This file proves Song–Zhang's Lemma "Simultaneous tensor estimates for row or column
differences": on one margin there is one trace-one positive semidefinite matrix `Q` and a set
of anchors of mass at least `3/4` at each of which inequality (7) holds for all coefficient
lists.

## Statement

`exists_goodAnchors`. Let `sc : SingularCoords S μ ν r` (a sign matrix `S = u^T Σ v` with
positive laws `μ`, `ν`, `E_μ[u u^T] = E_ν[v v^T] = I`), let `V ≥ 1`, and assume that for every
symmetric `r × r` matrix `F`,
`Var_μ(u^T F u) ≤ V tr(F²)` and `Var_ν(v^T F v) ≤ V tr(F²)`.
Then there are a positive semidefinite `Q` with `tr Q = 1` and either a set `G` of rows with
`μ(G) ≥ 3/4` and `GoodAnchor sc.σ sc.u V Q x` for `x ∈ G`, or a set `G` of columns with
`ν(G) ≥ 3/4` and `GoodAnchor sc.σ sc.v V Q y` for `y ∈ G`. Here `GoodAnchor σ w V Q x` says
that for every `m` and every list `c : Fin m → Ω → ℝ`,
`‖B_x‖_*² ≤ 10^5 (V tr Y_x + tr[Σ^{-1} Y_x] + r ∑_i tr[A_{xi} J A_{xi}])`,
with `B_x = coefRows σ w x c`, `Y_x = B_x^T B_x`, `A_{xi} = coefMat σ w x (c i)`,
`J = Σ^{-1} Q Σ^{-1}` and `‖·‖_*` the nuclear norm (`nuclearNorm`).

The variance hypothesis is in the form of Part (c) of `IsRegularMarginal` (with `4 V` there
in place of `V` here).

## Proof

Suppose the conclusion fails. Then for every trace-one positive semidefinite `Q` the rows that
are not good for `Q` have mass more than `1/4`, and the same for the columns.

* `exists_family_of_not_good`: for one `Q`, the bad anchors under the conditioned law, each
  with a violating list scaled to nuclear norm one and its polar factor (`exists_polar`),
  form an `AnchorFamily` whose mean matrix `K` has `tr[Q K] < 1 / (10^5 r)`.
* `exists_joint_family`: mean matrices of families form a convex set (`AnchorFamily.mix`), so
  the minimax step `exists_mem_quadForm_le` gives one family with
  `E[∑_i A_i²] ⪯ Σ² / (10^5 r)` (`AnchorFamily.Joint`).
* `AnchorFamily.pointwise_le`: at a pair of atoms, the mixed identity
  (`SingularCoords.mixed_identity_single`) is applied to the coefficients combined along the
  attached contractions (for any `AnchorFamily`, not only those of
  `exists_family_of_not_good`); this is its Hilbert–Schmidt pairing with `(R_x v_y)(T_y u_x)^T`. Each term is
  bounded pointwise by squares.
* `AnchorFamily.false_of_joint`: averaging over both families and using the estimates of
  `AnchorFamily.lean` gives `99/100 ≤ 1632 / 10^5 + 8/600`, a contradiction.

Also proved: `GoodAnchor.of_fintype` (inequality (7) for lists indexed by any finite type) and
`goodAnchor_of_le` (if `r ≤ 10^5 V`, every anchor is good for every positive semidefinite
`Q`, so the lemma has content only for `V < r / 10^5`).

## Differences from the paper

* **Statement.** "A set of anchors of probability at least `3/4`" is a finite set `G` with
  `∑_{x ∈ G} μ_x ≥ 3/4`. "On at least one margin there is `Q`" is `∃ Q, (rows) ∨ (columns)`.
  Coefficient lists are indexed by `Fin m`; `GoodAnchor.of_fintype` extends the inequality to
  any finite index type. The constant `L = 10^5` is the paper's. The number `r` is the number
  of singular coordinates. The hypotheses are those of the paper; the positivity of `μ` and
  `ν` (fields of `SingularCoords`) is not used in the proof.
* **Nuclear norm.** `‖B‖_*` is `nuclearNorm B`, the sum of the square roots of the eigenvalues
  of `B^T B` (equal to `tr (B^T B)^{1/2}`, `nuclearNorm_eq_trace_sqrt`).
* **Polar factor.** The proof uses `M = B^T R` positive semidefinite with `M² = B^T B`,
  `tr M = ‖B‖_*`, and that `R` is a contraction on both sides. The identity `B = R M` is not
  proved or used.
* **Compactness.** The paper takes a finite subcover of the trace-one positive semidefinite
  matrices and separates a compact convex hull from `{F ⪯ I/(Lr)}` by a closest pair. Here
  the set of mean matrices of all families is convex and is separated from the open set
  `{F : ∃ δ > 0, F ⪯ (1/(Lr) - δ) I}` by `geometric_hahn_banach_open`; no compactness is used.
* **The mixture.** The paper's `\widehat{μ}_X` is an `AnchorFamily`: a finite type of atoms
  with weights, each atom carrying a row, a list and an attached contraction `R`. It is the
  polar factor only in the witnesses built by `exists_family_of_not_good`; mixtures
  (`AnchorFamily.mix`) and the family given by the minimax step need only satisfy the listed
  conditions, and the argument uses nothing more.
  Domination by `4 μ` is
  stated for averages of nonnegative functions of the row.
* **Centering.** The paper centers `v v^T` at `G = E_{\widehat{μ}_Y}[v v^T] ⪯ 4I`. Here it is
  centered at `I`: `E_ν[F_x(v v^T)] = F_x(I)`, so the mean squared deviation from `F_x(I)`
  under `ν` is the variance, and `g_x = F_x(I)`. Then `‖R_x‖_HS² ≤ r` replaces
  `‖G R_x^*‖_HS² ≤ 16 r`.
* **Constants inside the proof.** Cauchy–Schwarz is used in the form
  `2ab ≤ θ a² + θ^{-1} b²` with rational `θ`, so no square root of `L` appears. The paper's
  final inequality `1 - 4/√L - 4/L ≤ U ≤ 28/L + 32/√L` becomes
  `99/100 ≤ 1632 / 10^5 + 8/600`.

## Not proved

Nothing of the lemma is left open. Singular coordinates exist (`exists_singularCoords`) and
their vectors are evaluation vectors (`SingularCoords.u_eq_spanEval`), but the variance
hypotheses are not yet derived from `exists_isRegularMarginal` (the laws `μ`, `ν` would have
to be regular marginal laws for both margins, which is part of the final assembly).
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

universe u

variable {Ω : Type u} [Fintype Ω] {r : ℕ}

/-! ### Pointwise bounds for the terms of the mixed identity -/

/-- The term `S(x, y) L`: `-(s m^T Σ^{-1} n) ≤ (‖Σ^{-1/2} m‖² + ‖Σ^{-1/2} n‖²) / 2` for
`s = ±1`. -/
theorem neg_mul_dotProduct_invDiag_le {σ : Fin r → ℝ} (hσ : ∀ k, 0 < σ k) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (m n : Fin r → ℝ) :
    -(s * (m ⬝ᵥ invDiag σ *ᵥ n)) ≤
      (∑ k, (σ k)⁻¹ * m k ^ 2 + ∑ k, (σ k)⁻¹ * n k ^ 2) / 2 := by
  have key : ∀ k, |m k * ((σ k)⁻¹ * n k)| ≤ ((σ k)⁻¹ * m k ^ 2 + (σ k)⁻¹ * n k ^ 2) / 2 := by
    intro k
    have h1 := mul_nonneg (inv_pos.2 (hσ k)).le (sq_nonneg (m k - n k))
    have h2 := mul_nonneg (inv_pos.2 (hσ k)).le (sq_nonneg (m k + n k))
    rw [abs_le]
    constructor <;> nlinarith
  have habs : |m ⬝ᵥ invDiag σ *ᵥ n| ≤
      (∑ k, (σ k)⁻¹ * m k ^ 2 + ∑ k, (σ k)⁻¹ * n k ^ 2) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    simp only [dotProduct, invDiag, mulVec_diagonal]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => key k)
  have := abs_le.1 habs
  rcases hs with h | h <;> rw [h] <;> linarith [this.1, this.2]

/-- The term `2 Q`: `-2 tr[𝒜 Σ^{-1} 𝒟 Σ^{-1}] ≤ ‖𝒜 Σ^{-1}‖_HS² + ‖𝒟 Σ^{-1}‖_HS²`. -/
theorem neg_two_mul_trace_invDiag_le (σ : Fin r → ℝ) (𝒜 𝒟 : Matrix (Fin r) (Fin r) ℝ) :
    -(2 * (𝒜 * invDiag σ * 𝒟 * invDiag σ).trace) ≤
      ∑ k, ∑ l, (𝒜 k l * (σ l)⁻¹) ^ 2 + ∑ k, ∑ l, (𝒟 k l * (σ l)⁻¹) ^ 2 := by
  have e : (𝒜 * invDiag σ * 𝒟 * invDiag σ).trace =
      ∑ k, ∑ l, (𝒜 k l * (σ l)⁻¹) * (𝒟 l k * (σ k)⁻¹) := by
    have hm : ∀ (A : Matrix (Fin r) (Fin r) ℝ) (k l : Fin r),
        (A * invDiag σ) k l = A k l * (σ l)⁻¹ := fun A k l => by rw [invDiag, mul_diagonal]
    rw [Matrix.mul_assoc (𝒜 * invDiag σ)]
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [hm, hm]
  have e2 : ∑ k, ∑ l, (𝒟 k l * (σ l)⁻¹) ^ 2 = ∑ k, ∑ l, (𝒟 l k * (σ k)⁻¹) ^ 2 :=
    Finset.sum_comm
  rw [e, e2, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  nlinarith [sq_nonneg (𝒜 k l * (σ l)⁻¹ + 𝒟 l k * (σ k)⁻¹)]

theorem dotProduct_mul_invDiag_mulVec (σ : Fin r → ℝ) (z : Fin r → ℝ)
    (𝒜 : Matrix (Fin r) (Fin r) ℝ) (n : Fin r → ℝ) :
    z ⬝ᵥ (𝒜 * invDiag σ) *ᵥ n = ∑ l, ((σ l)⁻¹ * ∑ k, z k * 𝒜 k l) * n l := by
  simp only [dotProduct, mulVec, invDiag, mul_diagonal, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

namespace AnchorFamily

variable {σ : Fin r → ℝ} {w : Ω → Fin r → ℝ} {μ : Ω → ℝ} {V : ℝ}

/-- The bound for one term on the right of the mixed identity:
`2 z^T 𝒜 Σ^{-1} N z' ≤ V^{-1} ‖F(z z^T) - F(I)‖² + V ‖N z'‖² + θ g^T N g + θ^{-1} z'^T N z'`. -/
theorem two_mul_cross_le (E : AnchorFamily σ w μ V) (hV : 0 < V) (a : E.W)
    (z z' : Fin r → ℝ) {N : Matrix (Fin r) (Fin r) ℝ} (hN : N.PosSemidef) {θ : ℝ}
    (hθ : 0 < θ) :
    2 * (z ⬝ᵥ (E.Am a z * invDiag σ) *ᵥ (N *ᵥ z')) ≤
      V⁻¹ * ∑ l, (E.phi a z l - E.gvec a l) ^ 2 + V * ∑ l, (N *ᵥ z') l ^ 2 +
        θ * (E.gvec a ⬝ᵥ N *ᵥ E.gvec a) + θ⁻¹ * (z' ⬝ᵥ N *ᵥ z') := by
  have e : z ⬝ᵥ (E.Am a z * invDiag σ) *ᵥ (N *ᵥ z') =
      ∑ l, (E.phi a z l - E.gvec a l) * (N *ᵥ z') l + E.gvec a ⬝ᵥ N *ᵥ z' := by
    rw [dotProduct_mul_invDiag_mulVec, dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [phi]; ring
  have h1 : 2 * ∑ l, (E.phi a z l - E.gvec a l) * (N *ᵥ z') l ≤
      V⁻¹ * ∑ l, (E.phi a z l - E.gvec a l) ^ 2 + V * ∑ l, (N *ᵥ z') l ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have h := mul_nonneg (inv_pos.2 hV).le
      (sq_nonneg ((E.phi a z l - E.gvec a l) - V * (N *ᵥ z') l))
    have h' : V⁻¹ * ((E.phi a z l - E.gvec a l) - V * (N *ᵥ z') l) ^ 2 =
        V⁻¹ * (E.phi a z l - E.gvec a l) ^ 2 -
          2 * ((E.phi a z l - E.gvec a l) * (N *ᵥ z') l) + V * (N *ᵥ z') l ^ 2 := by
      field_simp
      ring
    linarith
  have h2 := two_mul_dotProduct_mulVec_le hN (E.gvec a) z' hθ
  rw [e]
  linarith

end AnchorFamily

/-! ### Weighted double sums -/

section wsum

variable {W W' : Type*} [Fintype W] [Fintype W']

/-- The expectation of `f` under the product of the weights `p` and `q`. -/
noncomputable def wsum (p : W → ℝ) (q : W' → ℝ) (f : W → W' → ℝ) : ℝ :=
  ∑ a, ∑ a', p a * q a' * f a a'

theorem wsum_add (p : W → ℝ) (q : W' → ℝ) (f g : W → W' → ℝ) :
    wsum p q (fun a a' => f a a' + g a a') = wsum p q f + wsum p q g := by
  simp only [wsum, mul_add, Finset.sum_add_distrib]

theorem wsum_const_mul (p : W → ℝ) (q : W' → ℝ) (c : ℝ) (f : W → W' → ℝ) :
    wsum p q (fun a a' => c * f a a') = c * wsum p q f := by
  simp only [wsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring

theorem wsum_const {p : W → ℝ} {q : W' → ℝ} (hp : ∑ a, p a = 1) (hq : ∑ a', q a' = 1)
    (c : ℝ) : wsum p q (fun _ _ => c) = c := by
  simp only [wsum, ← Finset.sum_mul, ← Finset.mul_sum, hq, hp, mul_one, one_mul]

theorem wsum_mono {p : W → ℝ} {q : W' → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a', 0 ≤ q a')
    {f g : W → W' → ℝ} (h : ∀ a a', f a a' ≤ g a a') : wsum p q f ≤ wsum p q g :=
  Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ =>
    mul_le_mul_of_nonneg_left (h a a') (mul_nonneg (hp a) (hq a'))

theorem wsum_le_left {p : W → ℝ} (q : W' → ℝ) (hp : ∀ a, 0 ≤ p a) {f : W → W' → ℝ}
    {B : W → ℝ} (h : ∀ a, ∑ a', q a' * f a a' ≤ B a) : wsum p q f ≤ ∑ a, p a * B a := by
  refine Finset.sum_le_sum fun a _ => ?_
  have e : ∑ a', p a * q a' * f a a' = p a * ∑ a', q a' * f a a' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a' _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (h a) (hp a)

theorem wsum_le_right (p : W → ℝ) {q : W' → ℝ} (hq : ∀ a', 0 ≤ q a') {f : W → W' → ℝ}
    {B : W' → ℝ} (h : ∀ a', ∑ a, p a * f a a' ≤ B a') : wsum p q f ≤ ∑ a', q a' * B a' := by
  rw [wsum, Finset.sum_comm]
  refine Finset.sum_le_sum fun a' _ => ?_
  have e : ∑ a, p a * q a' * f a a' = q a' * ∑ a, p a * f a a' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (h a') (hq a')

end wsum

/-! ### Two joint families contradict the mixed identity -/

namespace AnchorFamily

variable {Ω' : Type*} [Fintype Ω']
variable {σ : Fin r → ℝ} {w : Ω → Fin r → ℝ} {μ : Ω → ℝ} {V : ℝ}

theorem M_posSemidef (E : AnchorFamily σ w μ V) (a : E.W) : (E.M a).PosSemidef := E.psd a

theorem quadForm_M_nonneg (E : AnchorFamily σ w μ V) (a : E.W) (z : Fin r → ℝ) :
    0 ≤ z ⬝ᵥ E.M a *ᵥ z := by
  have := (E.M_posSemidef a).dotProduct_mulVec_nonneg z
  rwa [star_trivial] at this

/-- Domination, with the family in the first slot: an average over the anchors of `E` of a
nonnegative function is at most four times its average under `μ`. -/
theorem wsum_le_of_dom_fst (E : AnchorFamily σ w μ V) {W' : Type*} [Fintype W'] {q : W' → ℝ}
    (hq : ∀ a', 0 ≤ q a') (F : W' → Ω → ℝ) (hF : ∀ a' x, 0 ≤ F a' x) {B : W' → ℝ}
    (hB : ∀ a', ∑ x, μ x * F a' x ≤ B a') :
    wsum E.p q (fun a a' => F a' (E.pt a)) ≤ 4 * ∑ a', q a' * B a' := by
  refine (wsum_le_right E.p hq (B := fun a' => 4 * B a') fun a' => ?_).trans (le_of_eq ?_)
  · exact (E.dom (F a') (hF a')).trans (mul_le_mul_of_nonneg_left (hB a') (by norm_num))
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a' _ => by ring

/-- Domination, with the family in the second slot. -/
theorem wsum_le_of_dom_snd (E : AnchorFamily σ w μ V) {W' : Type*} [Fintype W'] {q : W' → ℝ}
    (hq : ∀ a', 0 ≤ q a') (F : W' → Ω → ℝ) (hF : ∀ a' x, 0 ≤ F a' x) {B : W' → ℝ}
    (hB : ∀ a', ∑ x, μ x * F a' x ≤ B a') :
    wsum q E.p (fun a' a => F a' (E.pt a)) ≤ 4 * ∑ a', q a' * B a' := by
  refine (wsum_le_left E.p hq (B := fun a' => 4 * B a') fun a' => ?_).trans (le_of_eq ?_)
  · exact (E.dom (F a') (hF a')).trans (mul_le_mul_of_nonneg_left (hB a') (by norm_num))
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a' _ => by ring

end AnchorFamily

section core

variable {X Y : Type*} [Fintype X] [Fintype Y] {S : X → Y → ℤ} {μ : X → ℝ} {ν : Y → ℝ} {V : ℝ}

/-- The mixed identity at a pair of atoms, paired with the attached contractions, and the pointwise
bounds for its terms: with `z = v_y`, `z' = u_x`, `M = M_a`, `N = N_{a'}`,
`99/100 ≤ (101/2) ((z^T M z - 1)² + (z'^T N z' - 1)²) + ⋯`. -/
theorem AnchorFamily.pointwise_le (sc : SingularCoords S μ ν r) (hV : 0 < V)
    (E : AnchorFamily sc.σ sc.u μ V) (E' : AnchorFamily sc.σ sc.v ν V) (a : E.W) (a' : E'.W)
    {θ : ℝ} (hθ : 0 < θ) :
    (99 / 100 : ℝ) ≤
      101 / 2 * (sc.v (E'.pt a') ⬝ᵥ E.M a *ᵥ sc.v (E'.pt a') - 1) ^ 2 +
      101 / 2 * (sc.u (E.pt a) ⬝ᵥ E'.M a' *ᵥ sc.u (E.pt a) - 1) ^ 2 +
      V⁻¹ * ∑ l, (E.phi a (sc.v (E'.pt a')) l - E.gvec a l) ^ 2 +
      V * ∑ l, (E'.M a' *ᵥ sc.u (E.pt a)) l ^ 2 +
      θ * (E.gvec a ⬝ᵥ E'.M a' *ᵥ E.gvec a) +
      θ⁻¹ * (sc.u (E.pt a) ⬝ᵥ E'.M a' *ᵥ sc.u (E.pt a)) +
      V⁻¹ * ∑ l, (E'.phi a' (sc.u (E.pt a)) l - E'.gvec a' l) ^ 2 +
      V * ∑ l, (E.M a *ᵥ sc.v (E'.pt a')) l ^ 2 +
      θ * (E'.gvec a' ⬝ᵥ E.M a *ᵥ E'.gvec a') +
      θ⁻¹ * (sc.v (E'.pt a') ⬝ᵥ E.M a *ᵥ sc.v (E'.pt a')) +
      1 / 2 * ∑ k, (sc.σ k)⁻¹ * (E.M a *ᵥ sc.v (E'.pt a')) k ^ 2 +
      1 / 2 * ∑ k, (sc.σ k)⁻¹ * (E'.M a' *ᵥ sc.u (E.pt a)) k ^ 2 +
      ∑ k, ∑ l, (E.Am a (sc.v (E'.pt a')) k l * (sc.σ l)⁻¹) ^ 2 +
      ∑ k, ∑ l, (E'.Am a' (sc.u (E.pt a)) k l * (sc.σ l)⁻¹) ^ 2 := by
  set z := sc.v (E'.pt a') with hz
  set z' := sc.u (E.pt a) with hz'
  have hid : (E.M a *ᵥ z ⬝ᵥ z) * (E'.M a' *ᵥ z' ⬝ᵥ z') +
      S (E.pt a) (E'.pt a') * (E.M a *ᵥ z ⬝ᵥ invDiag sc.σ *ᵥ (E'.M a' *ᵥ z')) +
      2 * (E.Am a z * invDiag sc.σ * E'.Am a' z' * invDiag sc.σ).trace =
      2 * (z ⬝ᵥ (E.Am a z * invDiag sc.σ) *ᵥ (E'.M a' *ᵥ z')) +
      2 * (z' ⬝ᵥ (E'.Am a' z' * invDiag sc.σ) *ᵥ (E.M a *ᵥ z)) := by
    have h := sc.mixed_identity_single (E.pt a) (E'.pt a') (E.comb a z) (E'.comb a' z')
    rw [E.coefVec_comb, E'.coefVec_comb] at h
    exact h
  have hs : ((S (E.pt a) (E'.pt a') : ℤ) : ℝ) = 1 ∨ ((S (E.pt a) (E'.pt a') : ℤ) : ℝ) = -1 := by
    rcases sc.sign (E.pt a) (E'.pt a') with h | h <;> simp [h]
  have hL := neg_mul_dotProduct_invDiag_le sc.σ_pos hs (E.M a *ᵥ z) (E'.M a' *ᵥ z')
  have hQ := neg_two_mul_trace_invDiag_le sc.σ (E.Am a z) (E'.Am a' z')
  have hR1 := E.two_mul_cross_le hV a z z' (E'.psd a') hθ
  have hR2 := E'.two_mul_cross_le hV a' z' z (E.psd a) hθ
  have e1 : E.M a *ᵥ z ⬝ᵥ z = z ⬝ᵥ E.M a *ᵥ z := dotProduct_comm _ _
  have e2 : E'.M a' *ᵥ z' ⬝ᵥ z' = z' ⬝ᵥ E'.M a' *ᵥ z' := dotProduct_comm _ _
  rw [e1, e2] at hid
  obtain ⟨α, hα⟩ : ∃ α, α = z ⬝ᵥ E.M a *ᵥ z - 1 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = z' ⬝ᵥ E'.M a' *ᵥ z' - 1 := ⟨_, rfl⟩
  have e3 : z ⬝ᵥ E.M a *ᵥ z = 1 + α := by rw [hα]; ring
  have e4 : z' ⬝ᵥ E'.M a' *ᵥ z' = 1 + β := by rw [hβ]; ring
  have hlow : 1 - 1 / 100 - 101 / 2 * (α ^ 2 + β ^ 2) ≤ (1 + α) * (1 + β) := by
    nlinarith [sq_nonneg (α + 1 / 100), sq_nonneg (β + 1 / 100), sq_nonneg (α + β)]
  rw [e3, e4] at hid
  rw [← hα, ← hβ]
  have hR1' : 2 * (z ⬝ᵥ (E.Am a z * invDiag sc.σ) *ᵥ (E'.M a' *ᵥ z')) ≤
      V⁻¹ * ∑ l, (E.phi a z l - E.gvec a l) ^ 2 + V * ∑ l, (E'.M a' *ᵥ z') l ^ 2 +
        θ * (E.gvec a ⬝ᵥ E'.M a' *ᵥ E.gvec a) + θ⁻¹ * (z' ⬝ᵥ E'.M a' *ᵥ z') := hR1
  have hR2' : 2 * (z' ⬝ᵥ (E'.Am a' z' * invDiag sc.σ) *ᵥ (E.M a *ᵥ z)) ≤
      V⁻¹ * ∑ l, (E'.phi a' z' l - E'.gvec a' l) ^ 2 + V * ∑ l, (E.M a *ᵥ z) l ^ 2 +
        θ * (E'.gvec a' ⬝ᵥ E.M a *ᵥ E'.gvec a') + θ⁻¹ * (z ⬝ᵥ E.M a *ᵥ z) := hR2
  rw [e3] at hR2'
  rw [e4] at hR1'
  rw [e3, e4]
  linarith

/-- **The contradiction.** Two anchor families, one on each margin, cannot both satisfy the
joint bound when the quadratic forms of both margins have variance at most `V ‖F‖_HS²`. -/
theorem AnchorFamily.false_of_joint (sc : SingularCoords S μ ν r) (hV : 1 ≤ V)
    (hvarX : ∀ F : Matrix (Fin r) (Fin r) ℝ, Fᵀ = F →
      ∑ x, μ x * (sc.u x ⬝ᵥ F *ᵥ sc.u x - ∑ x', μ x' * (sc.u x' ⬝ᵥ F *ᵥ sc.u x')) ^ 2 ≤
        V * (F * F).trace)
    (hvarY : ∀ F : Matrix (Fin r) (Fin r) ℝ, Fᵀ = F →
      ∑ y, ν y * (sc.v y ⬝ᵥ F *ᵥ sc.v y - ∑ y', ν y' * (sc.v y' ⬝ᵥ F *ᵥ sc.v y')) ^ 2 ≤
        V * (F * F).trace)
    (E : AnchorFamily sc.σ sc.u μ V) (E' : AnchorFamily sc.σ sc.v ν V) (hE : E.Joint)
    (hE' : E'.Joint) : False := by
  have hV0 : 0 < V := by linarith
  have hr := sc.pos
  have hσ := sc.σ_pos
  have hG := hE.sum_Gam_le hσ hr
  have hG' := hE'.sum_Gam_le hσ hr
  have hVG : ∑ a, E.p a * (V * E.Gam a) = V * ∑ a, E.p a * E.Gam a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hVG' : ∑ a, E'.p a * (V * E'.Gam a) = V * ∑ a, E'.p a * E'.Gam a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have b1 : wsum E.p E'.p
      (fun a a' => (sc.v (E'.pt a') ⬝ᵥ E.M a *ᵥ sc.v (E'.pt a') - 1) ^ 2) ≤ 4 / 10 ^ 5 := by
    refine (E'.wsum_le_of_dom_snd E.p_nonneg (fun a y => (sc.v y ⬝ᵥ E.M a *ᵥ sc.v y - 1) ^ 2)
      (fun _ _ => sq_nonneg _) (B := fun _ => 1 / 10 ^ 5)
      fun a => E.sum_quadForm_sub_one_sq_le sc.moment_v hvarY a).trans ?_
    rw [← Finset.sum_mul, E.p_sum]
    norm_num
  have b2 : wsum E.p E'.p
      (fun a a' => (sc.u (E.pt a) ⬝ᵥ E'.M a' *ᵥ sc.u (E.pt a) - 1) ^ 2) ≤ 4 / 10 ^ 5 := by
    refine (E.wsum_le_of_dom_fst E'.p_nonneg (fun a' x => (sc.u x ⬝ᵥ E'.M a' *ᵥ sc.u x - 1) ^ 2)
      (fun _ _ => sq_nonneg _) (B := fun _ => 1 / 10 ^ 5)
      fun a' => E'.sum_quadForm_sub_one_sq_le sc.moment_u hvarX a').trans ?_
    rw [← Finset.sum_mul, E'.p_sum]
    norm_num
  have b3 : V⁻¹ * wsum E.p E'.p
      (fun a a' => ∑ l, (E.phi a (sc.v (E'.pt a')) l - E.gvec a l) ^ 2) ≤ 4 / 10 ^ 5 := by
    have h := E'.wsum_le_of_dom_snd E.p_nonneg
      (fun a y => ∑ l, (E.phi a (sc.v y) l - E.gvec a l) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (B := fun a => V * E.Gam a)
      fun a => E.sum_phi_sub_gvec_sq_le hV0.le sc.moment_v hvarY a
    rw [hVG] at h
    calc V⁻¹ * wsum E.p E'.p (fun a a' => ∑ l, (E.phi a (sc.v (E'.pt a')) l - E.gvec a l) ^ 2)
        ≤ V⁻¹ * (4 * (V * ∑ a, E.p a * E.Gam a)) :=
          mul_le_mul_of_nonneg_left h (inv_pos.2 hV0).le
      _ = 4 * ∑ a, E.p a * E.Gam a := by field_simp
      _ ≤ 4 / 10 ^ 5 := by linarith
  have b7 : V⁻¹ * wsum E.p E'.p
      (fun a a' => ∑ l, (E'.phi a' (sc.u (E.pt a)) l - E'.gvec a' l) ^ 2) ≤ 4 / 10 ^ 5 := by
    have h := E.wsum_le_of_dom_fst E'.p_nonneg
      (fun a' x => ∑ l, (E'.phi a' (sc.u x) l - E'.gvec a' l) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (B := fun a' => V * E'.Gam a')
      fun a' => E'.sum_phi_sub_gvec_sq_le hV0.le sc.moment_u hvarX a'
    rw [hVG'] at h
    calc V⁻¹ * wsum E.p E'.p
          (fun a a' => ∑ l, (E'.phi a' (sc.u (E.pt a)) l - E'.gvec a' l) ^ 2)
        ≤ V⁻¹ * (4 * (V * ∑ a, E'.p a * E'.Gam a)) :=
          mul_le_mul_of_nonneg_left h (inv_pos.2 hV0).le
      _ = 4 * ∑ a, E'.p a * E'.Gam a := by field_simp
      _ ≤ 4 / 10 ^ 5 := by linarith
  have b4 : V * wsum E.p E'.p
      (fun a a' => ∑ l, (E'.M a' *ᵥ sc.u (E.pt a)) l ^ 2) ≤ 4 / 10 ^ 5 := by
    have h := E.wsum_le_of_dom_fst E'.p_nonneg
      (fun a' x => ∑ l, (E'.M a' *ᵥ sc.u x) l ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (B := fun a' => ∑ x, μ x * ∑ l, (E'.M a' *ᵥ sc.u x) l ^ 2) fun a' => le_rfl
    have h2 : V * (4 * ∑ a', E'.p a' * ∑ x, μ x * ∑ l, (E'.M a' *ᵥ sc.u x) l ^ 2) ≤
        4 / 10 ^ 5 := by
      have h3 : ∑ a', E'.p a' * (V * ∑ x, μ x * ∑ l, (E'.M a' *ᵥ sc.u x) l ^ 2) ≤
          ∑ a', E'.p a' * (1 / 10 ^ 5) := Finset.sum_le_sum fun a' _ =>
        mul_le_mul_of_nonneg_left (E'.sum_M_sq_le sc.moment_u a') (E'.p_nonneg a')
      rw [← Finset.sum_mul, E'.p_sum, one_mul] at h3
      have e : ∀ T : E'.W → ℝ, V * (4 * ∑ a', E'.p a' * T a') =
          4 * ∑ a', E'.p a' * (V * T a') := fun T => by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a' _ => by ring
      rw [e]
      linarith
    exact (mul_le_mul_of_nonneg_left h hV0.le).trans h2
  have b8 : V * wsum E.p E'.p
      (fun a a' => ∑ l, (E.M a *ᵥ sc.v (E'.pt a')) l ^ 2) ≤ 4 / 10 ^ 5 := by
    have h := E'.wsum_le_of_dom_snd E.p_nonneg
      (fun a y => ∑ l, (E.M a *ᵥ sc.v y) l ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (B := fun a => ∑ y, ν y * ∑ l, (E.M a *ᵥ sc.v y) l ^ 2) fun a => le_rfl
    have h2 : V * (4 * ∑ a, E.p a * ∑ y, ν y * ∑ l, (E.M a *ᵥ sc.v y) l ^ 2) ≤
        4 / 10 ^ 5 := by
      have h3 : ∑ a, E.p a * (V * ∑ y, ν y * ∑ l, (E.M a *ᵥ sc.v y) l ^ 2) ≤
          ∑ a, E.p a * (1 / 10 ^ 5) := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (E.sum_M_sq_le sc.moment_v a) (E.p_nonneg a)
      rw [← Finset.sum_mul, E.p_sum, one_mul] at h3
      have e : ∀ T : E.W → ℝ, V * (4 * ∑ a, E.p a * T a) =
          4 * ∑ a, E.p a * (V * T a) := fun T => by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [e]
      linarith
    exact (mul_le_mul_of_nonneg_left h hV0.le).trans h2
  have b5 : wsum E.p E'.p (fun a a' => E.gvec a ⬝ᵥ E'.M a' *ᵥ E.gvec a) ≤ 1 / 10 ^ 5 := by
    refine (wsum_le_right E.p E'.p_nonneg (B := fun _ => 1 / 10 ^ 5) fun a' => ?_).trans ?_
    · have h := sum_quadForm_le_of_posSemidef (E'.psd a') E.p E.gvec
        (hE.sum_dotProduct_gvec_sq_le hσ hr)
      rw [E'.trace_eq a', mul_one] at h
      exact h
    · rw [← Finset.sum_mul, E'.p_sum, one_mul]
  have b9 : wsum E.p E'.p (fun a a' => E'.gvec a' ⬝ᵥ E.M a *ᵥ E'.gvec a') ≤ 1 / 10 ^ 5 := by
    refine (wsum_le_left E'.p E.p_nonneg (B := fun _ => 1 / 10 ^ 5) fun a => ?_).trans ?_
    · have h := sum_quadForm_le_of_posSemidef (E.psd a) E'.p E'.gvec
        (hE'.sum_dotProduct_gvec_sq_le hσ hr)
      rw [E.trace_eq a, mul_one] at h
      exact h
    · rw [← Finset.sum_mul, E.p_sum, one_mul]
  have b6 : wsum E.p E'.p
      (fun a a' => sc.u (E.pt a) ⬝ᵥ E'.M a' *ᵥ sc.u (E.pt a)) ≤ 4 := by
    refine (E.wsum_le_of_dom_fst E'.p_nonneg (fun a' x => sc.u x ⬝ᵥ E'.M a' *ᵥ sc.u x)
      (fun a' x => E'.quadForm_M_nonneg a' (sc.u x))
      (B := fun _ => 1) fun a' => le_of_eq (E'.sum_quadForm_M sc.moment_u a')).trans ?_
    rw [← Finset.sum_mul, E'.p_sum]
    norm_num
  have b10 : wsum E.p E'.p
      (fun a a' => sc.v (E'.pt a') ⬝ᵥ E.M a *ᵥ sc.v (E'.pt a')) ≤ 4 := by
    refine (E'.wsum_le_of_dom_snd E.p_nonneg (fun a y => sc.v y ⬝ᵥ E.M a *ᵥ sc.v y)
      (fun a y => E.quadForm_M_nonneg a (sc.v y))
      (B := fun _ => 1) fun a => le_of_eq (E.sum_quadForm_M sc.moment_v a)).trans ?_
    rw [← Finset.sum_mul, E.p_sum]
    norm_num
  have b11 : wsum E.p E'.p
      (fun a a' => ∑ k, (sc.σ k)⁻¹ * (E.M a *ᵥ sc.v (E'.pt a')) k ^ 2) ≤ 4 / 10 ^ 5 := by
    refine (E'.wsum_le_of_dom_snd E.p_nonneg
      (fun a y => ∑ k, (sc.σ k)⁻¹ * (E.M a *ᵥ sc.v y) k ^ 2)
      (fun _ _ => Finset.sum_nonneg fun k _ => mul_nonneg (inv_pos.2 (hσ k)).le (sq_nonneg _))
      (B := fun _ => 1 / 10 ^ 5) fun a => E.sum_invDiag_M_sq_le sc.moment_v a).trans ?_
    rw [← Finset.sum_mul, E.p_sum]
    norm_num
  have b12 : wsum E.p E'.p
      (fun a a' => ∑ k, (sc.σ k)⁻¹ * (E'.M a' *ᵥ sc.u (E.pt a)) k ^ 2) ≤ 4 / 10 ^ 5 := by
    refine (E.wsum_le_of_dom_fst E'.p_nonneg
      (fun a' x => ∑ k, (sc.σ k)⁻¹ * (E'.M a' *ᵥ sc.u x) k ^ 2)
      (fun _ _ => Finset.sum_nonneg fun k _ => mul_nonneg (inv_pos.2 (hσ k)).le (sq_nonneg _))
      (B := fun _ => 1 / 10 ^ 5) fun a' => E'.sum_invDiag_M_sq_le sc.moment_u a').trans ?_
    rw [← Finset.sum_mul, E'.p_sum]
    norm_num
  have b13 : wsum E.p E'.p
      (fun a a' => ∑ k, ∑ l, (E.Am a (sc.v (E'.pt a')) k l * (sc.σ l)⁻¹) ^ 2) ≤
      4 / 10 ^ 5 := by
    refine (E'.wsum_le_of_dom_snd E.p_nonneg
      (fun a y => ∑ k, ∑ l, (E.Am a (sc.v y) k l * (sc.σ l)⁻¹) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (B := fun a => E.Gam a) fun a => E.sum_Am_sq_le sc.moment_v a).trans ?_
    linarith
  have b14 : wsum E.p E'.p
      (fun a a' => ∑ k, ∑ l, (E'.Am a' (sc.u (E.pt a)) k l * (sc.σ l)⁻¹) ^ 2) ≤
      4 / 10 ^ 5 := by
    refine (E.wsum_le_of_dom_fst E'.p_nonneg
      (fun a' x => ∑ k, ∑ l, (E'.Am a' (sc.u x) k l * (sc.σ l)⁻¹) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (B := fun a' => E'.Gam a') fun a' => E'.sum_Am_sq_le sc.moment_u a').trans ?_
    linarith
  have hsum := wsum_mono E.p_nonneg E'.p_nonneg fun a a' =>
    AnchorFamily.pointwise_le sc hV0 E E' a a' (θ := 600) (by norm_num)
  rw [wsum_const E.p_sum E'.p_sum] at hsum
  simp only [wsum_add, wsum_const_mul] at hsum
  linarith

end core

/-! ### Building a joint family when the lemma fails on a margin -/

namespace AnchorFamily

variable {σ : Fin r → ℝ} {w : Ω → Fin r → ℝ} {μ : Ω → ℝ} {V : ℝ}

theorem invDiag_transpose (σ : Fin r → ℝ) : (invDiag σ)ᵀ = invDiag σ := diagonal_transpose _

theorem meanMat_transpose (E : AnchorFamily σ w μ V) : E.meanMat.transpose = E.meanMat := by
  simp only [meanMat, transpose_sum, transpose_smul, transpose_mul, E.A_transpose,
    invDiag_transpose, Matrix.mul_assoc]

/-- `tr[Q K] = E[∑_i tr[A_i J A_i]]` for the mean matrix `K` and `J = Σ^{-1} Q Σ^{-1}`. -/
theorem trace_mul_meanMat (E : AnchorFamily σ w μ V) (Q : Matrix (Fin r) (Fin r) ℝ) :
    (Q * E.meanMat).trace =
      ∑ a, E.p a * ∑ i, (E.A a i * (invDiag σ * Q * invDiag σ) * E.A a i).trace := by
  simp only [meanMat, Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : Q * (invDiag σ * (E.A a i * E.A a i) * invDiag σ) =
      (Q * invDiag σ * E.A a i) * (E.A a i * invDiag σ) := by
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The quadratic form of the mean matrix. -/
theorem dotProduct_meanMat_mulVec (E : AnchorFamily σ w μ V) (b : Fin r → ℝ) :
    b ⬝ᵥ E.meanMat *ᵥ b = ∑ a, E.p a * ∑ i,
      (E.A a i *ᵥ (invDiag σ *ᵥ b)) ⬝ᵥ (E.A a i *ᵥ (invDiag σ *ᵥ b)) := by
  simp only [meanMat, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec b,
    ← mulVec_transpose, invDiag_transpose, dotProduct_mulVec _ (E.A a i), ← mulVec_transpose,
    E.A_transpose]

/-- The mixture of two families with weights `s + t = 1`. -/
noncomputable def mix (E₁ E₂ : AnchorFamily σ w μ V) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : AnchorFamily σ w μ V where
  W := E₁.W ⊕ E₂.W
  p := Sum.elim (fun a => s * E₁.p a) (fun a => t * E₂.p a)
  pt := Sum.elim E₁.pt E₂.pt
  m := Sum.elim E₁.m E₂.m
  c := fun a => match a with
    | .inl a => E₁.c a
    | .inr a => E₂.c a
  R := fun a => match a with
    | .inl a => E₁.R a
    | .inr a => E₂.R a
  p_nonneg := by
    rintro (a | a)
    · exact mul_nonneg hs (E₁.p_nonneg a)
    · exact mul_nonneg ht (E₂.p_nonneg a)
  p_sum := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, E₁.p_sum, E₂.p_sum, mul_one, hst]
  dom := fun f hf => by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (E₁.dom f hf) hs
    have h2 := mul_le_mul_of_nonneg_left (E₂.dom f hf) ht
    have e : s * (4 * ∑ x, μ x * f x) + t * (4 * ∑ x, μ x * f x) = 4 * ∑ x, μ x * f x := by
      rw [← add_mul, hst, one_mul]
    linarith
  contr := by
    rintro (a | a) z
    · exact E₁.contr a z
    · exact E₂.contr a z
  contr' := by
    rintro (a | a) g
    · exact E₁.contr' a g
    · exact E₂.contr' a g
  psd := by
    rintro (a | a)
    · exact E₁.psd a
    · exact E₂.psd a
  trace_eq := by
    rintro (a | a)
    · exact E₁.trace_eq a
    · exact E₂.trace_eq a
  trace_sq := by
    rintro (a | a)
    · exact E₁.trace_sq a
    · exact E₂.trace_sq a
  trace_inv := by
    rintro (a | a)
    · exact E₁.trace_inv a
    · exact E₂.trace_inv a

theorem meanMat_mix (E₁ E₂ : AnchorFamily σ w μ V) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) :
    (E₁.mix E₂ s t hs ht hst).meanMat = s • E₁.meanMat + t • E₂.meanMat := by
  have h := Fintype.sum_sum_type (fun a : E₁.W ⊕ E₂.W =>
    (E₁.mix E₂ s t hs ht hst).p a • ∑ i, invDiag σ *
      ((E₁.mix E₂ s t hs ht hst).A a i * (E₁.mix E₂ s t hs ht hst).A a i) * invDiag σ)
  rw [meanMat]
  refine h.trans ?_
  rw [meanMat, meanMat, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => (smul_smul _ _ _).symm
  · exact Finset.sum_congr rfl fun a _ => (smul_smul _ _ _).symm

end AnchorFamily

/-- If, for a positive semidefinite `Q`, every set of good anchors has mass below `3/4`,
there is an anchor family whose mean matrix `K` has `tr[Q K] < 1 / (10^5 r)`: the bad anchors
under the conditioned law, each with a violating list scaled to nuclear norm one. -/
theorem exists_family_of_not_good {σ : Fin r → ℝ} {w : Ω → Fin r → ℝ} {μ : Ω → ℝ} {V : ℝ}
    (hσ : ∀ k, 0 < σ k) (hμ : IsLaw μ) (hV : 0 < V) (hr : 0 < r)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.PosSemidef)
    (hbad : ∀ G : Finset Ω, (∀ x ∈ G, GoodAnchor σ w V Q x) → ∑ x ∈ G, μ x < 3 / 4) :
    ∃ E : AnchorFamily σ w μ V, (Q * E.meanMat).trace < 1 / (10 ^ 5 * r) := by
  classical
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  -- the bad anchors carry mass more than 1/4
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun x => GoodAnchor σ w V Q x) μ
  have hgood : ∑ a : {x // GoodAnchor σ w V Q x}, μ a < 3 / 4 := by
    have h := hbad ((Finset.univ : Finset {x // GoodAnchor σ w V Q x}).map
      (Function.Embedding.subtype _)) (by
        intro x hx
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
        exact a.2)
    rwa [Finset.sum_map] at h
  set mB : ℝ := ∑ a : {x // ¬ GoodAnchor σ w V Q x}, μ a with hmB
  have hmass : 1 / 4 < mB := by linarith [hμ.2]
  -- violating lists and their polar factors
  have hex : ∀ a : {x // ¬ GoodAnchor σ w V Q x}, ∃ (m : ℕ) (c : Fin m → Ω → ℝ),
      10 ^ 5 * (V * ((coefRows σ w a.1 c)ᵀ * coefRows σ w a.1 c).trace +
        (invDiag σ * ((coefRows σ w a.1 c)ᵀ * coefRows σ w a.1 c)).trace +
        r * ∑ i, (coefMat σ w a.1 (c i) * (invDiag σ * Q * invDiag σ) *
          coefMat σ w a.1 (c i)).trace) < nuclearNorm (coefRows σ w a.1 c) ^ 2 := by
    intro a
    have h := a.2
    unfold GoodAnchor at h
    push Not at h
    exact h
  choose m c hviol using hex
  choose R M hMpsd hBR hMM htr hc1 hc2 using
    fun a : {x // ¬ GoodAnchor σ w V Q x} => exists_polar (coefRows σ w a.1 (c a))
  -- nonnegativity of the three terms
  have hDpsd : (invDiag σ).PosSemidef :=
    PosSemidef.diagonal fun k => (inv_pos.2 (hσ k)).le
  have hJpsd : (invDiag σ * Q * invDiag σ).PosSemidef := by
    have h := hQ.conjTranspose_mul_mul_same (invDiag σ)
    rwa [conjTranspose_eq_transpose_of_trivial, AnchorFamily.invDiag_transpose] at h
  have ht1 : ∀ a, 0 ≤ ((coefRows σ w a.1 (c a))ᵀ * coefRows σ w a.1 (c a)).trace := by
    intro a
    have h := (posSemidef_conjTranspose_mul_self (coefRows σ w a.1 (c a))).trace_nonneg
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have ht2 : ∀ a, 0 ≤ (invDiag σ *
      ((coefRows σ w a.1 (c a))ᵀ * coefRows σ w a.1 (c a))).trace := by
    intro a
    have h := posSemidef_conjTranspose_mul_self (coefRows σ w a.1 (c a))
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact trace_mul_nonneg_of_posSemidef hDpsd h
  have ht3 : ∀ a, 0 ≤ ∑ i, (coefMat σ w a.1 (c a i) * (invDiag σ * Q * invDiag σ) *
      coefMat σ w a.1 (c a i)).trace := by
    intro a
    refine Finset.sum_nonneg fun i _ => ?_
    have h := (hJpsd.conjTranspose_mul_mul_same (coefMat σ w a.1 (c a i))).trace_nonneg
    rwa [conjTranspose_eq_transpose_of_trivial, coefMat_transpose] at h
  have hn0 : ∀ a, 0 < nuclearNorm (coefRows σ w a.1 (c a)) := by
    intro a
    have h1 := hviol a
    have h2 : 0 < nuclearNorm (coefRows σ w a.1 (c a)) ^ 2 := by
      have := mul_nonneg hV.le (ht1 a)
      have := mul_nonneg hr'.le (ht3 a)
      nlinarith [ht2 a]
    exact lt_of_le_of_ne (nuclearNorm_nonneg _) fun h0 => by rw [← h0] at h2; simp at h2
  -- the scaled data
  have hpolar : ∀ a, polarMat σ w a.1
      (fun i t => (nuclearNorm (coefRows σ w a.1 (c a)))⁻¹ * c a i t) (R a) =
      (nuclearNorm (coefRows σ w a.1 (c a)))⁻¹ • M a := by
    intro a
    rw [polarMat, coefRows_smul, transpose_smul, Matrix.smul_mul, hBR]
  have hMMs : ∀ a, ((nuclearNorm (coefRows σ w a.1 (c a)))⁻¹ • M a) *
      ((nuclearNorm (coefRows σ w a.1 (c a)))⁻¹ • M a) =
      ((nuclearNorm (coefRows σ w a.1 (c a)))⁻¹ * (nuclearNorm (coefRows σ w a.1 (c a)))⁻¹) •
        ((coefRows σ w a.1 (c a))ᵀ * coefRows σ w a.1 (c a)) := by
    intro a
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hMM]
  have hinv : ∀ a, (nuclearNorm (coefRows σ w a.1 (c a)))⁻¹ *
      (nuclearNorm (coefRows σ w a.1 (c a)))⁻¹ * nuclearNorm (coefRows σ w a.1 (c a)) ^ 2 =
      1 := by
    intro a
    have := (hn0 a).ne'
    field_simp
  have hmB0 : 0 < mB := by linarith
  let E : AnchorFamily σ w μ V :=
    { W := {x // ¬ GoodAnchor σ w V Q x}
      p := fun a => μ a / mB
      pt := fun a => a.1
      m := m
      c := fun a i t => (nuclearNorm (coefRows σ w a.1 (c a)))⁻¹ * c a i t
      R := R
      p_nonneg := fun a => div_nonneg (hμ.1 a) hmB0.le
      p_sum := by rw [← Finset.sum_div, div_self hmB0.ne']
      dom := fun f hf => by
        have h1 := Fintype.sum_subtype_add_sum_subtype (fun x => GoodAnchor σ w V Q x)
          fun x => μ x * f x
        have h2 : 0 ≤ ∑ a : {x // GoodAnchor σ w V Q x}, μ a * f a :=
          Finset.sum_nonneg fun a _ => mul_nonneg (hμ.1 a) (hf a)
        have h3 : 0 ≤ ∑ a : {x // ¬ GoodAnchor σ w V Q x}, μ a * f a :=
          Finset.sum_nonneg fun a _ => mul_nonneg (hμ.1 a) (hf a)
        have e : ∑ a : {x // ¬ GoodAnchor σ w V Q x}, μ a / mB * f a =
            (∑ a : {x // ¬ GoodAnchor σ w V Q x}, μ a * f a) / mB := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [e, div_le_iff₀ hmB0]
        nlinarith
      contr := hc1
      contr' := hc2
      psd := fun a => by
        rw [hpolar]
        exact (hMpsd a).smul (inv_nonneg.2 (hn0 a).le)
      trace_eq := fun a => by
        rw [hpolar, trace_smul, htr, smul_eq_mul, inv_mul_cancel₀ (hn0 a).ne']
      trace_sq := fun a => by
        rw [hpolar, hMMs, trace_smul, smul_eq_mul]
        have h1 := hviol a
        have h2 := mul_nonneg hr'.le (ht3 a)
        have h3 := hinv a
        have h4 := ht2 a
        have h5 := mul_nonneg hV.le (ht1 a)
        have h6 : 0 ≤ (nuclearNorm (coefRows σ w a.1 (c a)))⁻¹ *
            (nuclearNorm (coefRows σ w a.1 (c a)))⁻¹ := mul_self_nonneg _
        nlinarith
      trace_inv := fun a => by
        rw [hpolar, hMMs, Matrix.mul_smul, trace_smul, smul_eq_mul]
        have h1 := hviol a
        have h2 := mul_nonneg hr'.le (ht3 a)
        have h3 := hinv a
        have h4 := ht2 a
        have h5 := mul_nonneg hV.le (ht1 a)
        have h6 : 0 ≤ (nuclearNorm (coefRows σ w a.1 (c a)))⁻¹ *
            (nuclearNorm (coefRows σ w a.1 (c a)))⁻¹ := mul_self_nonneg _
        nlinarith }
  refine ⟨E, ?_⟩
  rw [E.trace_mul_meanMat]
  have hA : ∀ (a : E.W) (i : Fin (E.m a)), E.A a i =
      (nuclearNorm (coefRows σ w a.1 (c a)))⁻¹ • coefMat σ w a.1 (c a i) := fun a i =>
    coefMat_smul _ _ _ _ _
  have hterm : ∀ a : E.W, ∑ i, (E.A a i * (invDiag σ * Q * invDiag σ) * E.A a i).trace <
      1 / (10 ^ 5 * r) := by
    intro a
    have e : ∑ i, (E.A a i * (invDiag σ * Q * invDiag σ) * E.A a i).trace =
        (nuclearNorm (coefRows σ w a.1 (c a)))⁻¹ * (nuclearNorm (coefRows σ w a.1 (c a)))⁻¹ *
          ∑ i, (coefMat σ w a.1 (c a i) * (invDiag σ * Q * invDiag σ) *
            coefMat σ w a.1 (c a i)).trace := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hA, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
        smul_eq_mul, smul_eq_mul]
      ring
    rw [e, lt_div_iff₀ (by positivity)]
    have h1 := hviol a
    have h3 := hinv a
    have h4 := ht2 a
    have h5 := mul_nonneg hV.le (ht1 a)
    have h6 : 0 < (nuclearNorm (coefRows σ w a.1 (c a)))⁻¹ *
        (nuclearNorm (coefRows σ w a.1 (c a)))⁻¹ :=
      mul_pos (inv_pos.2 (hn0 a)) (inv_pos.2 (hn0 a))
    nlinarith
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, 0 < E.p a₀ := by
    by_contra hno
    push Not at hno
    have h0 : ∑ a, E.p a = 0 :=
      Finset.sum_eq_zero fun a _ => le_antisymm (hno a) (E.p_nonneg a)
    have := E.p_sum
    linarith
  calc ∑ a, E.p a * ∑ i, (E.A a i * (invDiag σ * Q * invDiag σ) * E.A a i).trace
      < ∑ a, E.p a * (1 / (10 ^ 5 * r)) :=
        Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (hterm a).le (E.p_nonneg a))
          ⟨a₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hterm a₀) ha₀⟩
    _ = 1 / (10 ^ 5 * r) := by rw [← Finset.sum_mul, E.p_sum, one_mul]

/-- If on one margin, for every trace-one positive semidefinite `Q`, every set of good anchors
has mass below `3/4`, then that margin has an anchor family with the joint bound. -/
theorem exists_joint_family {σ : Fin r → ℝ} {w : Ω → Fin r → ℝ} {μ : Ω → ℝ} {V : ℝ}
    (hσ : ∀ k, 0 < σ k) (hμ : IsLaw μ) (hV : 0 < V) (hr : 0 < r)
    (hbad : ∀ Q : Matrix (Fin r) (Fin r) ℝ, Q.PosSemidef → Q.trace = 1 →
      ∀ G : Finset Ω, (∀ x ∈ G, GoodAnchor σ w V Q x) → ∑ x ∈ G, μ x < 3 / 4) :
    ∃ E : AnchorFamily σ w μ V, E.Joint := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  set 𝒦 : Set (Matrix (Fin r) (Fin r) ℝ) :=
    {K | ∃ E : AnchorFamily σ w μ V, E.meanMat = K} with h𝒦
  have hconv : Convex ℝ 𝒦 := by
    rintro K₁ ⟨E₁, rfl⟩ K₂ ⟨E₂, rfl⟩ s t hs ht hst
    exact ⟨E₁.mix E₂ s t hs ht hst, E₁.meanMat_mix E₂ s t hs ht hst⟩
  have hcover : ∀ Q : Matrix (Fin r) (Fin r) ℝ, Q.PosSemidef → Q.trace = 1 →
      ∃ K ∈ 𝒦, (Q * K).trace < 1 / (10 ^ 5 * r) := by
    intro Q hQ hQ1
    obtain ⟨E, hE⟩ := exists_family_of_not_good hσ hμ hV hr hQ (hbad Q hQ hQ1)
    exact ⟨E.meanMat, ⟨E, rfl⟩, hE⟩
  have hne : 𝒦.Nonempty := by
    obtain ⟨K, hK, -⟩ := hcover ((r : ℝ)⁻¹ • 1) (PosSemidef.one.smul (inv_nonneg.2 hr'.le))
      (by rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hr'.ne'])
    exact ⟨K, hK⟩
  have hsymm : ∀ K ∈ 𝒦, Kᵀ = K := by
    rintro K ⟨E, rfl⟩
    exact E.meanMat_transpose
  obtain ⟨K, ⟨E, rfl⟩, δ, hδ, hK⟩ :=
    exists_mem_quadForm_le (c := 1 / (10 ^ 5 * r)) (by positivity) hconv hne hsymm hcover
  refine ⟨E, fun b => ?_⟩
  have h := hK fun k => σ k * b k
  rw [E.dotProduct_meanMat_mulVec] at h
  have e1 : invDiag σ *ᵥ (fun k => σ k * b k) = b := by
    funext k
    rw [invDiag, mulVec_diagonal, ← mul_assoc, inv_mul_cancel₀ (hσ k).ne', one_mul]
  have e2 : (fun k => σ k * b k) ⬝ᵥ (fun k => σ k * b k) = ∑ k, σ k ^ 2 * b k ^ 2 := by
    rw [dotProduct]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1, e2] at h
  have h0 : 0 ≤ ∑ k, σ k ^ 2 * b k ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine h.trans ?_
  calc (1 / (10 ^ 5 * (r : ℝ)) - δ) * ∑ k, σ k ^ 2 * b k ^ 2
      ≤ 1 / (10 ^ 5 * (r : ℝ)) * ∑ k, σ k ^ 2 * b k ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) h0
    _ = (∑ k, σ k ^ 2 * b k ^ 2) / (10 ^ 5 * r) := by ring

/-! ### The lemma -/

section main

variable {X Y : Type*} [Fintype X] [Fintype Y] {S : X → Y → ℤ} {μ : X → ℝ} {ν : Y → ℝ} {V : ℝ}

/-- **Simultaneous tensor estimates for row or column differences** (Song–Zhang). Let
`S = u^T Σ v` be singular coordinates of a sign matrix for positive laws `μ`, `ν`, and let
`V ≥ 1` be such that `Var_μ(u^T F u) ≤ V ‖F‖_HS²` and `Var_ν(v^T F v) ≤ V ‖F‖_HS²` for every
symmetric `F`. Then there is a positive semidefinite `Q` of trace one such that on the rows
or on the columns a set of anchors of mass at least `3/4` satisfies inequality (7) for every
finite list of coefficients (`GoodAnchor`). -/
theorem exists_goodAnchors (sc : SingularCoords S μ ν r) (hV : 1 ≤ V)
    (hvarX : ∀ F : Matrix (Fin r) (Fin r) ℝ, Fᵀ = F →
      ∑ x, μ x * (sc.u x ⬝ᵥ F *ᵥ sc.u x - ∑ x', μ x' * (sc.u x' ⬝ᵥ F *ᵥ sc.u x')) ^ 2 ≤
        V * (F * F).trace)
    (hvarY : ∀ F : Matrix (Fin r) (Fin r) ℝ, Fᵀ = F →
      ∑ y, ν y * (sc.v y ⬝ᵥ F *ᵥ sc.v y - ∑ y', ν y' * (sc.v y' ⬝ᵥ F *ᵥ sc.v y')) ^ 2 ≤
        V * (F * F).trace) :
    ∃ Q : Matrix (Fin r) (Fin r) ℝ, Q.PosSemidef ∧ Q.trace = 1 ∧
      ((∃ G : Finset X, (∀ x ∈ G, GoodAnchor sc.σ sc.u V Q x) ∧ 3 / 4 ≤ ∑ x ∈ G, μ x) ∨
        ∃ G : Finset Y, (∀ y ∈ G, GoodAnchor sc.σ sc.v V Q y) ∧ 3 / 4 ≤ ∑ y ∈ G, ν y) := by
  by_contra hno
  have hX : ∀ Q : Matrix (Fin r) (Fin r) ℝ, Q.PosSemidef → Q.trace = 1 →
      ∀ G : Finset X, (∀ x ∈ G, GoodAnchor sc.σ sc.u V Q x) → ∑ x ∈ G, μ x < 3 / 4 := by
    intro Q hQ hQ1 G hG
    by_contra h
    exact hno ⟨Q, hQ, hQ1, Or.inl ⟨G, hG, not_lt.1 h⟩⟩
  have hY : ∀ Q : Matrix (Fin r) (Fin r) ℝ, Q.PosSemidef → Q.trace = 1 →
      ∀ G : Finset Y, (∀ y ∈ G, GoodAnchor sc.σ sc.v V Q y) → ∑ y ∈ G, ν y < 3 / 4 := by
    intro Q hQ hQ1 G hG
    by_contra h
    exact hno ⟨Q, hQ, hQ1, Or.inr ⟨G, hG, not_lt.1 h⟩⟩
  have hV0 : 0 < V := by linarith
  obtain ⟨E, hE⟩ := exists_joint_family sc.σ_pos sc.isLaw_μ hV0 sc.pos hX
  obtain ⟨E', hE'⟩ := exists_joint_family sc.σ_pos sc.isLaw_ν hV0 sc.pos hY
  exact AnchorFamily.false_of_joint sc hV hvarX hvarY E E' hE hE'

end main

/-! ### Remarks on the inequality at one anchor -/

/-- Inequality (7) for a list indexed by any finite type. -/
theorem GoodAnchor.of_fintype {σ : Fin r → ℝ} {w : Ω → Fin r → ℝ} {V : ℝ}
    {Q : Matrix (Fin r) (Fin r) ℝ} {x : Ω} (h : GoodAnchor σ w V Q x) {I : Type*} [Fintype I]
    (c : I → Ω → ℝ) :
    nuclearNorm (coefRows σ w x c) ^ 2 ≤
      10 ^ 5 * (V * ((coefRows σ w x c)ᵀ * coefRows σ w x c).trace +
        (invDiag σ * ((coefRows σ w x c)ᵀ * coefRows σ w x c)).trace +
        r * ∑ i, (coefMat σ w x (c i) * (invDiag σ * Q * invDiag σ) *
          coefMat σ w x (c i)).trace) := by
  set e := Fintype.equivFin I with he
  have h1 := h (Fintype.card I) fun j => c (e.symm j)
  have hY : (coefRows σ w x fun j => c (e.symm j))ᵀ * (coefRows σ w x fun j => c (e.symm j)) =
      (coefRows σ w x c)ᵀ * coefRows σ w x c := by
    ext k l
    simp only [Matrix.mul_apply, transpose_apply, coefRows, Matrix.of_apply]
    exact Equiv.sum_comp e.symm fun i => coefVec σ w x (c i) k * coefVec σ w x (c i) l
  have hsum : ∑ j, (coefMat σ w x (c (e.symm j)) * (invDiag σ * Q * invDiag σ) *
      coefMat σ w x (c (e.symm j))).trace =
      ∑ i, (coefMat σ w x (c i) * (invDiag σ * Q * invDiag σ) * coefMat σ w x (c i)).trace :=
    Equiv.sum_comp e.symm fun i =>
      (coefMat σ w x (c i) * (invDiag σ * Q * invDiag σ) * coefMat σ w x (c i)).trace
  rw [nuclearNorm_eq_trace_sqrt, hY, hsum] at h1
  rw [nuclearNorm_eq_trace_sqrt]
  exact h1

/-- **The trivial regime.** If `r ≤ 10^5 V` then inequality (7) holds at every anchor, for
every positive semidefinite `Q`: `‖B‖_*² ≤ r tr(B^T B)`. The lemma has content only when
`V < r / 10^5`. -/
theorem goodAnchor_of_le {σ : Fin r → ℝ} (hσ : ∀ k, 0 < σ k) (w : Ω → Fin r → ℝ) {V : ℝ}
    (hV : (r : ℝ) ≤ 10 ^ 5 * V) {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.PosSemidef) (x : Ω) :
    GoodAnchor σ w V Q x := by
  intro m c
  have hDpsd : (invDiag σ).PosSemidef :=
    PosSemidef.diagonal fun k => (inv_pos.2 (hσ k)).le
  have hJpsd : (invDiag σ * Q * invDiag σ).PosSemidef := by
    have h := hQ.conjTranspose_mul_mul_same (invDiag σ)
    rwa [conjTranspose_eq_transpose_of_trivial, AnchorFamily.invDiag_transpose] at h
  have hB := posSemidef_conjTranspose_mul_self (coefRows σ w x c)
  rw [conjTranspose_eq_transpose_of_trivial] at hB
  have ht1 := hB.trace_nonneg
  have ht2 := trace_mul_nonneg_of_posSemidef hDpsd hB
  have ht3 : 0 ≤ ∑ i, (coefMat σ w x (c i) * (invDiag σ * Q * invDiag σ) *
      coefMat σ w x (c i)).trace := by
    refine Finset.sum_nonneg fun i _ => ?_
    have h := (hJpsd.conjTranspose_mul_mul_same (coefMat σ w x (c i))).trace_nonneg
    rwa [conjTranspose_eq_transpose_of_trivial, coefMat_transpose] at h
  have h1 := nuclearNorm_sq_le_card_mul_trace (coefRows σ w x c)
  rw [Fintype.card_fin] at h1
  have h2 := mul_le_mul_of_nonneg_right hV ht1
  have h3 := mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) ht3
  nlinarith

end CommunicationComplexity.CubeRootRank
