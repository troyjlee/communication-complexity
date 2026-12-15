import CommunicationComplexity.Bounds.CubeRootRank.NuclearNorm
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# A minimax step for trace-one positive semidefinite matrices

The proof of Song–Zhang's Lemma "Simultaneous tensor estimates for row or column
differences" contains a compactness and separation argument: if every trace-one positive
semidefinite matrix `Q` has a matrix `K_Q` with `tr[Q K_Q] < c`, then some convex combination
of the `K_Q` is at most `c I`. This file proves that step.

## Result

`exists_mem_quadForm_le`: let `c > 0` and let `𝒦` be a nonempty convex set of real symmetric
`n × n` matrices such that for every positive semidefinite `Q` of trace one some `K ∈ 𝒦` has
`tr[Q K] < c`. Then some `K ∈ 𝒦` and some `δ > 0` satisfy `b^T K b ≤ (c - δ) ‖b‖²` for all
`b`.

## Differences from the paper

The paper takes a finite subcover of the compact set of trace-one positive semidefinite
matrices, forms the compact convex hull of the corresponding `K_Q`, and separates it from
`{F : F ⪯ c I}` through a closest pair. Here the set `𝒦` is assumed convex (in the
application it is the set of mean matrices of all finite mixtures), and the open convex set
`{F : ∃ δ > 0, F ⪯ (c - δ) I}` is separated from `𝒦` by the Hahn–Banach theorem
(`geometric_hahn_banach_open`); no compactness is used. The conclusion is the same, with the
strict form `K ⪯ (c - δ) I`.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The quadratic form of a matrix as a double sum. -/
theorem dotProduct_mulVec_eq_sum (F : Matrix n n ℝ) (b : n → ℝ) :
    b ⬝ᵥ F *ᵥ b = ∑ i, ∑ j, b i * F i j * b j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The set of matrices `F` with `F ⪯ (c - δ) I` for some `δ > 0`, as quadratic forms. -/
def strictBelow (n : Type*) [Fintype n] (c : ℝ) : Set (Matrix n n ℝ) :=
  {F | ∃ δ > 0, ∀ b : n → ℝ, b ⬝ᵥ F *ᵥ b ≤ (c - δ) * (b ⬝ᵥ b)}

omit [DecidableEq n] in
theorem dotProduct_self_nonneg' (b : n → ℝ) : 0 ≤ b ⬝ᵥ b :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

omit [DecidableEq n] in
theorem convex_strictBelow (c : ℝ) : Convex ℝ (strictBelow n c) := by
  rintro F ⟨δ₁, hδ₁, h₁⟩ G ⟨δ₂, hδ₂, h₂⟩ s t hs ht hst
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun b => ?_⟩
  have hb := dotProduct_self_nonneg' b
  have e : b ⬝ᵥ (s • F + t • G) *ᵥ b = s * (b ⬝ᵥ F *ᵥ b) + t * (b ⬝ᵥ G *ᵥ b) := by
    rw [add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
  rw [e]
  have h1 : s * (b ⬝ᵥ F *ᵥ b) ≤ s * ((c - min δ₁ δ₂) * (b ⬝ᵥ b)) :=
    mul_le_mul_of_nonneg_left ((h₁ b).trans (mul_le_mul_of_nonneg_right
      (by linarith [min_le_left δ₁ δ₂]) hb)) hs
  have h2 : t * (b ⬝ᵥ G *ᵥ b) ≤ t * ((c - min δ₁ δ₂) * (b ⬝ᵥ b)) :=
    mul_le_mul_of_nonneg_left ((h₂ b).trans (mul_le_mul_of_nonneg_right
      (by linarith [min_le_right δ₁ δ₂]) hb)) ht
  calc s * (b ⬝ᵥ F *ᵥ b) + t * (b ⬝ᵥ G *ᵥ b)
      ≤ s * ((c - min δ₁ δ₂) * (b ⬝ᵥ b)) + t * ((c - min δ₁ δ₂) * (b ⬝ᵥ b)) := add_le_add h1 h2
    _ = (c - min δ₁ δ₂) * (b ⬝ᵥ b) := by rw [← add_mul, hst, one_mul]

omit [DecidableEq n] in
theorem isOpen_strictBelow (c : ℝ) : IsOpen (strictBelow n c) := by
  rw [isOpen_iff_forall_mem_open]
  rintro F ⟨δ, hδ, hF⟩
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set ε : ℝ := δ / (2 * (N + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεN : ε * N ≤ δ / 2 := by
    rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨⋂ i, ⋂ j, {G : Matrix n n ℝ | |G i j - F i j| < ε}, ?_, ?_, ?_⟩
  · intro G hG
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hG
    refine ⟨δ / 2, by positivity, fun b => ?_⟩
    have hb := dotProduct_self_nonneg' b
    have h1 : b ⬝ᵥ G *ᵥ b - b ⬝ᵥ F *ᵥ b ≤ ε * N * (b ⬝ᵥ b) := by
      rw [dotProduct_mulVec_eq_sum, dotProduct_mulVec_eq_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ i j, b i * G i j * b j - b i * F i j * b j ≤
          ε * ((b i * b i + b j * b j) / 2) := by
        intro i j
        have h2 := hG i j
        have h3 : b i * G i j * b j - b i * F i j * b j = (G i j - F i j) * (b i * b j) := by
          ring
        rw [h3]
        calc (G i j - F i j) * (b i * b j) ≤ |(G i j - F i j) * (b i * b j)| := le_abs_self _
          _ = |G i j - F i j| * |b i * b j| := abs_mul _ _
          _ ≤ ε * |b i * b j| := mul_le_mul_of_nonneg_right h2.le (abs_nonneg _)
          _ ≤ ε * ((b i * b i + b j * b j) / 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hε0.le
              rw [abs_le]
              constructor <;> nlinarith [sq_nonneg (b i - b j), sq_nonneg (b i + b j)]
      calc ∑ i, (∑ j, b i * G i j * b j - ∑ j, b i * F i j * b j)
          = ∑ i, ∑ j, (b i * G i j * b j - b i * F i j * b j) := by
            simp only [Finset.sum_sub_distrib]
        _ ≤ ∑ i, ∑ j, ε * ((b i * b i + b j * b j) / 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = ε * N * (b ⬝ᵥ b) := by
            simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dotProduct, hN]
            have e : ∑ x, b x * ((Fintype.card n : ℝ) * b x) =
                (Fintype.card n : ℝ) * ∑ x, b x * b x := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ => by ring
            rw [e]
            ring
    have h4 := hF b
    nlinarith
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (((continuous_id.matrix_elem i j).sub continuous_const).abs) continuous_const
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq, sub_self, abs_zero]
    exact fun _ _ => hε0

/-- **The minimax step.** Let `c > 0` and let `𝒦` be a nonempty convex set of symmetric
matrices such that every positive semidefinite `Q` of trace one has some `K ∈ 𝒦` with
`tr[Q K] < c`. Then some `K ∈ 𝒦` satisfies `b^T K b ≤ (c - δ) ‖b‖²` for some `δ > 0` and all
`b`. -/
theorem exists_mem_quadForm_le {c : ℝ} (hc : 0 < c) {𝒦 : Set (Matrix n n ℝ)}
    (hconv : Convex ℝ 𝒦) (hne : 𝒦.Nonempty) (hsymm : ∀ K ∈ 𝒦, Kᵀ = K)
    (hcover : ∀ Q : Matrix n n ℝ, Q.PosSemidef → Q.trace = 1 → ∃ K ∈ 𝒦, (Q * K).trace < c) :
    ∃ K ∈ 𝒦, ∃ δ > 0, ∀ b : n → ℝ, b ⬝ᵥ K *ᵥ b ≤ (c - δ) * (b ⬝ᵥ b) := by
  by_contra hno
  have hdisj : Disjoint (strictBelow n c) 𝒦 := by
    rw [Set.disjoint_left]
    rintro K ⟨δ, hδ, hK⟩ hK𝒦
    exact hno ⟨K, hK𝒦, δ, hδ, hK⟩
  obtain ⟨f, u, hfO, hfK⟩ :=
    geometric_hahn_banach_open (convex_strictBelow c) (isOpen_strictBelow c) hconv hdisj
  -- the matrix of the functional, symmetrized
  set H : Matrix n n ℝ := Matrix.of fun i j => (f (Matrix.single i j 1) +
    f (Matrix.single j i 1)) / 2 with hH
  have hf : ∀ F : Matrix n n ℝ, f F = ∑ i, ∑ j, F i j * f (Matrix.single i j 1) := by
    intro F
    conv_lhs => rw [matrix_eq_sum_single F]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : Matrix.single i j (F i j) = F i j • Matrix.single i j (1 : ℝ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
  have hfs : ∀ F : Matrix n n ℝ, Fᵀ = F → f F = (H * F).trace := by
    intro F hFt
    have hFs : ∀ i j, F j i = F i j := fun i j => by
      have := congrFun (congrFun hFt i) j
      simpa using this
    have h1 : ∑ i, ∑ j, F i j * f (Matrix.single j i 1) = f F := by
      rw [hf F, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hFs]
    have h2 : (H * F).trace = (∑ i, ∑ j, F i j * f (Matrix.single i j 1) +
        ∑ i, ∑ j, F i j * f (Matrix.single j i 1)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hH, Matrix.of_apply, hFs i j]
      ring
    rw [h2, h1, ← hf F]
    ring
  have hzero : (0 : Matrix n n ℝ) ∈ strictBelow n c :=
    ⟨c / 2, by positivity, fun b => by
      rw [zero_mulVec, dotProduct_zero]
      exact mul_nonneg (by linarith) (dotProduct_self_nonneg' b)⟩
  have hu : 0 < u := by simpa using hfO 0 hzero
  -- `H` is positive semidefinite
  have hHherm : H.IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, star_trivial, hH, Matrix.of_apply]
    ring
  have hquad : ∀ a : n → ℝ, a ⬝ᵥ H *ᵥ a = f (vecMulVec a a) := by
    intro a
    rw [hfs _ (transpose_vecMulVec a a), mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have hHpsd : H.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hHherm fun a => ?_
    rw [star_trivial, hquad]
    by_contra hneg
    rw [not_le] at hneg
    have ht : 0 < u / (-f (vecMulVec a a)) := div_pos hu (by linarith)
    have hmem : (-(u / (-f (vecMulVec a a)))) • vecMulVec a a ∈ strictBelow n c :=
      ⟨c / 2, by positivity, fun b => by
        rw [smul_mulVec, dotProduct_smul, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, dotProduct_comm b a]
        have h1 : 0 ≤ (c - c / 2) * (b ⬝ᵥ b) :=
          mul_nonneg (by linarith) (dotProduct_self_nonneg' b)
        nlinarith [mul_nonneg ht.le (mul_self_nonneg (a ⬝ᵥ b))]⟩
    have h2 := hfO _ hmem
    rw [map_smul, smul_eq_mul] at h2
    have h3 : -(u / (-f (vecMulVec a a))) * f (vecMulVec a a) = u := by
      rw [div_neg, neg_neg, div_mul_cancel₀ _ hneg.ne]
    linarith
  have htr0 : 0 ≤ H.trace := hHpsd.trace_nonneg
  have hf1 : f 1 = H.trace := by rw [hfs 1 transpose_one, Matrix.mul_one]
  -- `c tr H ≤ u`
  have hcu : c * H.trace ≤ u := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ : ℝ := min (c / 2) (ε / (H.trace + 1)) with hδ
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    have hδc : δ < c := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hmem : (c - δ) • (1 : Matrix n n ℝ) ∈ strictBelow n c :=
      ⟨δ, hδ0, fun b => by rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]⟩
    have h2 := hfO _ hmem
    rw [map_smul, smul_eq_mul, hf1] at h2
    have h3 : δ * H.trace ≤ ε := by
      have h4 : δ ≤ ε / (H.trace + 1) := min_le_right _ _
      have h5 : δ * (H.trace + 1) ≤ ε := by
        rwa [le_div_iff₀ (by linarith)] at h4
      nlinarith
    nlinarith
  obtain ⟨K₁, hK₁⟩ := hne
  have htr : 0 < H.trace := by
    refine lt_of_le_of_ne htr0 fun h0 => ?_
    have hH0 : H = 0 := hHpsd.trace_eq_zero_iff.1 h0.symm
    have h1 := hfK K₁ hK₁
    rw [hfs K₁ (hsymm K₁ hK₁), hH0, Matrix.zero_mul, trace_zero] at h1
    linarith
  obtain ⟨K, hK, hQK⟩ := hcover ((H.trace)⁻¹ • H) (hHpsd.smul (inv_nonneg.2 htr0))
    (by rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.ne'])
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, inv_mul_lt_iff₀ htr] at hQK
  have h1 := hfK K hK
  rw [hfs K (hsymm K hK)] at h1
  nlinarith

end CommunicationComplexity.CubeRootRank
