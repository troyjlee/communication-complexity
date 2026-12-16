import CommunicationComplexity.Bounds.SubpolyRank.Local.Pins

/-!
# The commutator bound in the cluster bound (6.3)

`commutatorBound : CommutatorBound`. Luo, *A Subpolynomial Bound for the Log-Rank Problem*
(Hexagon 2612.02635v1), l.1179–1190, inside the proof of (6.3): for weights `p ≥ 0` on `Y`,
points `w_y ∈ ℝ^ι`, `L > 0` and `f` with `f_y - f_{y'} = ⟨X, (w_y - w_{y'})^{⊗d}⟩`, the coupling
`π` of the kernel `K_{yy'} = √(p_y p_{y'}) exp(-‖w_y - w_{y'}‖²/(2L))` has
`E_π (f_y - f_{y'})² ≤ d! L^d ‖X‖² ∑ p`. This is the referee's findings 6.3d and 6.3e.

## Proof

The proof is the referee's Gram-only variant of the paper's argument, in two steps.

* `vecMulVec_col_le` (the Gram form of the paper's `D_f K - K D_f = C E` with
  `‖E e_{y'}‖² ≤ p_{y'} d! L^d ‖X‖²`, l.1179–1186): column `y'` of `D_f K - K D_f` is
  `g_y = (f_y - f_{y'}) K_{yy'}`, and `g gᵀ ⪯ p_{y'} d! L^d ‖X‖² K`. In coordinates centred at
  `w_{y'}` (`u_y = w_y - w_{y'}`) the Gram matrix of the Gaussian features is a rank-one factor
  times `exp_ent(⟨u_y, u_{y''}⟩/L)` (`gaussGram_eq_hadamard`); its degree-`d` term
  `L^{-d}/d! ⟨u_y, u_{y''}⟩^d` is below the whole series (`smul_hpow_le_expEnt`) and is the Gram
  matrix of the tensors `u_y^{⊗d}/√(d! L^d)` (`inner_tpow`), and Cauchy–Schwarz against `X`
  (`vecMulVec_inner_le_gram`) gives the bound.
* `frob_comm_le` (l.1186–1190): if `C ⪰ 0` and every column `g_j` of `D_f C² - C² D_f` has
  `g_j g_jᵀ ⪯ κ_j C²`, then `‖D_f C - C D_f‖_HS² ≤ ∑_j κ_j`. In an orthonormal eigenbasis `O` of
  `C` (eigenvalues `λ ≥ 0`), with `G = Oᵀ D_f O`, the two commutators have the entries
  `G_{ab}(λ_b - λ_a)` and `G_{ab}(λ_b² - λ_a²)`. The hypothesis, tested on `O b`, gives
  `∑_{λ_a > 0} ((Oᵀ g_j)_a / λ_a)² ≤ κ_j` and `(Oᵀ g_j)_a = 0` when `λ_a = 0`; so each entry of
  `D_f C - C D_f` in the eigenbasis is in absolute value at most `1/λ_a` times the entry of
  `D_f C² - C² D_f` (the paper's factor `λ_a/(λ_a + λ_b)` relative to `E`, with the case
  `λ_a = 0 < λ_b` that the referee noted the paper does not mention: the entry is `0`), and
  orthogonal invariance of `‖·‖_HS` (`frob_mul_of_mul_transpose`) sums the columns.

Since `π_{yy'} = C_{yy'}²` for `C = K^{1/2}`, `E_π (f_y - f_{y'})² = ‖D_f C - C D_f‖_HS²`.
-/

namespace CommunicationComplexity.SubpolyRank.Local

open Matrix CubeRootRank
open scoped InnerProductSpace MatrixOrder

universe w

namespace Cluster

/-! ### The commutator with a square root -/

section Commutator

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
/-- Conjugation by `O` with `O Oᵀ = 1` is multiplicative. -/
theorem conj_mul {O : Matrix n n ℝ} [Fintype n] (hO2 : O * Oᵀ = 1) (A B : Matrix n n ℝ) :
    Oᵀ * (A * B) * O = Oᵀ * A * O * (Oᵀ * B * O) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc O Oᵀ (B * O), hO2, Matrix.one_mul]

/-- **The commutator bound, Gram form** (l.1186–1190; the referee's 6.3e). For `C ⪰ 0`, if every
column `g_j = ((f_i - f_j) (C²)_{ij})_i` of `D_f C² - C² D_f` has `g_j g_jᵀ ⪯ κ_j C²` with
`κ_j ≥ 0`, then `∑_{ij} C_{ij}² (f_i - f_j)² = ‖D_f C - C D_f‖_HS² ≤ ∑_j κ_j`. -/
theorem frob_comm_le {C : Matrix n n ℝ} (hC : C.PosSemidef) (f κ : n → ℝ)
    (hκ : ∀ j, 0 ≤ κ j)
    (h : ∀ j, vecMulVec (fun i => (f i - f j) * (C * C) i j)
      (fun i => (f i - f j) * (C * C) i j) ≤ κ j • (C * C)) :
    ∑ i, ∑ j, C i j ^ 2 * (f i - f j) ^ 2 ≤ ∑ j, κ j := by
  obtain ⟨O, l, hO1, hO2, hl, hCeq, -⟩ := exists_specProj_frame hC
  set D : Matrix n n ℝ := diagonal f with hD
  set K := C * C with hK
  set N := D * K - K * D with hN
  set Q := D * C - C * D with hQ
  set G := Oᵀ * D * O with hG
  have hNij : ∀ i j, N i j = (f i - f j) * K i j := fun i j => by
    rw [hN, Matrix.sub_apply, hD, diagonal_mul, mul_diagonal]
    ring
  have hQij : ∀ i j, Q i j = (f i - f j) * C i j := fun i j => by
    rw [hQ, Matrix.sub_apply, hD, diagonal_mul, mul_diagonal]
    ring
  -- the eigenbasis
  have hOCO : Oᵀ * C * O = diagonal l := by
    rw [hCeq]
    simp only [Matrix.mul_assoc]
    rw [hO1, Matrix.mul_one, ← Matrix.mul_assoc, hO1, Matrix.one_mul]
  have hOKO : Oᵀ * K * O = diagonal (fun a => l a * l a) := by
    rw [hK, conj_mul hO2, hOCO, diagonal_mul_diagonal]
  have hQ' : ∀ a b, (Oᵀ * Q * O) a b = G a b * l b - l a * G a b := fun a b => by
    rw [hQ, Matrix.mul_sub, Matrix.sub_mul, conj_mul hO2 D C, conj_mul hO2 C D, hOCO, ← hG,
      Matrix.sub_apply, mul_diagonal, diagonal_mul]
  have hN' : ∀ a b, (Oᵀ * N * O) a b = G a b * (l b * l b) - l a * l a * G a b := fun a b => by
    rw [hN, Matrix.mul_sub, Matrix.sub_mul, conj_mul hO2 D K, conj_mul hO2 K D, hOKO, ← hG,
      Matrix.sub_apply, mul_diagonal, diagonal_mul]
  -- the columns of `N` in the eigenbasis
  set M := Oᵀ * N with hM
  have hcol : ∀ j (b : n → ℝ), (∑ a, b a * M a j) ^ 2 ≤ κ j * ∑ a, l a * l a * b a ^ 2 := by
    intro j b
    have h1 := dotProduct_mulVec_le_of_le (h j) (O *ᵥ b)
    rw [dotProduct_vecMulVec_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
    have e1 : (O *ᵥ b) ⬝ᵥ (fun i => (f i - f j) * K i j) = ∑ a, b a * M a j := by
      simp only [dotProduct, mulVec, hM, mul_apply, transpose_apply, ← hNij, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
    have hKeq : K = O * diagonal (fun a => l a * l a) * Oᵀ := by
      rw [hK, hCeq, conjDiag_mul hO1]
    have e2 : (O *ᵥ b) ⬝ᵥ (K *ᵥ (O *ᵥ b)) = ∑ a, l a * l a * b a ^ 2 := by
      rw [hKeq, dotProduct_conj_diagonal_mulVec, mulVec_mulVec, hO1, one_mulVec]
    rwa [e1, e2] at h1
  have hzero : ∀ a, l a = 0 → ∀ j, M a j = 0 := by
    intro a ha j
    have h1 := hcol j (Pi.single a 1)
    have e1 : ∑ a', (Pi.single a (1 : ℝ) : n → ℝ) a' * M a' j = M a j := by
      simp [Pi.single_apply]
    have e2 : ∑ a', l a' * l a' * (Pi.single a (1 : ℝ) : n → ℝ) a' ^ 2 = l a * l a := by
      simp [Pi.single_apply]
    rw [e1, e2, ha, mul_zero, mul_zero] at h1
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h1 (sq_nonneg _))
  have hcolsum : ∀ j, ∑ a, ((l a)⁻¹ * M a j) ^ 2 ≤ κ j := by
    intro j
    set s := ∑ a, ((l a)⁻¹ * M a j) ^ 2 with hs
    have h1 := hcol j fun a => M a j / (l a * l a)
    have e1 : ∑ a, M a j / (l a * l a) * M a j = s := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases (hl a).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · field_simp
    have e2 : ∑ a, l a * l a * (M a j / (l a * l a)) ^ 2 = s := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases (hl a).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · field_simp
    rw [e1, e2] at h1
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun a _ => sq_nonneg _
    nlinarith [hκ j]
  -- each entry of the rotated commutator is below the scaled entry of `N`
  have hentry : ∀ a b, (Oᵀ * Q * O) a b ^ 2 ≤ ((l a)⁻¹ * (M * O) a b) ^ 2 := by
    intro a b
    rcases (hl a).eq_or_lt with h0 | h0
    · have hNz : (M * O) a b = 0 := by
        rw [mul_apply]
        exact Finset.sum_eq_zero fun j _ => by rw [hzero a h0.symm j, zero_mul]
      rw [hN', ← h0] at hNz
      rw [hQ', ← h0]
      have h2 : (G a b * l b - 0 * G a b) ^ 2 = G a b * (G a b * (l b * l b) - 0 * 0 * G a b) := by
        ring
      rw [h2, hNz, mul_zero]
      exact sq_nonneg _
    · rw [hQ', hN']
      have e : ((l a)⁻¹ * (G a b * (l b * l b) - l a * l a * G a b)) ^ 2 =
          (G a b * l b - l a * G a b) ^ 2 * ((l b + l a) / l a) ^ 2 := by
        field_simp
        ring
      rw [e]
      have h1 : 1 ≤ (l b + l a) / l a := by
        rw [le_div_iff₀ h0]
        linarith [hl b]
      exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h1)
  -- assemble
  have hfQ : ∑ i, ∑ j, C i j ^ 2 * (f i - f j) ^ 2 = frob Q := by
    simp only [frob, hQij]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hO1' : (Oᵀ)ᵀ * Oᵀ = 1 := by rw [transpose_transpose, hO2]
  have hfQ' : frob Q = frob (Oᵀ * Q * O) := by
    rw [frob_mul_of_mul_transpose _ hO2, frob_mul_of_transpose_mul _ hO1']
  have hfN : frob (diagonal (fun a => (l a)⁻¹) * (M * O)) =
      ∑ j, ∑ a, ((l a)⁻¹ * M a j) ^ 2 := by
    rw [← Matrix.mul_assoc, frob_mul_of_mul_transpose _ hO2, frob, Finset.sum_comm]
    simp only [diagonal_mul]
  rw [hfQ, hfQ']
  calc frob (Oᵀ * Q * O) ≤ frob (diagonal (fun a => (l a)⁻¹) * (M * O)) := by
        simp only [frob, diagonal_mul]
        exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hentry a b
    _ = ∑ j, ∑ a, ((l a)⁻¹ * M a j) ^ 2 := hfN
    _ ≤ ∑ j, κ j := Finset.sum_le_sum fun j _ => hcolsum j

end Commutator

/-! ### The columns of `D_f K - K D_f` -/

section Columns

variable {Y : Type*} [Fintype Y] {ι : Type*} [Fintype ι]

/-- **The column bound** (l.1179–1186; the referee's 6.3d). If
`f_y - f_{y'} = ⟨X, (w_y - w_{y'})^{⊗d}⟩` for all `y, y'`, then column `j` of `D_f K - K D_f`,
`g = ((f_y - f_j) K_{yj})_y` for the kernel `K = couplingKernel p (1/(2L)) w`, satisfies
`g gᵀ ⪯ p_j d! L^d ‖X‖² K`. -/
theorem vecMulVec_col_le (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (wp : Y → EuclideanSpace ℝ ι) {L : ℝ}
    (hL : 0 < L) (d : ℕ) (X : TPow ι d) (f : Y → ℝ)
    (hf : ∀ y y', f y - f y' = ⟪X, tpow (wp y - wp y') d⟫_ℝ) (j : Y) :
    vecMulVec (fun i => (f i - f j) * couplingKernel p (1 / (2 * L)) wp i j)
        (fun i => (f i - f j) * couplingKernel p (1 / (2 * L)) wp i j) ≤
      (p j * ((d.factorial : ℝ) * L ^ d * ‖X‖ ^ 2)) • couplingKernel p (1 / (2 * L)) wp := by
  classical
  set c : ℝ := 1 / (2 * L) with hc
  have hc0 : 0 ≤ c := by positivity
  set κ' : ℝ := (d.factorial : ℝ) * L ^ d * ‖X‖ ^ 2 with hκ'
  have hκ'0 : 0 ≤ κ' := by positivity
  set u : Y → EuclideanSpace ℝ ι := fun y => wp y - wp j with hu
  set t : Y → ℝ := fun y => ⟪tpow (u y) d, X⟫_ℝ with ht
  -- degree-`d` Cauchy–Schwarz
  have h1 : vecMulVec t t ≤ ‖X‖ ^ 2 • gram ℝ (fun y => tpow (u y) d) :=
    vecMulVec_inner_le_gram _ X
  have hg : gram ℝ (fun y => tpow (u y) d) = hpow (gram ℝ u) d := by
    ext a b
    rw [gram_apply, inner_tpow, hpow_apply, gram_apply]
  have hβ : 1 / ((d.factorial : ℝ) * L ^ d) ≤ (2 * c) ^ d / (d.factorial : ℝ) := by
    have : 2 * c = 1 / L := by rw [hc]; field_simp
    rw [this, div_pow, one_pow]
    apply le_of_eq
    field_simp
  have h2 := smul_hpow_le_expEnt (gram_nonneg u) (by positivity : (0 : ℝ) ≤ 2 * c) d hβ
  have h3 : vecMulVec t t ≤ κ' • expEnt ((2 * c) • gram ℝ u) := by
    refine h1.trans ?_
    rw [hg]
    have h4 := smul_le_smul_of_le (by positivity : (0 : ℝ) ≤ (d.factorial : ℝ) * L ^ d * ‖X‖ ^ 2)
      h2
    rw [smul_smul] at h4
    have e : (d.factorial : ℝ) * L ^ d * ‖X‖ ^ 2 * (1 / ((d.factorial : ℝ) * L ^ d)) = ‖X‖ ^ 2 := by
      field_simp
    rwa [e] at h4
  have h5 := vecMulVec_le_gaussGram_of_le wp (wp j) h3
  -- multiply by the weights
  have hK : couplingKernel p c wp =
      vecMulVec (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i)) ⊙ gaussGram c wp := by
    ext a b
    simp [couplingKernel, hadamard_apply, vecMulVec_apply, gaussGram_apply]
  have h6 := hadamard_le_hadamard_left
    (vecMulVec_self_nonneg (fun i => Real.sqrt (p i))) h5
  rw [hadamard_smul, ← hK] at h6
  have h7 := smul_le_smul_of_le (hp j) h6
  rw [smul_smul] at h7
  refine le_of_eq_of_le ?_ h7
  ext a b
  simp only [vecMulVec_apply, hadamard_apply, Matrix.smul_apply, smul_eq_mul, couplingKernel,
    of_apply, hf, ht, hu, real_inner_comm X]
  have hpj := Real.mul_self_sqrt (hp j)
  generalize Real.sqrt (p j) = σ at hpj ⊢
  rw [← hpj]
  ring

end Columns

end Cluster

open Cluster in
/-- **The commutator bound** (l.1179–1190): `CommutatorBound`, for every universe of the column
type. `E_π (f_y - f_{y'})² ≤ d! L^d ‖X‖² ∑ p` when `f_y - f_{y'} = ⟨X, (w_y - w_{y'})^{⊗d}⟩`,
for the coupling `π` of the kernel `√(p_y p_{y'}) exp(-‖w_y - w_{y'}‖²/(2L))`. -/
theorem commutatorBound : CommutatorBound.{w} := by
  intro Y _ _ ι _ p hp wp L hL d X f hf
  have hc : (0 : ℝ) ≤ 1 / (2 * L) := by positivity
  set K := couplingKernel p (1 / (2 * L)) wp with hKdef
  have hK : 0 ≤ K := couplingKernel_nonneg p hc wp
  have hCpsd : (CFC.sqrt K).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg K)
  have hCC : CFC.sqrt K * CFC.sqrt K = K := CFC.sqrt_mul_sqrt_self K hK
  have hmain := frob_comm_le hCpsd f (fun j => p j * ((d.factorial : ℝ) * L ^ d * ‖X‖ ^ 2))
    (fun j => by have := hp j; positivity)
    (fun j => by rw [hCC]; exact vecMulVec_col_le p hp wp hL d X f hf j)
  refine le_of_eq_of_le ?_ (hmain.trans (le_of_eq ?_))
  · rfl
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

end CommunicationComplexity.SubpolyRank.Local
