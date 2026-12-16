import CommunicationComplexity.Bounds.SubpolyRank.Local.Pins

/-!
# The estimate at one level (l.1259–1273)

`levelStep : LevelStep`, that is `TraceIneq → LevelBound`: the trace inequality (6.5) gives the
estimate of Luo's §6.3 at one level,
`max(f_a - r/Λ, 0)³ ≤ f_a f_b E_π tr(B_i P_x)` (*A Subpolynomial Bound for the Log-Rank
Problem*, Hexagon 2612.02635v1, l.1259–1273; the referee's findings 6.6d and 6.6e).

## Setting

`B_i = bmat a z S U i = (J_{i,a} U)^T (J_{i,a} U)` with Luo's `J_{i,a} = jmap a z S i`,
`f_a = ∑_i p_i tr B_i` and `f_b` the same at the scale `b < a`, `P_x` the spectral projection of
`B_x` for the eigenvalues at least `1/Λ`, and `π = coupling p c z` with `c = ab/(a-b)/2`: Luo's
coupling at the scale `q = ab/(a-b)` of (6.4), since Luo's `g_q` is the library's
`gaussKernel (q/2)`.

## Proof

Operators on `|P|` copies of `ℝ^κ` are matrices indexed by `κ × P` (the library's `blk`, `bdiag`,
`bkron` of `ProjectionOverlap.lean`). Put `C_i = P_i B_i`, `B = diag_i C_i` (the paper's `PB`),
`H = K ⊗ 1` for the kernel `K = couplingKernel p c z` and `Π = diag_i P_i`, and apply
`TraceIneq` to `B`, `H`, `Π`:

* `C_i` is positive semidefinite, `P_i C_i = C_i`, `C_i ⪯ B_i` and
  `tr B_i - tr C_i ≤ r/Λ` (`specProj_cut`, in an eigenbasis of `B_i`);
* `tr(BH) = ∑_i K_ii tr C_i = ∑_i p_i tr C_i ≥ f_a - r/Λ`;
* the block `(i, x)` of `BH` is `K_ix P_i B_i`, which the transport identity (6.4)
  (`smul_interp_mul_eq_factor` at the library's scales `a/2 > b/2`) factors as
  `(√p_i P_i (J_{i,a} U)^T A_i) (√p_x V_x J_{x,b} U)` with `A_i A_i^T = 1` and `V_x^T V_x = 1`,
  so `‖BH‖_*² ≤ f_a f_b` (`nuclearNorm_mul_sq_le`: `‖F G‖_* ≤ ‖F‖_HS ‖G‖_HS`);
* `√H = √K ⊗ 1` (`sqrt_bkron`), so `tr(B √H Π √H) = ∑_{i,x} π_{ix} tr(C_i P_x)`, and
  `tr(C_i P_x) ≤ tr(B_i P_x)` because `C_i ⪯ B_i`.

## Differences from the paper

The paper's cut `n^{-40}` is any `1/Λ > 0`, and its loss `r n^{-40} ≤ n^{-39}` is `r/Λ`. The
points `z` are any distinct points of a Euclidean space, `S` and `U` any matrices, and `p` any
probability law; `0 < b < a` replaces the paper's `a > b ≥ 1`.
-/

namespace CommunicationComplexity.SubpolyRank.Local.Level

open Matrix CubeRootRank
open scoped InnerProductSpace MatrixOrder

/-! ### Spectral cuts -/

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The spectral cut.** For `M ⪰ 0`, `c ≥ 0` and the spectral projection `P` of `M` for the
eigenvalues at least `c`: `P M ⪰ 0`, `M - P M ⪰ 0`, `P (P M) = P M` and
`tr M - tr(P M) ≤ |n| c`. -/
theorem specProj_cut {M : Matrix n n ℝ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (specProj M c * M).PosSemidef ∧ (M - specProj M c * M).PosSemidef ∧
      specProj M c * (specProj M c * M) = specProj M c * M ∧
      M.trace - (specProj M c * M).trace ≤ Fintype.card n * c := by
  have hPP := specProj_mul_self hM c
  obtain ⟨O, d, hO1, -, hd, hMd, hP⟩ := exists_specProj_frame hM
  have e : specProj M c * M =
      O * diagonal (fun k => (if c ≤ d k then (1 : ℝ) else 0) * d k) * Oᵀ := by
    rw [hP c, hMd, conjDiag_mul hO1]
  refine ⟨?_, ?_, by rw [← Matrix.mul_assoc, hPP], ?_⟩
  · rw [e]
    refine conjDiag_posSemidef O fun k => ?_
    split_ifs <;> simp [hd k]
  · rw [e, hMd, conjDiag_sub]
    refine conjDiag_posSemidef O fun k => ?_
    split_ifs <;> simp [hd k]
  · rw [e, hMd, trace_conjDiag hO1, trace_conjDiag hO1, ← Finset.sum_sub_distrib]
    calc ∑ k, (d k - (if c ≤ d k then (1 : ℝ) else 0) * d k) ≤ ∑ _k : n, c := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs with h
          · linarith
          · linarith [not_le.1 h]
      _ = Fintype.card n * c := by simp

end Spectral

/-! ### Block matrices -/

section Block

variable {I m : Type*} [Fintype I] [DecidableEq I] [Fintype m] [DecidableEq m]

omit [DecidableEq I] [DecidableEq m] in
/-- The trace of a block matrix is the sum of the traces of its diagonal blocks. -/
theorem trace_blk (F : I → I → Matrix m m ℝ) : (blk F).trace = ∑ i, (F i i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, blk_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- `R = (√R)^T √R` for `R ⪰ 0`. -/
theorem sqrt_transpose_mul_sqrt {R : Matrix m m ℝ} (hR : R.PosSemidef) :
    (CFC.sqrt R)ᵀ * CFC.sqrt R = R := by
  have ht : (CFC.sqrt R)ᵀ = CFC.sqrt R := by
    have := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg R)).1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  rw [ht, CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.2 hR)]

/-- A block diagonal matrix with positive semidefinite blocks is positive semidefinite. -/
theorem bdiag_posSemidef {C : I → Matrix m m ℝ} (hC : ∀ i, (C i).PosSemidef) :
    (bdiag C).PosSemidef := by
  have e : bdiag C = (bdiag fun i => CFC.sqrt (C i))ᴴ * bdiag fun i => CFC.sqrt (C i) := by
    rw [conjTranspose_eq_transpose_of_trivial, bdiag_transpose, bdiag_mul_bdiag]
    simp only [sqrt_transpose_mul_sqrt (hC _)]
  rw [e]
  exact posSemidef_conjTranspose_mul_self _

/-- `R ⊗ 1` is positive semidefinite for `R ⪰ 0`. -/
theorem bkron_posSemidef {R : Matrix I I ℝ} (hR : R.PosSemidef) :
    (bkron R : Matrix (m × I) (m × I) ℝ).PosSemidef := by
  have e : (bkron R : Matrix (m × I) (m × I) ℝ) =
      (bkron (CFC.sqrt R) : Matrix (m × I) (m × I) ℝ)ᴴ * bkron (CFC.sqrt R) := by
    rw [conjTranspose_eq_transpose_of_trivial, bkron_transpose, bkron_mul,
      sqrt_transpose_mul_sqrt hR]
  rw [e]
  exact posSemidef_conjTranspose_mul_self _

/-- `√(R ⊗ 1) = √R ⊗ 1` for `R ⪰ 0`. -/
theorem sqrt_bkron {R : Matrix I I ℝ} (hR : R.PosSemidef) :
    CFC.sqrt (bkron R : Matrix (m × I) (m × I) ℝ) = bkron (CFC.sqrt R) := by
  refine CFC.sqrt_unique ?_ ?_
  · rw [bkron_mul, CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.2 hR)]
  · exact Matrix.nonneg_iff_posSemidef.2
      (bkron_posSemidef (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg R)))

end Block

/-! ### The nuclear norm of a product -/

section Nuclear

variable {I k n : Type*} [Fintype I] [DecidableEq I] [Fintype k] [Fintype n] [DecidableEq n]

/-- **The nuclear-norm product inequality**, `‖F G‖_*² ≤ ‖F‖_HS² ‖G‖_HS²`, from the polar factor
(`exists_polar`) and its dual form `trace_transpose_mul_mul_sq_le`. -/
theorem nuclearNorm_mul_sq_le (F : Matrix I k ℝ) (G : Matrix k n ℝ) :
    nuclearNorm (F * G) ^ 2 ≤ frob F * frob G := by
  obtain ⟨R, M, -, hBR, -, htr, -, hc2⟩ := exists_polar (F * G)
  have hRR : R * Rᵀ ≤ 1 := by
    rw [Matrix.le_iff]
    have hH : ((1 : Matrix I I ℝ) - R * Rᵀ).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub,
        transpose_one, transpose_mul, transpose_transpose]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun g => ?_
    rw [star_trivial, sub_mulVec, dotProduct_sub, one_mulVec, ← mulVec_mulVec, dotProduct_mulVec g,
      mulVec_transpose]
    linarith [hc2 g]
  have e : nuclearNorm (F * G) = (Rᵀ * (F * G)).trace := by
    rw [← htr, ← hBR, ← Matrix.trace_transpose, transpose_mul, transpose_transpose]
  rw [e]
  exact trace_transpose_mul_mul_sq_le hRR F G

omit [Fintype I] [DecidableEq I] [Fintype k] [DecidableEq n] in
/-- Multiplying on the left by an orthogonal projection does not increase `‖·‖_HS`. -/
theorem frob_proj_mul_le [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ} (hQt : Qᵀ = Q)
    (hQ : Q * Q = Q) (A : Matrix I n ℝ) : frob (Q * A) ≤ frob A := by
  rw [← frob_transpose, transpose_mul, hQt, ← frob_transpose A]
  exact frob_mul_proj_le _ hQt hQ

end Nuclear

/-! ### The level bound -/

section Main

variable {P : Type} [Fintype P] [DecidableEq P] {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
  [DecidableEq κ]

omit [DecidableEq κ] in
theorem bmat_posSemidef (a : ℝ) (z : P → EuclideanSpace ℝ ι) (S : Matrix P κ ℝ)
    (U : Matrix κ κ ℝ) (i : P) : (bmat a z S U i).PosSemidef := by
  have := posSemidef_conjTranspose_mul_self (jmap a z S i * U)
  rwa [conjTranspose_eq_transpose_of_trivial] at this

omit [Fintype P] [DecidableEq P] [DecidableEq κ] in
theorem couplingKernel_self {p : P → ℝ} (hp : ∀ i, 0 ≤ p i) (c : ℝ) (z : P → EuclideanSpace ℝ ι)
    (i : P) : couplingKernel p c z i i = p i := by
  simp [couplingKernel, gaussKernel_self, Real.mul_self_sqrt (hp i)]

/-- **The estimate at one level** (l.1259–1273), from the trace inequality (6.5). -/
theorem level_bound (hTI : TraceIneq) {z : P → EuclideanSpace ℝ ι} (hz : Function.Injective z)
    (S : Matrix P κ ℝ) (U : Matrix κ κ ℝ) {p : P → ℝ} (hp : IsLaw p) {a b Λ : ℝ} (hb : 0 < b)
    (hab : b < a) (hΛ : 0 < Λ) :
    max (∑ i, p i * (bmat a z S U i).trace - Fintype.card κ / Λ) 0 ^ 3 ≤
      (∑ i, p i * (bmat a z S U i).trace) * (∑ i, p i * (bmat b z S U i).trace) *
        ∑ i, ∑ x, coupling p (a * b / (a - b) / 2) z i x *
          (bmat a z S U i * specProj (bmat a z S U x) Λ⁻¹).trace := by
  have ha : 0 < a := hb.trans hab
  have hb2 : 0 < b / 2 := by linarith
  have hab2 : b / 2 < a / 2 := by linarith
  set c := a * b / (a - b) / 2 with hc_def
  have hc' : c = a / 2 * (b / 2) / (a / 2 - b / 2) := by
    rw [hc_def]
    have : a - b ≠ 0 := (sub_pos.2 hab).ne'
    field_simp
  have hc0 : 0 ≤ c := by
    rw [hc_def]
    exact div_nonneg (div_nonneg (mul_nonneg ha.le hb.le) (sub_pos.2 hab).le) (by norm_num)
  have hΛi : 0 ≤ Λ⁻¹ := inv_nonneg.2 hΛ.le
  set Bm : P → Matrix κ κ ℝ := fun i => bmat a z S U i with hBm
  set Pm : P → Matrix κ κ ℝ := fun i => specProj (Bm i) Λ⁻¹ with hPm
  set Cm : P → Matrix κ κ ℝ := fun i => Pm i * Bm i with hCm
  have hB : ∀ i, (Bm i).PosSemidef := fun i => bmat_posSemidef a z S U i
  have hcut := fun i => specProj_cut (hB i) hΛi
  have hC1 : ∀ i, (Cm i).PosSemidef := fun i => (hcut i).1
  have hC2 : ∀ i, (Bm i - Cm i).PosSemidef := fun i => (hcut i).2.1
  have hC3 : ∀ i, Pm i * Cm i = Cm i := fun i => (hcut i).2.2.1
  have hC4 : ∀ i, (Bm i).trace - (Cm i).trace ≤ Fintype.card κ * Λ⁻¹ := fun i => (hcut i).2.2.2
  have hPt : ∀ i, (Pm i)ᵀ = Pm i := fun i => specProj_transpose (hB i) _
  have hPP : ∀ i, Pm i * Pm i = Pm i := fun i => specProj_mul_self (hB i) _
  have hPpsd : ∀ i, (Pm i).PosSemidef := fun i => proj_posSemidef (hPt i) (hPP i)
  set K := couplingKernel p c z with hK_def
  have hK : K.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (couplingKernel_nonneg p hc0 z)
  set R := CFC.sqrt K with hR_def
  have hRs : ∀ i x, R x i = R i x := fun i x =>
    congrFun (congrFun (sqrt_couplingKernel_transpose p c z) i) x
  -- the matrices of the trace inequality
  set Bb : Matrix (κ × P) (κ × P) ℝ := bdiag Cm with hBb
  set H : Matrix (κ × P) (κ × P) ℝ := bkron K with hH
  set Pb : Matrix (κ × P) (κ × P) ℝ := bdiag Pm with hPb
  have key := hTI Bb H Pb (bdiag_posSemidef hC1) (bkron_posSemidef hK)
    (by rw [hPb, bdiag_transpose]; simp only [hPt])
    (by rw [hPb, bdiag_mul_bdiag]; simp only [hPP])
    (by rw [hPb, hBb, bdiag_mul_bdiag]; simp only [hC3])
  -- the blocks of `BH`
  have hBH : Bb * H = blk fun i x => K i x • Cm i := by
    have h := bdiag_mul_bkron_mul_bdiag Cm (fun _ => (1 : Matrix κ κ ℝ)) K
    rw [bdiag_one, Matrix.mul_one] at h
    rw [hBb, hH, h]
    simp only [Matrix.mul_one]
  -- the left side
  set fa := ∑ i, p i * (Bm i).trace with hfa
  set fb := ∑ i, p i * (bmat b z S U i).trace with hfb
  set s := ∑ i, p i * (Cm i).trace with hs
  have htr : (Bb * H).trace = s := by
    rw [hBH, trace_blk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, hK_def, couplingKernel_self hp.1]
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) (hC1 i).trace_nonneg
  have hsf : fa - Fintype.card κ / Λ ≤ s := by
    have h1 : ∀ i, p i * (Bm i).trace - p i * (Fintype.card κ * Λ⁻¹) ≤ p i * (Cm i).trace :=
      fun i => by nlinarith [hC4 i, hp.1 i]
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul] at h2
    rw [div_eq_mul_inv]
    exact h2
  -- the nuclear norm
  have hnuc : nuclearNorm (Bb * H) ^ 2 ≤ fa * fb := by
    set A : P → Matrix P (P × ((P × P) ⊕ P)) ℝ := fun i => factorA (a / 2) (b / 2) z i
    set V : P → Matrix (P × ((P × P) ⊕ P)) P ℝ := fun x => factorV (a / 2) (b / 2) z x
    set F : P → Matrix κ (P × ((P × P) ⊕ P)) ℝ := fun i =>
      Real.sqrt (p i) • (Pm i * (jmap a z S i * U)ᵀ * A i) with hF
    set G : P → Matrix (P × ((P × P) ⊕ P)) κ ℝ := fun x =>
      Real.sqrt (p x) • (V x * (jmap b z S x * U)) with hG
    have hfac : Bb * H = blk (fun i (_ : Unit) => F i) * blk (fun (_ : Unit) x => G x) := by
      rw [hBH, blk_mul]
      refine congrArg blk ?_
      funext i x
      rw [Finset.univ_unique, Finset.sum_singleton]
      have hf := smul_interp_mul_eq_factor hb2 hab2 hz S U i x
      rw [← hc'] at hf
      calc K i x • Cm i
          = (Real.sqrt (p i) * Real.sqrt (p x)) •
              (Pm i * (jmap a z S i * U)ᵀ * (gaussKernel c (z i) (z x) • (jmap a z S i * U))) := by
            simp only [hK_def, couplingKernel, of_apply, hCm, hBm, bmat, Matrix.mul_smul, smul_smul,
              Matrix.mul_assoc]
        _ = F i * G x := by
            rw [jmap_def, hf]
            simp only [hF, hG, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
            rw [mul_comm (Real.sqrt (p x))]
            rfl
    have hFf : ∑ i, frob (F i) ≤ fa := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hF, frob_smul, Real.sq_sqrt (hp.1 i),
        frob_mul_of_mul_transpose _ (factorA_mul_transpose_self hb2 hab2 hz i)]
      refine mul_le_mul_of_nonneg_left ?_ (hp.1 i)
      refine (frob_proj_mul_le (hPt i) (hPP i) _).trans (le_of_eq ?_)
      rw [frob_transpose, frob_eq_trace_transpose_mul]
      rfl
    have hGf : ∑ x, frob (G x) = fb := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hG, frob_smul, Real.sq_sqrt (hp.1 x),
        frob_mul_of_transpose_mul _ (factorV_transpose_mul_self hab2 z x),
        frob_eq_trace_transpose_mul]
      rfl
    have h1 := nuclearNorm_mul_sq_le (blk (fun i (_ : Unit) => F i)) (blk (fun (_ : Unit) x => G x))
    rw [← hfac, frob_blk, frob_blk] at h1
    simp only [Finset.univ_unique, Finset.sum_singleton] at h1
    refine h1.trans (mul_le_mul hFf hGf.le (Finset.sum_nonneg fun _ _ => frob_nonneg _) ?_)
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) (hB i).trace_nonneg
  -- the right side
  set T := ∑ i, ∑ x, coupling p c z i x * (Cm i * Pm x).trace with hT
  have hright : (Bb * CFC.sqrt H * Pb * CFC.sqrt H).trace = T := by
    rw [hH, sqrt_bkron hK, ← hR_def, hBb, hPb, bdiag_mul_bkron_mul_bdiag, bkron, blk_mul,
      trace_blk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.trace_smul,
      smul_eq_mul, hRs i x, coupling, ← hR_def, sq]
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ =>
    mul_nonneg (coupling_nonneg _ _ _ _ _)
      (trace_mul_nonneg_of_posSemidef (hC1 i) (hPpsd x))
  have hTT : T ≤ ∑ i, ∑ x, coupling p c z i x * (Bm i * Pm x).trace := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (coupling_nonneg _ _ _ _ _)
    have := trace_mul_nonneg_of_posSemidef (hC2 i) (hPpsd x)
    rw [Matrix.sub_mul, Matrix.trace_sub] at this
    linarith
  rw [htr, hright] at key
  have hfa0 : 0 ≤ fa := Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) (hB i).trace_nonneg
  have hfb0 : 0 ≤ fb := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hp.1 i) (bmat_posSemidef b z S U i).trace_nonneg
  calc max (fa - Fintype.card κ / Λ) 0 ^ 3 ≤ s ^ 3 :=
        pow_le_pow_left₀ (le_max_right _ _) (max_le hsf hs0) 3
    _ ≤ nuclearNorm (Bb * H) ^ 2 * T := key
    _ ≤ fa * fb * T := mul_le_mul_of_nonneg_right hnuc hT0
    _ ≤ fa * fb * ∑ i, ∑ x, coupling p c z i x * (Bm i * Pm x).trace :=
        mul_le_mul_of_nonneg_left hTT (mul_nonneg hfa0 hfb0)

end Main

end CommunicationComplexity.SubpolyRank.Local.Level

namespace CommunicationComplexity.SubpolyRank.Local

/-- **The estimate at one level** (l.1259–1273): `TraceIneq → LevelBound`. -/
theorem levelStep : LevelStep := by
  intro hTI P _ _ ι _ κ _ _ z hz S U p hp a b Λ hb hab hΛ
  exact Level.level_bound hTI hz S U hp hb hab hΛ

end CommunicationComplexity.SubpolyRank.Local
