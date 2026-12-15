import CommunicationComplexity.Bounds.CubeRootRank.SupportMin

/-!
# Bounds on the potential, and the divergence bound of Part (a)

For the frames and minimizing pairs of `SupportMin.lean` this file proves the bounds
`0 ≤ Φ(E) ≤ 8 d ℓ` of Song–Zhang's lemma "A regular marginal law on the rows or columns of a
sign matrix", and from them Part (a): the divergence `KL(λ ‖ π)` and the log-likelihood
`log(λ_i / π_i)` are `O(k log 2n)` with `k = n / V`. With this the spectral floor of
`SupportMin.lean` no longer needs a hypothesis on the divergence.

## Results

* `SupportFrame.six_mul_le_pot`: `6 d ℓ ≤ Φ(E)`, so `Φ(E) ≥ 0` when `ℓ ≥ 0`. This is the
  support-change inequality `phi_sub_phi_ge` for the empty subfamily, that is, the integrality
  bound `det(d A_E) ≥ 1`.
* `SupportFrame.pot_le_of_sign`: for sign vectors (`|u_i a| ≤ 1` on `E`) in `m` coordinates,
  `Φ(E) ≤ d log d + d log m + 6 d ℓ`. `SupportFrame.pot_le`: with `m ≤ N + 1` and
  `ℓ = log(2N + 2)` this is `Φ(E) ≤ 8 d ℓ`.
* `regPot_nonneg`, `regPot_le`: `0 ≤ V_E(λ) ≤ d log(1 + 1/ε)` when `‖z_i‖² ≤ d`.
* `IsSupportMin.klSum_le`: for a minimizing pair, a prior `π` that is a probability law with
  positive weights, `N ≥ 1`, `ε = N^{-100}`: `KL(λ ‖ π) ≤ 117 (N + 1) log(2N + 2) / V`.
* `IsSupportMin.log_div_le`: `log(λ_i / π_i) ≤ 118 (N + 1) log(2N + 2) / V` for `i ∈ E`.
* `IsSupportMin.klSum_le_sq`: for `N ≥ 1000` and `V ≥ 1`, `KL(λ ‖ π) ≤ N²`.
* `IsSupportMin.posSemidef_moment_sub_of_sign`: **the spectral floor without a hypothesis on
  the divergence**: for `N ≥ 1000`, sign vectors in at most `N + 1` coordinates and
  `1 ≤ V ≤ N`, `E_λ[z z^T] ⪰ N^{-16} I`. Parts (c) and (d) follow in the same way from
  `IsSupportMin.variance_le`, `IsSupportMin.trace_mul_sub_two_le` and `klSum_le_sq`.

## Differences from the paper

* **The upper bound on `Φ`.** The paper projects onto `d` independent coordinates, bounds
  determinants of `d` vectors in lattice coordinates by Hadamard's inequality, and uses
  `E[det²] = d! det A_E`. Here, with `L` the lattice basis (an `m × d` integer matrix of
  independent columns), `G = L^T L` is an integer positive definite matrix, so `det G ≥ 1`;
  the second moment `M = L A_E L^T` of the sign vectors satisfies `M ≤ m I`, so
  `det(G)² det A_E = det(L^T M L) ≤ m^d det G` and `det A_E ≤ m^d`. This gives the same bound
  `Φ(E) ≤ 8 d ℓ`.
* **The potential.** `V_E ≤ d log(1 + 1/ε)`, from the arithmetic–geometric mean inequality
  and `tr B ≤ d`; the paper states `d log(1 + d/ε)`.
* **Constants and parameters.** The paper's `O(k log 2n)` is `117 (N + 1) log(2N + 2) / V`.
  The comparison is with the pair (whole index set, `π`), where the index set is the support
  of the paper's `π`; this needs `∑ π_i = 1`. The floor needs `KL ≤ N²`, which is derived for
  `V ≥ 1`; in the paper `V = n^{2/3} / 10^4`, which is at least one for `n ≥ 10^6`.

## Not proved

The positive-part form of Part (d) and uniqueness of `A_E`. The bound `‖e(i)‖ ≤ n^{10}` and
the representation `e = F^T z` are in `Evaluation.lean`, and the lemma is assembled in
`RegularMarginal.lean` (`exists_isRegularMarginal`), with Part (d) in the test-matrix form.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

variable {ι m : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The regularized potential -/

omit [DecidableEq ι] in
/-- `V_E(lam) ≥ 0`. -/
theorem regPot_nonneg {n : Type*} [Fintype n] [DecidableEq n] {ε : ℝ} (hε : 0 < ε)
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (z : ι → n → ℝ) : 0 ≤ regPot ε z lam := by
  have hB : (ε⁻¹ • moment lam z).PosSemidef := (posSemidef_moment hlam z).smul (inv_pos.2 hε).le
  have hY : (1 + ε⁻¹ • moment lam z).PosDef := PosDef.one.add_posSemidef hB
  have h := det_le_det_of_posSemidef_sub (X := (1 : Matrix n n ℝ)) PosSemidef.one hY
    (by rwa [add_sub_cancel_left])
  rw [det_one] at h
  rw [regPot_def]
  exact Real.log_nonneg h

omit [DecidableEq ι] in
/-- `V_E(lam) ≤ d log(1 + 1/ε)` when `‖z_i‖² ≤ d`: the determinant is at most the `d`-th power
of the mean of the eigenvalues, and `tr E_lam[z z^T] ≤ d`. -/
theorem regPot_le {n : Type*} [Fintype n] [DecidableEq n] {ε : ℝ} (hε : 0 < ε)
    {lam : ι → ℝ} (hlam : IsLaw lam) {z : ι → n → ℝ}
    (hz : ∀ i, z i ⬝ᵥ z i ≤ Fintype.card n) :
    regPot ε z lam ≤ Fintype.card n * Real.log (1 + ε⁻¹) := by
  rw [regPot_def]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  have hd : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hε' : 0 < ε⁻¹ := inv_pos.2 hε
  have hB : (ε⁻¹ • moment lam z).PosSemidef := (posSemidef_moment hlam.1 z).smul hε'.le
  have hY : (1 + ε⁻¹ • moment lam z).PosDef := PosDef.one.add_posSemidef hB
  have htrB : (moment lam z).trace ≤ Fintype.card n := by
    have h := trace_mul_moment (1 : Matrix n n ℝ) lam z
    rw [Matrix.one_mul] at h
    rw [h]
    calc ∑ i, lam i * (z i ⬝ᵥ (1 : Matrix n n ℝ) *ᵥ z i)
        ≤ ∑ i, lam i * (Fintype.card n : ℝ) :=
          Finset.sum_le_sum fun i _ => by
            rw [one_mulVec]; exact mul_le_mul_of_nonneg_left (hz i) (hlam.1 i)
      _ = Fintype.card n := by rw [← Finset.sum_mul, hlam.2, one_mul]
  have htr : (1 + ε⁻¹ • moment lam z).trace / Fintype.card n ≤ 1 + ε⁻¹ := by
    rw [trace_add, trace_one, trace_smul, smul_eq_mul, div_le_iff₀ hd]
    nlinarith
  have hdet := det_le_trace_div_card_pow hY
  have hpos : 0 < (1 + ε⁻¹ • moment lam z).trace / Fintype.card n := div_pos hY.trace_pos hd
  calc Real.log (1 + ε⁻¹ • moment lam z).det
      ≤ Real.log (((1 + ε⁻¹ • moment lam z).trace / Fintype.card n) ^ Fintype.card n) :=
        Real.log_le_log hY.det_pos hdet
    _ = Fintype.card n * Real.log ((1 + ε⁻¹ • moment lam z).trace / Fintype.card n) :=
        Real.log_pow _ _
    _ ≤ Fintype.card n * Real.log (1 + ε⁻¹) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hpos htr) hd.le

/-! ### The potential of a frame -/

namespace SupportFrame

variable {u : ι → m → ℤ} {E : Finset ι} (F : SupportFrame u E)

omit [Fintype ι] [DecidableEq ι] in
/-- `Φ(E) ≥ 6 d ℓ`: integrality gives `det(d A_E) ≥ 1`. -/
theorem six_mul_le_pot (ℓ : ℝ) : 6 * F.dim * ℓ ≤ F.pot ℓ := by
  have e : phi ℓ (1 : Matrix (Fin 0) (Fin 0) ℝ) = 0 := by simp [phi_def]
  have h := phi_sub_phi_ge (κ := Fin 0) ℓ (A := F.A) (A' := (1 : Matrix (Fin 0) (Fin 0) ℝ))
    (fun i : E => F.coords.coord i) F.coords.span_coord F.isDetMax (by simp)
    (0 : Matrix (Fin F.dim) (Fin 0) ℤ) fun x y _ => Subsingleton.elim x y
  rw [e] at h
  simp only [Fintype.card_fin, Nat.cast_zero, sub_zero, zero_mul, add_zero, det_isEmpty, mul_one,
    Real.log_one] at h
  rw [pot_def]
  exact h

omit [Fintype ι] [DecidableEq ι] in
/-- The second moment of vectors with entries in `[-1, 1]` is at most `m I`. -/
theorem posSemidef_card_smul_one_sub_moment [Fintype m] [DecidableEq m] {κ : Type*} [Fintype κ]
    {τ : κ → ℝ} (hτ : IsLaw τ) {x : κ → m → ℝ} (hx : ∀ i a, x i a ^ 2 ≤ 1) :
    ((Fintype.card m : ℝ) • (1 : Matrix m m ℝ) - moment τ x).PosSemidef := by
  have hH : ((Fintype.card m : ℝ) • (1 : Matrix m m ℝ) - moment τ x).IsHermitian := by
    refine IsHermitian.sub ?_ (isHermitian_moment τ x)
    ext a b; simp [Matrix.one_apply, eq_comm]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun y => ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, dotProduct_moment_mulVec, smul_mulVec,
    one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg]
  have hy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun a _ => mul_self_nonneg _
  calc ∑ i, τ i * (y ⬝ᵥ x i) ^ 2 ≤ ∑ i, τ i * ((Fintype.card m : ℝ) * (y ⬝ᵥ y)) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hτ.1 i)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (x i)
        have hxi : ∑ a, x i a ^ 2 ≤ Fintype.card m := by
          calc ∑ a, x i a ^ 2 ≤ ∑ _a : m, (1 : ℝ) := Finset.sum_le_sum fun a _ => hx i a
            _ = Fintype.card m := by simp
        have hyy : ∑ a, y a ^ 2 = y ⬝ᵥ y := by simp [dotProduct, sq]
        rw [hyy] at hcs
        calc (y ⬝ᵥ x i) ^ 2 ≤ (y ⬝ᵥ y) * ∑ a, x i a ^ 2 := hcs
          _ ≤ (y ⬝ᵥ y) * Fintype.card m := mul_le_mul_of_nonneg_left hxi hy
          _ = Fintype.card m * (y ⬝ᵥ y) := mul_comm _ _
    _ = Fintype.card m * (y ⬝ᵥ y) := by rw [← Finset.sum_mul, hτ.2, one_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- For sign vectors in `m` coordinates, `det A_E ≤ m^d`. -/
theorem det_A_le_of_sign [Fintype m] [DecidableEq m] (hsign : ∀ i ∈ E, ∀ a, |u i a| ≤ 1) :
    F.A.det ≤ (Fintype.card m : ℝ) ^ F.dim := by
  rcases Nat.eq_zero_or_pos F.dim with h0 | hpos
  · have : IsEmpty (Fin F.dim) := by rw [h0]; infer_instance
    rw [det_isEmpty, h0, pow_zero]
  have hm : (0 : ℝ) < Fintype.card m := by
    exact_mod_cast hpos.trans_le F.dim_le_card
  set L : Matrix m (Fin F.dim) ℝ := castMat F.coords.basis with hL
  set G : Matrix (Fin F.dim) (Fin F.dim) ℝ := Lᵀ * L with hG
  have hGpos : G.PosDef := posDef_gram F.coords.injective
  -- `det G` is a positive integer
  have hGint : G = castMat (F.coords.basisᵀ * F.coords.basis) := by
    rw [castMat_mul, hG, hL]; rfl
  have hG1 : 1 ≤ G.det := by
    have h := hGpos.det_pos
    rw [hGint, det_castMat] at h ⊢
    have : (0 : ℤ) < (F.coords.basisᵀ * F.coords.basis).det := by exact_mod_cast h
    exact_mod_cast this
  -- the second moment of the sign vectors
  obtain ⟨τ, hτ, hA, -⟩ := F.isDetMax
  have hM : L * F.A * Lᵀ = moment τ fun i : E => castVec (u i) := by
    rw [hA, mul_moment_mul_transpose]
    congr 1
    funext i
    rw [hL, castMat_mulVec, F.coords.basis_mulVec_coord]
  have hx : ∀ (i : E) (a : m), castVec (u i) a ^ 2 ≤ 1 := by
    intro i a
    have h := hsign i i.2 a
    have h' : |(u i a : ℝ)| ≤ 1 := by exact_mod_cast h
    rw [castVec_apply, sq_le_one_iff_abs_le_one]
    exact h'
  have hle := (posSemidef_card_smul_one_sub_moment hτ hx).conjTranspose_mul_mul_same L
  rw [conjTranspose_eq_transpose_of_trivial, ← hM] at hle
  have hX : (G * F.A * G).PosSemidef := by
    have := F.posDef_A.posSemidef.conjTranspose_mul_mul_same G
    rwa [conjTranspose_eq_transpose_of_trivial, hG, transpose_mul, transpose_transpose,
      ← hG] at this
  have hsub : (Fintype.card m : ℝ) • G - G * F.A * G =
      Lᵀ * ((Fintype.card m : ℝ) • (1 : Matrix m m ℝ) - L * F.A * Lᵀ) * L := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hG]
    simp only [Matrix.mul_assoc]
  have hdet := det_le_det_of_posSemidef_sub hX (hGpos.smul hm) (by rw [hsub]; exact hle)
  rw [det_mul, det_mul, det_smul, Fintype.card_fin] at hdet
  have hGd : 0 < G.det := hGpos.det_pos
  have hAd : 0 < F.A.det := F.posDef_A.det_pos
  have h1 : G.det * F.A.det ≤ (Fintype.card m : ℝ) ^ F.dim := by
    have : G.det * F.A.det * G.det ≤ (Fintype.card m : ℝ) ^ F.dim * G.det := hdet
    exact le_of_mul_le_mul_right this hGd
  calc F.A.det = 1 * F.A.det := (one_mul _).symm
    _ ≤ G.det * F.A.det := mul_le_mul_of_nonneg_right hG1 hAd.le
    _ ≤ _ := h1

omit [Fintype ι] [DecidableEq ι] in
/-- For sign vectors in `m` coordinates, `Φ(E) ≤ d log d + d log m + 6 d ℓ`. -/
theorem pot_le_of_sign [Fintype m] [DecidableEq m] (hsign : ∀ i ∈ E, ∀ a, |u i a| ≤ 1)
    (ℓ : ℝ) :
    F.pot ℓ ≤ F.dim * Real.log F.dim + F.dim * Real.log (Fintype.card m) + 6 * F.dim * ℓ := by
  have hAd : 0 < F.A.det := F.posDef_A.det_pos
  have h := Real.log_le_log hAd (F.det_A_le_of_sign hsign)
  rw [Real.log_pow] at h
  rw [pot_def, phi_eq ℓ hAd, Fintype.card_fin]
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- **The upper bound on the potential.** For sign vectors in at most `N + 1` coordinates and
`ℓ = log(2N + 2)`: `Φ(E) ≤ 8 d ℓ`. -/
theorem pot_le [Fintype m] [DecidableEq m] (hsign : ∀ i ∈ E, ∀ a, |u i a| ≤ 1) {N : ℕ}
    (hcard : Fintype.card m ≤ N + 1) {ℓ : ℝ} (hℓ : ℓ = Real.log (2 * N + 2)) :
    F.pot ℓ ≤ 8 * F.dim * ℓ := by
  have h := F.pot_le_of_sign hsign ℓ
  rcases Nat.eq_zero_or_pos F.dim with h0 | hpos
  · rw [h0] at h ⊢
    simpa using h
  have hd : (0 : ℝ) < F.dim := by exact_mod_cast hpos
  have hdm : (F.dim : ℝ) ≤ Fintype.card m := by exact_mod_cast F.dim_le_card
  have hmN : (Fintype.card m : ℝ) ≤ 2 * N + 2 := by
    have : (Fintype.card m : ℝ) ≤ N + 1 := by exact_mod_cast hcard
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have h1 : Real.log F.dim ≤ ℓ := by
    rw [hℓ]; exact Real.log_le_log hd (hdm.trans hmN)
  have h2 : Real.log (Fintype.card m) ≤ ℓ := by
    rw [hℓ]; exact Real.log_le_log (hd.trans_le hdm) hmN
  have h3 := mul_le_mul_of_nonneg_left h1 hd.le
  have h4 := mul_le_mul_of_nonneg_left h2 hd.le
  linarith

end SupportFrame

/-! ### Part (a): the divergence of a minimizing pair -/

namespace IsSupportMin

variable {u : ι → m → ℤ} {Fr : ∀ E : Finset ι, E.Nonempty → SupportFrame u E} {π : ι → ℝ}
  {V ε ℓ : ℝ} {E : Finset ι} {hE : E.Nonempty} {lam : ι → ℝ}

/-- **The divergence bound of Part (a).** For sign vectors in at most `N + 1` coordinates,
`N ≥ 1`, `ε = N^{-100}`, `ℓ = log(2N + 2)`, `V > 0`, and a prior that is a probability law
with positive weights: a minimizing pair satisfies
`KL(lam ‖ π) ≤ 117 (N + 1) log(2N + 2) / V`. The proof compares with the whole index set and
the law `π`, where the divergence is zero. -/
theorem klSum_le [Fintype m] [DecidableEq m] {N : ℕ} (hN : 1 ≤ N)
    (hcard : Fintype.card m ≤ N + 1) (hε : ε = (N : ℝ)⁻¹ ^ 100)
    (hℓ : ℓ = Real.log (2 * N + 2)) (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i = 1) (hV : 0 < V)
    (hsign : ∀ i a, |u i a| ≤ 1) (g : IsSupportMin Fr π V ε ℓ E hE lam) :
    klSum lam π ≤ 117 * (N + 1) * Real.log (2 * N + 2) / V := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hℓ0 : 0 ≤ ℓ := by rw [hℓ]; exact Real.log_nonneg (by linarith)
  have hne : Nonempty ι := ⟨hE.choose⟩
  have hU : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  have hπlaw : IsLaw π := ⟨fun i => (hπ i).le, hπ1⟩
  have h := g.2.2 Finset.univ hU π hπlaw fun i hi => absurd (Finset.mem_univ i) hi
  rw [supportObj_def, supportObj_def] at h
  have hkl0 : klSum π π = 0 := by
    rw [klSum_def]
    exact Finset.sum_eq_zero fun i _ => by rw [div_self (hπ i).ne', Real.log_one, mul_zero]
  rw [hkl0, zero_add] at h
  -- the pair `(E, lam)`
  have ha : 0 ≤ regPot ε (Fr E hE).vec lam := regPot_nonneg hε0 g.1.1 _
  have hb : 0 ≤ (Fr E hE).pot ℓ :=
    le_trans (by positivity) ((Fr E hE).six_mul_le_pot ℓ)
  -- the pair `(univ, π)`
  set F₀ := Fr Finset.univ hU with hF₀
  have hd₀ : (F₀.dim : ℝ) ≤ N + 1 := by exact_mod_cast F₀.dim_le_card.trans hcard
  have hd₀0 : (0 : ℝ) ≤ F₀.dim := Nat.cast_nonneg _
  have hlog : Real.log (1 + ε⁻¹) ≤ 100 * ℓ := by
    have e : ε⁻¹ = (N : ℝ) ^ 100 := by rw [hε, inv_pow, inv_inv]
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 100 := one_le_pow₀ hNr
    have h2 : (N : ℝ) ^ 100 ≤ (2 * N + 2) ^ 100 := pow_le_pow_left₀ (by linarith) (by linarith) _
    have h3 : (2 : ℝ) * (N : ℝ) ^ 100 ≤ (2 * N) ^ 100 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have h4 : ((2 : ℝ) * N) ^ 100 ≤ (2 * N + 2) ^ 100 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have h5 : 1 + ε⁻¹ ≤ (2 * (N : ℝ) + 2) ^ 100 := by rw [e]; linarith
    have h6 := Real.log_le_log (by positivity) h5
    rw [Real.log_pow] at h6
    rw [hℓ]
    exact_mod_cast h6
  have ha₀ : regPot ε F₀.vec π ≤ F₀.dim * (100 * ℓ) := by
    have h1 := regPot_le hε0 hπlaw (z := F₀.vec) fun i => by
      rw [Fintype.card_fin]; exact F₀.vec_dotProduct_vec_le i
    rw [Fintype.card_fin] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hlog hd₀0)
  have hb₀ : F₀.pot ℓ ≤ 8 * F₀.dim * ℓ := F₀.pot_le (fun i _ a => hsign i a) hcard hℓ
  have hnum : regPot ε F₀.vec π + 2 * F₀.pot ℓ ≤ 117 * (N + 1) * ℓ := by
    have h1 : (F₀.dim : ℝ) * ℓ ≤ (N + 1) * ℓ := mul_le_mul_of_nonneg_right hd₀ hℓ0
    nlinarith
  have h1 := div_le_div_of_nonneg_right hnum hV.le
  have h2 : 0 ≤ (regPot ε (Fr E hE).vec lam + 2 * (Fr E hE).pot ℓ) / V :=
    div_nonneg (by linarith) hV.le
  rw [← hℓ]
  linarith

/-- **The likelihood bound of Part (a).** Under the hypotheses of `klSum_le`,
`log(lam_i / π_i) ≤ 118 (N + 1) log(2N + 2) / V` for `i ∈ E`. In the paper this is
`O(k log 2n)` with `k = n / V`. -/
theorem log_div_le [Fintype m] [DecidableEq m] {N : ℕ} (hN : 1 ≤ N)
    (hcard : Fintype.card m ≤ N + 1) (hε : ε = (N : ℝ)⁻¹ ^ 100)
    (hℓ : ℓ = Real.log (2 * N + 2)) (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i = 1) (hV : 0 < V)
    (hsign : ∀ i a, |u i a| ≤ 1) (g : IsSupportMin Fr π V ε ℓ E hE lam) {i : ι} (hi : i ∈ E) :
    Real.log (lam i / π i) ≤ 118 * (N + 1) * Real.log (2 * N + 2) / V := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hε0 : 0 < ε := by rw [hε]; positivity
  have h1 := (g.isObjMin hπ hV hε0).log_div_le (fun i => hπ i) hV hε0 ⟨i, hi⟩
  rw [← klSum_restrict g.2.1 π, Fintype.card_fin] at h1
  have h2 := g.klSum_le hN hcard hε hℓ hπ hπ1 hV hsign
  have hd : ((Fr E hE).dim : ℝ) ≤ N + 1 := by
    exact_mod_cast (Fr E hE).dim_le_card.trans hcard
  have hℓ1 : 1 ≤ Real.log (2 * N + 2) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_three
    linarith
  have h3 : ((Fr E hE).dim : ℝ) / V ≤ (N + 1) * Real.log (2 * N + 2) / V := by
    refine div_le_div_of_nonneg_right ?_ hV.le
    nlinarith
  have e : 118 * ((N : ℝ) + 1) * Real.log (2 * N + 2) / V =
      117 * (N + 1) * Real.log (2 * N + 2) / V + (N + 1) * Real.log (2 * N + 2) / V := by ring
  rw [e]
  exact h1.trans (add_le_add h2 h3)

omit [Fintype ι] [DecidableEq ι] in
/-- `117 (N + 1) log(2N + 2) ≤ N²` for `N ≥ 1000`. -/
theorem mul_log_le_sq {N : ℝ} (hN : 1000 ≤ N) : 117 * (N + 1) * Real.log (2 * N + 2) ≤ N ^ 2 := by
  have hlog : Real.log (2 * N + 2) ≤ (2 * N + 2) / 1024 + 6 := by
    have h1 := Real.log_le_sub_one_of_pos (x := (2 * N + 2) / 1024) (by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    have h2 : Real.log 1024 ≤ 7 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have e : Real.exp 7 = Real.exp 1 ^ 7 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h3 : (2.7 : ℝ) ≤ Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith
      have h4 : (2.7 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) h3 7
      rw [e]
      refine le_trans ?_ h4
      norm_num
    linarith
  have h1 : 117 * (N + 1) * Real.log (2 * N + 2) ≤ 117 * (N + 1) * ((2 * N + 2) / 1024 + 6) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  refine h1.trans ?_
  nlinarith [mul_nonneg (sub_nonneg.2 hN) (sub_nonneg.2 hN)]

/-- For `N ≥ 1000` and `V ≥ 1` the divergence of a minimizing pair is at most `N²`, which is
the hypothesis of the spectral floor in `SupportMin.lean`. -/
theorem klSum_le_sq [Fintype m] [DecidableEq m] {N : ℕ} (hN : 1000 ≤ N)
    (hcard : Fintype.card m ≤ N + 1) (hε : ε = (N : ℝ)⁻¹ ^ 100)
    (hℓ : ℓ = Real.log (2 * N + 2)) (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i = 1) (hV : 1 ≤ V)
    (hsign : ∀ i a, |u i a| ≤ 1) (g : IsSupportMin Fr π V ε ℓ E hE lam) :
    klSum lam π ≤ (N : ℝ) ^ 2 := by
  have hNr : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 := g.klSum_le (by omega) hcard hε hℓ hπ hπ1 (by linarith) hsign
  have h2 := mul_log_le_sq hNr
  have h3 : 0 ≤ 117 * ((N : ℝ) + 1) * Real.log (2 * N + 2) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have h4 : 117 * ((N : ℝ) + 1) * Real.log (2 * N + 2) / V ≤
      117 * ((N : ℝ) + 1) * Real.log (2 * N + 2) := div_le_self h3 hV
  linarith

/-- **The spectral floor.** For sign vectors in at most `N + 1` coordinates, `N ≥ 1000`,
`ε = N^{-100}`, `η = N^{-16}`, `ℓ = log(2N + 2)`, `1 ≤ V ≤ N`, and a prior that is a
probability law with positive weights: a minimizing pair satisfies `E_lam[z z^T] ⪰ η I`. -/
theorem posSemidef_moment_sub_of_sign [Fintype m] [DecidableEq m] {N : ℕ} (hN : 1000 ≤ N)
    (hcard : Fintype.card m ≤ N + 1) {η : ℝ} (hε : ε = (N : ℝ)⁻¹ ^ 100)
    (hη : η = (N : ℝ)⁻¹ ^ 16) (hℓ : ℓ = Real.log (2 * N + 2)) (hπ : ∀ i, 0 < π i)
    (hπ1 : ∑ i, π i = 1) (hV : 1 ≤ V) (hVN : V ≤ N) (hsign : ∀ i a, |u i a| ≤ 1)
    (g : IsSupportMin Fr π V ε ℓ E hE lam) :
    (moment lam (Fr E hE).vec - η • (1 : Matrix _ _ ℝ)).PosSemidef :=
  g.posSemidef_moment_sub hN hcard hε hη hℓ hπ hπ1.le (by linarith) hVN
    (g.klSum_le_sq hN hcard hε hℓ hπ hπ1 hV hsign)

end IsSupportMin

end CommunicationComplexity.CubeRootRank
