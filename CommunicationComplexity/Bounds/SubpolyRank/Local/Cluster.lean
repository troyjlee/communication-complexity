import CommunicationComplexity.Bounds.SubpolyRank.Local.Steps

/-!
# The cluster bound (6.3) from its three ingredients

`clusterStep : ClusterStep`, that is `TensorRep → CommutatorBound → CouplingMass → ClusterBound`.
Luo, *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon 2612.02635v1), (6.3),
l.1162–1196: at an anchor `x`, for any law `q` on columns with `‖J_{x,h} v_y‖ ≤ |R|` on its
support, a set `T` of columns of `q`-mass at least `1/(300000 (r+1)^s)` has
`‖J_{x,dh}(v_y - v_{y'})‖ ≤ δ` on `T`. This is the referee's findings 6.3f and 6.3g.

## Proof

* `exists_coord`: vectors `e_k ∈ ℝ^P`, `k ∈ κ` (so at most `r` of them), of norm at most one with
  `‖J u‖² = ∑_k ⟨e_k, J u⟩²` for every `u`: the columns of the polar factor of `J = J_{x,dh}`
  (`exists_polar`). They replace the paper's orthonormal basis of the range of `J_{x,dh}`.
* With `w_y = J_{x,h} v_y`, `L = 1/(16d)` and `f^k_y = ⟨e_k, J_{x,dh} v_y⟩`, `TensorRep` (for the
  sign differences `S(v_y - v_{y'}) ∈ {0, ±2}`) and `CommutatorBound` give
  `E_π (f^k_y - f^k_{y'})² ≤ d! L^d ≤ 16^{-d}` (`d! ≤ d^d`), so
  `E_π ‖J_{x,dh}(v_y - v_{y'})‖² ≤ r 16^{-d} ≤ δ²/8`.
* `coupling_markov_le` (Markov's inequality for the coupling, for column types in any universe):
  the event `B = {‖J_{x,dh}(v_y - v_{y'})‖² ≤ δ²/4}` has `π(B) ≥ 1/100`.
* `CouplingMass` with `c = 1/(2L) = 8d` and `A = 16 d R²`, applied to the points
  `w'_y = (J_{x,h}^* J_{x,h})^{1/2} v_y ∈ ℝ^κ` (set to `0` off the support of `q`): they have the
  same pairwise distances as the `w_y` on the support, so the coupling kernel, hence the
  coupling, is the same (`couplingKernel_congr`). This gives `(q × q)(B) ≥ 1/(300000 (r+1)^s)`.
* `exists_heavy_row`: some `y₀` in the support has `q{y : (y₀, y) ∈ B} ≥ 1/(300000 (r+1)^s)`, and
  that set has diameter at most `δ` by the triangle inequality.
-/

namespace CommunicationComplexity.SubpolyRank.Local

open Matrix CubeRootRank
open scoped InnerProductSpace MatrixOrder

universe w

namespace Cluster

/-! ### Coordinates of a linear map -/

/-- **Coordinates of a linear map** (l.1175): for `J : ℝ^κ → ℝ^P` there are `|κ|` vectors
`e_k ∈ ℝ^P` of norm at most one with `‖J u‖² = ∑_k ⟨e_k, J u⟩²` for every `u`. They are the
columns of the polar factor `R` of `J` (`exists_polar`: `R` is a contraction and `Jᵀ R = M` with
`M ⪰ 0`, `M² = Jᵀ J`), so `⟨e_k, J u⟩ = (M u)_k`. -/
theorem exists_coord {P κ : Type*} [Fintype P] [Fintype κ] [DecidableEq κ] (J : Matrix P κ ℝ) :
    ∃ e : κ → P → ℝ, (∀ k, e k ⬝ᵥ e k ≤ 1) ∧
      ∀ u : κ → ℝ, ∑ k, (e k ⬝ᵥ (J *ᵥ u)) ^ 2 = (J *ᵥ u) ⬝ᵥ (J *ᵥ u) := by
  obtain ⟨R, M, hM, hJR, hMM, -, hR1, -⟩ := exists_polar J
  have hMt : Mᵀ = M := by
    have := hM.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨fun k => R *ᵥ Pi.single k 1, fun k => ?_, fun u => ?_⟩
  · have h := hR1 (Pi.single k 1)
    rwa [dotProduct_single, Pi.single_eq_same, mul_one] at h
  · have he : ∀ k, (R *ᵥ Pi.single k 1) ⬝ᵥ (J *ᵥ u) = (M *ᵥ u) k := fun k => by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_single, mul_one,
        mulVec_mulVec, ← hMt, ← hJR, transpose_mul, transpose_transpose]
    simp only [he]
    rw [show ∑ k, (M *ᵥ u) k ^ 2 = (M *ᵥ u) ⬝ᵥ (M *ᵥ u) by simp [dotProduct, sq],
      dotProduct_mulVec, ← mulVec_transpose, hMt, mulVec_mulVec, hMM, ← mulVec_mulVec,
      mulVec_transpose, ← dotProduct_mulVec]

/-! ### Markov's inequality and a heavy row -/

section Markov

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The coupling of a law has total mass one. -/
theorem sum_coupling_eq_one {p : Y → ℝ} (hp : IsLaw p) {c : ℝ} (hc : 0 ≤ c) (wp : Y → E) :
    ∑ i, ∑ x, coupling p c wp i x = 1 := by
  rw [← hp.2]
  exact Finset.sum_congr rfl fun i _ => sum_coupling_right hp.1 hc wp i

/-- **Markov's inequality for the coupling** (l.1191–1192), for column types in any universe. -/
theorem coupling_markov_le {p : Y → ℝ} (hp : IsLaw p) {c : ℝ} (hc : 0 ≤ c) (wp : Y → E)
    (φ : Y → Y → ℝ) (hφ : ∀ i x, 0 ≤ φ i x) {H : ℝ} (hH : 0 < H)
    (hE : ∑ i, ∑ x, coupling p c wp i x * φ i x ≤ 99 / 100 * H) :
    1 / 100 ≤ ∑ r ∈ Finset.univ.filter (fun r : Y × Y => φ r.1 r.2 ≤ H),
      coupling p c wp r.1 r.2 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hpt : ∀ i x, coupling p c wp i x ≤
      (if φ i x ≤ H then coupling p c wp i x else 0) + coupling p c wp i x * φ i x / H := by
    intro i x
    have h0 := coupling_nonneg p c wp i x
    split_ifs with h
    · have : 0 ≤ coupling p c wp i x * φ i x / H := by
        have := hφ i x
        positivity
      linarith
    · push Not at h
      rw [zero_add, le_div_iff₀ hH]
      exact mul_le_mul_of_nonneg_left h.le h0
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt i x
  simp only [Finset.sum_add_distrib] at hsum
  rw [sum_coupling_eq_one hp hc wp] at hsum
  have h2 : ∑ i, ∑ x, coupling p c wp i x * φ i x / H ≤ 99 / 100 := by
    simp only [← Finset.sum_div]
    rw [div_le_iff₀ hH]
    linarith
  linarith

omit [DecidableEq Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- **A heavy row** (l.1194–1195): if an event `B = {φ ≤ H}` has `(q × q)(B) ≥ m`, some `y₀` with
`q_{y₀} ≠ 0` has `q{y : φ(y₀, y) ≤ H} ≥ m`. -/
theorem exists_heavy_row {q : Y → ℝ} (hq : IsLaw q) (φ : Y → Y → ℝ) (H m : ℝ)
    (hm : m ≤ ∑ r ∈ Finset.univ.filter (fun r : Y × Y => φ r.1 r.2 ≤ H), q r.1 * q r.2) :
    ∃ y₀, q y₀ ≠ 0 ∧ m ≤ ∑ y ∈ Finset.univ.filter (fun y => φ y₀ y ≤ H), q y := by
  classical
  set row : Y → ℝ := fun y₀ => ∑ y ∈ Finset.univ.filter (fun y => φ y₀ y ≤ H), q y with hrow
  have hsplit : ∑ r ∈ Finset.univ.filter (fun r : Y × Y => φ r.1 r.2 ≤ H), q r.1 * q r.2 =
      ∑ y, q y * row y := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hrow, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    split_ifs <;> simp
  set s := Finset.univ.filter (fun y => q y ≠ 0) with hs
  have hsum : ∑ y ∈ s, q y = 1 := by
    rw [hs, Finset.sum_filter_ne_zero, hq.2]
  have hne : s.Nonempty := by
    obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := s) (f := q)
      (by rw [hsum]; exact one_ne_zero)
    exact ⟨y, hy⟩
  have hle : ∑ y ∈ s, q y * m ≤ ∑ y ∈ s, q y * row y := by
    rw [← Finset.sum_mul, hsum, one_mul]
    refine hm.trans (le_of_eq ?_)
    rw [hsplit, hs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · rfl
    · push Not at hy
      rw [hy, zero_mul]
  obtain ⟨y₀, hy₀, hle₀⟩ := Finset.exists_le_of_sum_le hne hle
  have hq0 : q y₀ ≠ 0 := (Finset.mem_filter.1 hy₀).2
  have hqpos : 0 < q y₀ := lt_of_le_of_ne (hq.1 y₀) (Ne.symm hq0)
  exact ⟨y₀, hq0, le_of_mul_le_mul_left hle₀ hqpos⟩

end Markov

/-! ### Kernels with the same distances -/

/-- `‖x‖² = x ⬝ x` in `ℝ^P`. -/
theorem norm_toLp_sq {P : Type*} [Fintype P] (x : P → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ P)‖ ^ 2 = x ⬝ᵥ x := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp]
  simp

/-- **The coupling kernel depends only on the distances on the support.** If
`‖w_y - w_{y'}‖ = ‖w'_y - w'_{y'}‖` whenever `q_y ≠ 0` and `q_{y'} ≠ 0`, the two kernels agree. -/
theorem couplingKernel_congr {Y : Type*} {E E' : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup E'] (q : Y → ℝ) (c : ℝ) (wp : Y → E) (wp' : Y → E')
    (h : ∀ y y', q y ≠ 0 → q y' ≠ 0 → ‖wp y - wp y'‖ = ‖wp' y - wp' y'‖) :
    couplingKernel q c wp = couplingKernel q c wp' := by
  ext y y'
  simp only [couplingKernel, of_apply]
  by_cases hy : q y = 0
  · simp [hy]
  by_cases hy' : q y' = 0
  · simp [hy']
  rw [gaussKernel, gaussKernel, h y y' hy hy']

end Cluster

open Cluster in
/-- **The cluster bound (6.3) from its parts** (l.1162–1196): `ClusterStep`, for every universe of
the column type. -/
theorem clusterStep : ClusterStep.{w} := by
  intro hTR hCB hCM P _ _ ι _ κ _ _ Y _ _ z hz S v hsign x h d R δ s hh hd hδ hmk hs q hq hfit
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.pos
  set Jd := jmap (d * h) z S x with hJd
  set Jh := jmap h z S x with hJh
  -- coordinates of `J_{x,dh}` and their tensors
  obtain ⟨e, he1, hesum⟩ := exists_coord Jd
  choose X hX1 hXrep using fun k => hTR z hz S x h d hh hd (e k) (he1 k)
  set wv : Y → EuclideanSpace ℝ P := fun y => WithLp.toLp 2 (Jh *ᵥ v y) with hwv
  have hdiff : ∀ y y' i, (S *ᵥ (v y - v y')) i = 0 ∨ (S *ᵥ (v y - v y')) i = 2 ∨
      (S *ᵥ (v y - v y')) i = -2 := by
    intro y y' i
    rw [mulVec_sub, Pi.sub_apply]
    rcases hsign i y with h1 | h1 <;> rcases hsign i y' with h2 | h2 <;> rw [h1, h2] <;> norm_num
  set F : κ → Y → ℝ := fun k y => e k ⬝ᵥ (Jd *ᵥ v y) with hFdef
  have hF : ∀ k y y', F k y - F k y' = ⟪X k, tpow (wv y - wv y') d⟫_ℝ := by
    intro k y y'
    simp only [hFdef, hwv]
    rw [← dotProduct_sub, ← mulVec_sub, hXrep k _ (hdiff y y'), mulVec_sub, WithLp.toLp_sub]
  -- the commutator bound at `L = 1/(16d)`
  set L : ℝ := 1 / (16 * d) with hLdef
  have hL : 0 < L := by positivity
  set c : ℝ := 1 / (2 * L) with hcdef
  have hc8 : c = 8 * d := by
    rw [hcdef, hLdef]
    field_simp
    ring
  have hc : 0 ≤ c := by positivity
  set φ : Y → Y → ℝ := fun y y' => (Jd *ᵥ (v y - v y')) ⬝ᵥ (Jd *ᵥ (v y - v y')) with hφdef
  have hφF : ∀ y y', φ y y' = ∑ k, (F k y - F k y') ^ 2 := by
    intro y y'
    show (Jd *ᵥ (v y - v y')) ⬝ᵥ (Jd *ᵥ (v y - v y')) = _
    rw [← hesum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hFdef]
    rw [mulVec_sub, dotProduct_sub]
  have hφ0 : ∀ y y', 0 ≤ φ y y' := fun y y' => by
    rw [hφF]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hfac : (d.factorial : ℝ) * L ^ d ≤ (1 / 16 : ℝ) ^ d := by
    have h1 : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
    have h2 : L ^ d * (d : ℝ) ^ d = (1 / 16 : ℝ) ^ d := by
      rw [← mul_pow, hLdef]
      congr 1
      field_simp
    calc (d.factorial : ℝ) * L ^ d ≤ (d : ℝ) ^ d * L ^ d :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 / 16 : ℝ) ^ d := by rw [mul_comm, h2]
  have hEk : ∀ k, ∑ y, ∑ y', coupling q c wv y y' * (F k y - F k y') ^ 2 ≤ (1 / 16 : ℝ) ^ d := by
    intro k
    refine (hCB q hq.1 wv L hL d (X k) (F k) (hF k)).trans ?_
    rw [hq.2, mul_one]
    have hX : ‖X k‖ ^ 2 ≤ 1 := by
      have := hX1 k
      nlinarith [norm_nonneg (X k)]
    calc (d.factorial : ℝ) * L ^ d * ‖X k‖ ^ 2 ≤ (d.factorial : ℝ) * L ^ d * 1 :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ ≤ (1 / 16 : ℝ) ^ d := by rw [mul_one]; exact hfac
  have hE : ∑ y, ∑ y', coupling q c wv y y' * φ y y' ≤ Fintype.card κ * (1 / 16 : ℝ) ^ d := by
    calc ∑ y, ∑ y', coupling q c wv y y' * φ y y'
        = ∑ k, ∑ y, ∑ y', coupling q c wv y y' * (F k y - F k y') ^ 2 := by
          have hrow : ∀ y, ∑ y', coupling q c wv y y' * φ y y' =
              ∑ k, ∑ y', coupling q c wv y y' * (F k y - F k y') ^ 2 := fun y => by
            simp only [hφF, Finset.mul_sum]
            exact Finset.sum_comm
          simp only [hrow]
          exact Finset.sum_comm
      _ ≤ ∑ _k : κ, (1 / 16 : ℝ) ^ d := Finset.sum_le_sum fun k _ => hEk k
      _ = Fintype.card κ * (1 / 16 : ℝ) ^ d := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- Markov's inequality: `π(‖J_{x,dh}(v_y - v_{y'})‖² ≤ δ²/4) ≥ 1/100`
  have hmark := coupling_markov_le hq hc wv φ hφ0 (H := δ ^ 2 / 4) (by positivity) (by
    refine hE.trans ?_
    nlinarith [hmk])
  -- the same coupling for points of `ℝ^κ`
  set Qh := qmat h z S x with hQh
  have hQpsd : Qh.PosSemidef := qmat_posSemidef h z S x
  set Sq := CFC.sqrt Qh with hSq
  have hSqt : Sqᵀ = Sq := by
    have := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Qh)).1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hSqSq : Sq * Sq = Qh := CFC.sqrt_mul_sqrt_self Qh (Matrix.nonneg_iff_posSemidef.2 hQpsd)
  have hSqn : ∀ u : κ → ℝ, (Sq *ᵥ u) ⬝ᵥ (Sq *ᵥ u) = (Jh *ᵥ u) ⬝ᵥ (Jh *ᵥ u) := fun u => by
    rw [← dotProduct_qmat, ← hQh, ← hSqSq, dotProduct_mulVec, ← mulVec_transpose, hSqt,
      dotProduct_comm, mulVec_mulVec]
  set wk : Y → EuclideanSpace ℝ κ :=
    fun y => WithLp.toLp 2 (if q y = 0 then 0 else Sq *ᵥ v y) with hwk
  have hker : couplingKernel q c wk = couplingKernel q c wv := by
    refine couplingKernel_congr q c wk wv fun y y' hy hy' => ?_
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hwk, hwv]
    simp only [hy, hy', ↓reduceIte]
    rw [← WithLp.toLp_sub, ← WithLp.toLp_sub, norm_toLp_sq, norm_toLp_sq, ← mulVec_sub,
      ← mulVec_sub, hSqn]
  have hcoup : ∀ y y', coupling q c wk y y' = coupling q c wv y y' := fun y y' => by
    simp only [coupling, hker]
  have hA : ∀ y, 2 * c * ‖wk y‖ ^ 2 ≤ 16 * d * R ^ 2 := by
    intro y
    rw [hc8, hwk]
    by_cases hy : q y = 0
    · simp only [hy, ↓reduceIte, WithLp.toLp_zero, norm_zero]
      have : (0 : ℝ) ≤ 16 * d * R ^ 2 := by positivity
      linarith
    · simp only [hy, ↓reduceIte]
      rw [norm_toLp_sq, hSqn, ← dotProduct_qmat]
      have := hfit y hy
      nlinarith
  have hmark' : 1 / 100 ≤ ∑ r ∈ Finset.univ.filter (fun r : Y × Y => φ r.1 r.2 ≤ δ ^ 2 / 4),
      coupling q c wk r.1 r.2 := by
    simpa only [hcoup] using hmark
  have hmass := hCM q hq c hc wk (16 * d * R ^ 2) hA s hs _ hmark'
  -- a heavy row
  obtain ⟨y₀, hy₀, hrow⟩ := exists_heavy_row hq φ (δ ^ 2 / 4) _ hmass
  refine ⟨Finset.univ.filter (fun y => q y ≠ 0 ∧ φ y₀ y ≤ δ ^ 2 / 4), fun y hy => ?_, ?_, ?_⟩
  · exact (Finset.mem_filter.1 hy).2.1
  · refine hrow.trans (le_of_eq ?_)
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : q y = 0
    · simp [hy]
    · simp [hy]
  · -- the diameter: the triangle inequality around `y₀`
    intro y hy y' hy'
    have h1 := (Finset.mem_filter.1 hy).2.2
    have h2 := (Finset.mem_filter.1 hy').2.2
    set a : Y → EuclideanSpace ℝ P := fun y => WithLp.toLp 2 (Jd *ᵥ v y) with ha
    have hφa : ∀ y y', φ y y' = ‖a y - a y'‖ ^ 2 := fun y y' => by
      rw [hφdef, ha]
      simp only
      rw [← WithLp.toLp_sub, norm_toLp_sq, mulVec_sub]
    have hhalf : ∀ y'', φ y₀ y'' ≤ δ ^ 2 / 4 → ‖a y₀ - a y''‖ ≤ δ / 2 := fun y'' h => by
      rw [hφa] at h
      nlinarith [norm_nonneg (a y₀ - a y'')]
    have htri : ‖a y - a y'‖ ≤ δ := by
      calc ‖a y - a y'‖ ≤ ‖a y - a y₀‖ + ‖a y₀ - a y'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ δ / 2 + δ / 2 := by
            rw [norm_sub_rev]
            exact add_le_add (hhalf y h1) (hhalf y' h2)
        _ = δ := by ring
    rw [dotProduct_qmat, ← hJd]
    change φ y y' ≤ δ ^ 2
    rw [hφa]
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2

end CommunicationComplexity.SubpolyRank.Local
