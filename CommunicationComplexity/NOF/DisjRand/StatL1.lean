import CommunicationComplexity.NOF.DisjRand.NuHist

/-!
# `‖λ_{k,m} − ν^i_{k,m}‖₁ ≤ √(27 · 2^k / m)` ([She13] Lemma 4.9)

Stage 7 of `NOF_DISJ_RAND_PLAN.md` (§2.2.2, §4 Stage 7). Source: [She13] A. Sherstov,
*Communication lower bounds using directional derivatives*, STOC 2013 (ECCC TR13-005),
pp. 40–41. Helpers live in `CommunicationComplexity.NOF.DisjRand.St`.

Route (outline §6 "Lemma 4.9"):

1. Condition on the bits: `λ = ¼ Σ_{f,f'} λ^{ff'}` (`lam_eq`) and `ν = ¼ Σ_{f,f'} ν^{ff'}`
   (`nu_eq`), so `‖λ − ν‖₁ ≤ ¼ Σ_{f,f'} ‖λ^{ff'} − ν^{ff'}‖₁`.
2. Given `f, f'`, both are mixtures of the *same* uniform arrangements
   `arrW (GA f f' c) ⊗ arrW (GB f f' c')` (`lamA_eq`, `lamB_eq`, `nuA_eq`, `nuB_eq`), so by the
   triangle inequality `‖λ^{ff'} − ν^{ff'}‖₁ ≤ Σ_{c,c'} |p_λ(c, c') − p_ν(c, c')|` (`l1_mix_le`;
   no injectivity of `c ↦ GA c` is needed).
3. Both weights are products over the blocks; Fact 2.1 (`l1_sq_le_eight_hellSq`) and the
   tensorization of the Hellinger distance (`hellSq_prod_le`, `hellSq_piDist_le`) reduce to one
   block at a time.
4. Blocks (`hellSq_beta_alpha_le`): the count of `(e_z, e'_z)` has law `hypBeta M` under `λ` and
   `hypAlpha M j` (`j ∈ {1, 2}`) under `ν`, with `M = 2m − 1` (`A`) or `m − 1` (`B`), so
   Stage 6's Lemma 4.8 (`hellinger_hypAlpha_hypBeta_le`) gives `H² ≤ 9/(4M)`. The block
   `1^{k−1}` of `A` is a two-point law against a point mass: `H² ≤ 1/(2m + 1)`
   (`hellSq_qOne_le`).
5. Summing over the `2^{k−1}` blocks of each matrix: `H² ≤ 2^{k−1}(9/(4(2m−1)) + 9/(4(m−1)))`,
   so `‖λ^{ff'} − ν^{ff'}‖₁² ≤ 8 H² ≤ 27 · 2^k / m` for `m ≥ 2` (`lemma49`). The constant is
   `√27 ≈ 5.2` (the paper's `c` is not explicit; the outline's estimate is `5`).
-/

namespace CommunicationComplexity.NOF.DisjRand

open Finset

namespace St

open P1

variable {k : ℕ}

/-! ### Finite distributions -/

/-- **Mixtures of the same family**: `‖Σ_θ p θ a_θ − Σ_θ q θ a_θ‖₁ ≤ Σ_θ |p θ − q θ|` when the
`a_θ` are nonnegative with total mass at most `1`. -/
theorem l1_mix_le {Θ Ω : Type*} [Fintype Θ] [Fintype Ω] (p q : Θ → ℝ) (a : Θ → Ω → ℝ)
    (ha : ∀ θ x, 0 ≤ a θ x) (ha1 : ∀ θ, ∑ x, a θ x ≤ 1) :
    ∑ x, |∑ θ, p θ * a θ x - ∑ θ, q θ * a θ x| ≤ ∑ θ, |p θ - q θ| := by
  calc ∑ x, |∑ θ, p θ * a θ x - ∑ θ, q θ * a θ x|
      = ∑ x, |∑ θ, (p θ - q θ) * a θ x| := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_sub_distrib]
        simp only [sub_mul]
    _ ≤ ∑ x, ∑ θ, |p θ - q θ| * a θ x := by
        refine Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun θ _ => ?_
        rw [abs_mul, abs_of_nonneg (ha θ x)]
    _ = ∑ θ, |p θ - q θ| * ∑ x, a θ x := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ θ, |p θ - q θ| := by
        refine Finset.sum_le_sum fun θ _ => ?_
        calc |p θ - q θ| * ∑ x, a θ x ≤ |p θ - q θ| * 1 :=
              mul_le_mul_of_nonneg_left (ha1 θ) (abs_nonneg _)
          _ = |p θ - q θ| := mul_one _

/-- For distributions, `H² = ½ Σ (√p − √q)²`. -/
theorem hellSq_eq_half {Ω : Type*} [Fintype Ω] {p q : Ω → ℝ} (hp : IsDist p) (hq : IsDist q) :
    hellSq p q = (∑ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) / 2 := by
  have h : ∀ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 =
      p x + q x - 2 * Real.sqrt (p x * q x) := by
    intro x
    rw [sub_sq, Real.sq_sqrt (hp.1 x), Real.sq_sqrt (hq.1 x), Real.sqrt_mul (hp.1 x)]
    ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp.2, hq.2, ← Finset.mul_sum]
  unfold hellSq bhatt
  ring

theorem isDist_piDist {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ} (hμ : ∀ i, IsDist (μ i)) : IsDist (piDist μ) :=
  ⟨fun x => Finset.prod_nonneg fun i _ => (hμ i).1 _, by
    rw [sum_piDist]; exact Finset.prod_eq_one fun i _ => (hμ i).2⟩

theorem isDist_prod {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] {μ₁ : Ω₁ → ℝ} {μ₂ : Ω₂ → ℝ}
    (h₁ : IsDist μ₁) (h₂ : IsDist μ₂) : IsDist (fun x : Ω₁ × Ω₂ => μ₁ x.1 * μ₂ x.2) :=
  ⟨fun x => mul_nonneg (h₁.1 _) (h₂.1 _), by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, h₂.2, mul_one, h₁.2]⟩

/-- Tensorization for a product of two distributions. -/
theorem hellSq_prod_le {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] {μ₁ ν₁ : Ω₁ → ℝ}
    {μ₂ ν₂ : Ω₂ → ℝ} (hμ₁ : IsDist μ₁) (hν₁ : IsDist ν₁) (hμ₂ : IsDist μ₂) (hν₂ : IsDist ν₂) :
    hellSq (fun x : Ω₁ × Ω₂ => μ₁ x.1 * μ₂ x.2) (fun x => ν₁ x.1 * ν₂ x.2) ≤
      hellSq μ₁ ν₁ + hellSq μ₂ ν₂ := by
  have hb : bhatt (fun x : Ω₁ × Ω₂ => μ₁ x.1 * μ₂ x.2) (fun x => ν₁ x.1 * ν₂ x.2) =
      bhatt μ₁ ν₁ * bhatt μ₂ ν₂ := by
    unfold bhatt
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← Real.sqrt_mul (mul_nonneg (hμ₁.1 a) (hν₁.1 a))]
    congr 1
    ring
  have h1 := bhatt_le_one hμ₁ hν₁
  have h2 := bhatt_le_one hμ₂ hν₂
  have h3 := bhatt_nonneg μ₁ ν₁
  have h4 := bhatt_nonneg μ₂ ν₂
  unfold hellSq
  rw [hb]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/-! ### The block laws are distributions -/

theorem hypAlpha_zero {M j : ℕ} (hj : j = 1 ∨ j = 2) : hypAlpha M j 0 = 0 :=
  hypAlpha_of_lt (by omega)

theorem isDist_beta (M n : ℕ) (hn : n = M + 3) : IsDist (fun c : Fin n => hypBeta M c) :=
  ⟨fun _ => hypBeta_nonneg _ _, sum_fin_hypBeta M n hn⟩

theorem isDist_alpha {M n j : ℕ} (hn : n = M + 3) (hj : j = 1 ∨ j = 2) :
    IsDist (fun c : Fin n => hypAlpha M j c) :=
  ⟨fun _ => An.hypAlpha_nonneg _ _ _, by
    rw [sum_fin_eq M n hn (fun c => hypAlpha M j c), hypAlpha_zero hj, sum_hypAlpha hj,
      zero_add]⟩

theorem jA_cases (f f' : Bool) (z : Col (k - 1)) : jA f f' z = 1 ∨ jA f f' z = 2 := by
  unfold jA; split_ifs <;> simp

theorem jB_cases (i f f' : Bool) (z : Col (k - 1)) : jB i f f' z = 1 ∨ jB i f f' z = 2 := by
  unfold jB; split_ifs <;> simp

theorem isDist_point (n : ℕ) (hn : 1 ≤ n) :
    IsDist (fun c : Fin n => if (c : ℕ) = 0 then (1 : ℝ) else 0) := by
  refine ⟨fun c => by dsimp only; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp
  · intro c _ hc
    rw [ite_eq_right]
    intro h; exact hc (Fin.ext h)
  · simp

theorem qOne_nonneg (m : ℕ) (f f' : Bool) (j : ℕ) : 0 ≤ qOne m f f' j := by
  unfold qOne; split_ifs <;> positivity

theorem isDist_qLA {m : ℕ} (hm : 1 ≤ m) (f f' : Bool) (z : Col (k - 1)) :
    IsDist (fun c : Fin (2 * m + 2) => qLA k m f f' z c) := by
  refine ⟨fun c => ?_, sum_fin_qLA m hm f f' z⟩
  unfold qLA; split_ifs
  · exact qOne_nonneg _ _ _ _
  · exact hypBeta_nonneg _ _

theorem isDist_qNA {m : ℕ} (hm : 1 ≤ m) (f f' : Bool) (z : Col (k - 1)) :
    IsDist (fun c : Fin (2 * m + 2) => qNA k m f f' z c) := by
  unfold qNA
  by_cases hz : z = allOnes (k - 1)
  · simp only [hz, ↓reduceIte]; exact isDist_point _ (by omega)
  · simp only [hz, ↓reduceIte]; exact isDist_alpha (by omega) (jA_cases f f' z)

theorem isDist_qNB (i : Bool) {m : ℕ} (hm : 1 ≤ m) (f f' : Bool) (z : Col (k - 1)) :
    IsDist (fun c : Fin (m + 2) => qNB i m f f' z c) :=
  isDist_alpha (by omega) (jB_cases i f f' z)

/-! ### The block Hellinger distances -/

/-- **Lemma 4.8 on a block**: `H²(hypBeta M, hypAlpha M j) ≤ 9/(4M)` on `Fin (M + 3)`. -/
theorem hellSq_beta_alpha_le {M n j : ℕ} (hM : 1 ≤ M) (hn : n = M + 3) (hj : j = 1 ∨ j = 2) :
    hellSq (fun c : Fin n => hypBeta M c) (fun c : Fin n => hypAlpha M j c) ≤ 9 / (4 * M) := by
  rw [hellSq_eq_half (isDist_beta M n hn) (isDist_alpha hn hj),
    sum_fin_eq M n hn (fun c => (Real.sqrt (hypBeta M c) - Real.sqrt (hypAlpha M j c)) ^ 2),
    hypBeta_zero, hypAlpha_zero hj]
  have h := hellinger_hypAlpha_hypBeta_le hM hj
  have hsw : ∑ c ∈ Icc 1 (M + 2), (Real.sqrt (hypBeta M c) - Real.sqrt (hypAlpha M j c)) ^ 2 =
      ∑ c ∈ Icc 1 (M + 2), (Real.sqrt (hypAlpha M j c) - Real.sqrt (hypBeta M c)) ^ 2 :=
    Finset.sum_congr rfl fun c _ => by ring
  rw [hsw]
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [Real.sqrt_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have : 9 / (2 * (M : ℝ)) * (4 * M) = 18 := by field_simp; ring
  nlinarith

/-- The block `1^{k−1}` of `A`: a two-point law against the point mass at `0`. -/
theorem hellSq_qOne_le (m : ℕ) (f f' : Bool) :
    hellSq (fun c : Fin (2 * m + 2) => qOne m f f' c)
      (fun c : Fin (2 * m + 2) => if (c : ℕ) = 0 then (1 : ℝ) else 0) ≤ 1 / (2 * m + 1) := by
  have hb : bhatt (fun c : Fin (2 * m + 2) => qOne m f f' c)
      (fun c : Fin (2 * m + 2) => if (c : ℕ) = 0 then (1 : ℝ) else 0) =
        Real.sqrt (qOne m f f' 0) := by
    unfold bhatt
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro c _ hc
      have : (c : ℕ) ≠ 0 := fun h => hc (Fin.ext h)
      simp [this]
    · simp
  have h0 : 0 ≤ qOne m f f' 0 := qOne_nonneg _ _ _ _
  have hz : qOne m f f' 0 = if f = true ∧ f' = true then (2 * m : ℝ) / (2 * m + 1) else 1 := by
    simp [qOne]
  have h1 : qOne m f f' 0 ≤ 1 := by
    rw [hz]
    split_ifs
    · rw [div_le_one (by positivity)]; linarith
    · rfl
  have hsq : qOne m f f' 0 ≤ Real.sqrt (qOne m f f' 0) := by
    calc qOne m f f' 0 = Real.sqrt (qOne m f f' 0) * Real.sqrt (qOne m f f' 0) :=
          (Real.mul_self_sqrt h0).symm
      _ ≤ Real.sqrt (qOne m f f' 0) * 1 :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr h1) (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  have hq : 1 - qOne m f f' 0 ≤ 1 / (2 * m + 1) := by
    have hpos : (0 : ℝ) < 2 * m + 1 := by positivity
    rw [hz]
    split_ifs
    · rw [show (1 : ℝ) - 2 * m / (2 * m + 1) = 1 / (2 * m + 1) by field_simp; ring]
    · simp only [sub_self]; positivity
  unfold hellSq
  rw [hb]
  linarith

/-- Every block of `A`: `H² ≤ 9/(4(2m − 1))`. -/
theorem hellSq_blockA_le {m : ℕ} (hm : 1 ≤ m) (f f' : Bool) (z : Col (k - 1)) :
    hellSq (fun c : Fin (2 * m + 2) => qLA k m f f' z c)
      (fun c : Fin (2 * m + 2) => qNA k m f f' z c) ≤ 9 / (4 * ((2 * m - 1 : ℕ) : ℝ)) := by
  have hM : (1 : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * m - 1 by omega)
  have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  unfold qLA qNA
  by_cases hz : z = allOnes (k - 1)
  · simp only [hz, ↓reduceIte]
    refine (hellSq_qOne_le m f f').trans ?_
    rw [hcast] at hM ⊢
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  · simp only [hz, ↓reduceIte]
    exact hellSq_beta_alpha_le (by omega) (by omega) (jA_cases f f' z)

/-! ### Lemma 4.9 -/

/-- The weights of `λ^{ff'}` and `ν^{ff'}` on pattern counts `(c, c')`. -/
noncomputable def pLam (k m : ℕ) (f f' : Bool)
    (c : (Col (k - 1) → Fin (2 * m + 2)) × (Col (k - 1) → Fin (m + 2))) : ℝ :=
  (∏ z, qLA k m f f' z (c.1 z)) * ∏ z, hypBeta (m - 1) (c.2 z)

/-- The weights of `ν^{i,ff'}` on pattern counts. -/
noncomputable def pNu (i : Bool) (k m : ℕ) (f f' : Bool)
    (c : (Col (k - 1) → Fin (2 * m + 2)) × (Col (k - 1) → Fin (m + 2))) : ℝ :=
  (∏ z, qNA k m f f' z (c.1 z)) * ∏ z, qNB i m f f' z (c.2 z)

/-- The common family: `arrW (GA f f' c) ⊗ arrW (GB f f' c')`. -/
noncomputable def aMix (k m : ℕ) (f f' : Bool)
    (c : (Col (k - 1) → Fin (2 * m + 2)) × (Col (k - 1) → Fin (m + 2))) (x : LamSpace k m) : ℝ :=
  arrW (GA k m f f' fun z => (c.1 z : ℕ)) x.1 * arrW (GB k m f f' fun z => (c.2 z : ℕ)) x.2

theorem lamAB_eq (hk : 1 ≤ k) {m : ℕ} (hm : 1 ≤ m) (f f' : Bool) (x : LamSpace k m) :
    lamA k m f f' x.1 * lamB k m f f' x.2 = ∑ c, pLam k m f f' c * aMix k m f f' c x := by
  rw [lamA_eq hk hm, lamB_eq hk hm, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  simp only [pLam, aMix]
  ring

theorem nuAB_eq (hk : 1 ≤ k) (i : Bool) {m : ℕ} (hm : 1 ≤ m) (f f' : Bool) (x : LamSpace k m) :
    nuA k m f f' x.1 * nuB i k m f f' x.2 = ∑ c, pNu i k m f f' c * aMix k m f f' c x := by
  rw [nuA_eq hk hm, nuB_eq hk i hm, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  simp only [pNu, aMix]
  ring

theorem aMix_nonneg (k m : ℕ) (f f' : Bool) (c) (x : LamSpace k m) : 0 ≤ aMix k m f f' c x :=
  mul_nonneg (arrW_nonneg _ _) (arrW_nonneg _ _)

theorem sum_aMix_le (k m : ℕ) (f f' : Bool) (c) : ∑ x : LamSpace k m, aMix k m f f' c x ≤ 1 := by
  unfold aMix
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  calc (∑ i, arrW (GA k m f f' fun z => (c.1 z : ℕ)) i) *
        ∑ i, arrW (GB k m f f' fun z => (c.2 z : ℕ)) i ≤ 1 * 1 :=
        mul_le_mul (sum_arrW_le_one _) (sum_arrW_le_one _)
          (Finset.sum_nonneg fun _ _ => arrW_nonneg _ _) zero_le_one
    _ = 1 := one_mul 1

theorem card_col (j : ℕ) : (Fintype.card (Col j) : ℝ) = 2 ^ j := by
  simp [Col]

/-- The Hellinger distance of the pattern-count weights given `f, f'`. -/
theorem hellSq_pLam_pNu_le (i : Bool) {m : ℕ} (hm : 2 ≤ m) (f f' : Bool) :
    hellSq (pLam k m f f') (pNu i k m f f') ≤
      2 ^ (k - 1) * (9 / (4 * ((2 * m - 1 : ℕ) : ℝ)) + 9 / (4 * ((m - 1 : ℕ) : ℝ))) := by
  have hm1 : 1 ≤ m := by omega
  have hA := hellSq_piDist_le (fun z => isDist_qLA (k := k) hm1 f f' z)
    (fun z => isDist_qNA (k := k) hm1 f f' z)
  have hB := hellSq_piDist_le (fun z => isDist_beta (m - 1) (m + 2) (by omega) : ∀ _z : Col (k - 1),
      IsDist (fun c : Fin (m + 2) => hypBeta (m - 1) c))
    (fun z => isDist_qNB (k := k) i hm1 f f' z)
  have hP := hellSq_prod_le (isDist_piDist fun z => isDist_qLA (k := k) hm1 f f' z)
    (isDist_piDist fun z => isDist_qNA (k := k) hm1 f f' z)
    (isDist_piDist (fun z => isDist_beta (m - 1) (m + 2) (by omega) : ∀ _z : Col (k - 1),
      IsDist (fun c : Fin (m + 2) => hypBeta (m - 1) c)))
    (isDist_piDist fun z => isDist_qNB (k := k) i hm1 f f' z)
  have hA' : ∑ z : Col (k - 1), hellSq (fun c : Fin (2 * m + 2) => qLA k m f f' z c)
      (fun c : Fin (2 * m + 2) => qNA k m f f' z c) ≤
      2 ^ (k - 1) * (9 / (4 * ((2 * m - 1 : ℕ) : ℝ))) := by
    refine (Finset.sum_le_sum fun z _ => hellSq_blockA_le hm1 f f' z).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_col]
  have hB' : ∑ z : Col (k - 1), hellSq (fun c : Fin (m + 2) => hypBeta (m - 1) c)
      (fun c : Fin (m + 2) => qNB i m f f' z c) ≤ 2 ^ (k - 1) * (9 / (4 * ((m - 1 : ℕ) : ℝ))) := by
    refine (Finset.sum_le_sum fun z _ => hellSq_beta_alpha_le (by omega) (by omega)
      (jB_cases i f f' z)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_col]
  have heq : pLam k m f f' = fun x => piDist (fun z (c : Fin (2 * m + 2)) => qLA k m f f' z c) x.1 *
      piDist (fun _z (c : Fin (m + 2)) => hypBeta (m - 1) c) x.2 := rfl
  have heq' : pNu i k m f f' = fun x =>
      piDist (fun z (c : Fin (2 * m + 2)) => qNA k m f f' z c) x.1 *
      piDist (fun z (c : Fin (m + 2)) => qNB i m f f' z c) x.2 := rfl
  rw [heq, heq']
  refine hP.trans ?_
  rw [mul_add]
  exact add_le_add (hA.trans hA') (hB.trans hB')

/-- `‖λ^{ff'} − ν^{i,ff'}‖₁² ≤ 27 · 2^k / m` for `m ≥ 2`. -/
theorem l1_ff_sq_le (hk : 2 ≤ k) (i : Bool) {m : ℕ} (hm : 2 ≤ m) (f f' : Bool) :
    (∑ x : LamSpace k m, |lamA k m f f' x.1 * lamB k m f f' x.2 -
        nuA k m f f' x.1 * nuB i k m f f' x.2|) ^ 2 ≤ 27 * 2 ^ k / m := by
  have hk1 : 1 ≤ k := by omega
  have hm1 : 1 ≤ m := by omega
  simp only [lamAB_eq hk1 hm1, nuAB_eq hk1 i hm1]
  have h1 := l1_mix_le (pLam k m f f') (pNu i k m f f') (aMix k m f f') (aMix_nonneg k m f f')
    (sum_aMix_le k m f f')
  have hdL : IsDist (pLam k m f f') :=
    isDist_prod (isDist_piDist fun z => isDist_qLA (k := k) hm1 f f' z)
      (isDist_piDist (fun z => isDist_beta (m - 1) (m + 2) (by omega) : ∀ _z : Col (k - 1),
        IsDist (fun c : Fin (m + 2) => hypBeta (m - 1) c)))
  have hdN : IsDist (pNu i k m f f') :=
    isDist_prod (isDist_piDist fun z => isDist_qNA (k := k) hm1 f f' z)
      (isDist_piDist fun z => isDist_qNB (k := k) i hm1 f f' z)
  have h2 := l1_sq_le_eight_hellSq hdL hdN
  have h3 := hellSq_pLam_pNu_le (k := k) i hm f f'
  have h0 : 0 ≤ ∑ x : LamSpace k m, |∑ c, pLam k m f f' c * aMix k m f f' c x -
      ∑ c, pNu i k m f f' c * aMix k m f f' c x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h4 : (∑ x : LamSpace k m, |∑ c, pLam k m f f' c * aMix k m f f' c x -
      ∑ c, pNu i k m f f' c * aMix k m f f' c x|) ^ 2 ≤
      (∑ c, |pLam k m f f' c - pNu i k m f f' c|) ^ 2 := pow_le_pow_left₀ h0 h1 2
  refine h4.trans (h2.trans ?_)
  -- arithmetic: 8 · 2^{k−1} (9/(4(2m−1)) + 9/(4(m−1))) ≤ 27 · 2^k / m
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have c1 : ((2 * m - 1 : ℕ) : ℝ) = 2 * m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c2 : ((m - 1 : ℕ) : ℝ) = m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hpow : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [c1, c2] at h3
  have hP : (0 : ℝ) < 2 ^ (k - 1) := by positivity
  have hb : 9 / (4 * (2 * (m : ℝ) - 1)) + 9 / (4 * ((m : ℝ) - 1)) ≤ 27 / (8 * m) * 2 := by
    have e1 : 9 / (4 * (2 * (m : ℝ) - 1)) ≤ 9 / (4 * m) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
    have e2 : 9 / (4 * ((m : ℝ) - 1)) ≤ 18 / (4 * m) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
    have e3 : 27 / (8 * (m : ℝ)) * 2 = 9 / (4 * m) + 18 / (4 * m) := by
      field_simp; ring
    linarith
  calc 8 * hellSq (pLam k m f f') (pNu i k m f f')
      ≤ 8 * (2 ^ (k - 1) * (9 / (4 * (2 * (m : ℝ) - 1)) + 9 / (4 * ((m : ℝ) - 1)))) := by
        linarith
    _ ≤ 8 * (2 ^ (k - 1) * (27 / (8 * m) * 2)) := by gcongr
    _ = 27 * 2 ^ k / m := by rw [hpow]; field_simp

/-- **[She13] Lemma 4.9**: `‖λ_{k,m} − ν^i_{k,m}‖₁ ≤ √(27 · 2^k / m)` for `k ≥ 2`, `m ≥ 2`. -/
theorem lemma49 (hk : 2 ≤ k) (i : Bool) {m : ℕ} (hm : 2 ≤ m) :
    ∑ x : LamSpace k m, |lam k m x - nu i k m x| ≤ Real.sqrt (27 * 2 ^ k / m) := by
  have hk1 : 1 ≤ k := by omega
  have hff : ∀ f f' : Bool, ∑ x : LamSpace k m, |lamA k m f f' x.1 * lamB k m f f' x.2 -
      nuA k m f f' x.1 * nuB i k m f f' x.2| ≤ Real.sqrt (27 * 2 ^ k / m) := fun f f' =>
    Real.le_sqrt_of_sq_le (l1_ff_sq_le hk i hm f f')
  calc ∑ x : LamSpace k m, |lam k m x - nu i k m x|
      = ∑ x : LamSpace k m, |∑ f : Bool, ∑ f' : Bool, (lamA k m f f' x.1 * lamB k m f f' x.2 -
          nuA k m f f' x.1 * nuB i k m f f' x.2) / 4| := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [lam_eq hk1, nu_eq]
        simp only [Fintype.sum_bool]
        ring_nf
    _ ≤ ∑ x : LamSpace k m, ∑ f : Bool, ∑ f' : Bool, |lamA k m f f' x.1 * lamB k m f f' x.2 -
          nuA k m f f' x.1 * nuB i k m f f' x.2| / 4 := by
        refine Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun f _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun f' _ => ?_
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ = ∑ f : Bool, ∑ f' : Bool, (∑ x : LamSpace k m, |lamA k m f f' x.1 * lamB k m f f' x.2 -
          nuA k m f f' x.1 * nuB i k m f f' x.2|) / 4 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f' _ => ?_
        rw [Finset.sum_div]
    _ ≤ ∑ _f : Bool, ∑ _f' : Bool, Real.sqrt (27 * 2 ^ k / m) / 4 := by
        gcongr with f _ f' _
        exact hff f f'
    _ = Real.sqrt (27 * 2 ^ k / m) := by
        simp only [Fintype.sum_bool]; ring

end St

end CommunicationComplexity.NOF.DisjRand
