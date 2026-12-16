import CommunicationComplexity.Bounds.SubpolyRank.Samples.Pins

/-!
# §5.5 (comparing the two experiments): the moment step and the choice of scales

Scalar steps of §5.5 of Luo's *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon
2612.02635v1).

* `moment_shift`: the second line of (5.7) (lines 1063 and 1068). From the moment bound (5.4),
  `E_{π,π} (f + c)^l ≤ 2 δ^{-2} (64 l δ^{-4}/κ + c)^l` for `c ≥ 0`. The paper uses the `L^l`
  triangle inequality and `(l!)^{1/l} ≤ l`; we expand `(f + c)^l` binomially and use `m! ≤ l^m`
  for `m ≤ l`, which gives the same bound.
* `exists_good_scale`: the telescoping argument for one label (lines 1071–1076). If
  `t_{j+1} = 2 t_j`, `0 ≤ m_{t_j}` and `m_{t_0} ≤ t_0 L`, and `J` scales give
  `J x / 1000 ≥ 2 L`, then some scale `j < J` has `2 m_{t_j} - m_{t_{j+1}} ≤ t_j x / 1000`.
* `exists_heavy`: the common scale, by averaging over the labels (line 1077): if every label of
  positive mass is good at some scale of a nonempty finite set `s`, one scale is good on a set
  of mass at least `1/|s|`.
* `exists_bin`: binning (lines 1077–1079): two quantities in `[0, R]`, binned into intervals of
  length `h`, have a pair of bins `[a, a + h) × [b, b + h)` that keeps at least a
  `(⌊R/h⌋ + 1)^{-2}` fraction of the mass.
-/

namespace CommunicationComplexity.SubpolyRank.Samples.Compare

section Moment

variable {Z α β : Type*} [Fintype Z] [Fintype α] [Fintype β]

theorem dl_pos {κ : ℝ} (hκ : 0 < κ) : 0 < dl κ := Real.rpow_pos_of_pos hκ _

theorem dl_le_one {κ : ℝ} (hκ : 1 ≤ κ) : dl κ ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hκ (by norm_num)

/-- **(5.7), second line**: `E_{π,π} (f + c)^l ≤ 2 δ^{-2} (l · 64 δ^{-4}/κ + c)^l`. -/
theorem moment_shift {κ : ℝ} (hκ : 1 ≤ κ) {π : FinDist Z} {P : Matrix (α × β) (α × β) ℝ}
    {ξ : Z → α → ℝ} {υ : Z → β → ℝ} (hm : MomentBound κ π P ξ υ) {c : ℝ} (hc : 0 ≤ c)
    (l : ℕ) :
    ∑ i, ∑ j, π.prob i * π.prob j * (pairResp P (ξ i) (υ j) + c) ^ l ≤
      2 * (dl κ ^ 2)⁻¹ * (l * (64 * (dl κ ^ 4)⁻¹ / κ) + c) ^ l := by
  set D : ℝ := 64 * (dl κ ^ 4)⁻¹ / κ with hD
  have hδ0 : 0 < dl κ := dl_pos (by linarith)
  have hD0 : 0 ≤ D := by positivity
  have hδ2 : 1 ≤ (dl κ ^ 2)⁻¹ :=
    one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ hδ0.le (dl_le_one hκ))
  -- the moments, with `m! ≤ l^m`
  have hE : ∀ m ∈ Finset.range (l + 1),
      ∑ i, ∑ j, π.prob i * π.prob j * pairResp P (ξ i) (υ j) ^ m ≤
        2 * (dl κ ^ 2)⁻¹ * (l * D) ^ m := fun m hmem => by
    have hml : m ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      simp only [pow_zero, mul_one]
      have : ∑ i, ∑ j, π.prob i * π.prob j = 1 := by
        simp only [← Finset.mul_sum, π.sum_eq_one, mul_one]
      rw [this]
      linarith
    · refine (hm m hpos).trans ?_
      have hfac : (m.factorial : ℝ) ≤ (l : ℝ) ^ m := by
        have h1 : m.factorial ≤ m ^ m := Nat.factorial_le_pow m
        have h2 : m ^ m ≤ l ^ m := Nat.pow_le_pow_left hml m
        exact_mod_cast h1.trans h2
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity))
        (pow_nonneg hD0 _)
  calc ∑ i, ∑ j, π.prob i * π.prob j * (pairResp P (ξ i) (υ j) + c) ^ l
      = ∑ m ∈ Finset.range (l + 1), (∑ i, ∑ j, π.prob i * π.prob j *
          pairResp P (ξ i) (υ j) ^ m) * (c ^ (l - m) * l.choose m) := by
        simp only [add_pow, Finset.mul_sum]
        refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
        refine Finset.sum_comm.trans ?_
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ m ∈ Finset.range (l + 1), 2 * (dl κ ^ 2)⁻¹ * (l * D) ^ m *
          (c ^ (l - m) * l.choose m) :=
        Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (hE m hm) (by positivity)
    _ = 2 * (dl κ ^ 2)⁻¹ * (l * D + c) ^ l := by
        rw [add_pow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring

end Moment

section Scales

/-- **The telescoping choice of a scale for one label** (lines 1071–1076). -/
theorem exists_good_scale (M T : ℕ → ℝ) (hT : ∀ j, T (j + 1) = 2 * T j) (hT0 : ∀ j, 0 < T j)
    (hM : ∀ j, 0 ≤ M j) {L x : ℝ} (hML : M 0 ≤ T 0 * L) {J : ℕ} (hJ : 1 ≤ J)
    (hJL : 2 * L ≤ J * x / 1000) :
    ∃ j < J, 2 * M j - M (j + 1) ≤ T j * x / 1000 := by
  by_contra hcon
  push Not at hcon
  have htel : ∑ j ∈ Finset.range J, (2 * M j - M (j + 1)) / T j =
      2 * (M 0 / T 0) - 2 * (M J / T J) := by
    rw [← Finset.sum_range_sub' (fun j => 2 * (M j / T j)) J]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT j]
    have := hT0 j
    field_simp
  have hlow : ∑ j ∈ Finset.range J, x / 1000 < ∑ j ∈ Finset.range J, (2 * M j - M (j + 1)) / T j :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun j hj => by
      rw [lt_div_iff₀ (hT0 j)]
      have := hcon j (Finset.mem_range.mp hj)
      linarith
  rw [htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlow
  have h1 : M 0 / T 0 ≤ L := by rw [div_le_iff₀ (hT0 0)]; linarith
  have h2 : 0 ≤ M J / T J := div_nonneg (hM J) (hT0 J).le
  have : (J : ℝ) * (x / 1000) = J * x / 1000 := by ring
  linarith

/-- **The common scale** (line 1077): averaging over the labels. -/
theorem exists_heavy {Z ι : Type*} [Fintype Z] (π : FinDist Z) (s : Finset ι) (hs : s.Nonempty)
    (good : ι → Z → Prop) [∀ j, DecidablePred (good j)]
    (hcover : ∀ i, 0 < π.prob i → ∃ j ∈ s, good j i) :
    ∃ j ∈ s, 1 / s.card ≤ ∑ i, if good j i then π.prob i else 0 := by
  have hsum : ∑ j ∈ s, (1 / s.card : ℝ) ≤ ∑ j ∈ s, ∑ i, if good j i then π.prob i else 0 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (by exact_mod_cast hs.card_pos.ne'),
      Finset.sum_comm, ← π.sum_eq_one]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (π.nonneg i).lt_or_eq with hi | hi
    · obtain ⟨j, hj, hg⟩ := hcover i hi
      refine le_trans (le_of_eq (ite_eq_left hg).symm) (Finset.single_le_sum (f := fun j =>
        if good j i then π.prob i else 0) (fun j _ => ?_) hj)
      split_ifs
      · exact π.nonneg i
      · exact le_rfl
    · rw [← hi]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp
  exact Finset.exists_le_of_sum_le hs hsum

/-- **Binning** (lines 1077–1079). -/
theorem exists_bin {Z : Type*} (w : Z → ℝ) (hw : ∀ i, 0 ≤ w i) (G : Finset Z) (u v : Z → ℝ)
    {h R : ℝ} (hh : 0 < h) (hu : ∀ i ∈ G, 0 ≤ u i ∧ u i ≤ R) (hv : ∀ i ∈ G, 0 ≤ v i ∧ v i ≤ R) :
    ∃ a b : ℝ, (∑ i ∈ G, w i) / ((⌊R / h⌋₊ + 1 : ℕ) : ℝ) ^ 2 ≤
      ∑ i ∈ G.filter (fun i => a ≤ u i ∧ u i < a + h ∧ b ≤ v i ∧ v i < b + h), w i := by
  classical
  set Nb := ⌊R / h⌋₊ + 1 with hNb
  let F : Z → ℕ × ℕ := fun i => (⌊u i / h⌋₊, ⌊v i / h⌋₊)
  set B := Finset.range Nb ×ˢ Finset.range Nb with hB
  have hmaps : ∀ i ∈ G, F i ∈ B := fun i hi => by
    have hR : 0 ≤ R := (hu i hi).1.trans (hu i hi).2
    simp only [hB, F, Finset.mem_product, Finset.mem_range, hNb]
    constructor <;> refine Nat.lt_succ_of_le (Nat.floor_le_floor ?_)
    · exact div_le_div_of_nonneg_right (hu i hi).2 hh.le
    · exact div_le_div_of_nonneg_right (hv i hi).2 hh.le
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps w
  have hBne : B.Nonempty := ⟨(0, 0), by simp [hB, hNb]⟩
  have hcard : (B.card : ℝ) = (Nb : ℝ) ^ 2 := by
    rw [hB, Finset.card_product, Finset.card_range]
    push_cast
    ring
  have hle : ∑ p ∈ B, (∑ i ∈ G, w i) / (Nb : ℝ) ^ 2 ≤
      ∑ p ∈ B, ∑ i ∈ G with F i = p, w i := by
    rw [hfib, Finset.sum_const, nsmul_eq_mul, hcard]
    have : (0 : ℝ) < (Nb : ℝ) ^ 2 := by positivity
    rw [mul_div_cancel₀ _ this.ne']
  obtain ⟨p, -, hp⟩ := Finset.exists_le_of_sum_le hBne hle
  refine ⟨p.1 * h, p.2 * h, hp.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
    fun i _ _ => hw i)⟩
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  obtain ⟨hiG, hFi⟩ := hi
  refine ⟨hiG, ?_⟩
  have hu0 : 0 ≤ u i / h := div_nonneg (hu i hiG).1 hh.le
  have hv0 : 0 ≤ v i / h := div_nonneg (hv i hiG).1 hh.le
  have h1 : (p.1 : ℝ) = ⌊u i / h⌋₊ := by rw [← hFi]
  have h2 : (p.2 : ℝ) = ⌊v i / h⌋₊ := by rw [← hFi]
  have hu1 := Nat.floor_le hu0
  have hu2 := Nat.lt_floor_add_one (u i / h)
  have hv1 := Nat.floor_le hv0
  have hv2 := Nat.lt_floor_add_one (v i / h)
  rw [← h1, le_div_iff₀ hh] at hu1
  rw [← h1, div_lt_iff₀ hh] at hu2
  rw [← h2, le_div_iff₀ hh] at hv1
  rw [← h2, div_lt_iff₀ hh] at hv2
  refine ⟨hu1, by linarith, hv1, by linarith⟩

end Scales

end CommunicationComplexity.SubpolyRank.Samples.Compare
