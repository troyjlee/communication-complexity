import CommunicationComplexity.Bounds.SubpolyRank.Construct.Structural.Factor

/-!
# The norm bounds of §4.3: `‖Δ₂‖ ≤ 1` (4.5) and `‖𝒜_u‖ ≤ 1`

Luo §4.3, lines 629–632 and 654–658 ((4.5)); milestone-0 report F35 and F41.

* **One slot** (`norm_anaM_one_le`): `𝒜_1` has at most one nonzero entry in each row (the output
  is `κ = ν + ω`), and the squared entries of a column `κ` are
  `(β^{|ν|} d_{|κ - ν|} mulCoef(ν, κ - ν)/d_{|κ|})²` over the divisors `ν` of `κ`. As
  `d_{|κ|-j} ≤ 16^j d_{|κ|}` and, by Vandermonde's identity, the squares `mulCoef(ν, κ - ν)²` sum to
  one over each degree `j` (multiplication of fixed degrees is a symmetric projection), the column
  sums are at most `∑_{j ≥ 1} (16 |β|)^{2j} ≤ ∑_{j ≥ 1} 4^{-j} < 1` for `|β| ≤ 1/32`.
* **(4.5)** (`norm_d2G_le_one`): `Δ₂` has at most one nonzero entry in each column, and the
  squared entries of the row of a moment `ν` of degree `l` sum to
  `∑_i (binom(l, i) x^i y^{l-i})²` with `x = β_u/β_a = a²/u²`, `y = β_u/β_c = c²/u²`
  (Vandermonde again); since `∑_i binom(l, i) x^i y^{l-i} = (x + y)^l ≤ 1`, this is at most one.
  This is the paper's degree-`l` cost `((a² + c²)/(a + c)²)^l ≤ 1`, in squared form.
* **`‖𝒜_u‖ ≤ 1`** (`norm_anaM_le_one`) for `β = β_u` and `u ≥ 1`, by induction on `u` through the
  factorization `𝒜_{k+1} = Δ₂ (𝒜_k ⊗ 𝒜_1)` (`anaM_split`): `‖F ⊗ G‖ ≤ ‖F‖ ‖G‖`. The paper bounds
  `‖𝒜_u‖` directly by `∑_{l ≥ u} 4^u (16 u β_u)^l < 1`; the induction avoids the multinomial
  estimates of that route and gives the same conclusion.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Structural

open Heat Finset
open scoped InnerProductSpace

variable {τ : Type} [Fintype τ] [DecidableEq τ] {gr : τ → ℕ} {base : Finset τ} {g : ℕ}

/-! ### A sum of squares bounded by a binomial sum -/

/-- For `x, y ≥ 0` with `x + y ≤ 1`: `∑_i (binom(l, i) x^i y^{l-i})² ≤ 1`. -/
theorem sum_sq_binom_le_one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) (l : ℕ) :
    ∑ i ∈ range (l + 1), (x ^ i * y ^ (l - i) * (l.choose i : ℝ)) ^ 2 ≤ 1 := by
  set t : ℕ → ℝ := fun i => x ^ i * y ^ (l - i) * (l.choose i : ℝ) with ht
  have ht0 : ∀ i, 0 ≤ t i := fun i => by positivity
  have hsum : ∑ i ∈ range (l + 1), t i ≤ 1 := by
    rw [ht, ← add_pow]
    exact pow_le_one₀ (add_nonneg hx hy) hxy
  calc ∑ i ∈ range (l + 1), t i ^ 2 ≤ ∑ i ∈ range (l + 1), t i := by
        refine sum_le_sum fun i hi => ?_
        have h1 : t i ≤ 1 := (single_le_sum (fun j _ => ht0 j) hi).trans hsum
        nlinarith [ht0 i]
    _ ≤ 1 := hsum

/-! ### One slot -/

theorem synthCond_one {ν : τ → ℕ} {ω : Fin 1 → Option (Fin (nB gr base g))}
    {κ : Fin 1 → Fin (nB gr base g)} (h : SynthCond gr base g ν ω κ) :
    ν = bmon gr base g (κ 0) - omon gr base g (ω 0) ∧ ν ≤ bmon gr base g (κ 0) ∧
      omon gr base g (ω 0) = bmon gr base g (κ 0) - ν ∧ 0 < mdeg ν := by
  have hν : ν = bmon gr base g (κ 0) - omon gr base g (ω 0) := by
    rw [← h.2, Fin.sum_univ_one]
  refine ⟨hν, ?_, ?_, ?_⟩
  · rw [hν]; exact fun v => Nat.sub_le _ _
  · rw [hν, sub_sub_of_le (h.1 0).1]
  · rw [hν]; exact (h.1 0).2

/-- The squared entry of `𝒜_1` on its support, as a function of the moment. -/
noncomputable def oneVal (β : ℝ) (K P : τ → ℕ) : ℝ :=
  (β ^ mdeg P * (damp (mdeg (K - P)) * mulCoef P (K - P) / damp (mdeg K))) ^ 2

theorem synthEntry_one_sq (β : ℝ) {ν : τ → ℕ} {ω : Fin 1 → Option (Fin (nB gr base g))}
    {κ : Fin 1 → Fin (nB gr base g)} (h : SynthCond gr base g ν ω κ) :
    synthEntry gr base g β ν ω κ ^ 2 = oneVal β (bmon gr base g (κ 0)) ν := by
  obtain ⟨h1, h2, h3, -⟩ := synthCond_one h
  rw [synthEntry_of_cond h, synthVal, splitCoef_one ν _ h1.symm, Fin.prod_univ_one, oneVal, h3,
    sub_sub_of_le h2, mul_one]

omit [DecidableEq τ] in
/-- `oneVal β K P ≤ (1/4)^{|P|} mulCoef(P, K - P)²` for `P ≤ K` and `|β| ≤ 1/32`. -/
theorem oneVal_le {β : ℝ} (hβ : |β| ≤ 1 / 32) {K P : τ → ℕ} (hP : P ≤ K) :
    oneVal β K P ≤ (1 / 4) ^ mdeg P * mulCoef P (K - P) ^ 2 := by
  have hd : mdeg (K - P) + mdeg P = mdeg K := by
    rw [mdeg_sub hP]; exact Nat.sub_add_cancel (mdeg_mono hP)
  have hdamp := damp_le (mdeg (K - P)) (mdeg P)
  rw [hd] at hdamp
  have hdK := damp_pos (mdeg K)
  have hdKP := damp_pos (mdeg (K - P))
  set r := damp (mdeg (K - P)) / damp (mdeg K) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 16 ^ mdeg P := by
    rw [hr, div_le_iff₀ hdK]; exact hdamp
  have habs : |β ^ mdeg P * r| ≤ (1 / 2) ^ mdeg P := by
    rw [abs_mul, abs_pow, abs_of_nonneg hr0]
    calc |β| ^ mdeg P * r ≤ (1 / 32) ^ mdeg P * 16 ^ mdeg P :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hβ _) hr1 hr0 (by positivity)
      _ = (1 / 2) ^ mdeg P := by rw [← mul_pow]; norm_num
  have hsq : (β ^ mdeg P * r) ^ 2 ≤ (1 / 4) ^ mdeg P := by
    calc (β ^ mdeg P * r) ^ 2 = |β ^ mdeg P * r| ^ 2 := (sq_abs _).symm
      _ ≤ ((1 / 2) ^ mdeg P) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (1 / 4) ^ mdeg P := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have heq : oneVal β K P = (β ^ mdeg P * r) ^ 2 * mulCoef P (K - P) ^ 2 := by
    rw [oneVal, hr]; field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Over the positive-degree divisors of `K`: `∑ (1/4)^{|P|} mulCoef(P, K - P)² ≤ 1`. -/
theorem sum_mulCoef_sq_le (K : τ → ℕ) :
    ∑ P ∈ box K with 0 < mdeg P, (1 / 4 : ℝ) ^ mdeg P * mulCoef P (K - P) ^ 2 ≤ 1 := by
  have hmaps : ∀ P ∈ (box K).filter (fun P => 0 < mdeg P), mdeg P ∈ range (mdeg K + 1) := by
    intro P hP
    rw [mem_range, Nat.lt_succ_iff]
    exact mdeg_mono (mem_box.1 (mem_filter.1 hP).1)
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hinner : ∀ j ∈ range (mdeg K + 1),
      ∑ P ∈ (box K).filter (fun P => 0 < mdeg P) with mdeg P = j,
          (1 / 4 : ℝ) ^ mdeg P * mulCoef P (K - P) ^ 2 =
        if j = 0 then 0 else (1 / 4 : ℝ) ^ j := by
    intro j hj
    have hjK : j ≤ mdeg K := Nat.lt_succ_iff.1 (mem_range.1 hj)
    by_cases h0 : j = 0
    · rw [ite_eq_left h0]
      refine sum_eq_zero fun P hP => ?_
      simp only [mem_filter] at hP
      omega
    · rw [ite_eq_right h0]
      have hfilt : ((box K).filter (fun P => 0 < mdeg P)).filter (fun P => mdeg P = j) =
          (box K).filter (fun P => mdeg P = j) := by
        ext P; simp only [mem_filter]
        constructor
        · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
      rw [hfilt]
      have hc : ((mdeg K).choose j : ℝ) ≠ 0 := by
        have := Nat.choose_pos hjK; positivity
      have hP : ∀ P ∈ (box K).filter (fun P => mdeg P = j),
          (1 / 4 : ℝ) ^ mdeg P * mulCoef P (K - P) ^ 2 =
            (1 / 4 : ℝ) ^ j / ((mdeg K).choose j : ℝ) * ∏ i, ((K i).choose (P i) : ℝ) := by
        intro P hP
        simp only [mem_filter] at hP
        rw [← mulCoef_sq_mul_choose (mem_box.1 hP.1), hP.2]
        field_simp
      rw [sum_congr rfl hP, ← mul_sum, sum_box_choose]
      field_simp
  rw [sum_congr rfl hinner, sum_range_succ', ite_eq_left rfl, add_zero]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, pow_succ]
  rw [← sum_mul]
  have hg : ∑ i ∈ range (mdeg K), (1 / 4 : ℝ) ^ i ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have hp : 0 ≤ (1 / 4 : ℝ) ^ mdeg K := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    nlinarith
  nlinarith

/-- The column sums of `𝒜_1`. -/
theorem sum_sq_synth_one_le (S : Finset τ) (b : ℕ) {β : ℝ} (hβ : |β| ≤ 1 / 32)
    (κ : Fin 1 → Fin (nB gr base g)) :
    ∑ q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))),
      synthEntry gr base g β q.1.1 q.2 κ ^ 2 ≤ 1 := by
  set K := bmon gr base g (κ 0) with hK
  set s := (univ : Finset (Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))))).filter
    (fun q => synthEntry gr base g β q.1.1 q.2 κ ≠ 0) with hs
  have hinj : Set.InjOn (fun q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))) => q.1.1)
      (s : Set _) := by
    intro q hq q' hq' he
    simp only [hs, mem_coe, mem_filter, mem_univ, true_and] at hq hq'
    have h1 := synthCond_one (cond_of_synthEntry_ne_zero hq)
    have h2 := synthCond_one (cond_of_synthEntry_ne_zero hq')
    simp only at he
    have ho : q.2 0 = q'.2 0 := omon_injective gr base g (by rw [h1.2.2.1, h2.2.2.1, he])
    refine Prod.ext (Subtype.ext he) (funext fun k => ?_)
    rw [Subsingleton.elim k 0]; exact ho
  calc ∑ q : Mon gr S b × (Fin 1 → Option (Fin (nB gr base g))),
        synthEntry gr base g β q.1.1 q.2 κ ^ 2
      = ∑ q ∈ s, synthEntry gr base g β q.1.1 q.2 κ ^ 2 := by
        rw [hs, sum_filter_of_ne]
        intro q _ hq h0; exact hq (by rw [h0]; ring)
    _ = ∑ q ∈ s, oneVal β K q.1.1 := by
        refine sum_congr rfl fun q hq => ?_
        simp only [hs, mem_filter, mem_univ, true_and] at hq
        exact synthEntry_one_sq β (cond_of_synthEntry_ne_zero hq)
    _ = ∑ P ∈ s.image (fun q => q.1.1), oneVal β K P := (sum_image hinj).symm
    _ ≤ ∑ P ∈ box K with 0 < mdeg P, oneVal β K P := by
        refine sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) (fun P _ _ => sq_nonneg _)
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hP
        simp only [hs, mem_filter, mem_univ, true_and] at hq
        have h1 := synthCond_one (cond_of_synthEntry_ne_zero hq)
        exact mem_filter.2 ⟨mem_box.2 h1.2.1, h1.2.2.2⟩
    _ ≤ ∑ P ∈ box K with 0 < mdeg P, (1 / 4 : ℝ) ^ mdeg P * mulCoef P (K - P) ^ 2 :=
        sum_le_sum fun P hP => oneVal_le hβ (mem_box.1 (mem_filter.1 hP).1)
    _ ≤ 1 := sum_mulCoef_sq_le K

/-- **`‖𝒜_1‖ ≤ 1`** for `|β| ≤ 1/32`. -/
theorem norm_anaM_one_le (S : Finset τ) (b : ℕ) {β : ℝ} (hβ : |β| ≤ 1 / 32) :
    ‖anaM gr base g S b β 1‖ ≤ 1 := by
  refine norm_matCLM_le_of_rowUnique _ zero_le_one (fun q κ κ' h h' => ?_) (fun κ => ?_)
  · simp only [Matrix.of_apply] at h h'
    have h1 := synthCond_one (cond_of_synthEntry_ne_zero h)
    have h2 := synthCond_one (cond_of_synthEntry_ne_zero h')
    have hc1 := (cond_of_synthEntry_ne_zero h).1 0
    have hc2 := (cond_of_synthEntry_ne_zero h').1 0
    have e : bmon gr base g (κ 0) = bmon gr base g (κ' 0) := by
      rw [← sub_add_of_le hc1.1, ← sub_add_of_le hc2.1, ← h1.1, ← h2.1]
    funext k
    rw [Subsingleton.elim k 0]
    exact bmon_injective gr base g e
  · simp only [Matrix.of_apply, one_pow]
    exact sum_sq_synth_one_le S b hβ κ

/-! ### (4.5): `‖Δ₂‖ ≤ 1` -/

/-- `β_u/β_a + β_u/β_c ≤ 1` for `u = a + c`: `(a² + c²)/(a + c)² ≤ 1`. -/
theorem mw_ratio_add_le {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    mw (a + c) / mw a + mw (a + c) / mw c ≤ 1 := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  simp only [mw]
  push_cast
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_one (by positivity)]
  field_simp
  nlinarith [mul_pos (by linarith : (0 : ℝ) < a) (by linarith : (0 : ℝ) < c)]

theorem mw_pos {u : ℕ} (hu : 1 ≤ u) : 0 < mw u := by
  have : (1 : ℝ) ≤ u := by exact_mod_cast hu
  unfold mw; positivity

/-- **(4.5)**: `‖Δ₂‖ ≤ 1` for the weights `β_{a+c}`, `β_a`, `β_c`. -/
theorem norm_d2G_le_one {S S₁ S₂ : Finset τ} {b b₁ b₂ a c n : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    ‖(matCLM (Matrix.of (d2G gr (mw (a + c)) (mw a) (mw c))) :
        EuclideanSpace ℝ ((Mon gr S₁ b₁ × (Fin a → Option (Fin n))) ×
          (Mon gr S₂ b₂ × (Fin c → Option (Fin n)))) →L[ℝ]
        EuclideanSpace ℝ (Mon gr S b × (Fin (a + c) → Option (Fin n))))‖ ≤ 1 := by
  refine norm_matCLM_le_of_colUnique _ zero_le_one (fun p q q' h h' => ?_) (fun q => ?_)
  · simp only [Matrix.of_apply] at h h'
    have h1 := d2G_ne_zero h
    have h2 := d2G_ne_zero h'
    exact Prod.ext (Subtype.ext (h1.2.trans h2.2.symm)) (h1.1.trans h2.1.symm)
  · simp only [Matrix.of_apply, one_pow]
    -- notation
    set ν : τ → ℕ := q.1.1 with hν
    set l := mdeg ν with hl
    set x : ℝ := mw (a + c) / mw a with hx
    set y : ℝ := mw (a + c) / mw c with hy
    have hma := mw_pos ha
    have hmc := mw_pos hc
    have hmu := mw_pos (le_add_right ha : 1 ≤ a + c)
    set gP : (τ → ℕ) → ℝ := fun P =>
      (mw (a + c) ^ l * splitCoef ν ![P, ν - P] / (mw a ^ mdeg P * mw c ^ mdeg (ν - P))) ^ 2
      with hgP
    set s := (univ : Finset ((Mon gr S₁ b₁ × (Fin a → Option (Fin n))) ×
      (Mon gr S₂ b₂ × (Fin c → Option (Fin n))))).filter (fun p => d2G gr (mw (a + c)) (mw a)
        (mw c) q p ≠ 0) with hs
    have hsupp : ∀ p ∈ s, q.2 = Fin.append p.1.2 p.2.2 ∧ ν = p.1.1.1 + p.2.1.1 := by
      intro p hp
      simp only [hs, mem_filter, mem_univ, true_and] at hp
      exact d2G_ne_zero hp
    have hsecond : ∀ p ∈ s, p.2.1.1 = ν - p.1.1.1 := by
      intro p hp
      rw [(hsupp p hp).2]; funext v; simp
    have hinj : Set.InjOn (fun p : (Mon gr S₁ b₁ × (Fin a → Option (Fin n))) ×
        (Mon gr S₂ b₂ × (Fin c → Option (Fin n))) => p.1.1.1) (s : Set _) := by
      intro p hp p' hp' he
      have h1 := hsupp p hp
      have h2 := hsupp p' hp'
      have e2 : p.2.1.1 = p'.2.1.1 := by
        rw [hsecond p hp, hsecond p' hp']; simp only at he; rw [he]
      have ew := h1.1.symm.trans h2.1
      refine Prod.ext (Prod.ext (Subtype.ext he) ?_) (Prod.ext (Subtype.ext e2) ?_)
      · funext k
        have := congrFun ew (Fin.castAdd c k)
        simpa only [Fin.append_left] using this
      · funext k
        have := congrFun ew (Fin.natAdd a k)
        simpa only [Fin.append_right] using this
    have hg : ∀ P ∈ box ν, gP P =
        (x ^ mdeg P * y ^ (l - mdeg P)) ^ 2 * ((l.choose (mdeg P) : ℝ) *
          ∏ i, ((ν i).choose (P i) : ℝ)) := by
      intro P hP
      have hPle := mem_box.1 hP
      rw [hgP]
      simp only
      rw [← splitCoef_two_sq hPle, mdeg_sub hPle, ← hl, hx, hy]
      simp only [div_pow]
      have hle : mdeg P ≤ l := mdeg_mono hPle
      have hsplit : mw (a + c) ^ l = mw (a + c) ^ mdeg P * mw (a + c) ^ (l - mdeg P) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hsplit]
      field_simp
    calc ∑ p, d2G gr (mw (a + c)) (mw a) (mw c) q p ^ 2
        = ∑ p ∈ s, d2G gr (mw (a + c)) (mw a) (mw c) q p ^ 2 := by
          rw [hs, sum_filter_of_ne]
          intro p _ hp h0; exact hp (by rw [h0]; ring)
      _ = ∑ p ∈ s, gP p.1.1.1 := by
          refine sum_congr rfl fun p hp => ?_
          rw [d2G_of (hsupp p hp), hgP]
          simp only
          rw [hsecond p hp]
      _ = ∑ P ∈ s.image (fun p => p.1.1.1), gP P := (sum_image hinj).symm
      _ ≤ ∑ P ∈ box ν, gP P := by
          refine sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) (fun P _ _ => sq_nonneg _)
          obtain ⟨p, hp, rfl⟩ := mem_image.1 hP
          refine mem_box.2 ?_
          rw [(hsupp p hp).2]
          exact fun v => Nat.le_add_right _ _
      _ = ∑ i ∈ range (l + 1), ∑ P ∈ box ν with mdeg P = i, gP P := by
          refine (sum_fiberwise_of_maps_to (fun P hP => ?_) _).symm
          rw [mem_range, Nat.lt_succ_iff]
          exact mdeg_mono (mem_box.1 hP)
      _ = ∑ i ∈ range (l + 1), (x ^ i * y ^ (l - i) * (l.choose i : ℝ)) ^ 2 := by
          refine sum_congr rfl fun i _ => ?_
          rw [sum_congr rfl fun P hP => by
            rw [hg P (mem_filter.1 hP).1, (mem_filter.1 hP).2]]
          rw [← mul_sum, ← mul_sum, sum_box_choose]
          ring
      _ ≤ 1 := sum_sq_binom_le_one (by positivity) (by positivity) (mw_ratio_add_le ha hc) l

/-! ### `‖𝒜_u‖ ≤ 1` -/

/-- **`𝒜_u` is a contraction** (line 632, F35), for the weight `β_u` and `u ≥ 1`. -/
theorem norm_anaM_le_one (S : Finset τ) (b : ℕ) :
    ∀ u, 1 ≤ u → ‖anaM gr base g S b (mw u) u‖ ≤ 1 := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base =>
    refine norm_anaM_one_le S b ?_
    rw [abs_of_pos (mw_pos le_rfl)]
    norm_num [mw]
  | succ k hk ih =>
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [anaM_split (mw (k + 1)) (mw k) (mw 1) (mw_pos hk).ne' (mw_pos le_rfl).ne' subset_rfl
      subset_rfl le_rfl le_rfl hk le_rfl x]
    have h1 := norm_anaM_one_le (gr := gr) (base := base) (g := g) S b
      (β := mw 1) (by rw [abs_of_pos (mw_pos le_rfl)]; norm_num [mw])
    calc ‖matCLM (Matrix.of (d2G gr (mw (k + 1)) (mw k) (mw 1)))
          (kron (anaM gr base g S b (mw k) k) (anaM gr base g S b (mw 1) 1) (splitT x))‖
        ≤ 1 * ‖kron (anaM gr base g S b (mw k) k) (anaM gr base g S b (mw 1) 1) (splitT x)‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (norm_d2G_le_one hk le_rfl) (norm_nonneg _))
      _ ≤ 1 * (1 * 1 * ‖splitT x‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_kron_le _ _ _).trans ?_) zero_le_one
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul ih h1 (norm_nonneg _) zero_le_one) (norm_nonneg _)
      _ = 1 * ‖x‖ := by rw [norm_splitT]; ring

end CommunicationComplexity.SubpolyRank.Construct.Structural
