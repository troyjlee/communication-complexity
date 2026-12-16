import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Reduce
import CommunicationComplexity.Bounds.SubpolyRank.Construct.ThirdComb
import CommunicationComplexity.Bounds.SubpolyRank.Construct.SecondFit

/-!
# The translation argument (§4.5): coordinates of shifted monomials

The polynomial facts behind the translation argument of Luo §4.5 (lines 739–787), in the
coordinates `p_ν = √(|ν|!/ν!) z^ν` of `Poly.lean` (`nrm ν = √(|ν|!/ν!)`, `ThirdComb.lean`):

* `pmon_add`: the shift identity `p_μ(z + w) = ∑_{ν ≤ μ} splitCoef(μ; ν, μ - ν) p_ν(z) p_{μ-ν}(w)`
  (derived from the binomial theorem in every variable, `sum_boxF_binom`; it underlies lines
  595–598 and 739–752);
* `sum_splitCoef_sq_le`: `∑_{ν ≤ μ} splitCoef(μ; ν, μ - ν)² (x^{|ν|} y^{|μ-ν|})² ≤ ((x + y)^{|μ|})²`
  for `x, y ≥ 0`, from `splitCoef(μ; ν, μ - ν)² = binom(|μ|, |ν|) ∏_i binom(μ_i, ν_i)` (the
  Vandermonde bound behind (4.9) and the summation of line 785);
* `pmon_single_add`: inserting a new variable `v` into a monomial `μ'` not using it divides by
  `√(|μ'| + 1)` (lines 778–782): `p_{e_v + μ'}(z) · nrm μ' = nrm (e_v + μ') · z_v p_{μ'}(z)`, and
  `nrm μ' ≤ nrm (e_v + μ')`;
* membership in `monSet` of the parts `ν ≤ μ`, and the conversion of sums over `Mon gr S b` to sums
  over the box `ν ≤ μ` (`sum_mon_le_eq`).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append.Translate

open Finset
open scoped InnerProductSpace

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-! ### The binomial theorem over the box `ν ≤ μ` -/

/-- `∑_{ν ≤ μ} binom(μ, ν) ∏ a_i^{ν_i} ∏ b_i^{μ_i - ν_i} = ∏_i (a_i + b_i)^{μ_i}`. -/
theorem sum_boxF_binom (a b : τ → ℝ) (μ : τ → ℕ) :
    ∑ ν ∈ Third.boxF μ, (Third.mchoose μ ν : ℝ) * (∏ i, a i ^ ν i) * ∏ i, b i ^ (μ i - ν i) =
      ∏ i, (a i + b i) ^ μ i := by
  simp_rw [add_pow]
  rw [prod_univ_sum]
  refine sum_congr rfl fun ν _ => ?_
  unfold Third.mchoose
  push_cast
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  ring

omit [DecidableEq τ] in
/-- `splitCoef(μ; ν, μ - ν) · nrm ν · nrm (μ - ν) = nrm μ · binom(μ, ν)`. -/
theorem splitCoef_two_mul (μ ν : τ → ℕ) (h : ν ≤ μ) :
    splitCoef μ ![ν, μ - ν] * Third.nrm ν * Third.nrm (μ - ν) =
      Third.nrm μ * (Third.mchoose μ ν : ℝ) := by
  rw [Third.splitCoef_eq]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpos : ∀ ν : τ → ℕ, (0 : ℝ) < mfact ν := fun ν => by exact_mod_cast Third.mfact_pos ν
  have h1 := Third.nrm_pos ν
  have h2 := Third.nrm_pos (μ - ν)
  have hm := Third.mchoose_mul h
  have hm' : (Third.mchoose μ ν : ℝ) * mfact ν * mfact (μ - ν) = mfact μ := by exact_mod_cast hm
  have := hpos ν
  have := hpos (μ - ν)
  rw [← hm']
  field_simp

/-- **The shift identity** (the binomial identity behind lines 595–598 and 739–752): `p_μ(z + w) = ∑_{ν ≤ μ} splitCoef(μ; ν, μ - ν) p_ν(z)
p_{μ-ν}(w)`. -/
theorem pmon_add (μ : τ → ℕ) (z w : EuclideanSpace ℝ τ) :
    pmon μ (z + w) =
      ∑ ν ∈ Third.boxF μ, splitCoef μ ![ν, μ - ν] * pmon ν z * pmon (μ - ν) w := by
  rw [Third.pmon_eq]
  have hzw : ∏ i, (z + w) i ^ μ i = ∏ i, (z i + w i) ^ μ i := by
    refine prod_congr rfl fun i _ => ?_
    rw [PiLp.add_apply]
  rw [hzw, ← sum_boxF_binom, mul_sum]
  refine sum_congr rfl fun ν hν => ?_
  have hle := Third.mem_boxF.1 hν
  rw [Third.pmon_eq, Third.pmon_eq]
  have key := splitCoef_two_mul μ ν hle
  have hw : ∏ i, w i ^ (μ - ν) i = ∏ i, w i ^ (μ i - ν i) := rfl
  rw [hw]
  calc Third.nrm μ * ((Third.mchoose μ ν : ℝ) * (∏ i, z i ^ ν i) * ∏ i, w i ^ (μ i - ν i))
      = (Third.nrm μ * (Third.mchoose μ ν : ℝ)) * (∏ i, z i ^ ν i) *
          ∏ i, w i ^ (μ i - ν i) := by ring
    _ = (splitCoef μ ![ν, μ - ν] * Third.nrm ν * Third.nrm (μ - ν)) * (∏ i, z i ^ ν i) *
          ∏ i, w i ^ (μ i - ν i) := by rw [key]
    _ = _ := by ring

omit [DecidableEq τ] in
/-- `splitCoef(μ; 0, μ) = 1`. -/
theorem splitCoef_zero_left (μ : τ → ℕ) : splitCoef μ ![0, μ - 0] = 1 := by
  have h := splitCoef_two_mul μ 0 (fun _ => Nat.zero_le _)
  rw [Third.nrm_zero, mul_one, tsub_zero] at h
  have hm : Third.mchoose μ 0 = 1 := by
    unfold Third.mchoose; simp
  rw [hm, Nat.cast_one, mul_one] at h
  have hp := Third.nrm_pos μ
  rw [tsub_zero]
  exact (mul_left_inj' hp.ne').mp (h.trans (one_mul _).symm)

omit [DecidableEq τ] in
/-- `splitCoef(μ; μ, 0) = 1`. -/
theorem splitCoef_self (μ : τ → ℕ) : splitCoef μ ![μ, μ - μ] = 1 := by
  have h := splitCoef_two_mul μ μ le_rfl
  rw [tsub_self, Third.nrm_zero, mul_one] at h
  have hm : Third.mchoose μ μ = 1 := by
    unfold Third.mchoose; simp
  rw [hm, Nat.cast_one, mul_one] at h
  have hp := Third.nrm_pos μ
  rw [tsub_self]
  exact (mul_left_inj' hp.ne').mp (h.trans (one_mul _).symm)

omit [DecidableEq τ] in
/-- `splitCoef(μ; ν, μ - ν)² = binom(|μ|, |ν|) ∏_i binom(μ_i, ν_i)`. -/
theorem splitCoef_two_sq (μ ν : τ → ℕ) (h : ν ≤ μ) :
    splitCoef μ ![ν, μ - ν] ^ 2 =
      ((mdeg μ).choose (mdeg ν) : ℝ) * (Third.mchoose μ ν : ℝ) := by
  have hpos : ∀ ν : τ → ℕ, (0 : ℝ) < mfact ν := fun ν => by exact_mod_cast Third.mfact_pos ν
  have hfpos : ∀ l : ℕ, (0 : ℝ) < l.factorial := fun l => by exact_mod_cast Nat.factorial_pos l
  unfold splitCoef
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.sq_sqrt (by
    have := hpos ν; have := hpos (μ - ν); have := hfpos (mdeg ν); have := hfpos (mdeg (μ - ν))
    positivity)]
  have hd : mdeg ν ≤ mdeg μ := Third.mdeg_le_of_le h
  have hsub : mdeg (μ - ν) = mdeg μ - mdeg ν := Third.mdeg_sub h
  have hc := Nat.choose_mul_factorial_mul_factorial hd
  have hc' : ((mdeg μ).choose (mdeg ν) : ℝ) * (mdeg ν).factorial * (mdeg (μ - ν)).factorial =
      (mdeg μ).factorial := by
    rw [hsub]; exact_mod_cast hc
  have hm' : (Third.mchoose μ ν : ℝ) * mfact ν * mfact (μ - ν) = mfact μ := by
    exact_mod_cast Third.mchoose_mul h
  rw [← hc', ← hm']
  have := hpos ν; have := hpos (μ - ν); have := hfpos (mdeg ν); have := hfpos (mdeg (μ - ν))
  push_cast
  field_simp

/-- One term of the binomial expansion: `binom(d, k) x^k y^{d-k} ≤ (x + y)^d`. -/
theorem choose_mul_le_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {d k : ℕ} (hk : k ≤ d) :
    (d.choose k : ℝ) * (x ^ k * y ^ (d - k)) ≤ (x + y) ^ d := by
  rw [add_pow]
  have hmem : k ∈ range (d + 1) := mem_range.2 (by omega)
  have := single_le_sum (f := fun m => x ^ m * y ^ (d - m) * (d.choose m : ℝ))
    (fun m _ => by positivity) hmem
  calc (d.choose k : ℝ) * (x ^ k * y ^ (d - k)) = x ^ k * y ^ (d - k) * (d.choose k : ℝ) := by
        ring
    _ ≤ _ := this

/-- **The Vandermonde bound** (lines 785–787): for `x, y ≥ 0`,
`∑_{ν ≤ μ} splitCoef(μ; ν, μ - ν)² (x^{|ν|} y^{|μ-ν|})² ≤ ((x + y)^{|μ|})²`. -/
theorem sum_splitCoef_sq_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (μ : τ → ℕ) :
    ∑ ν ∈ Third.boxF μ, splitCoef μ ![ν, μ - ν] ^ 2 * (x ^ mdeg ν * y ^ mdeg (μ - ν)) ^ 2 ≤
      ((x + y) ^ mdeg μ) ^ 2 := by
  have hbin := sum_boxF_binom (fun _ => x) (fun _ => y) μ
  simp only [prod_pow_eq_pow_sum] at hbin
  have hdeg : ∀ ν : τ → ℕ, ∑ i, ν i = mdeg ν := fun ν => rfl
  simp only [hdeg] at hbin
  calc ∑ ν ∈ Third.boxF μ, splitCoef μ ![ν, μ - ν] ^ 2 * (x ^ mdeg ν * y ^ mdeg (μ - ν)) ^ 2
      ≤ ∑ ν ∈ Third.boxF μ, (x + y) ^ mdeg μ *
          ((Third.mchoose μ ν : ℝ) * x ^ mdeg ν * y ^ mdeg (μ - ν)) := by
        refine sum_le_sum fun ν hν => ?_
        have hle := Third.mem_boxF.1 hν
        rw [splitCoef_two_sq μ ν hle, Third.mdeg_sub hle]
        have hd : mdeg ν ≤ mdeg μ := Third.mdeg_le_of_le hle
        have h1 := choose_mul_le_pow hx hy hd
        have h2 : (0 : ℝ) ≤ (Third.mchoose μ ν : ℝ) * x ^ mdeg ν * y ^ (mdeg μ - mdeg ν) := by
          positivity
        calc ((mdeg μ).choose (mdeg ν) : ℝ) * (Third.mchoose μ ν : ℝ) *
              (x ^ mdeg ν * y ^ (mdeg μ - mdeg ν)) ^ 2
            = ((mdeg μ).choose (mdeg ν) : ℝ) * (x ^ mdeg ν * y ^ (mdeg μ - mdeg ν)) *
                ((Third.mchoose μ ν : ℝ) * x ^ mdeg ν * y ^ (mdeg μ - mdeg ν)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 h2
    _ = (x + y) ^ mdeg μ * (x + y) ^ mdeg μ := by
        rw [← mul_sum]
        congr 1
    _ = _ := by ring

/-! ### Inserting a new variable -/

/-- `|e_v + μ| = |μ| + 1`. -/
theorem mdeg_single_add (v : τ) (μ : τ → ℕ) : mdeg (Pi.single v 1 + μ) = mdeg μ + 1 := by
  rw [Third.mdeg_add]
  have : mdeg (Pi.single v 1 : τ → ℕ) = 1 := by
    unfold mdeg
    rw [sum_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_univ v) h
  omega

/-- `(e_v + μ)! = μ!` when `μ_v = 0`. -/
theorem mfact_single_add {v : τ} {μ : τ → ℕ} (hv : μ v = 0) :
    mfact (Pi.single v 1 + μ) = mfact μ := by
  unfold mfact
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i = v
  · subst hi; simp [hv]
  · simp [hi]

/-- `∏ z_i^{(e_v + μ)_i} = z_v ∏ z_i^{μ_i}`. -/
theorem prod_pow_single_add (v : τ) (μ : τ → ℕ) (z : EuclideanSpace ℝ τ) :
    ∏ i, z i ^ ((Pi.single v 1 : τ → ℕ) + μ) i = z v * ∏ i, z i ^ μ i := by
  have h : ∀ i, z i ^ ((Pi.single v 1 : τ → ℕ) + μ) i =
      z i ^ (Pi.single v 1 : τ → ℕ) i * z i ^ μ i :=
    fun i => by rw [Pi.add_apply, pow_add]
  simp only [h]
  rw [prod_mul_distrib]
  congr 1
  rw [prod_eq_single v]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (mem_univ v) h

/-- **Insertion of a new variable** (lines 778–782): for `μ_v = 0`,
`p_{e_v + μ}(z) · nrm μ = nrm (e_v + μ) · z_v p_μ(z)`. -/
theorem pmon_single_add {v : τ} {μ : τ → ℕ} (z : EuclideanSpace ℝ τ) :
    pmon (Pi.single v 1 + μ) z * Third.nrm μ = Third.nrm (Pi.single v 1 + μ) * (z v * pmon μ z) := by
  rw [Third.pmon_eq, Third.pmon_eq, prod_pow_single_add]
  ring

/-- `nrm μ ≤ nrm (e_v + μ)` when `μ_v = 0`: inserting a variable costs `1/√(|μ| + 1) ≤ 1`. -/
theorem nrm_le_nrm_single_add {v : τ} {μ : τ → ℕ} (hv : μ v = 0) :
    Third.nrm μ ≤ Third.nrm (Pi.single v 1 + μ) := by
  unfold Third.nrm
  apply Real.sqrt_le_sqrt
  rw [mdeg_single_add, mfact_single_add hv]
  have hpos : (0 : ℝ) < mfact μ := by exact_mod_cast Third.mfact_pos μ
  apply div_le_div_of_nonneg_right _ hpos.le
  exact_mod_cast Nat.factorial_le (Nat.le_succ _)

/-! ### Monomial sets -/

theorem zero_not_mem_monSet (gr : τ → ℕ) (S : Finset τ) (b : ℕ) : (0 : τ → ℕ) ∉ monSet gr S b := by
  intro h
  have := (Second.mem_monSet_iff.mp h).2.2.1
  simp [mdeg] at this

omit [DecidableEq τ] in
theorem mdeg_pos_of_ne_zero {ν : τ → ℕ} (h : ν ≠ 0) : 0 < mdeg ν := by
  obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (funext hc)
  unfold mdeg
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (single_le_sum (fun j _ => Nat.zero_le _)
    (mem_univ i))

omit [DecidableEq τ] in
theorem mgrade_le_of_le (gr : τ → ℕ) {ν μ : τ → ℕ} (h : ν ≤ μ) : mgrade gr ν ≤ mgrade gr μ :=
  sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)

/-- A nonzero part `ν ≤ μ` of a monomial of `monSet gr S b` lies in `monSet gr S b'`, `b ≤ b'`. -/
theorem mem_monSet_of_le {gr : τ → ℕ} {S : Finset τ} {b b' : ℕ} {μ ν : τ → ℕ}
    (hμ : μ ∈ monSet gr S b) (hle : ν ≤ μ) (hne : ν ≠ 0) (hb : b ≤ b') : ν ∈ monSet gr S b' := by
  obtain ⟨h1, h2, -, h4⟩ := Second.mem_monSet_iff.mp hμ
  refine Second.mem_monSet_iff.mpr ⟨fun i hi => ?_, fun i => ?_, mdeg_pos_of_ne_zero hne, ?_⟩
  · exact Nat.le_zero.mp ((hle i).trans (h1 i hi).le)
  · exact (hle i).trans ((h2 i).trans hb)
  · exact (mgrade_le_of_le gr hle).trans (h4.trans hb)

/-- A monomial of `monSet gr S b` is in `monSet gr S' b'` for `S ⊆ S'`, `b ≤ b'`. -/
theorem mem_monSet_mono {gr : τ → ℕ} {S S' : Finset τ} {b b' : ℕ} {μ : τ → ℕ}
    (hμ : μ ∈ monSet gr S b) (hS : S ⊆ S') (hb : b ≤ b') : μ ∈ monSet gr S' b' := by
  obtain ⟨h1, h2, h3, h4⟩ := Second.mem_monSet_iff.mp hμ
  exact Second.mem_monSet_iff.mpr ⟨fun i hi => h1 i fun h => hi (hS h),
    fun i => (h2 i).trans hb, h3, h4.trans hb⟩

theorem eq_zero_of_not_mem {gr : τ → ℕ} {S : Finset τ} {b : ℕ} {μ : τ → ℕ}
    (hμ : μ ∈ monSet gr S b) {v : τ} (hv : v ∉ S) : μ v = 0 :=
  (Second.mem_monSet_iff.mp hμ).1 v hv

/-- Sums over the monomials `ν ≤ μ` of `Mon gr S b'` are sums over the nonzero `ν` of the box. -/
theorem sum_mon_le_eq {gr : τ → ℕ} {S : Finset τ} {b b' : ℕ} {μ : τ → ℕ}
    (hμ : μ ∈ monSet gr S b) (hb : b ≤ b') (f : (τ → ℕ) → ℝ) :
    ∑ ν : Mon gr S b', (if ν.1 ≤ μ then f ν.1 else 0) = ∑ ν ∈ (Third.boxF μ).erase 0, f ν := by
  rw [Finset.sum_coe_sort (monSet gr S b') (fun ν => if ν ≤ μ then f ν else 0), ← sum_filter]
  congr 1
  ext ν
  simp only [mem_filter, mem_erase, Third.mem_boxF]
  constructor
  · rintro ⟨hν, hle⟩
    refine ⟨fun h => zero_not_mem_monSet gr S b' (h ▸ hν), hle⟩
  · rintro ⟨hne, hle⟩
    exact ⟨mem_monSet_of_le hμ hle hne hb, hle⟩

/-- The zero extension `t ↦ y_t` of a vector on `Mon gr S b` to all monomials. -/
noncomputable def ext {gr : τ → ℕ} {S : Finset τ} {b : ℕ} (y : EuclideanSpace ℝ (Mon gr S b))
    (t : τ → ℕ) : ℝ :=
  if h : t ∈ monSet gr S b then y ⟨t, h⟩ else 0

theorem ext_of_mem {gr : τ → ℕ} {S : Finset τ} {b : ℕ} (y : EuclideanSpace ℝ (Mon gr S b))
    {t : τ → ℕ} (h : t ∈ monSet gr S b) : ext y t = y ⟨t, h⟩ :=
  dite_eq_left h

theorem ext_val {gr : τ → ℕ} {S : Finset τ} {b : ℕ} (y : EuclideanSpace ℝ (Mon gr S b))
    (ρ : Mon gr S b) : ext y ρ.1 = y ρ :=
  dite_eq_left ρ.2

/-- `∑_ρ [t = ρ] c y_ρ = c · y_t` (zero extended). -/
theorem sum_mon_ite_eq {gr : τ → ℕ} {S : Finset τ} {b : ℕ} (y : EuclideanSpace ℝ (Mon gr S b))
    (t : τ → ℕ) (c : ℝ) :
    ∑ ρ : Mon gr S b, (if t = ρ.1 then c else 0) * y ρ = c * ext y t := by
  by_cases h : t ∈ monSet gr S b
  · rw [sum_eq_single ⟨t, h⟩, ite_eq_left rfl, ext_of_mem y h]
    · intro ρ _ hρ
      rw [ite_eq_right (fun e => hρ (Subtype.ext e.symm)), zero_mul]
    · intro hc; exact absurd (mem_univ _) hc
  · unfold ext
    rw [dite_eq_right h, mul_zero]
    refine sum_eq_zero fun ρ _ => ?_
    rw [ite_eq_right (fun (e : t = ρ.1) => h (by rw [e]; exact ρ.2)), zero_mul]

end CommunicationComplexity.SubpolyRank.Construct.Append.Translate
