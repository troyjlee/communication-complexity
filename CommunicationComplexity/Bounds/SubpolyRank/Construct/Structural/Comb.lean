import CommunicationComplexity.Bounds.SubpolyRank.Construct.Structural.Basic

/-!
# Monomials, coefficients and Vandermonde's identity

The combinatorics behind the norm bounds of §4.3 (Luo, lines 586–593, 629–632 and (4.5)).

* Degrees, grades and the sets `monSet`: `mdeg_add`, `mdeg_sub`, `mem_monSet_iff`, and
  `mem_monSet_of_le` (a positive-degree divisor of a monomial of `monSet gr S b` lies in
  `monSet gr S' b'` for `S ⊆ S'`, `b ≤ b'`; this is why grades "cannot decrease", line 586).
* **Vandermonde's identity for monomials** (`sum_box_choose`): for `K : τ → ℕ`,
  `∑_{P ≤ K, |P| = j} ∏_i binom(K_i, P_i) = binom(|K|, j)`, from the coefficients of
  `∏_i (1 + X)^{K_i} = (1 + X)^{|K|}`.
* The coefficients: `mulCoef P (K - P)² · binom(|K|, |P|) = ∏_i binom(K_i, P_i)`
  (`mulCoef_sq_mul_choose`; with Vandermonde's identity, the squares `mulCoef(P, K - P)²` over the
  divisors `P` of `K` of a fixed degree sum to one), `splitCoef K (P, K - P)² = binom(|K|, |P|) ∏_i binom(K_i, P_i)`
  (`splitCoef_two_sq`), the multiplicativity of `splitCoef` under a split of the slots
  (`splitCoef_append`, line 661: "splitting first into two groups and then within each group"), and
  its invariance under permutations of the slots (`splitCoef_comp_perm`).
* The damping: `d_k ≤ 16^j d_{k+j}` (`damp_le`; "changing basis costs at most `16^l`", line 599).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Structural

open Finset Polynomial

variable {τ : Type} [Fintype τ]

/-! ### Degrees, grades and `monSet` -/

theorem mdeg_add (ν μ : τ → ℕ) : mdeg (ν + μ) = mdeg ν + mdeg μ := by
  simp [mdeg, sum_add_distrib]

@[simp] theorem mdeg_zero : mdeg (0 : τ → ℕ) = 0 := by simp [mdeg]

theorem mdeg_mono {ν μ : τ → ℕ} (h : ν ≤ μ) : mdeg ν ≤ mdeg μ :=
  sum_le_sum fun i _ => h i

omit [Fintype τ] in
theorem sub_add_of_le {ν μ : τ → ℕ} (h : ν ≤ μ) : μ - ν + ν = μ := by
  funext i; simp [Nat.sub_add_cancel (h i)]

omit [Fintype τ] in
theorem add_sub_of_le {ν μ : τ → ℕ} (h : ν ≤ μ) : ν + (μ - ν) = μ := by
  funext i; simp [Nat.add_sub_cancel' (h i)]

omit [Fintype τ] in
@[simp] theorem pi_sub_zero (ν : τ → ℕ) : ν - 0 = ν := by
  funext i; simp

omit [Fintype τ] in
theorem sub_sub_of_le {ν μ : τ → ℕ} (h : ν ≤ μ) : μ - (μ - ν) = ν := by
  funext i; simp [Nat.sub_sub_self (h i)]

theorem mdeg_sub {ν μ : τ → ℕ} (h : ν ≤ μ) : mdeg (μ - ν) = mdeg μ - mdeg ν := by
  have := mdeg_add (μ - ν) ν
  rw [sub_add_of_le h] at this
  omega

theorem mgrade_mono (gr : τ → ℕ) {ν μ : τ → ℕ} (h : ν ≤ μ) : mgrade gr ν ≤ mgrade gr μ :=
  sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)

theorem mdeg_sum {ι : Type*} (s : Finset ι) (f : ι → τ → ℕ) :
    mdeg (∑ k ∈ s, f k) = ∑ k ∈ s, mdeg (f k) := by
  simp only [mdeg, Finset.sum_apply]
  exact sum_comm

theorem mfact_pos (ν : τ → ℕ) : 0 < mfact ν :=
  prod_pos fun _ _ => Nat.factorial_pos _

section Dec

variable [DecidableEq τ]

theorem mem_monSet_iff {gr : τ → ℕ} {S : Finset τ} {b : ℕ} {ν : τ → ℕ} :
    ν ∈ monSet gr S b ↔
      (∀ i, (i ∈ S → ν i ≤ b) ∧ (i ∉ S → ν i = 0)) ∧ 0 < mdeg ν ∧ mgrade gr ν ≤ b := by
  simp only [monSet, mem_filter, Fintype.mem_piFinset]
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ S <;> simp [hi]

theorem eq_zero_of_mem_monSet {gr : τ → ℕ} {S : Finset τ} {b : ℕ} {ν : τ → ℕ}
    (h : ν ∈ monSet gr S b) {i : τ} (hi : i ∉ S) : ν i = 0 :=
  ((mem_monSet_iff.1 h).1 i).2 hi

theorem pos_mdeg_of_mem_monSet {gr : τ → ℕ} {S : Finset τ} {b : ℕ} {ν : τ → ℕ}
    (h : ν ∈ monSet gr S b) : 0 < mdeg ν :=
  (mem_monSet_iff.1 h).2.1

/-- A positive-degree divisor of a monomial of `monSet gr S b` lies in `monSet gr S' b'` for
`S ⊆ S'`, `b ≤ b'`. -/
theorem mem_monSet_of_le {gr : τ → ℕ} {S S' : Finset τ} {b b' : ℕ} {ν μ : τ → ℕ}
    (hν : ν ∈ monSet gr S b) (hle : μ ≤ ν) (hpos : 0 < mdeg μ) (hS : S ⊆ S') (hb : b ≤ b') :
    μ ∈ monSet gr S' b' := by
  obtain ⟨hbox, -, hgr⟩ := mem_monSet_iff.1 hν
  refine mem_monSet_iff.2 ⟨fun i => ⟨fun _ => ?_, fun hi => ?_⟩, hpos,
    (mgrade_mono gr hle).trans (hgr.trans hb)⟩
  · by_cases hiS : i ∈ S
    · exact (hle i).trans (((hbox i).1 hiS).trans hb)
    · have h1 : ν i = 0 := (hbox i).2 hiS
      have h2 : μ i ≤ ν i := hle i
      rw [h1] at h2
      exact (Nat.le_zero.1 h2).symm ▸ Nat.zero_le _
  · have h1 : ν i = 0 := (hbox i).2 (fun h => hi (hS h))
    have h2 : μ i ≤ ν i := hle i
    rw [h1] at h2
    exact Nat.le_zero.1 h2

/-- Membership in `monSet` depends only on the variables a monomial uses: a monomial of
`monSet gr S b` vanishing off `B ⊆ S'` lies in `monSet gr S' b`. -/
theorem mem_monSet_of_support {gr : τ → ℕ} {S S' B : Finset τ} {b : ℕ} {ν : τ → ℕ}
    (hν : ν ∈ monSet gr S b) (hB : B ⊆ S') (hsupp : ∀ i, i ∉ B → ν i = 0) :
    ν ∈ monSet gr S' b := by
  obtain ⟨hbox, hpos, hgr⟩ := mem_monSet_iff.1 hν
  refine mem_monSet_iff.2 ⟨fun i => ⟨fun _ => ?_, fun hi => hsupp i (fun h => hi (hB h))⟩,
    hpos, hgr⟩
  by_cases hiS : i ∈ S
  · exact (hbox i).1 hiS
  · rw [(hbox i).2 hiS]; exact Nat.zero_le _

/-! ### Vandermonde's identity -/

/-- The box `{P : P ≤ K}`. -/
def box (K : τ → ℕ) : Finset (τ → ℕ) := Fintype.piFinset fun i => range (K i + 1)

theorem mem_box {K P : τ → ℕ} : P ∈ box K ↔ P ≤ K := by
  simp [box, Fintype.mem_piFinset, Pi.le_def]

theorem sum_box_choose_nat (K : τ → ℕ) (j : ℕ) :
    ∑ P ∈ box K with mdeg P = j, ∏ i, (K i).choose (P i) = (mdeg K).choose j := by
  have h1 : ((X + 1 : ℕ[X]) ^ mdeg K) = ∏ i, (X + 1) ^ K i := by
    rw [prod_pow_eq_pow_sum]; rfl
  have h2 : ∀ i, ((X + 1 : ℕ[X]) ^ K i) =
      ∑ m ∈ range (K i + 1), C ((K i).choose m) * X ^ m := by
    intro i
    rw [add_pow]
    refine sum_congr rfl fun m _ => ?_
    simp [mul_comm]
  have h3 : ((X + 1 : ℕ[X]) ^ mdeg K) =
      ∑ P ∈ box K, C (∏ i, (K i).choose (P i)) * X ^ mdeg P := by
    rw [h1]
    simp_rw [h2]
    rw [prod_univ_sum]
    refine sum_congr rfl fun P _ => ?_
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, map_prod]
    rfl
  have h4 := congrArg (fun p => Polynomial.coeff p j) h3
  simp only [coeff_X_add_one_pow, finsetSum_coeff, coeff_C_mul_X_pow] at h4
  rw [Nat.cast_id] at h4
  rw [h4, sum_filter]
  refine sum_congr rfl fun P _ => ?_
  by_cases h : mdeg P = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- **Vandermonde's identity for monomials**: `∑_{P ≤ K, |P| = j} ∏_i binom(K_i, P_i) =
binom(|K|, j)`. -/
theorem sum_box_choose (K : τ → ℕ) (j : ℕ) :
    ∑ P ∈ box K with mdeg P = j, ∏ i, ((K i).choose (P i) : ℝ) = ((mdeg K).choose j : ℝ) := by
  rw [← sum_box_choose_nat K j]
  push_cast
  rfl

omit [DecidableEq τ] in
/-- `K! = (∏_i binom(K_i, P_i)) P! (K - P)!` for `P ≤ K`. -/
theorem mfact_eq_choose_mul {P K : τ → ℕ} (h : P ≤ K) :
    (mfact K : ℝ) = (∏ i, ((K i).choose (P i) : ℝ)) * mfact P * mfact (K - P) := by
  simp only [mfact, Nat.cast_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Pi.sub_apply]
  exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (h i)).symm

end Dec

/-! ### The coefficients -/

theorem mulCoef_nonneg (ν μ : τ → ℕ) : 0 ≤ mulCoef ν μ := Real.sqrt_nonneg _

theorem splitCoef_nonneg {s : ℕ} (ν : τ → ℕ) (κ : Fin s → τ → ℕ) : 0 ≤ splitCoef ν κ :=
  Real.sqrt_nonneg _

@[simp] theorem mfact_zero : mfact (0 : τ → ℕ) = 1 := by simp [mfact]

@[simp] theorem mulCoef_zero_right (ν : τ → ℕ) : mulCoef ν 0 = 1 := by
  have h1 : ((mdeg ν).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (mfact ν : ℝ) ≠ 0 := by have := mfact_pos ν; positivity
  rw [mulCoef, add_zero, mdeg_zero, mfact_zero]
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one]
  rw [Real.sqrt_eq_one, div_eq_one_iff_eq (mul_ne_zero h2 h1), mul_comm]

/-- `mulCoef P (K - P)² · binom(|K|, |P|) = ∏_i binom(K_i, P_i)` for `P ≤ K`. -/
theorem mulCoef_sq_mul_choose {P K : τ → ℕ} (h : P ≤ K) :
    mulCoef P (K - P) ^ 2 * ((mdeg K).choose (mdeg P) : ℝ) = ∏ i, ((K i).choose (P i) : ℝ) := by
  have hK : P + (K - P) = K := add_sub_of_le h
  have hd : mdeg (K - P) = mdeg K - mdeg P := mdeg_sub h
  have hdle : mdeg P ≤ mdeg K := mdeg_mono h
  rw [mulCoef, hK, Real.sq_sqrt (by positivity), Nat.cast_choose ℝ hdle, ← hd,
    mfact_eq_choose_mul h]
  have h1 : ((mdeg P).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((mdeg (K - P)).factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((mdeg K).factorial : ℝ) ≠ 0 := by positivity
  have h4 : (mfact P : ℝ) ≠ 0 := by have := mfact_pos P; positivity
  have h5 : (mfact (K - P) : ℝ) ≠ 0 := by have := mfact_pos (K - P); positivity
  field_simp

/-- `splitCoef K (P, K - P)² = binom(|K|, |P|) ∏_i binom(K_i, P_i)` for `P ≤ K`. -/
theorem splitCoef_two_sq {P K : τ → ℕ} (h : P ≤ K) :
    splitCoef K ![P, K - P] ^ 2 =
      ((mdeg K).choose (mdeg P) : ℝ) * ∏ i, ((K i).choose (P i) : ℝ) := by
  have hd : mdeg (K - P) = mdeg K - mdeg P := mdeg_sub h
  have hdle : mdeg P ≤ mdeg K := mdeg_mono h
  rw [splitCoef, Real.sq_sqrt (by positivity), Nat.cast_choose ℝ hdle, ← hd]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_mul]
  have e := mfact_eq_choose_mul h
  have h1 : ((mdeg P).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((mdeg (K - P)).factorial : ℝ) ≠ 0 := by positivity
  have h4 : (mfact P : ℝ) ≠ 0 := by have := mfact_pos P; positivity
  have h5 : (mfact (K - P) : ℝ) ≠ 0 := by have := mfact_pos (K - P); positivity
  rw [e]
  field_simp

/-- `splitCoef ν (ν) = 1` for one slot. -/
theorem splitCoef_one (ν : τ → ℕ) (κ : Fin 1 → τ → ℕ) (h : κ 0 = ν) : splitCoef ν κ = 1 := by
  have h1 : ((mdeg ν).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (mfact ν : ℝ) ≠ 0 := by have := mfact_pos ν; positivity
  rw [splitCoef, Fin.prod_univ_one, Fin.prod_univ_one, h, Real.sqrt_eq_one,
    div_eq_one_iff_eq (mul_ne_zero h2 h1)]
  ring

/-- **Multiplicativity of `splitCoef`** (line 661): splitting into the first `a` and the last `c`
slots, and then within each group. -/
theorem splitCoef_append {a c : ℕ} (ν ν₁ ν₂ : τ → ℕ) (κ : Fin (a + c) → τ → ℕ) :
    splitCoef ν κ = splitCoef ν ![ν₁, ν₂] * splitCoef ν₁ (fun k => κ (Fin.castAdd c k)) *
      splitCoef ν₂ (fun k => κ (Fin.natAdd a k)) := by
  simp only [splitCoef]
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  congr 1
  push_cast
  rw [Fin.prod_univ_add (f := fun k => (mfact (κ k) : ℝ)),
    Fin.prod_univ_add (f := fun k => ((mdeg (κ k)).factorial : ℝ))]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : ((mdeg ν₁).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((mdeg ν₂).factorial : ℝ) ≠ 0 := by positivity
  have h4 : (mfact ν₁ : ℝ) ≠ 0 := by have := mfact_pos ν₁; positivity
  have h5 : (mfact ν₂ : ℝ) ≠ 0 := by have := mfact_pos ν₂; positivity
  have h6 : ∏ k : Fin a, (mfact (κ (Fin.castAdd c k)) : ℝ) ≠ 0 :=
    prod_ne_zero_iff.2 fun k _ => by have := mfact_pos (κ (Fin.castAdd c k)); positivity
  have h7 : ∏ k : Fin c, (mfact (κ (Fin.natAdd a k)) : ℝ) ≠ 0 :=
    prod_ne_zero_iff.2 fun k _ => by have := mfact_pos (κ (Fin.natAdd a k)); positivity
  have h8 : ∏ k : Fin a, ((mdeg (κ (Fin.castAdd c k))).factorial : ℝ) ≠ 0 :=
    prod_ne_zero_iff.2 fun k _ => by positivity
  have h9 : ∏ k : Fin c, ((mdeg (κ (Fin.natAdd a k))).factorial : ℝ) ≠ 0 :=
    prod_ne_zero_iff.2 fun k _ => by positivity
  field_simp

/-- `splitCoef` is invariant under permutations of the slots. -/
theorem splitCoef_comp_perm {s : ℕ} (ν : τ → ℕ) (κ : Fin s → τ → ℕ) (σ : Equiv.Perm (Fin s)) :
    splitCoef ν (fun k => κ (σ k)) = splitCoef ν κ := by
  simp only [splitCoef]
  rw [Equiv.prod_comp σ (fun k => mfact (κ k)),
    Equiv.prod_comp σ (fun k => (mdeg (κ k)).factorial)]

/-! ### The damping -/

theorem damp_pos (l : ℕ) : 0 < damp l := by
  unfold damp; positivity

@[simp] theorem damp_zero : damp 0 = 1 := by simp [damp]

/-- `d_k ≤ 16^j d_{k+j}`. -/
theorem damp_le (k j : ℕ) : damp k ≤ 16 ^ j * damp (k + j) := by
  unfold damp
  have h2 : (1 + (j : ℝ)) ≤ 2 ^ j := by
    have := Nat.lt_two_pow_self (n := j)
    have h : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h; linarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have key : (1 + ((k + j : ℕ) : ℝ)) ≤ 2 ^ j * (1 + k) := by
    push_cast
    nlinarith
  have h8 : (0 : ℝ) < 8 ^ k := by positivity
  rw [show (16 : ℝ) ^ j = 2 ^ j * 8 ^ j by rw [← mul_pow]; norm_num, pow_add]
  rw [div_le_iff₀ (by positivity)]
  have hk1 : (0 : ℝ) < 1 + k := by positivity
  have hkj : (0 : ℝ) < 1 + ((k + j : ℕ) : ℝ) := by positivity
  calc ((8 : ℝ) ^ k)⁻¹ = (2 ^ j * 8 ^ j * (((8 : ℝ) ^ k * 8 ^ j)⁻¹ / (1 + ((k + j : ℕ) : ℝ))))
        * ((1 + ((k + j : ℕ) : ℝ)) / 2 ^ j) := by
          field_simp
    _ ≤ (2 ^ j * 8 ^ j * (((8 : ℝ) ^ k * 8 ^ j)⁻¹ / (1 + ((k + j : ℕ) : ℝ)))) * (1 + k) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ (by positivity)]
          linarith
    _ = _ := by ring

end CommunicationComplexity.SubpolyRank.Construct.Structural
