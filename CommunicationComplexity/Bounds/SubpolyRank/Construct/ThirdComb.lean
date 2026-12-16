import CommunicationComplexity.Bounds.SubpolyRank.Construct.Pins
import Mathlib.Algebra.Order.Sub.Prod

/-!
# Combinatorics of the coordinates `p_ν` (for hypothesis (iii), §4.6)

The coefficient identities behind "Synthesis with external constants gives exactly (iii), since the
two factors must together use every argument of the split" (Luo §4.6, lines 833–835), and behind
the evaluation of `W² + 2θW` at the base differences ((4.3), line 550).

* `boxF l`: the multi-indices `ν ≤ l`; `mchoose l a = ∏_i binom(l_i, a_i)`.
* `vandS`: the multi-index Vandermonde identity
  `∑_{a_1 + ⋯ + a_s = ν, a_r ≤ l_r} ∏_r binom(l_r, a_r) = binom(l_1 + ⋯ + l_s, ν)`, by induction
  on `s` from the two-term identity `vand2` (`Nat.add_choose_eq` in every variable).
* `nrm ν = √(|ν|!/ν!)`, so that `p_ν = nrm ν · z^ν`; `splitCoef_eq` and `mulCoef_eq` write the
  coefficients of `Poly.lean` with it.
* `sqC W`: the coefficients of `W²` in the coordinates `p_ν`
  (`(W²)_Λ = ∑_{ν ≤ Λ} W_ν W_{Λ-ν} mulCoef(ν, Λ-ν)`, from `p_ν p_μ = mulCoef(ν, μ) p_{ν+μ}`,
  `pmon_mul`).
* `core_identity`: the coefficient of `∏_r p_{l_r}(z_r)` in `(W²)(z_1 + ⋯ + z_s)` is the sum over
  all slotwise splittings `l_r = a_r + b_r` of the products of the coefficients of
  `∏_r p_{a_r}(z_r)` and `∏_r p_{b_r}(z_r)` in `W(z_1 + ⋯ + z_s)`, multiplied slotwise. This is
  the identity `Δ_s(W²) = ∑_{I ∪ J = [s]} Δ_I W · Δ_J W` in coordinates.
* `sum_box_conv`: `∑_Λ ∑_{ν ≤ Λ} f(ν, Λ - ν) = ∑_ν ∑_μ f(ν, μ)` for finitely supported `f`.
* `mulCoef_le`, `card_boxF_le`: crude bounds `mulCoef(ν, μ) ≤ 2^{|ν+μ|}`, `#{ν ≤ l} ≤ 2^{|l|}`.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Third

open Finset
open scoped InnerProductSpace

variable {τ : Type} [Fintype τ]

/-! ### Multi-indices -/

theorem mdeg_add (ν μ : τ → ℕ) : mdeg (ν + μ) = mdeg ν + mdeg μ := by
  simp [mdeg, sum_add_distrib]

theorem mgrade_add (gr ν μ : τ → ℕ) : mgrade gr (ν + μ) = mgrade gr ν + mgrade gr μ := by
  simp [mgrade, mul_add, sum_add_distrib]

theorem mdeg_zero : mdeg (0 : τ → ℕ) = 0 := by simp [mdeg]

theorem mfact_zero : mfact (0 : τ → ℕ) = 1 := by simp [mfact]

theorem mfact_pos (ν : τ → ℕ) : 0 < mfact ν :=
  prod_pos fun _ _ => Nat.factorial_pos _

theorem mdeg_sum {ι : Type*} (s : Finset ι) (f : ι → τ → ℕ) :
    mdeg (∑ r ∈ s, f r) = ∑ r ∈ s, mdeg (f r) := by
  simp only [mdeg, Finset.sum_apply]
  exact Finset.sum_comm

theorem mdeg_le_of_le {ν μ : τ → ℕ} (h : ν ≤ μ) : mdeg ν ≤ mdeg μ :=
  sum_le_sum fun i _ => h i

/-- `mdeg (μ - ν) = mdeg μ - mdeg ν` for `ν ≤ μ`. -/
theorem mdeg_sub {ν μ : τ → ℕ} (h : ν ≤ μ) : mdeg (μ - ν) = mdeg μ - mdeg ν := by
  have h1 : mdeg (ν + (μ - ν)) = mdeg μ := by rw [add_tsub_cancel_of_le h]
  rw [mdeg_add] at h1
  omega

/-! ### Multi-index binomials and the Vandermonde identity -/

/-- `binom(l, a) = ∏_i binom(l_i, a_i)`. -/
def mchoose (l a : τ → ℕ) : ℕ := ∏ i, (l i).choose (a i)

theorem mchoose_mul {l a : τ → ℕ} (h : a ≤ l) : mchoose l a * mfact a * mfact (l - a) = mfact l := by
  unfold mchoose mfact
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => Nat.choose_mul_factorial_mul_factorial (h i)

theorem mchoose_zero_left (ν : τ → ℕ) : mchoose 0 ν = if ν = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [mchoose]
  · obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
      by_contra hc
      exact h (funext fun i => not_not.1 fun hi => hc ⟨i, hi⟩)
    exact prod_eq_zero (mem_univ i) (Nat.choose_eq_zero_of_lt (by simp; omega))

/-! ### The normalization `p_ν = nrm ν · z^ν` -/

/-- `√(|ν|!/ν!)`, the normalization of `p_ν`. -/
noncomputable def nrm (ν : τ → ℕ) : ℝ := Real.sqrt ((mdeg ν).factorial / mfact ν)

theorem nrm_pos (ν : τ → ℕ) : 0 < nrm ν := by
  unfold nrm
  apply Real.sqrt_pos.2
  have h1 : (0 : ℝ) < (mdeg ν).factorial := by exact_mod_cast Nat.factorial_pos _
  have h2 : (0 : ℝ) < mfact ν := by exact_mod_cast mfact_pos ν
  positivity

theorem nrm_zero : nrm (0 : τ → ℕ) = 1 := by
  simp [nrm, mdeg_zero, mfact_zero]

theorem nrm_mul_self (ν : τ → ℕ) : nrm ν * nrm ν = (mdeg ν).factorial / mfact ν := by
  unfold nrm
  apply Real.mul_self_sqrt
  positivity

theorem pmon_eq (ν : τ → ℕ) (z : EuclideanSpace ℝ τ) : pmon ν z = nrm ν * ∏ i, z i ^ ν i := rfl

theorem prod_nrm_mul_self {ι : Type*} (s : Finset ι) (κ : ι → τ → ℕ) :
    (∏ k ∈ s, nrm (κ k)) * ∏ k ∈ s, nrm (κ k) =
      ∏ k ∈ s, ((mdeg (κ k)).factorial / mfact (κ k) : ℝ) := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun k _ => nrm_mul_self _

/-- `splitCoef ν κ = nrm ν · (ν!/∏_k κ_k!) / ∏_k nrm κ_k`. -/
theorem splitCoef_eq {s : ℕ} (ν : τ → ℕ) (κ : Fin s → τ → ℕ) :
    splitCoef ν κ = nrm ν * ((mfact ν : ℝ) / ∏ k, (mfact (κ k) : ℝ)) / ∏ k, nrm (κ k) := by
  have hpos : ∀ ν : τ → ℕ, (0 : ℝ) < mfact ν := fun ν => by exact_mod_cast mfact_pos ν
  have hfpos : ∀ l : ℕ, (0 : ℝ) < l.factorial := fun l => by exact_mod_cast Nat.factorial_pos l
  have hP : (0 : ℝ) < ∏ k, nrm (κ k) := prod_pos fun k _ => nrm_pos _
  have hA : (0 : ℝ) < ∏ k, (mfact (κ k) : ℝ) := prod_pos fun k _ => hpos _
  have hB : (0 : ℝ) < ∏ k, ((mdeg (κ k)).factorial : ℝ) := prod_pos fun k _ => hfpos _
  unfold splitCoef
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by have := nrm_pos ν; positivity)]
  have e1 := nrm_mul_self ν
  have e2 := prod_nrm_mul_self univ κ
  rw [prod_div_distrib] at e2
  push_cast
  set N := ∏ k, nrm (κ k) with hN
  set A := ∏ k, (mfact (κ k) : ℝ) with hA'
  set B := ∏ k, ((mdeg (κ k)).factorial : ℝ) with hB'
  have : (nrm ν * ((mfact ν : ℝ) / A) / N) * (nrm ν * ((mfact ν : ℝ) / A) / N) =
      (nrm ν * nrm ν) * ((mfact ν : ℝ) / A) ^ 2 / (N * N) := by ring
  rw [this, e1, e2]
  have := hpos ν
  have := hfpos (mdeg ν)
  field_simp

/-- `mulCoef ν μ = nrm ν · nrm μ / nrm (ν + μ)`. -/
theorem mulCoef_eq (ν μ : τ → ℕ) : mulCoef ν μ = nrm ν * nrm μ / nrm (ν + μ) := by
  have hpos : ∀ ν : τ → ℕ, (0 : ℝ) < mfact ν := fun ν => by exact_mod_cast mfact_pos ν
  have hfpos : ∀ l : ℕ, (0 : ℝ) < l.factorial := fun l => by exact_mod_cast Nat.factorial_pos l
  have h1 := nrm_pos ν
  have h2 := nrm_pos μ
  have h3 := nrm_pos (ν + μ)
  unfold mulCoef
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have : nrm ν * nrm μ / nrm (ν + μ) * (nrm ν * nrm μ / nrm (ν + μ)) =
      (nrm ν * nrm ν) * (nrm μ * nrm μ) / (nrm (ν + μ) * nrm (ν + μ)) := by
    field_simp
  rw [this, nrm_mul_self, nrm_mul_self, nrm_mul_self]
  have := hpos ν
  have := hpos μ
  have := hpos (ν + μ)
  have := hfpos (mdeg ν)
  have := hfpos (mdeg μ)
  have := hfpos (mdeg (ν + μ))
  field_simp

theorem mulCoef_zero_right (ν : τ → ℕ) : mulCoef ν 0 = 1 := by
  rw [mulCoef_eq, add_zero, nrm_zero, mul_one, div_self (nrm_pos ν).ne']

theorem mulCoef_zero_left (ν : τ → ℕ) : mulCoef 0 ν = 1 := by
  rw [mulCoef_eq, zero_add, nrm_zero, one_mul, div_self (nrm_pos ν).ne']

/-- `p_ν p_μ = mulCoef(ν, μ) p_{ν+μ}`. -/
theorem pmon_mul (ν μ : τ → ℕ) (z : EuclideanSpace ℝ τ) :
    pmon ν z * pmon μ z = mulCoef ν μ * pmon (ν + μ) z := by
  rw [pmon_eq, pmon_eq, pmon_eq, mulCoef_eq]
  have h3 := nrm_pos (ν + μ)
  have hz : ∏ i, z i ^ (ν + μ) i = (∏ i, z i ^ ν i) * ∏ i, z i ^ μ i := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]
  rw [hz]
  field_simp

/-- `(ν + μ)! ≤ 2^{|ν+μ|} ν! μ!`. -/
theorem mfact_add_le (ν μ : τ → ℕ) : mfact (ν + μ) ≤ 2 ^ mdeg (ν + μ) * (mfact ν * mfact μ) := by
  unfold mfact mdeg
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod fun i _ => ?_
  rw [Pi.add_apply, ← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (ν i) (μ i)),
    Nat.add_sub_cancel_left, mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)

/-- `mulCoef(ν, μ) ≤ 2^{|ν + μ|}`. -/
theorem mulCoef_le (ν μ : τ → ℕ) : mulCoef ν μ ≤ 2 ^ mdeg (ν + μ) := by
  unfold mulCoef
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hpos : ∀ ν : τ → ℕ, (0 : ℝ) < mfact ν := fun ν => by exact_mod_cast mfact_pos ν
  have hfpos : ∀ l : ℕ, (0 : ℝ) < l.factorial := fun l => by exact_mod_cast Nat.factorial_pos l
  have h1 : (mdeg ν).factorial * (mdeg μ).factorial ≤ (mdeg (ν + μ)).factorial := by
    rw [mdeg_add]
    exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  have h2 := mfact_add_le ν μ
  have h1' : ((mdeg ν).factorial : ℝ) * (mdeg μ).factorial ≤ (mdeg (ν + μ)).factorial := by
    exact_mod_cast h1
  have h2' : (mfact (ν + μ) : ℝ) ≤ 2 ^ mdeg (ν + μ) * (mfact ν * mfact μ) := by exact_mod_cast h2
  have hp : (1 : ℝ) ≤ 2 ^ mdeg (ν + μ) := one_le_pow₀ (by norm_num)
  rw [div_le_iff₀ (by have := hpos ν; have := hpos μ; have := hfpos (mdeg (ν + μ)); positivity)]
  calc ((mdeg ν).factorial : ℝ) * (mdeg μ).factorial * mfact (ν + μ)
      ≤ (mdeg (ν + μ)).factorial * (2 ^ mdeg (ν + μ) * (mfact ν * mfact μ)) :=
        mul_le_mul h1' h2' (by positivity) (by positivity)
    _ ≤ (2 ^ mdeg (ν + μ)) ^ 2 * (mfact ν * mfact μ * (mdeg (ν + μ)).factorial) := by
        have : (2 : ℝ) ^ mdeg (ν + μ) ≤ (2 ^ mdeg (ν + μ)) ^ 2 := by nlinarith
        have h0 : (0 : ℝ) ≤ mfact ν * mfact μ * (mdeg (ν + μ)).factorial := by positivity
        nlinarith

variable [DecidableEq τ]

/-- The multi-indices `ν ≤ l`. -/
def boxF (l : τ → ℕ) : Finset (τ → ℕ) := Fintype.piFinset fun i => range (l i + 1)

theorem mem_boxF {l ν : τ → ℕ} : ν ∈ boxF l ↔ ν ≤ l := by
  simp [boxF, Fintype.mem_piFinset, Pi.le_def]

/-- Vandermonde with an indicator: `binom(m + n, k) = ∑_{j ≤ m, j ≤ k} binom(m, j) binom(n, k - j)`. -/
theorem choose_add_eq_sum (m n k : ℕ) :
    (m + n).choose k =
      ∑ j ∈ range (m + 1), if j ≤ k then m.choose j * n.choose (k - j) else 0 := by
  rw [Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i * n.choose j), ← sum_filter]
  rw [← sum_filter_of_ne (p := fun j => j ≤ m)]
  · congr 1
    ext j
    simp only [mem_filter, mem_range]
    omega
  · intro j _ hj
    by_contra hc
    exact hj (by rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul])

/-- **Two-term multi-index Vandermonde.** -/
theorem vand2 (l l' ν : τ → ℕ) :
    ∑ a ∈ boxF l, (if a ≤ ν then mchoose l a * mchoose l' (ν - a) else 0) =
      mchoose (l + l') ν := by
  unfold mchoose
  simp only [Pi.add_apply, choose_add_eq_sum]
  rw [prod_univ_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_ite_zero]
  simp only [mem_univ, true_implies, Pi.le_def, prod_mul_distrib, Pi.sub_apply]

omit [Fintype τ] [DecidableEq τ] in
/-- Splitting the first slot off a sum over `piFinset`. -/
theorem sum_piFinset_succ {M : Type*} [AddCommMonoid M] {s : ℕ} (t : Fin (s + 1) → Finset (τ → ℕ))
    (f : (Fin (s + 1) → τ → ℕ) → M) :
    ∑ a ∈ Fintype.piFinset t, f a =
      ∑ a₀ ∈ t 0, ∑ a' ∈ Fintype.piFinset (fun i => t i.succ), f (Fin.cons a₀ a') := by
  rw [← sum_product' (s := t 0) (t := Fintype.piFinset (fun i => t i.succ))
    (f := fun a₀ a' => f (Fin.cons a₀ a'))]
  refine sum_nbij' (fun a => (a 0, Fin.tail a)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Fintype.mem_piFinset] at ha
    exact mem_product.2 ⟨ha 0, Fintype.mem_piFinset.2 fun i => ha i.succ⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    rw [Fintype.mem_piFinset] at h2
    rw [Fintype.mem_piFinset]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h1
    · simpa using h2 j
  · intro a _
    exact Fin.cons_self_tail a
  · intro p _
    simp
  · intro a _
    simp

/-- **Multi-index Vandermonde**: `∑_{a_1 + ⋯ + a_s = ν, a_r ≤ l_r} ∏_r binom(l_r, a_r) =
binom(l_1 + ⋯ + l_s, ν)`. -/
theorem vandS : ∀ (s : ℕ) (lam : Fin s → τ → ℕ) (ν : τ → ℕ),
    ∑ a ∈ Fintype.piFinset (fun r => boxF (lam r)),
      (if ∑ r, a r = ν then ∏ r, mchoose (lam r) (a r) else 0) = mchoose (∑ r, lam r) ν
  | 0, lam, ν => by
    simp only [univ_eq_empty, sum_empty, prod_empty]
    rw [mchoose_zero_left]
    simp only [eq_comm (a := (0 : τ → ℕ))]
    rw [sum_const]
    have : (Fintype.piFinset fun r : Fin 0 => boxF (lam r)).card = 1 := by
      rw [Fintype.card_piFinset]; simp
    rw [this, one_smul]
  | s + 1, lam, ν => by
    rw [sum_piFinset_succ]
    simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have key : ∀ a₀ ∈ boxF (lam 0),
        (∑ a' ∈ Fintype.piFinset (fun i : Fin s => boxF (lam i.succ)),
          if a₀ + ∑ r, a' r = ν then mchoose (lam 0) a₀ * ∏ r : Fin s, mchoose (lam r.succ) (a' r)
          else 0) =
        if a₀ ≤ ν then mchoose (lam 0) a₀ * mchoose (∑ r : Fin s, lam r.succ) (ν - a₀) else 0 := by
      intro a₀ _
      split_ifs with h
      · rw [← vandS s (fun r => lam r.succ) (ν - a₀), mul_sum]
        refine sum_congr rfl fun a' _ => ?_
        have hiff : a₀ + ∑ r, a' r = ν ↔ ∑ r, a' r = ν - a₀ := by
          constructor
          · intro e; rw [← e, add_tsub_cancel_left]
          · intro e; rw [e, add_tsub_cancel_of_le h]
        by_cases hc : ∑ r, a' r = ν - a₀
        · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc]
        · rw [ite_eq_right (fun e => hc (hiff.1 e)), ite_eq_right hc, mul_zero]
      · refine sum_eq_zero fun a' _ => ?_
        rw [ite_eq_right]
        intro e
        exact h (e ▸ le_self_add)
    rw [sum_congr rfl key, vand2]

/-- The real form of `vandS`: with `Λ = ∑_r l_r` and `ν ≤ Λ`,
`∑_{∑_r a_r = ν} (ν!/∏_r a_r!) ((Λ - ν)!/∏_r (l_r - a_r)!) = Λ!/∏_r l_r!`. -/
theorem vand_real {s : ℕ} (lam : Fin s → τ → ℕ) (ν : τ → ℕ) (hν : ν ≤ ∑ r, lam r) :
    ∑ a ∈ Fintype.piFinset (fun r => boxF (lam r)),
      (if ∑ r, a r = ν then ((mfact ν : ℝ) / ∏ r, (mfact (a r) : ℝ)) *
        ((mfact (∑ r, lam r - ν) : ℝ) / ∏ r, (mfact (lam r - a r) : ℝ)) else 0) =
      (mfact (∑ r, lam r) : ℝ) / ∏ r, (mfact (lam r) : ℝ) := by
  set Λ := ∑ r, lam r with hΛ
  have hpos : ∀ ν : τ → ℕ, (0 : ℝ) < mfact ν := fun ν => by exact_mod_cast mfact_pos ν
  have hprodpos : (0 : ℝ) < ∏ r, (mfact (lam r) : ℝ) := prod_pos fun r _ => hpos _
  have key : ∀ a ∈ Fintype.piFinset (fun r => boxF (lam r)),
      (if ∑ r, a r = ν then ((mfact ν : ℝ) / ∏ r, (mfact (a r) : ℝ)) *
        ((mfact (Λ - ν) : ℝ) / ∏ r, (mfact (lam r - a r) : ℝ)) else 0) =
      ((mfact ν : ℝ) * mfact (Λ - ν) / ∏ r, (mfact (lam r) : ℝ)) *
        ((if ∑ r, a r = ν then ∏ r, mchoose (lam r) (a r) else 0 : ℕ) : ℝ) := by
    intro a ha
    have hle : ∀ r, a r ≤ lam r := fun r => mem_boxF.1 (Fintype.mem_piFinset.1 ha r)
    split_ifs with h
    · have hfac : ∏ r, (mfact (lam r) : ℝ) =
          (∏ r, (mchoose (lam r) (a r) : ℝ)) * (∏ r, (mfact (a r) : ℝ)) *
            ∏ r, (mfact (lam r - a r) : ℝ) := by
        rw [← prod_mul_distrib, ← prod_mul_distrib]
        refine prod_congr rfl fun r _ => ?_
        exact_mod_cast (mchoose_mul (hle r)).symm
      have ha0 : (0 : ℝ) < ∏ r, (mfact (a r) : ℝ) := prod_pos fun r _ => hpos _
      have hb0 : (0 : ℝ) < ∏ r, (mfact (lam r - a r) : ℝ) := prod_pos fun r _ => hpos _
      have hc0 : (0 : ℝ) < ∏ r, (mchoose (lam r) (a r) : ℝ) := prod_pos fun r _ => by
        have : 0 < mchoose (lam r) (a r) :=
          prod_pos fun i _ => Nat.choose_pos ((hle r) i)
        exact_mod_cast this
      rw [hfac]
      push_cast
      field_simp
    · simp
  rw [sum_congr rfl key, ← mul_sum, ← Nat.cast_sum, vandS, ← hΛ]
  have hm := mchoose_mul hν
  have hm' : (mchoose Λ ν : ℝ) * mfact ν * mfact (Λ - ν) = mfact Λ := by exact_mod_cast hm
  rw [← hm']
  field_simp

/-! ### The square of a polynomial and the splitting identity -/

/-- The coefficients of `W²` in the coordinates `p_ν`: `∑_{ν ≤ Λ} W_ν W_{Λ-ν} mulCoef(ν, Λ - ν)`. -/
noncomputable def sqC (W : (τ → ℕ) → ℝ) (Λ : τ → ℕ) : ℝ :=
  ∑ ν ∈ boxF Λ, W ν * W (Λ - ν) * mulCoef ν (Λ - ν)

/-- **The splitting identity.** For slot monomials `l_1, …, l_s` with sum `Λ`: the sum over the
slotwise splittings `l_r = a_r + b_r` of the coefficient of `∏_r p_{a_r}(z_r)` in `W(∑ z_r)`, times
that of `∏_r p_{b_r}(z_r)`, times the slotwise multiplication coefficients, is the coefficient of
`∏_r p_{l_r}(z_r)` in `(W²)(∑ z_r)`. -/
theorem core_identity {s : ℕ} (W : (τ → ℕ) → ℝ) (lam : Fin s → τ → ℕ) :
    ∑ a ∈ Fintype.piFinset (fun r => boxF (lam r)),
      W (∑ r, a r) * W (∑ r, (lam r - a r)) * (splitCoef (∑ r, a r) a *
        splitCoef (∑ r, (lam r - a r)) (fun r => lam r - a r) * ∏ r, mulCoef (a r) (lam r - a r)) =
      sqC W (∑ r, lam r) * splitCoef (∑ r, lam r) lam := by
  set Λ := ∑ r, lam r with hΛ
  set P := Fintype.piFinset (fun r => boxF (lam r)) with hP
  have hle : ∀ a ∈ P, ∀ r, a r ≤ lam r := fun a ha r =>
    mem_boxF.1 (Fintype.mem_piFinset.1 ha r)
  have hmaps : ∀ a ∈ P, ∑ r, a r ∈ boxF Λ := fun a ha =>
    mem_boxF.2 (sum_le_sum fun r _ => hle a ha r)
  have hsub : ∀ a ∈ P, ∑ r, (lam r - a r) = Λ - ∑ r, a r := fun a ha =>
    sum_tsub_distrib _ fun r _ => hle a ha r
  rw [← sum_fiberwise_of_maps_to hmaps]
  unfold sqC
  rw [sum_mul]
  refine sum_congr rfl fun ν hν => ?_
  have hνΛ : ν ≤ Λ := mem_boxF.1 hν
  have hNP : (0 : ℝ) < ∏ r, nrm (lam r) := prod_pos fun r _ => nrm_pos _
  -- each term of the fiber
  have hterm : ∀ a ∈ P.filter (fun a => ∑ r, a r = ν),
      W (∑ r, a r) * W (∑ r, (lam r - a r)) * (splitCoef (∑ r, a r) a *
        splitCoef (∑ r, (lam r - a r)) (fun r => lam r - a r) *
          ∏ r, mulCoef (a r) (lam r - a r)) =
      W ν * W (Λ - ν) * (nrm ν * nrm (Λ - ν) / ∏ r, nrm (lam r)) *
        (if ∑ r, a r = ν then ((mfact ν : ℝ) / ∏ r, (mfact (a r) : ℝ)) *
          ((mfact (Λ - ν) : ℝ) / ∏ r, (mfact (lam r - a r) : ℝ)) else 0) := by
    intro a ha
    obtain ⟨haP, haν⟩ := mem_filter.1 ha
    rw [ite_eq_left haν, hsub a haP, haν, splitCoef_eq, splitCoef_eq]
    have hmul : ∏ r, mulCoef (a r) (lam r - a r) =
        (∏ r, nrm (a r)) * (∏ r, nrm (lam r - a r)) / ∏ r, nrm (lam r) := by
      rw [← prod_mul_distrib, ← prod_div_distrib]
      refine prod_congr rfl fun r _ => ?_
      rw [mulCoef_eq, add_tsub_cancel_of_le (hle a haP r)]
    rw [hmul]
    have hA : (0 : ℝ) < ∏ r, nrm (a r) := prod_pos fun r _ => nrm_pos _
    have hB : (0 : ℝ) < ∏ r, nrm (lam r - a r) := prod_pos fun r _ => nrm_pos _
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum, sum_filter]
  have hfilt : ∑ a ∈ P, (if ∑ r, a r = ν then
      (if ∑ r, a r = ν then ((mfact ν : ℝ) / ∏ r, (mfact (a r) : ℝ)) *
        ((mfact (Λ - ν) : ℝ) / ∏ r, (mfact (lam r - a r) : ℝ)) else 0) else 0) =
      (mfact Λ : ℝ) / ∏ r, (mfact (lam r) : ℝ) := by
    rw [← vand_real lam ν hνΛ]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> rfl
  rw [hfilt, mulCoef_eq, splitCoef_eq, add_tsub_cancel_of_le hνΛ]
  have hN := nrm_pos Λ
  field_simp

/-! ### Reindexing convolutions -/

/-- `∑_{Λ ∈ SΛ} ∑_{ν ≤ Λ} f(ν, Λ - ν)` is the sum of `f(ν, μ)` over the pairs of `S₁ × S₁` with
`ν + μ ∈ SΛ`, when `f` vanishes off `S₁ × S₁`. -/
theorem sum_box_conv_filter (SΛ S₁ : Finset (τ → ℕ)) (f : (τ → ℕ) → (τ → ℕ) → ℝ)
    (hf : ∀ ν μ, f ν μ ≠ 0 → ν ∈ S₁ ∧ μ ∈ S₁) :
    ∑ Λ ∈ SΛ, ∑ ν ∈ boxF Λ, f ν (Λ - ν) =
      ∑ p ∈ (S₁ ×ˢ S₁).filter (fun p => p.1 + p.2 ∈ SΛ), f p.1 p.2 := by
  rw [sum_sigma']
  refine sum_bij_ne_zero (fun x _ _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
  · intro x hx hne
    obtain ⟨hx1, hx2⟩ := mem_sigma.1 hx
    have := hf _ _ hne
    refine mem_filter.2 ⟨mem_product.2 this, ?_⟩
    simp only
    rw [add_tsub_cancel_of_le (mem_boxF.1 hx2)]
    exact hx1
  · intro x hx _ y hy _ hxy
    obtain ⟨-, hx2⟩ := mem_sigma.1 hx
    obtain ⟨-, hy2⟩ := mem_sigma.1 hy
    simp only [Prod.mk.injEq] at hxy
    have e1 : x.1 = y.1 := by
      rw [← add_tsub_cancel_of_le (mem_boxF.1 hx2), ← add_tsub_cancel_of_le (mem_boxF.1 hy2),
        hxy.2, hxy.1]
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    simp only at e1 hxy
    subst e1
    rw [hxy.1]
  · intro p hp hne
    obtain ⟨-, hp2⟩ := mem_filter.1 hp
    refine ⟨⟨p.1 + p.2, p.1⟩, mem_sigma.2 ⟨hp2, mem_boxF.2 le_self_add⟩, ?_, ?_⟩
    · simpa using hne
    · simp
  · intro x _ _
    rfl

/-- `∑_{Λ ∈ SΛ} ∑_{ν ≤ Λ} f(ν, Λ - ν) = ∑_{ν, μ ∈ S₁} f(ν, μ)` when `f` vanishes off `S₁ × S₁`
and `S₁ + S₁ ⊆ SΛ`. -/
theorem sum_box_conv (SΛ S₁ : Finset (τ → ℕ)) (f : (τ → ℕ) → (τ → ℕ) → ℝ)
    (hf : ∀ ν μ, f ν μ ≠ 0 → ν ∈ S₁ ∧ μ ∈ S₁) (hS : ∀ ν ∈ S₁, ∀ μ ∈ S₁, ν + μ ∈ SΛ) :
    ∑ Λ ∈ SΛ, ∑ ν ∈ boxF Λ, f ν (Λ - ν) = ∑ ν ∈ S₁, ∑ μ ∈ S₁, f ν μ := by
  rw [sum_box_conv_filter SΛ S₁ f hf, filter_true_of_mem, sum_product]
  intro p hp
  obtain ⟨h1, h2⟩ := mem_product.1 hp
  exact hS _ h1 _ h2

/-- The inequality form of `sum_box_conv` for nonnegative `f`, for any `SΛ`. -/
theorem sum_box_conv_le (SΛ S₁ : Finset (τ → ℕ)) (f : (τ → ℕ) → (τ → ℕ) → ℝ)
    (hf : ∀ ν μ, f ν μ ≠ 0 → ν ∈ S₁ ∧ μ ∈ S₁) (hf0 : ∀ ν μ, 0 ≤ f ν μ) :
    ∑ Λ ∈ SΛ, ∑ ν ∈ boxF Λ, f ν (Λ - ν) ≤ ∑ ν ∈ S₁, ∑ μ ∈ S₁, f ν μ := by
  rw [sum_box_conv_filter SΛ S₁ f hf, ← sum_product']
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => hf0 _ _

/-! ### Crude bounds -/

theorem card_boxF_le (l : τ → ℕ) : ((boxF l).card : ℝ) ≤ 2 ^ mdeg l := by
  have h : (boxF l).card ≤ 2 ^ mdeg l := by
    rw [boxF, Fintype.card_piFinset, mdeg, ← prod_pow_eq_pow_sum]
    refine prod_le_prod fun i _ => ?_
    rw [card_range]
    exact Nat.lt_two_pow_self
  exact_mod_cast h

end CommunicationComplexity.SubpolyRank.Construct.Third
