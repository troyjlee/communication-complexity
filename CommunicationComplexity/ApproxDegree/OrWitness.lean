import CommunicationComplexity.ApproxDegree.Bridge

/-!
# The dual witness for `OR`, and approximate degree `Ω(√n)`

Ported from the approximate-degree library `ApproxDegOr` (`~/TEX/APPROX/lean`, commit `22c5777`,
file `ApproxDegOr/Headline.lean`), for Stage 8 of `NOF_PLAN.md` (§2.7, step 3).

For `0 < ε < 1/2` put `c(ε) = (1 − 2ε)/(10(1 − ε))` and `D = ⌊c(ε) √n⌋₊`.

* `exists_dualWitness_OR`: for `n ≥ 1` there is a `DualWitness ORf ε D` on `{0,1}ⁿ`.
  - `dualWitness_OR_of_one_le`, the case `D ≥ 1`: the univariate witness `Φ` is the (negated,
    weight-reindexed) divided-difference certificate of `Certificate.lean` on the
    rounded-Chebyshev alternation set of `Chebyshev.lean`, and `dualWitness_of_univariate`
    symmetrizes it. The mass condition `ε(1 + B_P) < 1` follows from `B_P ≤ λa ≤ 1/(1 − 5c)`,
    via `log ρ ≤ 2/(√n − 1)` and `cosh t ≤ eᵗ ≤ 1/(1 − t)`. This case forces `n ≥ 100`.
  - `orZeroDualWitness`, the case `D = 0`: `ψ = (δ_{1…1} − δ_{0…0}) / 2` (`orZeroPsi`) is
    orthogonal to the constants and has correlation `1/2 > ε` with `ORf`, for every `n ≥ 1`.
* `approxDegree_OR_lower_explicit`: no polynomial of total degree at most `D` approximates `ORf`
  within `ε` pointwise, from the witness and weak duality (`no_approx_of_dualWitness`);
  `approxDegree_OR_lower` is its existential form.

The hypothesis is `ε < 1/2`: for `ε ≥ 1/2` the constant polynomial `1/2` approximates `ORf`
within `1/2`.

**Changes from the source.** The namespace is `CommunicationComplexity.ApproxDegree`. The
file-wide `set_option maxHeartbeats 1000000` is now scoped to `dualWitness_OR_of_one_le`.
Mechanical updates for the pinned Mathlib: `MvPolynomial.coeff 0 p` is written `p.coeff 0`, and
the deprecated `if_pos`/`if_neg` are `ite_eq_left`/`ite_eq_right`. The mathematics changes only to
export the witness:
* in the source, `approxDegree_OR_lower_explicit` builds the witness inside its proof (case
  `D ≥ 1`) and handles `D = 0` by `no_const_approx`. Its `D ≥ 1` branch is now the lemma
  `dualWitness_OR_of_one_le`, verbatim up to indentation, except that it states the floor as
  `1 ≤ D` instead of `0 < D`, repeats the five-line preamble defining `c`, and returns the witness
  (`dualWitness_of_univariate …`) instead of applying weak duality to it;
* `orZeroPsi`, its lemmas and `orZeroDualWitness` are new, adapted from the degree-`0` example in
  `CommunicationComplexityChecks/NOFInterfaces.lean`; `exists_dualWitness_OR` is new;
* `approxDegree_OR_lower_explicit` (same statement) is now proved from `exists_dualWitness_OR` and
  `no_approx_of_dualWitness`. `no_const_approx` is kept as in the source, although the headline no
  longer uses it.
-/

namespace CommunicationComplexity.ApproxDegree

open Polynomial Finset Real

/-- A polynomial of total degree 0 cannot `ε`-approximate `ORf` for `ε < 1/2`
(as soon as the cube has both a true and a false point, i.e. `n ≥ 1`). -/
lemma no_const_approx (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε' : ε < 1/2)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree = 0) :
    ¬ Approximates p ORf ε := by
  intro happ
  have hpC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp
  have hconst : ∀ x : Fin n → Bool, evalB p x = p.coeff 0 := by
    intro x
    rw [evalB]
    conv_lhs => rw [hpC]
    rw [MvPolynomial.eval_C]
  have hor0 : ORf (fun _ : Fin n => false) = 0 := by
    rw [ORf, ite_eq_right]
    rintro ⟨i, hi⟩
    simp at hi
  have hor1 : ORf (fun _ : Fin n => true) = 1 := by
    rw [ORf, ite_eq_left ⟨⟨0, by omega⟩, rfl⟩]
  have h0 := happ (fun _ => false)
  have h1 := happ (fun _ => true)
  rw [hconst, hor0] at h0
  rw [hconst, hor1] at h1
  obtain ⟨h0a, h0b⟩ := abs_le.mp h0
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  linarith

/-! ## The witness in degree `0` -/

/-- The degree-`0` witness for `OR` on `{0,1}ᵐ`: `1/2` at the all-ones point, `−1/2` at the
all-zeros point, `0` elsewhere. (For `m = 0` the two points coincide; the lemmas assume
`m ≥ 1`.) -/
noncomputable def orZeroPsi (m : ℕ) (x : Fin m → Bool) : ℝ :=
  if x = (fun _ => true) then 1 / 2 else if x = (fun _ => false) then -1 / 2 else 0

theorem orZeroPsi_one (m : ℕ) : orZeroPsi m (fun _ => true) = 1 / 2 := by
  simp [orZeroPsi]

theorem orZeroPsi_zero {m : ℕ} (hm : 1 ≤ m) : orZeroPsi m (fun _ => false) = -1 / 2 := by
  have hne : (fun _ : Fin m => false) ≠ fun _ => true := fun h => by
    simpa using congr_fun h ⟨0, hm⟩
  simp [orZeroPsi, hne]

/-- Against any `φ`, the degree-`0` witness picks out `(φ(1…1) − φ(0…0)) / 2`. -/
theorem sum_orZeroPsi_mul {m : ℕ} (hm : 1 ≤ m) (φ : (Fin m → Bool) → ℝ) :
    ∑ x, orZeroPsi m x * φ x = (φ (fun _ => true) - φ (fun _ => false)) / 2 := by
  have hne : (fun _ : Fin m => true) ≠ fun _ => false := fun h => by
    simpa using congr_fun h ⟨0, hm⟩
  rw [Finset.sum_eq_add (fun _ => true) (fun _ => false) hne
    (fun x _ hx => by simp [orZeroPsi, hx.1, hx.2]) (by simp) (by simp),
    orZeroPsi_one, orZeroPsi_zero hm]
  ring

/-- The degree-`0` witness has `ℓ¹` mass `1`. -/
theorem sum_abs_orZeroPsi {m : ℕ} (hm : 1 ≤ m) : ∑ x, |orZeroPsi m x| = 1 := by
  have hne : (fun _ : Fin m => true) ≠ fun _ => false := fun h => by
    simpa using congr_fun h ⟨0, hm⟩
  rw [Finset.sum_eq_add (fun _ => true) (fun _ => false) hne
    (fun x _ hx => by simp [orZeroPsi, hx.1, hx.2]) (by simp) (by simp),
    orZeroPsi_one, orZeroPsi_zero hm]
  norm_num

/-- The degree-`0` witness has correlation `1/2` with `ORf`. -/
theorem sum_orZeroPsi_mul_ORf {m : ℕ} (hm : 1 ≤ m) :
    ∑ x, orZeroPsi m x * ORf x = 1 / 2 := by
  have h1 : ORf (fun _ : Fin m => true) = 1 := by
    rw [ORf, ite_eq_left_iff]
    exact fun h => absurd ⟨⟨0, hm⟩, rfl⟩ h
  have h0 : ORf (fun _ : Fin m => false) = 0 := by
    rw [ORf, ite_eq_right_iff]
    rintro ⟨i, hi⟩
    simp at hi
  rw [sum_orZeroPsi_mul hm, h1, h0]
  norm_num

/-- **The dual witness for `OR` in degree `0`**: for `m ≥ 1` and `ε < 1/2`, `orZeroPsi` is
orthogonal to the constants (the polynomials of total degree `0`) and has correlation
`1/2 > ε = ε ‖ψ‖₁` with `ORf`. -/
noncomputable def orZeroDualWitness (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε' : ε < 1 / 2) :
    DualWitness (ORf : (Fin m → Bool) → ℝ) ε 0 where
  ψ := orZeroPsi m
  orth q hq := by
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hq)
    have hev : ∀ x, evalB q x = q.coeff 0 := fun x => by
      rw [evalB]
      conv_lhs => rw [hC]
      rw [MvPolynomial.eval_C]
    rw [sum_orZeroPsi_mul hm, hev, hev, sub_self, zero_div]
  wellCorrelated := by
    rw [sum_abs_orZeroPsi hm, sum_orZeroPsi_mul_ORf hm]
    linarith

/-! ## The witness in degree `D ≥ 1` -/

set_option maxHeartbeats 1000000 in
/-- **The dual witness for `OR` when `D ≥ 1`**, for `D = ⌊(1 − 2ε)/(10(1 − ε)) √n⌋₊`. This is the
`D ≥ 1` branch of the source's `approxDegree_OR_lower_explicit`, returning the witness. -/
theorem dualWitness_OR_of_one_le (n : ℕ) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1/2)
    (hD1 : 1 ≤ ⌊(1 - 2 * ε) / (10 * (1 - ε)) * Real.sqrt n⌋₊) :
    Nonempty (DualWitness (ORf : (Fin n → Bool) → ℝ) ε
      ⌊(1 - 2 * ε) / (10 * (1 - ε)) * Real.sqrt n⌋₊) := by
  have hε1 : (0 : ℝ) < 1 - ε := by linarith
  have h2ε : (0 : ℝ) < 1 - 2 * ε := by linarith
  set c : ℝ := (1 - 2 * ε) / (10 * (1 - ε)) with hcdef
  have hcpos : 0 < c := div_pos h2ε (by linarith)
  have hc10 : c ≤ 1 / 10 := by
    rw [hcdef, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  set D := ⌊c * Real.sqrt n⌋₊ with hDdef
  -- basic size bounds: the D ≥ 1 case forces n ≥ 100
  have hsq0 : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg n
  have hDle : (D : ℝ) ≤ c * Real.sqrt n := Nat.floor_le (by positivity)
  have hDR1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hcsq : c * Real.sqrt n ≤ Real.sqrt n / 10 := by
    have := mul_le_mul_of_nonneg_right hc10 hsq0
    linarith
  have hsn10 : (10 : ℝ) ≤ Real.sqrt n := by linarith
  have hsqn : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by nlinarith
  have hD2n : (D : ℝ) ^ 2 ≤ (n : ℝ) / 100 := by
    have h2 : (D : ℝ) ≤ Real.sqrt n / 10 := le_trans hDle hcsq
    nlinarith
  have hdn : (D : ℝ) ^ 2 < (n : ℝ) - 1 := by nlinarith
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by nlinarith
  have hD1' : 1 ≤ D := hD1
  -- the rounded-Chebyshev node set and its certificate bound
  have hadj : ∀ k < D, tNode n D k < tNode n D (k + 1) := fun k hk =>
    tNode_adj n D hD1' hdn hk
  have htn : ∀ k ≤ D, tNode n D k < n := fun k _ =>
    tNode_lt n D k hpos (sNode_nonneg n D hpos k) (sNode_le n D hpos k)
  have hlampos : 0 < ((n : ℝ) - 1) / ((n : ℝ) - 1 - (D : ℝ) ^ 2) :=
    div_pos (by linarith) (by linarith)
  have hlaminv : 1 / (((n : ℝ) - 1) / ((n : ℝ) - 1 - (D : ℝ) ^ 2))
      = 1 - (D : ℝ) ^ 2 / ((n : ℝ) - 1) := by
    rw [one_div_div, sub_div, div_self (ne_of_gt hpos)]
  have halt : ∀ k ≤ D, 1 / (((n : ℝ) - 1) / ((n : ℝ) - 1 - (D : ℝ) ^ 2))
      ≤ (-1 : ℝ) ^ (D - k) * (Tch n D).eval ((tNode n D k : ℕ) : ℝ) := by
    intro k hk
    rw [hlaminv]
    exact markov_at_node n D hD1' hdn hk
  have hBP := BP_le_lam_mul hadj htn (natDegree_Tch_le n D) hlampos halt
  set P := nodesP D (tNode n D) with hPdef
  have hPn : ∀ q ∈ P, q < n := nodesP_lt htn
  have hPcard : P.card = D + 1 := card_nodesP hadj
  have hBP0 : 0 ≤ BP n P := by
    rw [BP]
    exact sum_nonneg fun _ _ => abs_nonneg _
  -- the analytic bound  λ·a ≤ 1/(1−5c)
  set L : ℝ := Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)) with hLdef
  set a : ℝ := (Tch n D).eval ((n : ℕ) : ℝ) with hadef
  have hacosh : a = Real.cosh ((D : ℝ) * L) := Tch_eval_n_eq_cosh n D (by linarith)
  have hsm1 : (0 : ℝ) < Real.sqrt n - 1 := by linarith
  have hρpos : (0 : ℝ) < (Real.sqrt n + 1) / (Real.sqrt n - 1) := by positivity
  have hρ1 : (1 : ℝ) ≤ (Real.sqrt n + 1) / (Real.sqrt n - 1) := by
    rw [le_div_iff₀ hsm1]
    linarith
  have hlog0 : 0 ≤ L := Real.log_nonneg hρ1
  have hlogle : L ≤ 2 / (Real.sqrt n - 1) := by
    have h1 := Real.log_le_sub_one_of_pos hρpos
    have h2 : (Real.sqrt n + 1) / (Real.sqrt n - 1) - 1 = 2 / (Real.sqrt n - 1) := by
      field_simp
      ring
    rw [hLdef]
    linarith [h2 ▸ h1]
  have hDlog : (D : ℝ) * L ≤ 4 * c := by
    have h1 : (D : ℝ) * L ≤ (c * Real.sqrt n) * (2 / (Real.sqrt n - 1)) :=
      mul_le_mul hDle hlogle hlog0 (by positivity)
    have h2 : (c * Real.sqrt n) * (2 / (Real.sqrt n - 1)) ≤ 4 * c := by
      rw [show c * Real.sqrt n * (2 / (Real.sqrt n - 1))
          = 2 * c * Real.sqrt n / (Real.sqrt n - 1) from by ring, div_le_iff₀ hsm1]
      nlinarith [mul_pos hcpos (show (0 : ℝ) < Real.sqrt n - 2 by linarith)]
    linarith
  have h4c : (0 : ℝ) < 1 - 4 * c := by linarith
  have hale : a ≤ 1 / (1 - 4 * c) := by
    rw [hacosh]
    have ht0 : 0 ≤ (D : ℝ) * L := mul_nonneg (by positivity) hlog0
    have h1 : Real.cosh ((D : ℝ) * L) ≤ Real.exp ((D : ℝ) * L) := by
      rw [Real.cosh_eq]
      have h2 : Real.exp (-((D : ℝ) * L)) ≤ Real.exp ((D : ℝ) * L) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    have h3 : Real.exp ((D : ℝ) * L) ≤ Real.exp (4 * c) := Real.exp_le_exp.mpr hDlog
    have h4 : Real.exp (4 * c) ≤ 1 / (1 - 4 * c) := by
      have h5 := Real.add_one_le_exp (-(4 * c))
      rw [Real.exp_neg] at h5
      rw [le_div_iff₀ h4c]
      have h6 := Real.exp_pos (4 * c)
      have h7 := mul_le_mul_of_nonneg_left h5 (le_of_lt h6)
      rw [mul_inv_cancel₀ (ne_of_gt h6)] at h7
      nlinarith
    linarith
  have h2c2 : (0 : ℝ) < 1 - 2 * c ^ 2 := by nlinarith
  have hlamle : ((n : ℝ) - 1) / ((n : ℝ) - 1 - (D : ℝ) ^ 2) ≤ 1 / (1 - 2 * c ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) h2c2]
    have h1 : (D : ℝ) * (D : ℝ) ≤ (c * Real.sqrt n) * (c * Real.sqrt n) :=
      mul_self_le_mul_self (Nat.cast_nonneg D) hDle
    have h1' : (D : ℝ) ^ 2 ≤ c ^ 2 * (n : ℝ) := by nlinarith
    have hD2' : (D : ℝ) ^ 2 ≤ 2 * c ^ 2 * ((n : ℝ) - 1) := by
      nlinarith [sq_nonneg c]
    nlinarith
  have ha0 : (0 : ℝ) ≤ a := by
    rw [hacosh]
    exact le_of_lt (Real.cosh_pos _)
  have hlamA : ((n : ℝ) - 1) / ((n : ℝ) - 1 - (D : ℝ) ^ 2) * a
      ≤ (1 / (1 - 2 * c ^ 2)) * (1 / (1 - 4 * c)) :=
    mul_le_mul hlamle hale ha0 (by positivity)
  have h5c : (0 : ℝ) < 1 - 5 * c := by linarith
  have hprodc : 1 - 5 * c ≤ (1 - 2 * c ^ 2) * (1 - 4 * c) := by
    nlinarith [hcpos, hc10, sq_nonneg c, mul_pos hcpos (mul_pos hcpos hcpos)]
  have hlamA2 : ((n : ℝ) - 1) / ((n : ℝ) - 1 - (D : ℝ) ^ 2) * a ≤ 1 / (1 - 5 * c) := by
    have h1 : (1 / (1 - 2 * c ^ 2)) * (1 / (1 - 4 * c))
        = 1 / ((1 - 2 * c ^ 2) * (1 - 4 * c)) := by
      rw [div_mul_div_comm, one_mul]
    have h2 : 1 / ((1 - 2 * c ^ 2) * (1 - 4 * c)) ≤ 1 / (1 - 5 * c) :=
      one_div_le_one_div_of_le h5c hprodc
    linarith
  have hBPle : BP n P ≤ 1 / (1 - 5 * c) := le_trans hBP hlamA2
  -- ε(1 + B_P) < 1
  have hεBP : ε * (1 + BP n P) < 1 := by
    have hkey : (1 - 5 * c) - ε * (2 - 5 * c) = (1 - 2 * ε) / 2 := by
      rw [hcdef]
      field_simp
      ring
    have h1 : ε * (1 + BP n P) ≤ ε * (1 + 1 / (1 - 5 * c)) := by
      have := mul_le_mul_of_nonneg_left (by linarith : 1 + BP n P ≤ 1 + 1 / (1 - 5 * c))
        (le_of_lt hε)
      linarith
    have h3 : 1 + 1 / (1 - 5 * c) = (2 - 5 * c) / (1 - 5 * c) := by
      field_simp
      ring
    have h2 : ε * (1 + 1 / (1 - 5 * c)) < 1 := by
      rw [h3, ← mul_div_assoc, div_lt_one h5c]
      linarith
    linarith
  -- the univariate witness Φ: the negated, weight-reindexed certificate
  have hvn : 0 < vFn n P n := vFn_pos hPn
  set Φ : ℕ → ℝ := fun k => if k ≤ n then -(vFn n P (n - k)) else 0 with hΦdef
  have horthΦ : ∀ j ≤ D, ∑ k ∈ range (n + 1), Φ k * (k : ℝ) ^ j = 0 := by
    intro j hj
    have h1 : ∀ k ∈ range (n + 1), Φ k * (k : ℝ) ^ j
        = -(vFn n P (n - k) * (k : ℝ) ^ j) := by
      intro k hk
      rw [hΦdef]
      simp only
      rw [ite_eq_left (by have := mem_range.mp hk; omega : k ≤ n)]
      ring
    rw [sum_congr rfl h1, sum_neg_distrib, neg_eq_zero]
    have h2 := Finset.sum_range_reflect (fun k => vFn n P (n - k) * (k : ℝ) ^ j) (n + 1)
    rw [← h2]
    have h3 : ∀ k ∈ range (n + 1),
        vFn n P (n - (n + 1 - 1 - k)) * (((n + 1 - 1 - k : ℕ)) : ℝ) ^ j
          = vFn n P k
            * ((Polynomial.C ((n : ℕ) : ℝ) - Polynomial.X) ^ j).eval ((k : ℕ) : ℝ) := by
      intro k hk
      have hk' : k ≤ n := by have := mem_range.mp hk; omega
      rw [show n + 1 - 1 - k = n - k from by omega, Nat.sub_sub_self hk']
      congr 1
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
        Nat.cast_sub hk']
    rw [sum_congr rfl h3]
    refine sum_vFn_mul_eval hPn _ ?_
    have h4 : ((Polynomial.C ((n : ℕ) : ℝ) - Polynomial.X) ^ j).natDegree ≤ j := by
      have h5 : (Polynomial.C ((n : ℕ) : ℝ) - Polynomial.X).natDegree = 1 := by
        rw [show Polynomial.C ((n : ℕ) : ℝ) - Polynomial.X
            = -(Polynomial.X - Polynomial.C ((n : ℕ) : ℝ)) from by ring,
          Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
      rw [Polynomial.natDegree_pow, h5, mul_one]
    rw [hPcard]
    omega
  have hmassΦ : ε * (∑ k ∈ range (n + 1), |Φ k|) < -Φ 0 := by
    have h1 : Φ 0 = -(vFn n P n) := by
      rw [hΦdef]
      simp only
      rw [ite_eq_left (Nat.zero_le n), Nat.sub_zero]
    have h2 : ∑ k ∈ range (n + 1), |Φ k| = ∑ z ∈ range (n + 1), |vFn n P z| := by
      have h3 : ∀ k ∈ range (n + 1), |Φ k| = |vFn n P (n - k)| := by
        intro k hk
        rw [hΦdef]
        simp only
        rw [ite_eq_left (by have := mem_range.mp hk; omega : k ≤ n), abs_neg]
      rw [sum_congr rfl h3]
      have h4 := Finset.sum_range_reflect (fun k => |vFn n P (n - k)|) (n + 1)
      rw [← h4]
      refine sum_congr rfl fun z hz => ?_
      have hz' : z ≤ n := by have := mem_range.mp hz; omega
      rw [show n + 1 - 1 - z = n - z from by omega, Nat.sub_sub_self hz']
    rw [h1, h2, neg_neg, sum_abs_vFn hPn]
    calc ε * (vFn n P n * (1 + BP n P))
        = vFn n P n * (ε * (1 + BP n P)) := by ring
      _ < vFn n P n * 1 := mul_lt_mul_of_pos_left hεBP hvn
      _ = vFn n P n := mul_one _
  exact dualWitness_of_univariate ε D Φ horthΦ hmassΦ

/-! ## The dual witness for `OR`, and the headline -/

/-- **The dual witness for `OR`.** For `m ≥ 1` and `0 < ε < 1/2` there is a dual witness for
`ORf` on `{0,1}ᵐ` at error `ε` and degree `⌊(1 − 2ε)/(10(1 − ε)) √m⌋₊`. -/
theorem exists_dualWitness_OR (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 2) :
    Nonempty (DualWitness (ORf : (Fin m → Bool) → ℝ) ε
      ⌊(1 - 2 * ε) / (10 * (1 - ε)) * Real.sqrt m⌋₊) := by
  rcases Nat.eq_zero_or_pos ⌊(1 - 2 * ε) / (10 * (1 - ε)) * Real.sqrt m⌋₊ with hD0 | hD1
  · rw [hD0]
    exact ⟨orZeroDualWitness m hm ε hε'⟩
  · exact dualWitness_OR_of_one_le m ε hε hε' hD1

/-- **Approximate degree of OR is `Ω(√n)`**, with the explicit constant
`c(ε) = (1−2ε)/(10(1−ε))`: for `0 < ε < 1/2`, no polynomial of total degree at
most `⌊c(ε)·√n⌋` ε-approximates `ORf` on `{0,1}ⁿ`. -/
theorem approxDegree_OR_lower_explicit (n : ℕ) (hn : 1 ≤ n) (ε : ℝ)
    (hε : 0 < ε) (hε' : ε < 1/2) :
    ∀ p : MvPolynomial (Fin n) ℝ,
      p.totalDegree ≤ ⌊(1 - 2 * ε) / (10 * (1 - ε)) * Real.sqrt n⌋₊ →
        ¬ Approximates p ORf ε := by
  obtain ⟨W⟩ := exists_dualWitness_OR n hn ε hε hε'
  exact no_approx_of_dualWitness W

/-- **Approximate degree of OR is `Ω(√n)`** (existential form of
`approxDegree_OR_lower_explicit`). -/
theorem approxDegree_OR_lower (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : MvPolynomial (Fin n) ℝ,
      p.totalDegree ≤ ⌊c * Real.sqrt n⌋₊ → ¬ Approximates p ORf ε := by
  refine ⟨(1 - 2 * ε) / (10 * (1 - ε)), div_pos (by linarith) (by linarith), ?_⟩
  exact approxDegree_OR_lower_explicit n hn ε hε hε'

end CommunicationComplexity.ApproxDegree
