import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The univariate dual certificate (`thm:dual` of `or_approx.tex`)

For every set `P ⊆ {0,…,n−1}` of `d+1` integers, every polynomial `q` of degree
at most `d` incurs error at least `ε_P = 2/(1+B_P)` in approximating
`OR_n : {0,…,n} → {−1,+1}` (value `+1` only at `n`), where
`B_P = ∑_{p∈P} |L_p(n)|` is the value at `n` of the interpolant oscillating
between `∓1` on `P`.

The certificate is `v(z) = (−1)^{n−z}·C(n,z)·u(z)` with
`u(z) = ∏_{j ∈ {0,…,n} \ (P∪{n})} (z−j)`:
* orthogonality to degree < `|P|` comes from the `n`-th finite difference of a
  polynomial of degree < `n` vanishing (`Polynomial.fwdDiff_iter_eq_zero_of_degree_lt`);
* on its support `S = P ∪ {n}` the certificate has the divided-difference form
  `v(z) = n! / ∏_{j ∈ S, j≠z} (z−j)`, from which `v(n) > 0`,
  `|v(p)| = v(n)·|L_p(n)|`, and hence `‖v‖₁ = v(n)·(1+B_P)`;
* since `∑ v = 0` and `OR + 1` is supported at `n`, `⟨OR, v⟩ = 2·v(n)`,
  and weak duality (Hölder) gives the bound.

This is the entire "LP duality" content of the lower bound: no strong duality.

Ported from the approximate-degree library `ApproxDegOr` (commit `22c5777`,
file `ApproxDegOr/Univariate/Certificate.lean`), for Stage 8 of `NOF_PLAN.md` (§2.7).
Labels such as `thm:dual` refer to `or_approx.tex`, the note accompanying `ApproxDegOr`.

**Changes from the source.** The namespace is `CommunicationComplexity.ApproxDegree` (was
`ApproxDegOr`); the deprecated import `Mathlib.Data.Real.Basic` is `Mathlib.Basic.Real.Basic`; the
option `linter.style.header` is no longer set. The proofs are unchanged.
-/

namespace CommunicationComplexity.ApproxDegree

open Polynomial Finset

/-- OR on `{0,…,n}` in the ±1 convention of `or_approx.tex` (§2): `−1` (true) on
`0,…,n−1`, `+1` (false) at `n`.  Here `z` counts the *false* inputs. -/
def ORu (n z : ℕ) : ℝ := if z = n then 1 else -1

variable (n : ℕ) (P : Finset ℕ)

/-- The Lagrange basis value `L_p(n) = ∏_{j∈P, j≠p} (n−j)/(p−j)` for the node
`p ∈ P`. -/
noncomputable def Lval (p : ℕ) : ℝ := ∏ j ∈ P.erase p, (((n : ℝ) - j) / ((p : ℝ) - j))

/-- `B_P = ∑_{p∈P} |L_p(n)|`.  (This is `D_P(n)`, the value at `n` of the
oscillating interpolant — the identification is `lem:bpos`, proved with the
Chebyshev material.)  The dual bound is `2/(1+B_P)`. -/
noncomputable def BP : ℝ := ∑ p ∈ P, |Lval n P p|

/-- The support of the certificate: `S = P ∪ {n}`. -/
def SS : Finset ℕ := insert n P

/-- `u = ∏_{j ∈ {0,…,n} \ S} (X − j)`, vanishing off the support. -/
noncomputable def uPoly : ℝ[X] := ∏ j ∈ range (n + 1) \ SS n P, (X - C (j : ℝ))

/-- The dual certificate `v(z) = (−1)^{n−z}·C(n,z)·u(z)`. -/
noncomputable def vFn (z : ℕ) : ℝ :=
  (-1) ^ (n - z) * (n.choose z) * (uPoly n P).eval (z : ℝ)

/-! ## Elementary product identities -/

private lemma prod_range_add_one (m : ℕ) : ∏ i ∈ range m, (i + 1) = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih => rw [prod_range_succ, ih, Nat.factorial_succ, mul_comm]

private lemma prod_range_sub_self (z : ℕ) : ∏ j ∈ range z, (z - j) = z.factorial := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [prod_range_succ', Nat.factorial_succ]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ih]
    ring

/-- `∏_{j∈{0,…,n}, j≠z} (z−j) = (−1)^{n−z}·z!·(n−z)!` — the factorial identity
behind the divided-difference form of the certificate (`rem:divdiff`). -/
lemma prod_erase_range_sub {z : ℕ} (hz : z ≤ n) :
    ∏ j ∈ (range (n + 1)).erase z, ((z : ℝ) - j) =
      (-1) ^ (n - z) * z.factorial * (n - z).factorial := by
  have hsplit : (range (n + 1)).erase z = range z ∪ Ico (z + 1) (n + 1) := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range z) (Ico (z + 1) (n + 1)) := by
    simp only [disjoint_left, mem_range, mem_Ico]
    omega
  rw [hsplit, prod_union hdisj]
  have hlow : ∏ j ∈ range z, ((z : ℝ) - j) = z.factorial := by
    rw [← Nat.cast_inj (R := ℝ) |>.mpr (prod_range_sub_self z), Nat.cast_prod]
    exact prod_congr rfl fun j hj => by
      have : j ≤ z := le_of_lt (mem_range.mp hj)
      push_cast [Nat.cast_sub this]
      ring
  have hhigh : ∏ j ∈ Ico (z + 1) (n + 1), ((z : ℝ) - j) =
      (-1) ^ (n - z) * (n - z).factorial := by
    have hcast : ∀ j ∈ Ico (z + 1) (n + 1), ((z : ℝ) - j) = (-1) * ((j - z : ℕ) : ℝ) := by
      intro j hj
      have : z ≤ j := by have := (mem_Ico.mp hj).1; omega
      push_cast [Nat.cast_sub this]
      ring
    rw [prod_congr rfl hcast, prod_mul_distrib, prod_const, Nat.card_Ico]
    have : ∏ j ∈ Ico (z + 1) (n + 1), ((j - z : ℕ) : ℝ) = ((n - z).factorial : ℝ) := by
      rw [← Nat.cast_prod, Nat.cast_inj]
      rw [prod_Ico_eq_prod_range]
      have h1 : ∀ i ∈ range (n + 1 - (z + 1)), z + 1 + i - z = i + 1 := fun i _ => by omega
      rw [prod_congr rfl h1]
      have h2 : n + 1 - (z + 1) = n - z := by omega
      rw [h2, prod_range_add_one]
    rw [this, show n + 1 - (z + 1) = n - z from by omega]
  rw [hlow, hhigh]
  ring

/-! ## The certificate on and off its support -/

section Support

variable {n P}

lemma SS_subset (hPn : ∀ p ∈ P, p < n) : SS n P ⊆ range (n + 1) := by
  intro z hz
  rcases mem_insert.mp hz with h | h
  · simp [h]
  · exact mem_range.mpr (by have := hPn z h; omega)

lemma notMem_P (hPn : ∀ p ∈ P, p < n) : n ∉ P := fun h => absurd (hPn n h) (lt_irrefl n)

/-- Off the support, the certificate vanishes. -/
lemma vFn_eq_zero {z : ℕ} (hz : z ∈ range (n + 1)) (hzS : z ∉ SS n P) :
    vFn n P z = 0 := by
  have hmem : z ∈ range (n + 1) \ SS n P := mem_sdiff.mpr ⟨hz, hzS⟩
  have hu : (uPoly n P).eval (z : ℝ) = 0 := by
    rw [uPoly, eval_prod]
    exact prod_eq_zero hmem (by simp)
  simp [vFn, hu]

/-- **Divided-difference form** (`rem:divdiff`): on the support,
`v(z) · ∏_{j∈S, j≠z} (z−j) = n!`. -/
lemma vFn_mul_prod (hPn : ∀ p ∈ P, p < n) {z : ℕ} (hzS : z ∈ SS n P) :
    vFn n P z * ∏ j ∈ (SS n P).erase z, ((z : ℝ) - j) = n.factorial := by
  have hzn : z ≤ n := by
    have := mem_range.mp (SS_subset hPn hzS)
    omega
  have hsplit : (range (n + 1) \ SS n P) ∪ (SS n P).erase z = (range (n + 1)).erase z := by
    ext j
    simp only [mem_union, mem_sdiff, mem_erase, mem_range]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨fun hjz => h2 (hjz ▸ hzS), h1⟩
      · exact ⟨h1, mem_range.mp (SS_subset hPn h2)⟩
    · rintro ⟨h1, h2⟩
      by_cases hj : j ∈ SS n P
      · exact Or.inr ⟨h1, hj⟩
      · exact Or.inl ⟨h2, hj⟩
  have hdisj : Disjoint (range (n + 1) \ SS n P) ((SS n P).erase z) :=
    disjoint_left.mpr fun j hj hj' => (mem_sdiff.mp hj).2 (erase_subset _ _ hj')
  have hu : (uPoly n P).eval (z : ℝ) = ∏ j ∈ range (n + 1) \ SS n P, ((z : ℝ) - j) := by
    rw [uPoly, eval_prod]
    exact prod_congr rfl fun j _ => by simp
  calc vFn n P z * ∏ j ∈ (SS n P).erase z, ((z : ℝ) - j)
      = (-1) ^ (n - z) * (n.choose z) *
        ((∏ j ∈ range (n + 1) \ SS n P, ((z : ℝ) - j)) *
          ∏ j ∈ (SS n P).erase z, ((z : ℝ) - j)) := by
        rw [vFn, hu]; ring
    _ = (-1) ^ (n - z) * (n.choose z) * ∏ j ∈ (range (n + 1)).erase z, ((z : ℝ) - j) := by
        rw [← prod_union hdisj, hsplit]
    _ = (-1) ^ (n - z) * (n.choose z) *
        ((-1) ^ (n - z) * z.factorial * (n - z).factorial) := by
        rw [prod_erase_range_sub n hzn]
    _ = ((-1) ^ (n - z) * (-1) ^ (n - z)) *
        ((n.choose z) * z.factorial * (n - z).factorial) := by ring
    _ = (n.choose z) * z.factorial * (n - z).factorial := by
        rw [← pow_add]
        rw [Even.neg_one_pow ⟨n - z, by ring⟩, one_mul]
    _ = n.factorial := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj]
        exact Nat.choose_mul_factorial_mul_factorial hzn

/-- The certificate is strictly positive at `n`. -/
lemma vFn_pos (hPn : ∀ p ∈ P, p < n) : 0 < vFn n P n := by
  have h := vFn_mul_prod hPn (mem_insert_self n P)
  rw [show (SS n P).erase n = P from erase_insert (notMem_P hPn)] at h
  have hprod : 0 < ∏ j ∈ P, ((n : ℝ) - j) :=
    prod_pos fun j hj => by
      have := hPn j hj
      have : (j : ℝ) < n := by exact_mod_cast this
      linarith
  have hfact : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  nlinarith [h, hprod, hfact]

/-- **Ratio identity**: `|v(p)| = v(n)·|L_p(n)|` for `p ∈ P`. -/
lemma abs_vFn_eq (hPn : ∀ p ∈ P, p < n) {p : ℕ} (hp : p ∈ P) :
    |vFn n P p| = vFn n P n * |Lval n P p| := by
  have hpn : p < n := hPn p hp
  have hpS : p ∈ SS n P := mem_insert_of_mem hp
  -- divided-difference forms at p and at n
  have hvp := vFn_mul_prod hPn hpS
  have hvn := vFn_mul_prod hPn (mem_insert_self n P)
  rw [show (SS n P).erase n = P from erase_insert (notMem_P hPn)] at hvn
  -- S.erase p = insert n (P.erase p)
  have hSp : (SS n P).erase p = insert n (P.erase p) :=
    erase_insert_of_ne (by omega : n ≠ p) ▸ rfl
  have hnP' : n ∉ P.erase p := fun h => notMem_P hPn (erase_subset _ _ h)
  -- nonvanishing denominators
  have hfacP : ∀ j ∈ P, (0 : ℝ) < (n : ℝ) - j := fun j hj => by
    have := hPn j hj
    have : (j : ℝ) < n := by exact_mod_cast this
    linarith
  have hprodP : 0 < ∏ j ∈ P, ((n : ℝ) - j) := prod_pos hfacP
  have hfacp : ∀ j ∈ P.erase p, ((p : ℝ) - j) ≠ 0 := fun j hj => by
    have hjp : j ≠ p := ne_of_mem_erase hj
    have : (j : ℝ) ≠ p := by exact_mod_cast hjp
    intro h
    apply this
    linarith
  have hvnpos : 0 < vFn n P n := vFn_pos hPn
  -- compute |v p| from its divided-difference form
  have habs : |vFn n P p| * ((↑n - ↑p) * ∏ j ∈ P.erase p, |(p : ℝ) - j|) =
      n.factorial := by
    have h1 : |vFn n P p * ∏ j ∈ (SS n P).erase p, ((p : ℝ) - j)| = n.factorial := by
      rw [hvp]
      exact abs_of_nonneg (by positivity)
    rw [abs_mul, abs_prod] at h1
    rw [hSp, prod_insert hnP'] at h1
    have : |(p : ℝ) - n| = (n : ℝ) - p := by
      rw [abs_sub_comm]
      exact abs_of_pos (by exact_mod_cast sub_pos.mpr (by exact_mod_cast hpn : (p : ℝ) < n))
    rw [this] at h1
    linarith [h1]
  -- compute v n * |Lval p| against the same product
  have hLval : |Lval n P p| * ∏ j ∈ P.erase p, |(p : ℝ) - j| =
      ∏ j ∈ P.erase p, ((n : ℝ) - j) := by
    rw [Lval, abs_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    rw [abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr (hfacp j hj))]
    exact abs_of_pos (hfacP j (erase_subset _ _ hj))
  have hprodsplit : ∏ j ∈ P, ((n : ℝ) - j) = ((n : ℝ) - p) * ∏ j ∈ P.erase p, ((n : ℝ) - j) :=
    (mul_prod_erase P _ hp).symm
  -- combine: both sides times the positive quantity (n−p)·∏|p−j| agree
  have hpos : (0 : ℝ) < ((n : ℝ) - p) * ∏ j ∈ P.erase p, |(p : ℝ) - j| := by
    have h1 : (0 : ℝ) < (n : ℝ) - p := by
      have : (p : ℝ) < n := by exact_mod_cast hpn
      linarith
    have h2 : 0 < ∏ j ∈ P.erase p, |(p : ℝ) - j| :=
      prod_pos fun j hj => abs_pos.mpr (hfacp j hj)
    positivity
  have key : (vFn n P n * |Lval n P p|) * (((n : ℝ) - p) * ∏ j ∈ P.erase p, |(p : ℝ) - j|) =
      n.factorial := by
    calc (vFn n P n * |Lval n P p|) * (((n : ℝ) - p) * ∏ j ∈ P.erase p, |(p : ℝ) - j|)
        = vFn n P n * (((n : ℝ) - p) *
            (|Lval n P p| * ∏ j ∈ P.erase p, |(p : ℝ) - j|)) := by ring
      _ = vFn n P n * (((n : ℝ) - p) * ∏ j ∈ P.erase p, ((n : ℝ) - j)) := by rw [hLval]
      _ = vFn n P n * ∏ j ∈ P, ((n : ℝ) - j) := by rw [hprodsplit]
      _ = n.factorial := hvn
  have := habs.trans key.symm
  exact mul_right_cancel₀ (ne_of_gt hpos) this

end Support

/-! ## Orthogonality to low degrees -/

section Orthogonality

variable {n P}

lemma card_le (hPn : ∀ p ∈ P, p < n) : P.card ≤ n := by
  calc P.card ≤ (range n).card := card_le_card fun p hp => mem_range.mpr (hPn p hp)
    _ = n := card_range n

lemma uPoly_natDegree (hPn : ∀ p ∈ P, p < n) : (uPoly n P).natDegree = n - P.card := by
  rw [uPoly, natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
  have h1 : ∑ j ∈ range (n + 1) \ SS n P, (X - C (j : ℝ)).natDegree
      = (range (n + 1) \ SS n P).card := by
    calc ∑ j ∈ range (n + 1) \ SS n P, (X - C (j : ℝ)).natDegree
        = ∑ _j ∈ range (n + 1) \ SS n P, 1 :=
          sum_congr rfl fun j _ => natDegree_X_sub_C _
      _ = (range (n + 1) \ SS n P).card := by simp
  rw [h1, card_sdiff, inter_eq_left.mpr (SS_subset hPn), card_range, SS,
    card_insert_of_notMem (notMem_P hPn)]
  omega

/-- **Orthogonality** (dual feasibility): the certificate annihilates every
polynomial of degree less than `|P|` on `{0,…,n}`.  This is the `n`-th finite
difference of the degree-`< n` polynomial `u·q` vanishing (`fact:findiff`). -/
lemma sum_vFn_mul_eval (hPn : ∀ p ∈ P, p < n) (q : ℝ[X]) (hq : q.natDegree < P.card) :
    ∑ z ∈ range (n + 1), vFn n P z * q.eval (z : ℝ) = 0 := by
  have hdeg : (uPoly n P * q).natDegree < n := by
    calc (uPoly n P * q).natDegree ≤ (uPoly n P).natDegree + q.natDegree :=
          natDegree_mul_le
      _ = (n - P.card) + q.natDegree := by rw [uPoly_natDegree hPn]
      _ < n := by have := card_le hPn; omega
  have h0 : ((fwdDiff (1 : ℝ))^[n] fun x : ℝ => (uPoly n P * q).eval x) = 0 :=
    Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg
  have h1 := fwdDiff_iter_eq_sum_shift (1 : ℝ) (fun x : ℝ => (uPoly n P * q).eval x) n 0
  rw [congrFun h0 0] at h1
  have h2 : ∑ k ∈ range (n + 1),
      ((-1 : ℤ) ^ (n - k) * (n.choose k) : ℤ) • (uPoly n P * q).eval ((0 : ℝ) + k • (1 : ℝ))
      = 0 := h1.symm
  calc ∑ z ∈ range (n + 1), vFn n P z * q.eval (z : ℝ)
      = ∑ z ∈ range (n + 1),
          ((-1 : ℤ) ^ (n - z) * (n.choose z) : ℤ) •
            (uPoly n P * q).eval ((0 : ℝ) + z • (1 : ℝ)) := by
        refine sum_congr rfl fun z _ => ?_
        rw [zsmul_eq_mul]
        push_cast
        simp only [vFn, eval_mul, zero_add, nsmul_eq_mul, mul_one]
        ring
    _ = 0 := h2

/-- The `q = 1` case: the certificate has zero total mass. -/
lemma sum_vFn (hPn : ∀ p ∈ P, p < n) (hne : P.Nonempty) :
    ∑ z ∈ range (n + 1), vFn n P z = 0 := by
  have h := sum_vFn_mul_eval hPn 1 (by simpa using card_pos.mpr hne)
  simpa using h

end Orthogonality

/-! ## The certificate theorem -/

section Main

variable {n P}

/-- ℓ¹ mass of the certificate: `∑_z |v(z)| = v(n)·(1+B_P)`. -/
lemma sum_abs_vFn (hPn : ∀ p ∈ P, p < n) :
    ∑ z ∈ range (n + 1), |vFn n P z| = vFn n P n * (1 + BP n P) := by
  have h1 : ∑ z ∈ range (n + 1), |vFn n P z| = ∑ z ∈ SS n P, |vFn n P z| :=
    (sum_subset (SS_subset hPn) fun z hz hzS => by rw [vFn_eq_zero hz hzS, abs_zero]).symm
  rw [h1, SS, sum_insert (notMem_P hPn),
    abs_of_pos (vFn_pos hPn)]
  have h2 : ∑ p ∈ P, |vFn n P p| = vFn n P n * BP n P := by
    rw [BP, mul_sum]
    exact sum_congr rfl fun p hp => abs_vFn_eq hPn hp
  rw [h2]
  ring

/-- **`thm:dual` of `or_approx.tex` (univariate certificate bound).**
For every `P ⊆ {0,…,n−1}` and every real polynomial `q` with
`deg q < |P|`, the approximation error of `q` against `OR_n` on `{0,…,n}` is at
least `ε_P = 2/(1+B_P)` at some point. -/
theorem dual_certificate_bound (hPn : ∀ p ∈ P, p < n) (q : ℝ[X])
    (hq : q.natDegree < P.card) :
    ∃ z ∈ range (n + 1), 2 / (1 + BP n P) ≤ |ORu n z - q.eval (z : ℝ)| := by
  have hne : P.Nonempty := card_pos.mp (Nat.pos_of_ne_zero (by omega))
  by_contra hcon
  push Not at hcon
  have hBP0 : 0 ≤ BP n P := sum_nonneg fun _ _ => abs_nonneg _
  have hBP1 : (0 : ℝ) < 1 + BP n P := by linarith
  have hvn : 0 < vFn n P n := vFn_pos hPn
  -- the pairing ⟨OR − q, v⟩ equals 2·v(n) …
  have hkey : ∑ z ∈ range (n + 1), (ORu n z - q.eval (z : ℝ)) * vFn n P z =
      2 * vFn n P n := by
    have hsub : ∑ z ∈ range (n + 1), (ORu n z - q.eval (z : ℝ)) * vFn n P z =
        (∑ z ∈ range (n + 1), (ORu n z + 1) * vFn n P z)
          - (∑ z ∈ range (n + 1), vFn n P z)
          - (∑ z ∈ range (n + 1), vFn n P z * q.eval (z : ℝ)) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun z _ => by ring
    rw [hsub, sum_vFn hPn hne, sum_vFn_mul_eval hPn q hq, sub_zero, sub_zero]
    rw [sum_eq_single_of_mem n (self_mem_range_succ n)
      (fun z _ hz => by simp [ORu, hz])]
    have hor : ORu n n = 1 := by simp [ORu]
    rw [hor]
    ring
  -- … but is strictly less than ε_P · ‖v‖₁ = 2·v(n).  Contradiction.
  have hlt : ∑ z ∈ range (n + 1), (ORu n z - q.eval (z : ℝ)) * vFn n P z <
      ∑ z ∈ range (n + 1), 2 / (1 + BP n P) * |vFn n P z| := by
    refine sum_lt_sum (fun z hz => ?_) ⟨n, self_mem_range_succ n, ?_⟩
    · calc (ORu n z - q.eval (z : ℝ)) * vFn n P z
          ≤ |ORu n z - q.eval (z : ℝ)| * |vFn n P z| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ 2 / (1 + BP n P) * |vFn n P z| :=
            mul_le_mul_of_nonneg_right (le_of_lt (hcon z hz)) (abs_nonneg _)
    · calc (ORu n n - q.eval (n : ℝ)) * vFn n P n
          ≤ |ORu n n - q.eval (n : ℝ)| * |vFn n P n| := by
            rw [← abs_mul]; exact le_abs_self _
        _ < 2 / (1 + BP n P) * |vFn n P n| :=
            mul_lt_mul_of_pos_right (hcon n (self_mem_range_succ n))
              (abs_pos.mpr (ne_of_gt hvn))
  rw [hkey, ← mul_sum, sum_abs_vFn hPn] at hlt
  have hc : (1 + BP n P) ≠ 0 := ne_of_gt hBP1
  have heq : 2 / (1 + BP n P) * (vFn n P n * (1 + BP n P)) = 2 * vFn n P n := by
    calc 2 / (1 + BP n P) * (vFn n P n * (1 + BP n P))
        = 2 * vFn n P n * ((1 + BP n P) / (1 + BP n P)) := by ring
      _ = 2 * vFn n P n := by rw [div_self hc, mul_one]
  rw [heq] at hlt
  exact lt_irrefl _ hlt

end Main

end CommunicationComplexity.ApproxDegree
