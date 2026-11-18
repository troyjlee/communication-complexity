import Mathlib.LinearAlgebra.Lagrange
import CommunicationComplexity.ApproxDegree.Certificate

/-!
# The generic rounded-alternation bound: `B_P ≤ λ · T(n)`

Let `t 0 < t 1 < ⋯ < t d < n` be integer nodes and `T` a real polynomial of
degree at most `d` whose values at the nodes alternate in sign with margin
`1/λ`: `(−1)^(d−k) · T(t k) ≥ 1/λ`.  Because degree-`d` interpolation on `d+1`
nodes is exact,
`T(n) = ∑ₖ T(t k)·L_k(n)`, and `lem:bpos` gives `sign L_k(n) = (−1)^(d−k)`, so
every term is at least `|L_k(n)|/λ`; summing yields `B_P ≤ λ·T(n)`.

This replaces the root-counting comparison `lem:compare` of `or_approx.tex`
with a purely algebraic argument (interpolation exactness), which combined with
the Markov-at-the-nodes estimate gives the explicit bound `b ≤ λa` of
`thm:sandwich`.

Ported from the approximate-degree library `ApproxDegOr` (commit `22c5777`,
file `ApproxDegOr/Univariate/RoundedNodes.lean`), for Stage 8 of `NOF_PLAN.md` (§2.7).
Labels such as `thm:dual` refer to `or_approx.tex`, the note accompanying `ApproxDegOr`.

**Changes from the source.** The namespace is `CommunicationComplexity.ApproxDegree` (was
`ApproxDegOr`); the option `linter.style.header` is no longer set. In the proofs: an unused `simp`
argument (`Nat.lt_succ_iff`, in `mem_nodesP`) is removed, and one line is wrapped to 100
characters.
-/

namespace CommunicationComplexity.ApproxDegree

open Polynomial Finset

variable {n d : ℕ} {t : ℕ → ℕ}

/-- The node set `P = {t 0, …, t d}`. -/
def nodesP (d : ℕ) (t : ℕ → ℕ) : Finset ℕ := (range (d + 1)).image t

/-- The Lagrange value `L_k(n)` in node coordinates. -/
noncomputable def nodeL (n d : ℕ) (t : ℕ → ℕ) (k : ℕ) : ℝ :=
  ∏ j ∈ (range (d + 1)).erase k, (((n : ℝ) - t j) / ((t k : ℝ) - t j))

/-- Full strict monotonicity from adjacent increases. -/
lemma lt_of_adj (hadj : ∀ k < d, t k < t (k + 1)) :
    ∀ {j k : ℕ}, j < k → k ≤ d → t j < t k := by
  intro j k
  induction k with
  | zero => omega
  | succ m ih =>
    intro hjk hkd
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with h | h
    · exact (ih h (by omega)).trans (hadj m (by omega))
    · subst h
      exact hadj j (by omega)

lemma t_inj_of_le (hadj : ∀ k < d, t k < t (k + 1)) {a b : ℕ}
    (ha : a ≤ d) (hb : b ≤ d) (hab : t a = t b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab (ne_of_lt (lt_of_adj hadj h hb))
  · exact h
  · exact absurd hab.symm (ne_of_lt (lt_of_adj hadj h ha))

lemma card_nodesP (hadj : ∀ k < d, t k < t (k + 1)) : (nodesP d t).card = d + 1 := by
  rw [nodesP, card_image_of_injOn, card_range]
  intro a ha b hb hab
  have ha' : a ≤ d := by have := mem_range.mp (mem_coe.mp ha); omega
  have hb' : b ≤ d := by have := mem_range.mp (mem_coe.mp hb); omega
  exact t_inj_of_le hadj ha' hb' hab

lemma mem_nodesP {p : ℕ} : p ∈ nodesP d t ↔ ∃ k, k ≤ d ∧ t k = p := by
  simp [nodesP, mem_image, mem_range]

lemma nodesP_lt (htn : ∀ k ≤ d, t k < n) : ∀ p ∈ nodesP d t, p < n := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := mem_nodesP.mp hp
  exact htn k hk

/-- The Phase-1 `Lval` over the node finset agrees with `nodeL`. -/
lemma Lval_nodesP (hadj : ∀ k < d, t k < t (k + 1)) {k : ℕ} (hk : k ≤ d) :
    Lval n (nodesP d t) (t k) = nodeL n d t k := by
  rw [Lval, nodeL]
  have himg : (nodesP d t).erase (t k) = ((range (d + 1)).erase k).image t := by
    ext p
    constructor
    · intro hp
      obtain ⟨hne, hmem⟩ := mem_erase.mp hp
      obtain ⟨j, hj, rfl⟩ := mem_nodesP.mp hmem
      refine mem_image.mpr
        ⟨j, mem_erase.mpr ⟨fun h => hne (h ▸ rfl), mem_range.mpr (by omega)⟩, rfl⟩
    · intro hp
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
      obtain ⟨hjk, hjm⟩ := mem_erase.mp hj
      have hjd : j ≤ d := by have := mem_range.mp hjm; omega
      refine mem_erase.mpr ⟨fun h => hjk (t_inj_of_le hadj hjd hk h), ?_⟩
      exact mem_nodesP.mpr ⟨j, hjd, rfl⟩
  rw [himg, prod_image]
  intro a ha b hb hab
  have ha' : a ≤ d := by have := mem_range.mp (mem_erase.mp ha).2; omega
  have hb' : b ≤ d := by have := mem_range.mp (mem_erase.mp hb).2; omega
  exact t_inj_of_le hadj ha' hb' hab

/-- **`lem:bpos` in node coordinates**: `(−1)^(d−k)·L_k(n) > 0`. -/
lemma neg_one_pow_nodeL_pos (hadj : ∀ k < d, t k < t (k + 1)) (htn : ∀ k ≤ d, t k < n)
    {k : ℕ} (hk : k ≤ d) :
    0 < (-1 : ℝ) ^ (d - k) * nodeL n d t k := by
  have hsplit : (range (d + 1)).erase k = range k ∪ Ico (k + 1) (d + 1) := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range k) (Ico (k + 1) (d + 1)) := by
    simp only [disjoint_left, mem_range, mem_Ico]
    omega
  have hnum : ∀ j, j ≤ d → (0 : ℝ) < (n : ℝ) - t j := by
    intro j hj
    have h1 : ((t j : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast htn j hj
    linarith
  have hlow : (0 : ℝ) < ∏ j ∈ range k, (((n : ℝ) - t j) / ((t k : ℝ) - t j)) := by
    refine prod_pos fun j hj => div_pos (hnum j (by have := mem_range.mp hj; omega)) ?_
    have h1 : ((t j : ℕ) : ℝ) < ((t k : ℕ) : ℝ) := by
      exact_mod_cast lt_of_adj hadj (mem_range.mp hj) hk
    linarith
  have hcast : ∀ j ∈ Ico (k + 1) (d + 1),
      ((n : ℝ) - t j) / ((t k : ℝ) - t j)
        = -1 * (((n : ℝ) - t j) / ((t j : ℝ) - t k)) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Ico.mp hj
    rw [show ((t k : ℝ) - (t j : ℝ)) = -((t j : ℝ) - (t k : ℝ)) from by ring, div_neg]
    exact (neg_one_mul _).symm
  have hhigh : (0 : ℝ) < ∏ j ∈ Ico (k + 1) (d + 1), (((n : ℝ) - t j) / ((t j : ℝ) - t k)) := by
    refine prod_pos fun j hj => ?_
    obtain ⟨hj1, hj2⟩ := mem_Ico.mp hj
    refine div_pos (hnum j (by omega)) ?_
    have h1 : ((t k : ℕ) : ℝ) < ((t j : ℕ) : ℝ) := by
      exact_mod_cast lt_of_adj hadj (by omega : k < j) (by omega)
    linarith
  have hcard : (Ico (k + 1) (d + 1)).card = d - k := by rw [Nat.card_Ico]; omega
  have hsq : (-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ (d - k) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨d - k, by ring⟩
  have hexp : nodeL n d t k
      = (-1 : ℝ) ^ (d - k)
        * ((∏ j ∈ range k, (((n : ℝ) - t j) / ((t k : ℝ) - t j)))
          * ∏ j ∈ Ico (k + 1) (d + 1), (((n : ℝ) - t j) / ((t j : ℝ) - t k))) := by
    rw [nodeL, hsplit, prod_union hdisj, prod_congr rfl hcast, prod_mul_distrib,
      prod_const, hcard]
    ring
  rw [hexp, ← mul_assoc, hsq, one_mul]
  exact mul_pos hlow hhigh

lemma abs_nodeL (hadj : ∀ k < d, t k < t (k + 1)) (htn : ∀ k ≤ d, t k < n)
    {k : ℕ} (hk : k ≤ d) :
    |nodeL n d t k| = (-1 : ℝ) ^ (d - k) * nodeL n d t k := by
  have h := neg_one_pow_nodeL_pos hadj htn hk
  rcases Nat.even_or_odd (d - k) with he | ho
  · rw [he.neg_one_pow, one_mul] at h ⊢
    exact abs_of_pos h
  · rw [ho.neg_one_pow, neg_one_mul] at h ⊢
    rw [abs_of_neg (by linarith)]

lemma BP_eq_sum_abs_nodeL (hadj : ∀ k < d, t k < t (k + 1)) :
    BP n (nodesP d t) = ∑ k ∈ range (d + 1), |nodeL n d t k| := by
  rw [BP, nodesP, sum_image]
  · refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ d := by have := mem_range.mp hk; omega
    show |Lval n (nodesP d t) (t k)| = |nodeL n d t k|
    rw [Lval_nodesP hadj hk']
  · intro a ha b hb hab
    have ha' : a ≤ d := by have := mem_range.mp ha; omega
    have hb' : b ≤ d := by have := mem_range.mp hb; omega
    exact t_inj_of_le hadj ha' hb' hab

/-- **Interpolation exactness at the nodes**: for `deg T ≤ d`,
`T(n) = ∑ₖ T(t k)·L_k(n)`. -/
lemma eval_n_eq_interpolation (hadj : ∀ k < d, t k < t (k + 1))
    {T : ℝ[X]} (hT : T.natDegree ≤ d) :
    T.eval ((n : ℕ) : ℝ) = ∑ k ∈ range (d + 1), T.eval ((t k : ℝ)) * nodeL n d t k := by
  classical
  have hvs : Set.InjOn (fun k : ℕ => ((t k : ℕ) : ℝ)) ↑(range (d + 1)) := by
    intro a ha b hb hab
    have ha' : a ≤ d := by have := mem_range.mp (mem_coe.mp ha); omega
    have hb' : b ≤ d := by have := mem_range.mp (mem_coe.mp hb); omega
    have hab' : ((t a : ℕ) : ℝ) = ((t b : ℕ) : ℝ) := hab
    exact t_inj_of_le hadj ha' hb' (by exact_mod_cast hab')
  have hdeg : T.degree < ((range (d + 1)).card : WithBot ℕ) := by
    rw [card_range]
    calc T.degree ≤ (T.natDegree : WithBot ℕ) := degree_le_natDegree
      _ < ((d + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.lt_succ_of_le hT
  have hinterp := Lagrange.eq_interpolate hvs hdeg
  have hev := congrArg (Polynomial.eval ((n : ℕ) : ℝ)) hinterp
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hev
  rw [hev]
  refine sum_congr rfl fun k hk => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  congr 1
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  rw [nodeL]
  refine prod_congr rfl fun j hj => ?_
  rw [div_eq_inv_mul]

/-- **The generic bound `B_P ≤ λ·T(n)`.**  If a degree-`≤ d` polynomial
alternates at the nodes with margin `1/λ`, its value at `n` dominates the
certificate mass. -/
theorem BP_le_lam_mul (hadj : ∀ k < d, t k < t (k + 1)) (htn : ∀ k ≤ d, t k < n)
    {T : ℝ[X]} (hT : T.natDegree ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (halt : ∀ k ≤ d, 1 / lam ≤ (-1 : ℝ) ^ (d - k) * T.eval ((t k : ℝ))) :
    BP n (nodesP d t) ≤ lam * T.eval ((n : ℕ) : ℝ) := by
  have key : (1 / lam) * BP n (nodesP d t) ≤ T.eval ((n : ℕ) : ℝ) := by
    rw [BP_eq_sum_abs_nodeL hadj, eval_n_eq_interpolation hadj hT, mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' : k ≤ d := by have := mem_range.mp hk; omega
    have hsq : (-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ (d - k) = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨d - k, by ring⟩
    have h1 : T.eval ((t k : ℝ)) * nodeL n d t k
        = ((-1 : ℝ) ^ (d - k) * T.eval ((t k : ℝ)))
          * ((-1 : ℝ) ^ (d - k) * nodeL n d t k) := by
      calc T.eval ((t k : ℝ)) * nodeL n d t k
          = ((-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ (d - k))
              * (T.eval ((t k : ℝ)) * nodeL n d t k) := by rw [hsq, one_mul]
        _ = _ := by ring
    rw [h1, ← abs_nodeL hadj htn hk']
    exact mul_le_mul_of_nonneg_right (halt k hk') (abs_nonneg _)
  have hstep := mul_le_mul_of_nonneg_left key (le_of_lt hlam)
  have hcancel : lam * ((1 / lam) * BP n (nodesP d t)) = BP n (nodesP d t) := by
    rw [one_div, mul_inv_cancel_left₀ (ne_of_gt hlam)]
  linarith

end CommunicationComplexity.ApproxDegree
