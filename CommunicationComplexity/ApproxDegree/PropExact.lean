import CommunicationComplexity.ApproxDegree.Alternation
import CommunicationComplexity.ApproxDegree.RoundedNodes
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 800000

/-!
# `prop:exact`: the dual certificate method is lossless

For every `d < n` there is an alternation set `P ⊆ {0,…,n−1}` of size `d+1`
whose certificate value `ε_P = 2/(1+B_P)` is **exactly** the optimal error:
every degree-`d` polynomial errs at least `ε_P` somewhere (the lower half is
`dual_certificate_bound`), and some degree-`d` polynomial errs at most `ε_P`
everywhere.  Together with `dual_certificate_bound` for arbitrary `P` this is
`prop:exact` of [Lee]: `α_d(OR_n) = max_P ε_P`.

Unlike the paper's proof (strong LP duality plus the extreme-point structure
of the dual polytope), the argument here goes through the alternation
theorem, so no LP machinery at all is used:

* a best approximation `q*` exists (`exists_best_approx`) and its error `E`
  is positive (`OR_n` is not a polynomial of degree `< n`);
* by necessity (`exists_alternation_of_best`) its error equioscillates on
  `d+2` integer points; the point `n` must be among them, else `q* + 1`
  would strictly alternate at `d+2` points (`no_strict_alternation`);
* writing `P` for the remaining `d+1` points, interpolation exactness
  (`eval_n_eq_interpolation`) applied to `q*` and to the constant `1`,
  together with the sign lemma `abs_nodeL`, yields
  `(−1)^d r₀ (1 + B_P) = −2` for the alternating error `r₀ = ±E`, hence
  `E = 2/(1+B_P)` — with no analysis of the certificate's signs.

Ported from the approximate-degree library `approx-degree-or` (version 0.1.0,
file `ApproxDegOr/PropExact.lean`), for the dual witness of `ApproxDegree/CubeReduction.lean`.
Labels such as `thm:sharp` refer to the manuscript accompanying `approx-degree-or`.

**Changes from the source.** The namespace is `CommunicationComplexity.ApproxDegree` (was
`ApproxDegOr`); the option `linter.style.header` is no longer set.  `import Mathlib.Tactic.LinearCombination` is
added, since `BestApprox.lean` no longer imports all of Mathlib.  Mechanical updates for the
pinned Mathlib: the deprecated `if_pos`, `if_neg` and `dif_pos` are `ite_eq_left`,
`ite_eq_right` and `dite_eq_left`.  The statements and proofs are otherwise unchanged.
-/

namespace CommunicationComplexity.ApproxDegree

open Polynomial Finset

/-- The ±1-valued OR function on the reals (for the best-approximation
machinery); agrees with `ORu` on `{0,…,n}`. -/
noncomputable def fOR (n : ℕ) : ℝ → ℝ := fun x => if x = (n : ℝ) then 1 else -1

lemma fOR_cast (n z : ℕ) : fOR n ((z : ℕ) : ℝ) = ORu n z := by
  rw [fOR, ORu]
  by_cases h : z = n
  · rw [ite_eq_left (by exact_mod_cast h), ite_eq_left h]
  · rw [ite_eq_right (fun hc => h (by exact_mod_cast hc)), ite_eq_right h]

/-- **`prop:exact`** (losslessness of the dual method).  For `d < n` there is
an alternation set `P` of `d+1` integers below `n` such that the optimal
degree-`d` error of `OR_n` on `{0,…,n}` is exactly `ε_P = 2/(1+B_P)`.
Combined with `dual_certificate_bound` (every `P` certifies a lower bound),
this says `α_d(OR_n) = max_P ε_P`. -/
theorem prop_exact (n d : ℕ) (hdn : d < n) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p < n) ∧ P.card = d + 1 ∧
      (∀ q : ℝ[X], q.natDegree ≤ d →
        ∃ z ∈ range (n + 1), 2 / (1 + BP n P) ≤ |ORu n z - q.eval (z : ℝ)|) ∧
      (∃ q : ℝ[X], q.natDegree ≤ d ∧
        ∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ 2 / (1 + BP n P)) := by
  classical
  -- the grid as a real finset
  set Xn : Finset ℝ := (range (n + 1)).image (fun z : ℕ => (z : ℝ)) with hXndef
  have hXn : Xn.Nonempty :=
    ⟨((0 : ℕ) : ℝ), mem_image_of_mem _ (mem_range.mpr (by omega))⟩
  have hmemXn : ∀ z ∈ range (n + 1), ((z : ℕ) : ℝ) ∈ Xn := fun z hz =>
    mem_image_of_mem _ hz
  have hXncard : Xn.card = n + 1 := by
    rw [hXndef, Finset.card_image_of_injOn (fun a _ b _ h => Nat.cast_injective h),
      card_range]
  -- a best approximation
  obtain ⟨qs, hqsd, hbest⟩ := exists_best_approx Xn hXn (fOR n) d
    (by rw [hXncard]; omega)
  set E := Xn.sup' hXn fun x => |fOR n x - qs.eval x| with hEdef
  -- the optimal error is positive: OR is not a polynomial of degree < n
  have hE : 0 < E := by
    rcases le_or_gt E 0 with hE0 | hE0
    · exfalso
      have hall : ∀ z ∈ range (n + 1), qs.eval ((z : ℕ) : ℝ) = ORu n z := by
        intro z hz
        have h1 : |fOR n ((z : ℕ) : ℝ) - qs.eval ((z : ℕ) : ℝ)| ≤ E :=
          Finset.le_sup' (fun x => |fOR n x - qs.eval x|) (hmemXn z hz)
        have h2 : fOR n ((z : ℕ) : ℝ) - qs.eval ((z : ℕ) : ℝ) = 0 :=
          abs_eq_zero.mp (le_antisymm (le_trans h1 hE0) (abs_nonneg _))
        rw [← fOR_cast n z]
        linarith
      have hzero : ∀ x ∈ (range n).image (fun z : ℕ => (z : ℝ)),
          (qs + 1).eval x = 0 := by
        intro x hx
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
        have hz' : z < n := mem_range.mp hz
        have h1 := hall z (mem_range.mpr (by omega))
        rw [ORu, ite_eq_right (by omega : z ≠ n)] at h1
        rw [Polynomial.eval_add, Polynomial.eval_one, h1]
        ring
      have hq1 : qs + 1 = 0 := by
        refine eq_zero_of_forall_eval_zero _ _ ?_ hzero
        rw [Finset.card_image_of_injOn (fun a _ b _ h => Nat.cast_injective h),
          card_range]
        calc (qs + 1).natDegree ≤ max qs.natDegree (1 : ℝ[X]).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ d := by rw [Polynomial.natDegree_one]; omega
          _ < n := hdn
      have h2 := hall n (self_mem_range_succ n)
      rw [ORu, ite_eq_left rfl] at h2
      have h3 : (qs + 1).eval ((n : ℕ) : ℝ) = 0 := by rw [hq1]; simp
      rw [Polynomial.eval_add, Polynomial.eval_one] at h3
      linarith
    · exact hE0
  -- necessity: the alternation points
  obtain ⟨w, hwX, hwmono, hwmax, hwalt⟩ :=
    exists_alternation_of_best Xn hXn (fOR n) d qs hqsd hbest hE
  -- integer preimages
  have hpre : ∃ ζ : ℕ → ℕ, ∀ i, i ≤ d + 1 → ζ i < n + 1 ∧ w i = ((ζ i : ℕ) : ℝ) := by
    have h1 : ∀ i, i ≤ d + 1 → ∃ z : ℕ, z < n + 1 ∧ w i = (z : ℝ) := by
      intro i hi
      obtain ⟨z, hz, hzw⟩ := mem_image.mp (hwX i hi)
      exact ⟨z, mem_range.mp hz, hzw.symm⟩
    choose ζ h2 h3 using h1
    exact ⟨fun i => if h : i ≤ d + 1 then ζ i h else 0,
      fun i hi => by simp only [dite_eq_left hi]; exact ⟨h2 i hi, h3 i hi⟩⟩
  obtain ⟨ζ, hζ⟩ := hpre
  have hζmono : ∀ i, i < d + 1 → ζ i < ζ (i + 1) := by
    intro i hi
    have h1 := hwmono i hi
    rw [(hζ i (by omega)).2, (hζ (i + 1) (by omega)).2] at h1
    exact_mod_cast h1
  -- the last alternation point must be n
  have hlast : ζ (d + 1) = n := by
    by_contra hne
    have hlt : ∀ i, i ≤ d + 1 → ζ i < n := by
      intro i hi
      have h1 : ζ i ≤ ζ (d + 1) := by
        rcases Nat.eq_or_lt_of_le hi with rfl | h
        · exact le_refl _
        · exact le_of_lt (lt_of_adj hζmono h (le_refl _))
      have h2 : ζ (d + 1) < n + 1 := (hζ (d + 1) (le_refl _)).1
      omega
    refine no_strict_alternation
      (g := qs + 1) (m := d)
      (le_trans (Polynomial.natDegree_add_le _ _)
        (by rw [Polynomial.natDegree_one]; omega)) hwmono ?_
    intro i hi
    have hf : ∀ j, j ≤ d + 1 → fOR n (w j) = -1 := by
      intro j hj
      rw [(hζ j hj).2, fOR, ite_eq_right]
      intro hc
      have : ζ j = n := by exact_mod_cast hc
      have := hlt j hj
      omega
    have h1 : (qs + 1).eval (w i) = -(fOR n (w i) - qs.eval (w i)) := by
      rw [Polynomial.eval_add, Polynomial.eval_one, hf i (by omega)]
      ring
    have h2 : (qs + 1).eval (w (i + 1)) = -(fOR n (w (i + 1)) - qs.eval (w (i + 1))) := by
      rw [Polynomial.eval_add, Polynomial.eval_one, hf (i + 1) (by omega)]
      ring
    rw [h1, h2]
    have h3 := hwalt i hi
    nlinarith [h3]
  -- the error alternates as ±r₀
  set r₀ := fOR n (w 0) - qs.eval (w 0) with hr₀def
  have hstep : ∀ i, i < d + 1 →
      fOR n (w (i + 1)) - qs.eval (w (i + 1)) = -(fOR n (w i) - qs.eval (w i)) := by
    intro i hi
    have ha := hwmax i (le_of_lt hi)
    have hb := hwmax (i + 1) (by omega)
    have hab := hwalt i hi
    rcases (abs_eq (le_of_lt hE)).mp ha with ha' | ha' <;>
      rcases (abs_eq (le_of_lt hE)).mp hb with hb' | hb'
    · exfalso
      rw [ha', hb'] at hab
      nlinarith
    · rw [ha', hb']
    · rw [ha', hb']
      ring
    · exfalso
      rw [ha', hb'] at hab
      nlinarith
  have hpow : ∀ i, i ≤ d + 1 →
      fOR n (w i) - qs.eval (w i) = (-1 : ℝ) ^ i * r₀ := by
    intro i
    induction i with
    | zero => intro _; simp [hr₀def]
    | succ k ih =>
      intro hk
      rw [hstep k (by omega), ih (by omega), pow_succ]
      ring
  -- the node machinery on the first d+1 points
  have hadj : ∀ k, k < d → ζ k < ζ (k + 1) := fun k hk => hζmono k (by omega)
  have htn : ∀ k, k ≤ d → ζ k < n := by
    intro k hk
    have h1 : ζ k < ζ (d + 1) := lt_of_adj hζmono (by omega) (le_refl _)
    rwa [hlast] at h1
  have hqsval : ∀ k, k ≤ d → qs.eval ((ζ k : ℕ) : ℝ) = -1 - (-1 : ℝ) ^ k * r₀ := by
    intro k hk
    have h1 := hpow k (by omega)
    rw [(hζ k (by omega)).2] at h1
    have h2 : fOR n ((ζ k : ℕ) : ℝ) = -1 := by
      rw [fOR, ite_eq_right]
      intro hc
      have : ζ k = n := by exact_mod_cast hc
      have := htn k hk
      omega
    rw [h2] at h1
    linarith
  -- interpolation identities
  have hone : (1 : ℝ) = ∑ k ∈ range (d + 1), nodeL n d ζ k := by
    have h1 := eval_n_eq_interpolation (n := n) hadj (T := 1)
      (by rw [Polynomial.natDegree_one]; omega)
    simpa using h1
  have hpar : ∀ k, k ≤ d →
      (-1 : ℝ) ^ k * nodeL n d ζ k = (-1 : ℝ) ^ d * |nodeL n d ζ k| := by
    intro k hk
    rw [abs_nodeL hadj htn hk]
    have h1 : (-1 : ℝ) ^ d = (-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ k := by
      rw [← pow_add]
      congr 1
      omega
    have hsq : (-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ (d - k) = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨d - k, by ring⟩
    calc (-1 : ℝ) ^ k * nodeL n d ζ k
        = ((-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ (d - k)) * ((-1 : ℝ) ^ k * nodeL n d ζ k) := by
          rw [hsq, one_mul]
      _ = ((-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ k) * ((-1 : ℝ) ^ (d - k) * nodeL n d ζ k) := by
          ring
      _ = (-1 : ℝ) ^ d * ((-1 : ℝ) ^ (d - k) * nodeL n d ζ k) := by rw [← h1]
  have hsum_alt : ∑ k ∈ range (d + 1), (-1 : ℝ) ^ k * nodeL n d ζ k
      = (-1 : ℝ) ^ d * BP n (nodesP d ζ) := by
    rw [BP_eq_sum_abs_nodeL hadj, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    exact hpar k (by have := mem_range.mp hk; omega)
  have hqn : qs.eval ((n : ℕ) : ℝ)
      = -1 - r₀ * ((-1 : ℝ) ^ d * BP n (nodesP d ζ)) := by
    rw [eval_n_eq_interpolation (n := n) hadj hqsd]
    have h1 : ∀ k ∈ range (d + 1),
        qs.eval ((ζ k : ℕ) : ℝ) * nodeL n d ζ k
          = -nodeL n d ζ k - r₀ * ((-1 : ℝ) ^ k * nodeL n d ζ k) := by
      intro k hk
      rw [hqsval k (by have := mem_range.mp hk; omega)]
      ring
    rw [sum_congr rfl h1, sum_sub_distrib, sum_neg_distrib, ← mul_sum, hsum_alt, ← hone]
  -- the equation at n
  have hwd1 : w (d + 1) = ((n : ℕ) : ℝ) := by
    rw [(hζ (d + 1) (le_refl _)).2, hlast]
  have hBP0 : 0 ≤ BP n (nodesP d ζ) := by
    rw [BP]
    exact sum_nonneg fun _ _ => abs_nonneg _
  have h1BP : (0 : ℝ) < 1 + BP n (nodesP d ζ) := by linarith
  have hueq : (-1 : ℝ) ^ d * r₀ * (1 + BP n (nodesP d ζ)) = -2 := by
    have h1 := hpow (d + 1) (le_refl _)
    rw [hwd1, show fOR n ((n : ℕ) : ℝ) = 1 from by rw [fOR]; exact ite_eq_left rfl, hqn,
      show (-1 : ℝ) ^ (d + 1) = -(-1 : ℝ) ^ d from by rw [pow_succ]; ring] at h1
    linear_combination h1
  have hE_eq : E = 2 / (1 + BP n (nodesP d ζ)) := by
    have h1 : |(-1 : ℝ) ^ d * r₀| = E := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hwmax 0 (by omega)
    have h2 : (-1 : ℝ) ^ d * r₀ = -2 / (1 + BP n (nodesP d ζ)) := by
      rw [eq_div_iff (ne_of_gt h1BP)]
      exact hueq
    rw [h2, abs_div, abs_neg] at h1
    rw [← h1, abs_of_pos h1BP]
    norm_num
  -- package the two halves
  refine ⟨nodesP d ζ, nodesP_lt htn, card_nodesP hadj, ?_, ?_⟩
  · intro q hq
    exact dual_certificate_bound (nodesP_lt htn) q
      (by rw [card_nodesP hadj]; omega)
  · refine ⟨qs, hqsd, ?_⟩
    intro z hz
    rw [← hE_eq, ← fOR_cast n z]
    exact Finset.le_sup' (fun x => |fOR n x - qs.eval x|) (hmemXn z hz)

end CommunicationComplexity.ApproxDegree
