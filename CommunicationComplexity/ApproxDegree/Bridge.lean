import CommunicationComplexity.ApproxDegree.Upper
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.BigOperators.Field

/-!
# The symmetrization bridge (Part B)

A univariate signed measure `Φ` on `{0,…,n}` that is orthogonal to all
polynomials of degree ≤ `d` and whose ℓ¹ mass is dominated by the negative
atom `−Φ 0` lifts to a `DualWitness` for `ORf` on the Boolean cube, via
`ψ x = Φ(|x|)/C(n,|x|)`.

No multilinearization map is needed: on `{0,1}`-points the powers in a
monomial collapse (`toReal_pow`), so `evalB` of a monomial is the indicator
of a subset-containment, and orthogonality reduces to the counting identity
`#{x : |x| = k, S ⊆ x} = C(n−s, k−s)` together with the subset-chain identity
`C(n,k)·C(k,s) = C(n,s)·C(n−s,k−s)` and the fact that `k ↦ C(k,s)` is a
polynomial of degree `s` (the `descPochhammer`).

Ported from the approximate-degree library `ApproxDegOr` (commit `22c5777`,
file `ApproxDegOr/Bridge.lean`), for Stage 8 of `NOF_PLAN.md` (§2.7).
Labels such as `thm:dual` refer to `or_approx.tex`, the note accompanying `ApproxDegOr`.

**Changes from the source.** The namespace is `CommunicationComplexity.ApproxDegree` (was
`ApproxDegOr`); it also imports `Mathlib.Algebra.BigOperators.Field` (for `Finset.sum_div`, which
the source got from `import Mathlib` in `Cube.lean`); the option `linter.style.header` is no
longer set. In the proofs: `MvPolynomial.coeff m p` is written `p.coeff m` (the pinned Mathlib
has no constant `MvPolynomial.coeff`), and the deprecated `if_pos`/`if_neg` are
`ite_eq_left`/`ite_eq_right` (same statements).
-/

namespace CommunicationComplexity.ApproxDegree

open Polynomial Finset

variable {n : ℕ}

/-! ## The cube ↔ subsets dictionary -/

/-- The Boolean point with support `T`. -/
def cubeOf (n : ℕ) (T : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ T)

lemma cubeOf_filter (x : Fin n → Bool) :
    cubeOf n (univ.filter fun i => x i = true) = x := by
  funext i
  simp [cubeOf]

lemma filter_cubeOf (T : Finset (Fin n)) :
    (univ.filter fun i => cubeOf n T i = true) = T := by
  ext i
  simp [cubeOf]

lemma sum_cube (F : (Fin n → Bool) → ℝ) :
    ∑ x, F x = ∑ T ∈ (univ : Finset (Fin n)).powerset, F (cubeOf n T) := by
  refine Finset.sum_nbij' (fun x => univ.filter fun i => x i = true) (cubeOf n)
    (fun x _ => mem_powerset.mpr (filter_subset _ _)) (fun T _ => mem_univ _)
    (fun x _ => cubeOf_filter x) (fun T _ => filter_cubeOf T)
    (fun x _ => by rw [cubeOf_filter])

lemma wt_cubeOf (T : Finset (Fin n)) : wt (cubeOf n T) = T.card := by
  rw [wt, filter_cubeOf]

lemma wt_false : wt (fun _ : Fin n => false) = 0 := by
  rw [wt]
  simp

lemma toReal_pow (x : Fin n → Bool) (i : Fin n) {e : ℕ} (he : e ≠ 0) :
    toReal x i ^ e = toReal x i := by
  simp only [toReal]
  cases hx : x i
  · simp [zero_pow he]
  · simp

lemma prod_toReal_cubeOf (S T : Finset (Fin n)) :
    ∏ i ∈ S, toReal (cubeOf n T) i = if S ⊆ T then 1 else 0 := by
  by_cases h : S ⊆ T
  · rw [ite_eq_left h]
    refine prod_eq_one fun i hi => ?_
    simp [toReal, cubeOf, h hi]
  · rw [ite_eq_right h]
    obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp h
    refine prod_eq_zero hiS ?_
    simp [toReal, cubeOf, hiT]

/-! ## Counting subsets by cardinality -/

lemma sum_powerset_card (f : ℕ → ℝ) :
    ∑ T ∈ (univ : Finset (Fin n)).powerset, f T.card
      = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * f k := by
  rw [Finset.sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2],
    sum_const, Finset.card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The superset count: `#{T : S ⊆ T ⊆ [n], |T| = k} = C(n−s, k−s)`. -/
lemma card_superset_fiber (S : Finset (Fin n)) (k : ℕ) :
    ((((univ : Finset (Fin n)).powerset.filter fun T => S ⊆ T)).filter
        fun T => T.card = k).card
      = if S.card ≤ k then (n - S.card).choose (k - S.card) else 0 := by
  by_cases hs : S.card ≤ k
  · rw [ite_eq_left hs]
    have htarget : (Finset.powersetCard (k - S.card) Sᶜ).card
        = (n - S.card).choose (k - S.card) := by
      rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
    rw [← htarget]
    refine Finset.card_nbij' (fun T => T \ S) (fun U => S ∪ U) ?_ ?_ ?_ ?_
    · intro T hT
      obtain ⟨hT1, hTcard⟩ := mem_filter.mp (Finset.mem_coe.mp hT)
      have hST : S ⊆ T := (mem_filter.mp hT1).2
      refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨?_, ?_⟩)
      · intro a ha
        exact mem_compl.mpr (mem_sdiff.mp ha).2
      · rw [Finset.card_sdiff, inter_eq_left.mpr hST, hTcard]
    · intro U hU
      obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hU)
      have hdisj : Disjoint S U := by
        rw [Finset.disjoint_left]
        intro a haS haU
        exact (mem_compl.mp (hUsub haU)) haS
      refine Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_powerset.mpr (subset_univ _), subset_union_left⟩, ?_⟩)
      rw [Finset.card_union_of_disjoint hdisj, hUcard]
      omega
    · intro T hT
      have hST : S ⊆ T := (mem_filter.mp (mem_filter.mp (Finset.mem_coe.mp hT)).1).2
      exact Finset.union_sdiff_of_subset hST
    · intro U hU
      obtain ⟨hUsub, _⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hU)
      have hdisj : Disjoint S U := by
        rw [Finset.disjoint_left]
        intro a haS haU
        exact (mem_compl.mp (hUsub haU)) haS
      exact Finset.union_sdiff_cancel_left hdisj
  · rw [ite_eq_right hs, Finset.card_eq_zero]
    refine Finset.filter_eq_empty_iff.mpr fun T hT => ?_
    have hST : S ⊆ T := (mem_filter.mp hT).2
    have := Finset.card_le_card hST
    omega

lemma sum_superset_card (S : Finset (Fin n)) (g : ℕ → ℝ) :
    ∑ T ∈ (univ : Finset (Fin n)).powerset.filter (fun T => S ⊆ T), g T.card
      = ∑ k ∈ range (n + 1),
          (if S.card ≤ k then ((n - S.card).choose (k - S.card) : ℝ) else 0) * g k := by
  have hmaps : ∀ T ∈ (univ : Finset (Fin n)).powerset.filter (fun T => S ⊆ T),
      T.card ∈ range (n + 1) := by
    intro T hT
    have h1 : T ⊆ univ := mem_powerset.mp (mem_filter.mp hT).1
    have h2 := Finset.card_le_card h1
    rw [card_univ, Fintype.card_fin] at h2
    exact mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun T => g T.card)]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl fun T hT => by rw [(mem_filter.mp hT).2], sum_const,
    card_superset_fiber S k]
  split_ifs with h
  · rw [nsmul_eq_mul]
  · simp

/-- Grouping supersets of `S` and applying the subset-chain identity:
`∑_{T ⊇ S} Φ(|T|)/C(n,|T|) = (∑ₖ Φ(k)·C(k,s))/C(n,s)`. -/
lemma sum_superset_ratio (S : Finset (Fin n)) (Φ : ℕ → ℝ) :
    ∑ T ∈ (univ : Finset (Fin n)).powerset.filter (fun T => S ⊆ T),
        Φ T.card / (n.choose T.card : ℝ)
      = (∑ k ∈ range (n + 1), Φ k * (k.choose S.card : ℝ)) / (n.choose S.card : ℝ) := by
  rw [sum_superset_card S (fun m => Φ m / (n.choose m : ℝ)), sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have := mem_range.mp hk; omega
  by_cases hs : S.card ≤ k
  · rw [ite_eq_left hs]
    have h1 : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk').ne'
    have h2 : (n.choose S.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (le_trans hs hk')).ne'
    have hidR : (n.choose k : ℝ) * (k.choose S.card : ℝ)
        = (n.choose S.card : ℝ) * ((n - S.card).choose (k - S.card) : ℝ) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul hs)
    field_simp
    linear_combination (-(Φ k)) * hidR
  · rw [ite_eq_right hs]
    rw [Nat.choose_eq_zero_of_lt (by omega : k < S.card)]
    simp

/-! ## Orthogonality of `Φ` against polynomials of low degree -/

variable {d : ℕ} {Φ : ℕ → ℝ}

lemma sum_phi_poly_zero
    (horth : ∀ j ≤ d, ∑ k ∈ range (n + 1), Φ k * (k : ℝ) ^ j = 0)
    {P : ℝ[X]} (hP : P.natDegree ≤ d) :
    ∑ k ∈ range (n + 1), Φ k * P.eval (k : ℝ) = 0 := by
  have h1 : ∀ k ∈ range (n + 1), Φ k * P.eval (k : ℝ)
      = ∑ j ∈ range (P.natDegree + 1), P.coeff j * (Φ k * (k : ℝ) ^ j) := by
    intro k _
    rw [Polynomial.eval_eq_sum_range, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_eq_zero fun j hj => ?_
  rw [← mul_sum, horth j (by have := mem_range.mp hj; omega), mul_zero]

lemma sum_phi_choose_zero
    (horth : ∀ j ≤ d, ∑ k ∈ range (n + 1), Φ k * (k : ℝ) ^ j = 0)
    {s : ℕ} (hs : s ≤ d) :
    ∑ k ∈ range (n + 1), Φ k * (k.choose s : ℝ) = 0 := by
  have h1 : ∀ k : ℕ, (k.choose s : ℝ)
      = (descPochhammer ℝ s).eval (k : ℝ) / (s.factorial : ℝ) := by
    intro k
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr s.factorial_ne_zero)]
  rw [sum_congr rfl fun k _ => by rw [h1 k, ← mul_div_assoc], ← sum_div]
  rw [sum_phi_poly_zero horth (le_trans (le_of_eq (descPochhammer_natDegree ℝ s)) hs),
    zero_div]

/-- The symmetric witness annihilates every subset-indicator of size ≤ `d`. -/
lemma sum_psi_indicator_zero
    (horth : ∀ j ≤ d, ∑ k ∈ range (n + 1), Φ k * (k : ℝ) ^ j = 0)
    (S : Finset (Fin n)) (hS : S.card ≤ d) :
    ∑ x : Fin n → Bool,
        (Φ (wt x) / (n.choose (wt x) : ℝ)) * ∏ i ∈ S, toReal x i = 0 := by
  rw [sum_cube (fun x => (Φ (wt x) / (n.choose (wt x) : ℝ)) * ∏ i ∈ S, toReal x i)]
  have h1 : ∀ T ∈ (univ : Finset (Fin n)).powerset,
      (Φ (wt (cubeOf n T)) / (n.choose (wt (cubeOf n T)) : ℝ))
          * ∏ i ∈ S, toReal (cubeOf n T) i
        = if S ⊆ T then Φ T.card / (n.choose T.card : ℝ) else 0 := by
    intro T _
    rw [wt_cubeOf, prod_toReal_cubeOf, mul_ite, mul_one, mul_zero]
  rw [sum_congr rfl h1, ← Finset.sum_filter]
  rw [sum_superset_ratio, sum_phi_choose_zero horth hS, zero_div]

/-! ## The bridge -/

/-- **Symmetrization (`dualWitness_of_univariate`).**  A univariate signed
measure `Φ` on `{0,…,n}`, orthogonal to degree ≤ `d` and with ℓ¹ mass
dominated by the negative atom at `0`, yields a dual witness for `ORf` on the
Boolean cube. -/
theorem dualWitness_of_univariate (ε : ℝ) (d : ℕ) (Φ : ℕ → ℝ)
    (horth : ∀ j ≤ d, ∑ k ∈ Finset.range (n + 1), Φ k * (k : ℝ) ^ j = 0)
    (hmass : ε * (∑ k ∈ Finset.range (n + 1), |Φ k|) < -Φ 0) :
    Nonempty (DualWitness (ORf : (Fin n → Bool) → ℝ) ε d) := by
  have hCpos : ∀ k, k ≤ n → (0 : ℝ) < (n.choose k : ℝ) := fun k hk => by
    exact_mod_cast Nat.choose_pos hk
  -- orthogonality of the symmetric witness
  have horthψ : ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d →
      ∑ x, (Φ (wt x) / (n.choose (wt x) : ℝ)) * evalB p x = 0 := by
    intro p hp
    have hdecomp : ∀ x : Fin n → Bool, evalB p x
        = ∑ m ∈ p.support, p.coeff m * ∏ i ∈ m.support, toReal x i := by
      intro x
      rw [evalB]
      conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
      rw [map_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.eval_monomial]
      congr 1
      rw [Finsupp.prod]
      exact prod_congr rfl fun i hi => toReal_pow x i (Finsupp.mem_support_iff.mp hi)
    calc ∑ x, (Φ (wt x) / (n.choose (wt x) : ℝ)) * evalB p x
        = ∑ x, ∑ m ∈ p.support, p.coeff m
            * ((Φ (wt x) / (n.choose (wt x) : ℝ)) * ∏ i ∈ m.support, toReal x i) := by
          refine sum_congr rfl fun x _ => ?_
          rw [hdecomp x, mul_sum]
          exact sum_congr rfl fun m _ => by ring
      _ = ∑ m ∈ p.support, p.coeff m
            * ∑ x, (Φ (wt x) / (n.choose (wt x) : ℝ)) * ∏ i ∈ m.support, toReal x i := by
          rw [sum_comm]
          exact sum_congr rfl fun m _ => (mul_sum _ _ _).symm
      _ = 0 := by
          refine sum_eq_zero fun m hm => ?_
          have hcard : m.support.card ≤ d := by
            have h1 : m.support.card ≤ m.sum fun _ e => e := by
              rw [Finsupp.sum, card_eq_sum_ones]
              exact sum_le_sum fun i hi =>
                Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
            exact le_trans h1 (le_trans (MvPolynomial.le_totalDegree hm) hp)
          rw [sum_psi_indicator_zero horth m.support hcard, mul_zero]
  -- ℓ¹ mass of the symmetric witness
  have habs : ∑ x : Fin n → Bool, |Φ (wt x) / (n.choose (wt x) : ℝ)|
      = ∑ k ∈ range (n + 1), |Φ k| := by
    rw [sum_cube (fun x => |Φ (wt x) / (n.choose (wt x) : ℝ)|)]
    have h1 : ∀ T ∈ (univ : Finset (Fin n)).powerset,
        |Φ (wt (cubeOf n T)) / (n.choose (wt (cubeOf n T)) : ℝ)|
          = |Φ T.card| / (n.choose T.card : ℝ) := by
      intro T _
      rw [wt_cubeOf, abs_div, Nat.abs_cast]
    rw [sum_congr rfl h1, sum_powerset_card (fun k => |Φ k| / (n.choose k : ℝ))]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := by have := mem_range.mp hk; omega
    rw [mul_div_cancel₀ _ (ne_of_gt (hCpos k hk'))]
  -- total mass is zero (the j = 0 orthogonality)
  have hsum0 : ∑ x : Fin n → Bool, Φ (wt x) / (n.choose (wt x) : ℝ) = 0 := by
    rw [sum_cube (fun x => Φ (wt x) / (n.choose (wt x) : ℝ))]
    have h1 : ∀ T ∈ (univ : Finset (Fin n)).powerset,
        Φ (wt (cubeOf n T)) / (n.choose (wt (cubeOf n T)) : ℝ)
          = Φ T.card / (n.choose T.card : ℝ) := fun T _ => by rw [wt_cubeOf]
    rw [sum_congr rfl h1, sum_powerset_card (fun k => Φ k / (n.choose k : ℝ))]
    have h2 : ∀ k ∈ range (n + 1),
        (n.choose k : ℝ) * (Φ k / (n.choose k : ℝ)) = Φ k * (k : ℝ) ^ 0 := by
      intro k hk
      have hk' : k ≤ n := by have := mem_range.mp hk; omega
      rw [mul_div_cancel₀ _ (ne_of_gt (hCpos k hk')), pow_zero, mul_one]
    rw [sum_congr rfl h2]
    exact horth 0 (Nat.zero_le d)
  -- correlation collapses to −Φ 0
  have hcorr : ∑ x : Fin n → Bool, (Φ (wt x) / (n.choose (wt x) : ℝ)) * ORf x = -Φ 0 := by
    have h1 : ∀ x : Fin n → Bool,
        (Φ (wt x) / (n.choose (wt x) : ℝ)) * ORf x
          = Φ (wt x) / (n.choose (wt x) : ℝ)
            - (if x = (fun _ => false) then Φ (wt x) / (n.choose (wt x) : ℝ) else 0) := by
      intro x
      rw [ORf]
      by_cases h : ∃ i, x i
      · rw [ite_eq_left h, mul_one, ite_eq_right, sub_zero]
        intro hx
        obtain ⟨i, hi⟩ := h
        rw [hx] at hi
        simp at hi
      · have hx : x = (fun _ => false) := by
          funext i
          rcases Bool.eq_false_or_eq_true (x i) with ht | hf
          · exact absurd ⟨i, ht⟩ h
          · exact hf
        rw [ite_eq_right h, mul_zero, ite_eq_left hx, sub_self]
    rw [sum_congr rfl fun x _ => h1 x, sum_sub_distrib, hsum0,
      Finset.sum_ite_eq' (univ : Finset (Fin n → Bool)) (fun _ => false) _]
    rw [ite_eq_left (mem_univ _), wt_false]
    simp
  refine ⟨⟨fun x => Φ (wt x) / (n.choose (wt x) : ℝ), horthψ, ?_⟩⟩
  show ε * (∑ x : Fin n → Bool, |Φ (wt x) / (n.choose (wt x) : ℝ)|)
      < ∑ x : Fin n → Bool, (Φ (wt x) / (n.choose (wt x) : ℝ)) * ORf x
  rw [habs, hcorr]
  exact hmass

end CommunicationComplexity.ApproxDegree
