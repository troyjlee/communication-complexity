import CommunicationComplexity.ApproxDegree.BestApprox

set_option maxHeartbeats 800000

/-!
# The discrete alternation theorem: necessity and uniqueness

Discrete Chebyshev theory, part 2 (`thm:alternation` of [Lee]).

The engine is a recursive **separator construction** (`exists_separators`),
which for any sign function on a finite `A ⊆ ℝ` produces simultaneously
* a set `M` of separators avoiding `A`, such that `±∏_{ζ∈M}(ζ − x)` matches
  the signs on all of `A` (a polynomial of degree `|M|`), and
* a strictly increasing alternating chain in `A` of length `|M| + 1`.

Applied to the extremal set of a best approximation `q` this yields the
classical dichotomy with no "sign block" bookkeeping: either the chain has
`d+2` points — the alternation conclusion — or the sign-matching polynomial
has degree ≤ `d` and a small perturbation `q + t·h` strictly improves the
error (`exists_better_of_signPoly`), contradicting optimality.

Main results:
* `exists_alternation_of_best` — necessity: a best approximation
  equioscillates on `d+2` points;
* `best_iff_alternation` — the full alternation criterion;
* `best_approx_unique` — uniqueness of the best approximation.

Ported from the approximate-degree library `approx-degree-or` (version 0.1.0,
file `ApproxDegOr/Univariate/Alternation.lean`), for the dual witness of `ApproxDegree/CubeReduction.lean`.
Labels such as `thm:sharp` refer to the manuscript accompanying `approx-degree-or`.

**Changes from the source.** The namespace is `CommunicationComplexity.ApproxDegree` (was
`ApproxDegOr`); the option `linter.style.header` is no longer set.  Mechanical updates for the pinned Mathlib, all in the
chain construction of `exists_alternating_chain`: the deprecated `if_pos`/`if_neg` are
`ite_eq_left`/`ite_eq_right`, and `simp only` calls drop the arguments that the pinned Mathlib
reports as unused.  The statements and the other proofs are unchanged.
-/

namespace CommunicationComplexity.ApproxDegree

open Polynomial Finset

/-- **The separator construction.**  For a nowhere-zero sign function on a
finite nonempty `A ⊆ ℝ`: separators `M` with `0 < σ(min A)·σ(x)·∏_{ζ∈M}(ζ−x)`
on all of `A`, all lying above `min A`, together with a strictly increasing
alternating chain in `A` of length `|M| + 1` starting at the sign of
`σ(min A)`. -/
lemma exists_separators (σ : ℝ → ℝ) (A : Finset ℝ) :
    ∀ (hA : A.Nonempty), (∀ x ∈ A, σ x ≠ 0) →
    ∃ (M : Finset ℝ) (w : ℕ → ℝ),
      (∀ ζ ∈ M, A.min' hA < ζ) ∧
      (∀ x ∈ A, 0 < σ (A.min' hA) * σ x * ∏ ζ ∈ M, (ζ - x)) ∧
      (∀ i, i ≤ M.card → w i ∈ A) ∧
      (∀ i, i < M.card → w i < w (i + 1)) ∧
      (∀ i, i < M.card → σ (w i) * σ (w (i + 1)) < 0) ∧
      0 < σ (A.min' hA) * σ (w 0) := by
  induction A using Finset.strongInduction with
  | _ A ih =>
    intro hA hσ
    by_cases hB : (A.filter fun y => σ (A.min' hA) * σ y < 0).Nonempty
    · -- there is a sign change
      set x₀ := A.min' hA with hx₀
      set b := (A.filter fun y => σ x₀ * σ y < 0).min' hB with hb
      have hbmem := Finset.min'_mem _ hB
      rw [← hb] at hbmem
      obtain ⟨hbA, hbop⟩ := mem_filter.mp hbmem
      have hbfirst : ∀ y ∈ A, y < b → 0 < σ x₀ * σ y := by
        intro y hyA hyb
        rcases le_or_gt (σ x₀ * σ y) 0 with h | h
        · have h1 : σ x₀ * σ y < 0 :=
            lt_of_le_of_ne h (mul_ne_zero (hσ x₀ (Finset.min'_mem _ hA)) (hσ y hyA))
          have h2 : b ≤ y := by
            rw [hb]
            exact Finset.min'_le _ _ (mem_filter.mpr ⟨hyA, h1⟩)
          linarith
        · exact h
      have hx₀b : x₀ < b := by
        rcases le_or_gt b x₀ with h | h
        · have h1 : x₀ ≤ b := Finset.min'_le _ _ hbA
          have h2 : x₀ = b := le_antisymm h1 h
          have h3 : 0 < σ x₀ * σ x₀ :=
            mul_self_pos.mpr (hσ x₀ (Finset.min'_mem _ hA))
          rw [h2] at h3 hbop
          linarith
        · exact h
      set Alow := A.filter fun y => y < b with hAlow
      have hAlowne : Alow.Nonempty := ⟨x₀, mem_filter.mpr ⟨Finset.min'_mem _ hA, hx₀b⟩⟩
      set a := Alow.max' hAlowne with ha
      have hamem := Finset.max'_mem _ hAlowne
      rw [← ha] at hamem
      obtain ⟨haA, hab⟩ := mem_filter.mp hamem
      have hgap : ∀ y ∈ A, y ≤ a ∨ b ≤ y := by
        intro y hy
        rcases le_or_gt b y with h | h
        · exact Or.inr h
        · exact Or.inl (Finset.le_max' _ _ (mem_filter.mpr ⟨hy, h⟩))
      set ξ := (a + b) / 2 with hξ
      have haξ : a < ξ := by rw [hξ]; linarith
      have hξb : ξ < b := by rw [hξ]; linarith
      set A' := A.filter fun y => ξ < y with hA'
      have hA'ne : A'.Nonempty := ⟨b, mem_filter.mpr ⟨hbA, hξb⟩⟩
      have hx₀a : x₀ ≤ a := Finset.min'_le _ _ haA
      have hA'ss : A' ⊂ A := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        refine ⟨x₀, Finset.min'_mem _ hA, ?_⟩
        intro hmem
        have := (mem_filter.mp hmem).2
        linarith
      have hminA' : A'.min' hA'ne = b := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (mem_filter.mpr ⟨hbA, hξb⟩)
        · apply Finset.le_min'
          intro y hy
          obtain ⟨hyA, hyξ⟩ := mem_filter.mp hy
          rcases hgap y hyA with h | h
          · linarith
          · exact h
      have hσ' : ∀ x ∈ A', σ x ≠ 0 := fun x hx => hσ x (mem_of_mem_filter x hx)
      obtain ⟨M', w', hlb', hsgn', hwmem', hwmono', hwalt', hw0'⟩ :=
        ih A' hA'ss hA'ne hσ'
      rw [hminA'] at hlb' hsgn' hw0'
      have hξM' : ξ ∉ M' := by
        intro h
        have := hlb' ξ h
        linarith
      have hcard : (insert ξ M').card = M'.card + 1 := Finset.card_insert_of_notMem hξM'
      have hbσ : σ x₀ * σ b < 0 := hbop
      -- membership of A splits at ξ
      have hsplit : ∀ x ∈ A, x ≤ a ∨ x ∈ A' := by
        intro x hx
        rcases hgap x hx with h | h
        · exact Or.inl h
        · exact Or.inr (mem_filter.mpr ⟨hx, by linarith⟩)
      refine ⟨insert ξ M', fun i => if i = 0 then a else w' (i - 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- lower bounds
        intro ζ hζ
        rcases mem_insert.mp hζ with rfl | h
        · linarith
        · have := hlb' ζ h
          linarith
      · -- the sign identity
        intro x hx
        rw [Finset.prod_insert hξM']
        rcases hsplit x hx with h | h
        · -- x ≤ a : below the first separator, all factors positive
          have h1 : 0 < σ x₀ * σ x := hbfirst x hx (by linarith)
          have h2 : 0 < ξ - x := by linarith
          have h3 : 0 < ∏ ζ ∈ M', (ζ - x) := by
            refine Finset.prod_pos fun ζ hζ => ?_
            have := hlb' ζ hζ
            linarith
          calc (0 : ℝ) < (σ x₀ * σ x) * ((ξ - x) * ∏ ζ ∈ M', (ζ - x)) :=
                mul_pos h1 (mul_pos h2 h3)
            _ = σ x₀ * σ x * ((ξ - x) * ∏ ζ ∈ M', (ζ - x)) := by ring
        · -- x ∈ A' : recurse across the sign change
          obtain ⟨hxA, hxξ⟩ := mem_filter.mp h
          have h1 : 0 < σ b * σ x * ∏ ζ ∈ M', (ζ - x) := hsgn' x h
          have h2 : ξ - x < 0 := by linarith
          have h3 : 0 < (σ x₀ * σ b) * (ξ - x) := mul_pos_of_neg_of_neg hbσ h2
          have h4 : 0 < ((σ x₀ * σ b) * (ξ - x)) * (σ b * σ x * ∏ ζ ∈ M', (ζ - x)) :=
            mul_pos h3 h1
          have h5 : σ b ≠ 0 := hσ b hbA
          by_contra hG
          push Not at hG
          nlinarith [h4, hG, sq_nonneg (σ b)]
      · -- chain membership
        intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · simpa using haA
        · have h1 : i - 1 ≤ M'.card := by omega
          have h2 := hwmem' (i - 1) h1
          simp only [Nat.pos_iff_ne_zero.mp hi0]
          exact mem_of_mem_filter _ h2
      · -- chain strictly increasing
        intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · simp only [ite_eq_right (by omega : (0 : ℕ) + 1 ≠ 0)]
          have h1 := hwmem' 0 (Nat.zero_le _)
          have h2 := (mem_filter.mp h1).2
          simpa using lt_trans haξ h2
        · have hne : i ≠ 0 := Nat.pos_iff_ne_zero.mp hi0
          have hne1 : i + 1 ≠ 0 := by omega
          simp only [ite_eq_right hne, ite_eq_right hne1]
          have h1 : i - 1 < M'.card := by omega
          have h2 := hwmono' (i - 1) h1
          rwa [show i - 1 + 1 = i + 1 - 1 from by omega] at h2
      · -- chain alternating
        intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · simp only [ite_eq_right (by omega : (0 : ℕ) + 1 ≠ 0)]
          norm_num
          have h1 : 0 < σ x₀ * σ a := hbfirst a haA hab
          have h2 : 0 < σ b * σ (w' 0) := hw0'
          have h3 : 0 < (σ x₀ * σ a) * (σ b * σ (w' 0)) := mul_pos h1 h2
          by_contra hG
          push Not at hG
          nlinarith [h3, hbσ, hG]
        · have hne : i ≠ 0 := Nat.pos_iff_ne_zero.mp hi0
          have hne1 : i + 1 ≠ 0 := by omega
          simp only [ite_eq_right hne, ite_eq_right hne1]
          have h1 : i - 1 < M'.card := by omega
          have h2 := hwalt' (i - 1) h1
          rwa [show i - 1 + 1 = i + 1 - 1 from by omega] at h2
      · -- chain starts with the base sign
        simp only
        exact hbfirst a haA hab
    · -- no sign change: constant sign polynomial, singleton chain
      refine ⟨∅, fun _ => A.min' hA, by simp, ?_, ?_, by simp, by simp, ?_⟩
      · intro x hx
        rw [Finset.prod_empty, mul_one]
        rcases le_or_gt (σ (A.min' hA) * σ x) 0 with h | h
        · exfalso
          have h1 : σ (A.min' hA) * σ x < 0 :=
            lt_of_le_of_ne h (mul_ne_zero (hσ _ (Finset.min'_mem _ hA)) (hσ x hx))
          exact hB ⟨x, mem_filter.mpr ⟨hx, h1⟩⟩
        · exact h
      · intro i _
        exact Finset.min'_mem _ hA
      · exact mul_self_pos.mpr (hσ _ (Finset.min'_mem _ hA))

/-- Either a long alternating chain, or a sign-matching polynomial of the
corresponding degree. -/
lemma exists_signPoly (σ : ℝ → ℝ) (A : Finset ℝ) (hA : A.Nonempty)
    (hσ : ∀ x ∈ A, σ x ≠ 0) :
    ∃ (m : ℕ) (h : ℝ[X]) (w : ℕ → ℝ),
      h.natDegree ≤ m ∧ (∀ x ∈ A, 0 < σ x * h.eval x) ∧
      (∀ i, i ≤ m → w i ∈ A) ∧ (∀ i, i < m → w i < w (i + 1)) ∧
      (∀ i, i < m → σ (w i) * σ (w (i + 1)) < 0) := by
  obtain ⟨M, w, hlb, hsgn, hwmem, hwmono, hwalt, hw0⟩ := exists_separators σ A hA hσ
  have hfac : ∀ ζ : ℝ, (C ζ - X : ℝ[X]) ≠ 0 := by
    intro ζ h0
    have h1 := congrArg (Polynomial.eval (ζ + 1)) h0
    simp at h1
  have hfacdeg : ∀ ζ : ℝ, (C ζ - X : ℝ[X]).natDegree = 1 := by
    intro ζ
    rw [show (C ζ - X : ℝ[X]) = -(X - C ζ) from by ring, Polynomial.natDegree_neg,
      Polynomial.natDegree_X_sub_C]
  refine ⟨M.card, C (σ (A.min' hA)) * ∏ ζ ∈ M, (C ζ - X), w, ?_, ?_, hwmem, hwmono, hwalt⟩
  · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_prod _ _ fun ζ _ => hfac ζ,
      Finset.sum_congr rfl fun ζ _ => hfacdeg ζ, Finset.sum_const, smul_eq_mul, mul_one]
  · intro x hx
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have h1 := hsgn x hx
    have h2 : ∀ ζ ∈ M, (C ζ - X : ℝ[X]).eval x = ζ - x := fun ζ _ => by simp
    rw [Finset.prod_congr rfl h2]
    nlinarith [h1]

/-- **The perturbation step**: if `h` matches the sign of the error of `q` at
every point of maximal deviation, then `q + t·h` is strictly better for small
`t > 0`. -/
lemma exists_better_of_signPoly (X : Finset ℝ) (hX : X.Nonempty) (f : ℝ → ℝ)
    (q h : ℝ[X]) (hE : 0 < X.sup' hX fun x => |f x - q.eval x|)
    (hsign : ∀ x ∈ X, |f x - q.eval x| = (X.sup' hX fun x => |f x - q.eval x|) →
      0 < (f x - q.eval x) * h.eval x) :
    ∃ t : ℝ, 0 < t ∧
      (X.sup' hX fun x => |f x - (q + Polynomial.C t * h).eval x|)
        < X.sup' hX fun x => |f x - q.eval x| := by
  classical
  set E := X.sup' hX fun x => |f x - q.eval x| with hEdef
  set Ext := X.filter fun x => |f x - q.eval x| = E with hExtdef
  have hExtne : Ext.Nonempty := by
    obtain ⟨x₀, hx₀, hx₀E⟩ := Finset.exists_mem_eq_sup' hX fun x => |f x - q.eval x|
    exact ⟨x₀, mem_filter.mpr ⟨hx₀, hx₀E.symm⟩⟩
  have hrh : ∀ x ∈ Ext, 0 < (f x - q.eval x) * h.eval x := fun x hx =>
    hsign x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have hh0 : ∀ x ∈ Ext, h.eval x ≠ 0 := by
    intro x hx h0
    have h1 := hrh x hx
    rw [h0, mul_zero] at h1
    exact lt_irrefl 0 h1
  set t₀ := Ext.inf' hExtne fun x => ((f x - q.eval x) * h.eval x) / (h.eval x) ^ 2
    with ht₀def
  have ht₀pos : 0 < t₀ := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    exact div_pos (hrh x hx)
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (hh0 x hx))))
  -- the extremal-point estimate, for any 0 < t ≤ t₀
  have hExtCase : ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ x ∈ Ext,
      |f x - q.eval x - t * h.eval x| < E := by
    intro t ht htle x hx
    have hxE : |f x - q.eval x| = E := (mem_filter.mp hx).2
    have hprod := hrh x hx
    have hne := hh0 x hx
    have ht₀x : t₀ ≤ ((f x - q.eval x) * h.eval x) / (h.eval x) ^ 2 :=
      Finset.inf'_le _ hx
    rcases lt_trichotomy (f x - q.eval x) 0 with hr | hr | hr
    · -- r < 0 hence h < 0; then 0 ≥ r − t·h > r = −E
      have hrE : f x - q.eval x = -E := by
        rw [abs_of_neg hr] at hxE
        linarith
      have hhx : h.eval x < 0 := by
        rcases lt_trichotomy (h.eval x) 0 with h' | h' | h'
        · exact h'
        · rw [h', mul_zero] at hprod; exact absurd hprod (lt_irrefl 0)
        · nlinarith
      have halg : ((f x - q.eval x) * h.eval x) / (h.eval x) ^ 2 * (-h.eval x)
          = -(f x - q.eval x) := by
        field_simp
      have h1 : t * (-h.eval x) ≤ t₀ * (-h.eval x) :=
        mul_le_mul_of_nonneg_right htle (by linarith)
      have h2 : t₀ * (-h.eval x)
          ≤ ((f x - q.eval x) * h.eval x) / (h.eval x) ^ 2 * (-h.eval x) :=
        mul_le_mul_of_nonneg_right ht₀x (by linarith)
      rw [halg] at h2
      rw [abs_lt]
      constructor
      · have h3 : 0 < t * (-h.eval x) := mul_pos ht (by linarith)
        linarith [hrE]
      · -- r − t·h = r + t·(−h) ≤ r + (−r) = 0 < E
        have h4 : f x - q.eval x - t * h.eval x
            = (f x - q.eval x) + t * (-h.eval x) := by ring
        rw [h4]
        linarith
    · rw [hr, abs_zero] at hxE
      linarith
    · -- r > 0 hence h > 0; then E = r > r − t·h ≥ 0
      have hrE : f x - q.eval x = E := by
        rw [abs_of_pos hr] at hxE
        exact hxE
      have hhx : 0 < h.eval x := by
        rcases lt_trichotomy (h.eval x) 0 with h' | h' | h'
        · nlinarith
        · rw [h', mul_zero] at hprod; exact absurd hprod (lt_irrefl 0)
        · exact h'
      have halg : ((f x - q.eval x) * h.eval x) / (h.eval x) ^ 2 * h.eval x
          = f x - q.eval x := by
        field_simp
      have h1 : t * h.eval x ≤ t₀ * h.eval x :=
        mul_le_mul_of_nonneg_right htle (by linarith)
      have h2 : t₀ * h.eval x
          ≤ ((f x - q.eval x) * h.eval x) / (h.eval x) ^ 2 * h.eval x :=
        mul_le_mul_of_nonneg_right ht₀x (by linarith)
      rw [halg] at h2
      rw [abs_lt]
      constructor
      · linarith
      · have h3 : 0 < t * h.eval x := mul_pos ht hhx
        linarith [hrE]
  have hgoal : ∀ t : ℝ, 0 < t →
      (∀ x ∈ X, |f x - q.eval x - t * h.eval x| < E) →
      (X.sup' hX fun x => |f x - (q + Polynomial.C t * h).eval x|) < E := by
    intro t ht hall
    rw [Finset.sup'_lt_iff]
    intro x hx
    have h1 : f x - (q + Polynomial.C t * h).eval x
        = f x - q.eval x - t * h.eval x := by
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      ring
    rw [h1]
    exact hall x hx
  by_cases hN : (X.filter fun x => |f x - q.eval x| ≠ E).Nonempty
  · -- there are non-extremal points
    set E' := (X.filter fun x => |f x - q.eval x| ≠ E).sup' hN
      fun x => |f x - q.eval x| with hE'def
    have hE'lt : E' < E := by
      rw [Finset.sup'_lt_iff]
      intro x hx
      obtain ⟨hxX, hxne⟩ := mem_filter.mp hx
      exact lt_of_le_of_ne (Finset.le_sup' (fun x => |f x - q.eval x|) hxX) hxne
    set H := (X.sup' hX fun x => |h.eval x|) + 1 with hHdef
    have hH1 : ∀ x ∈ X, |h.eval x| ≤ H - 1 := by
      intro x hx
      have := Finset.le_sup' (fun x => |h.eval x|) hx
      linarith
    have hH0 : 0 < H := by
      obtain ⟨x₀, hx₀⟩ := hX
      have h1 := le_trans (abs_nonneg (h.eval x₀)) (hH1 x₀ hx₀)
      linarith
    refine ⟨min t₀ ((E - E') / H), lt_min ht₀pos (div_pos (by linarith) hH0), ?_⟩
    refine hgoal _ (lt_min ht₀pos (div_pos (by linarith) hH0)) ?_
    intro x hx
    by_cases hxE : |f x - q.eval x| = E
    · exact hExtCase _ (lt_min ht₀pos (div_pos (by linarith) hH0)) (min_le_left _ _)
        x (mem_filter.mpr ⟨hx, hxE⟩)
    · have h1 : |f x - q.eval x| ≤ E' :=
        Finset.le_sup' (fun x => |f x - q.eval x|) (mem_filter.mpr ⟨hx, hxE⟩)
      have h2 : |min t₀ ((E - E') / H) * h.eval x| < E - E' := by
        rw [abs_mul]
        have h3 : |min t₀ ((E - E') / H)| = min t₀ ((E - E') / H) :=
          abs_of_pos (lt_min ht₀pos (div_pos (by linarith) hH0))
        rw [h3]
        calc min t₀ ((E - E') / H) * |h.eval x|
            ≤ (E - E') / H * |h.eval x| :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
          _ ≤ (E - E') / H * (H - 1) :=
              mul_le_mul_of_nonneg_left (hH1 x hx)
                (le_of_lt (div_pos (by linarith) hH0))
          _ < E - E' := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ hH0]
              nlinarith
      obtain ⟨h1a, h1b⟩ := abs_le.mp h1
      obtain ⟨h2a, h2b⟩ := abs_lt.mp h2
      rw [abs_lt]
      constructor <;> linarith
  · -- every point is extremal
    refine ⟨t₀, ht₀pos, hgoal _ ht₀pos ?_⟩
    intro x hx
    have hxE : |f x - q.eval x| = E := by
      by_contra hne
      exact hN ⟨x, mem_filter.mpr ⟨hx, hne⟩⟩
    exact hExtCase t₀ ht₀pos (le_refl _) x (mem_filter.mpr ⟨hx, hxE⟩)

/-- **Necessity** (`thm:alternation`, ⇒): a best degree-`d` approximation with
positive error equioscillates: its error attains the maximum at `d+2`
increasing points of `X` with alternating signs. -/
theorem exists_alternation_of_best (X : Finset ℝ) (hX : X.Nonempty) (f : ℝ → ℝ) (d : ℕ)
    (q : ℝ[X]) (hq : q.natDegree ≤ d)
    (hbest : ∀ p : ℝ[X], p.natDegree ≤ d →
      (X.sup' hX fun x => |f x - q.eval x|) ≤ X.sup' hX fun x => |f x - p.eval x|)
    (hE : 0 < X.sup' hX fun x => |f x - q.eval x|) :
    ∃ w : ℕ → ℝ,
      (∀ i, i ≤ d + 1 → w i ∈ X) ∧
      (∀ i, i < d + 1 → w i < w (i + 1)) ∧
      (∀ i, i ≤ d + 1 →
        |f (w i) - q.eval (w i)| = X.sup' hX fun x => |f x - q.eval x|) ∧
      (∀ i, i < d + 1 →
        (f (w i) - q.eval (w i)) * (f (w (i + 1)) - q.eval (w (i + 1))) < 0) := by
  classical
  set E := X.sup' hX fun x => |f x - q.eval x| with hEdef
  set Ext := X.filter fun x => |f x - q.eval x| = E with hExtdef
  have hExtne : Ext.Nonempty := by
    obtain ⟨x₀, hx₀, hx₀E⟩ := Finset.exists_mem_eq_sup' hX fun x => |f x - q.eval x|
    exact ⟨x₀, mem_filter.mpr ⟨hx₀, hx₀E.symm⟩⟩
  have hσ : ∀ x ∈ Ext, f x - q.eval x ≠ 0 := by
    intro x hx h0
    have h1 := (mem_filter.mp hx).2
    rw [h0, abs_zero] at h1
    linarith
  obtain ⟨m, h, w, hdeg, hsgn, hwmem, hwmono, hwalt⟩ :=
    exists_signPoly (fun x => f x - q.eval x) Ext hExtne hσ
  by_cases hm : d + 1 ≤ m
  · -- long chain: the first d+2 points witness the alternation
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact (mem_filter.mp (hwmem i (le_trans hi hm))).1
    · intro i hi
      exact hwmono i (lt_of_lt_of_le hi hm)
    · intro i hi
      exact (mem_filter.mp (hwmem i (le_trans hi hm))).2
    · intro i hi
      exact hwalt i (lt_of_lt_of_le hi hm)
  · -- short chain: perturb and contradict optimality
    exfalso
    push Not at hm
    obtain ⟨t, ht0, htlt⟩ := exists_better_of_signPoly X hX f q h hE
      (fun x hxX hxE => hsgn x (mem_filter.mpr ⟨hxX, hxE⟩))
    have hple : (q + Polynomial.C t * h).natDegree ≤ d :=
      le_trans (Polynomial.natDegree_add_le _ _)
        (max_le hq (le_trans (Polynomial.natDegree_C_mul_le _ _)
          (le_trans hdeg (by omega))))
    exact absurd (hbest _ hple) (not_le.mpr htlt)

/-- **The discrete alternation theorem** (`thm:alternation`): a polynomial of
degree ≤ `d` with positive error is a best approximation of `f` on `X` if and
only if its error attains its maximum at `d+2` increasing points of `X` with
alternating signs. -/
theorem best_iff_alternation (X : Finset ℝ) (hX : X.Nonempty) (f : ℝ → ℝ) (d : ℕ)
    (q : ℝ[X]) (hq : q.natDegree ≤ d)
    (hE : 0 < X.sup' hX fun x => |f x - q.eval x|) :
    (∀ p : ℝ[X], p.natDegree ≤ d →
        (X.sup' hX fun x => |f x - q.eval x|) ≤ X.sup' hX fun x => |f x - p.eval x|)
      ↔ ∃ w : ℕ → ℝ,
          (∀ i, i ≤ d + 1 → w i ∈ X) ∧
          (∀ i, i < d + 1 → w i < w (i + 1)) ∧
          (∀ i, i ≤ d + 1 →
            |f (w i) - q.eval (w i)| = X.sup' hX fun x => |f x - q.eval x|) ∧
          (∀ i, i < d + 1 →
            (f (w i) - q.eval (w i)) * (f (w (i + 1)) - q.eval (w (i + 1))) < 0) := by
  constructor
  · intro hbest
    exact exists_alternation_of_best X hX f d q hq hbest hE
  · rintro ⟨w, hwX, hwmono, hwmax, hwalt⟩ p hp
    exact le_of_alternation X hX f d q hq w hwX hwmono hwmax hwalt p hp

/-- **Uniqueness of the best approximation** (`thm:alternation`, uniqueness):
if `|X| ≥ d+2`, two best degree-`d` approximations coincide. -/
theorem best_approx_unique (X : Finset ℝ) (hX : X.Nonempty) (f : ℝ → ℝ) (d : ℕ)
    (hcard : d + 2 ≤ X.card) (q₁ q₂ : ℝ[X]) (h₁ : q₁.natDegree ≤ d) (h₂ : q₂.natDegree ≤ d)
    (hbest₁ : ∀ p : ℝ[X], p.natDegree ≤ d →
      (X.sup' hX fun x => |f x - q₁.eval x|) ≤ X.sup' hX fun x => |f x - p.eval x|)
    (hbest₂ : ∀ p : ℝ[X], p.natDegree ≤ d →
      (X.sup' hX fun x => |f x - q₂.eval x|) ≤ X.sup' hX fun x => |f x - p.eval x|) :
    q₁ = q₂ := by
  classical
  set E := X.sup' hX fun x => |f x - q₁.eval x| with hEdef
  have hE₂ : (X.sup' hX fun x => |f x - q₂.eval x|) = E :=
    le_antisymm (hbest₂ q₁ h₁) (hbest₁ q₂ h₂)
  have hE0 : 0 ≤ E := by
    obtain ⟨x₀, hx₀⟩ := hX
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun x => |f x - q₁.eval x|) hx₀)
  have hpt₁ : ∀ x ∈ X, |f x - q₁.eval x| ≤ E := fun x hx =>
    Finset.le_sup' (fun x => |f x - q₁.eval x|) hx
  have hpt₂ : ∀ x ∈ X, |f x - q₂.eval x| ≤ E := fun x hx => by
    rw [← hE₂]
    exact Finset.le_sup' (fun x => |f x - q₂.eval x|) hx
  rcases eq_or_lt_of_le hE0 with hE0' | hE0'
  · -- zero error: both interpolate f on X
    have hz : ∀ x ∈ X, (q₁ - q₂).eval x = 0 := by
      intro x hx
      have h1 := hpt₁ x hx
      have h2 := hpt₂ x hx
      rw [← hE0'] at h1 h2
      have h3 : f x - q₁.eval x = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
      have h4 : f x - q₂.eval x = 0 := abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))
      rw [Polynomial.eval_sub]
      linarith
    have h5 : q₁ - q₂ = 0 :=
      eq_zero_of_forall_eval_zero _ X
        (lt_of_le_of_lt (le_trans (Polynomial.natDegree_sub_le q₁ q₂) (max_le h₁ h₂))
          (by omega)) hz
    exact sub_eq_zero.mp h5
  · -- positive error: the midpoint is best, apply necessity
    set qm := Polynomial.C (1/2 : ℝ) * (q₁ + q₂) with hqm
    have hqmdeg : qm.natDegree ≤ d :=
      le_trans (Polynomial.natDegree_C_mul_le _ _)
        (le_trans (Polynomial.natDegree_add_le _ _) (max_le h₁ h₂))
    have hqmeval : ∀ x : ℝ, qm.eval x = (q₁.eval x + q₂.eval x) / 2 := by
      intro x
      rw [hqm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add]
      ring
    have hqmle : (X.sup' hX fun x => |f x - qm.eval x|) ≤ E := by
      rw [Finset.sup'_le_iff]
      intro x hx
      rw [hqmeval]
      have h1 := hpt₁ x hx
      have h2 := hpt₂ x hx
      obtain ⟨h1a, h1b⟩ := abs_le.mp h1
      obtain ⟨h2a, h2b⟩ := abs_le.mp h2
      rw [abs_le]
      constructor <;> linarith
    have hqmbest : ∀ p : ℝ[X], p.natDegree ≤ d →
        (X.sup' hX fun x => |f x - qm.eval x|) ≤ X.sup' hX fun x => |f x - p.eval x| :=
      fun p hp => le_trans hqmle (hbest₁ p hp)
    have hqmE : (X.sup' hX fun x => |f x - qm.eval x|) = E :=
      le_antisymm hqmle (hbest₁ qm hqmdeg)
    have hqmpos : 0 < X.sup' hX fun x => |f x - qm.eval x| := by
      rw [hqmE]
      exact hE0'
    obtain ⟨w, hwX, hwmono, hwmax, hwalt⟩ :=
      exists_alternation_of_best X hX f d qm hqmdeg hqmbest hqmpos
    -- at the alternation points both errors are extreme with the same sign,
    -- so q₁ and q₂ agree there
    have hagree : ∀ i, i ≤ d + 1 → (q₁ - q₂).eval (w i) = 0 := by
      intro i hi
      have h1 := hwmax i hi
      rw [hqmE] at h1
      have h2 := hpt₁ (w i) (hwX i hi)
      have h3 := hpt₂ (w i) (hwX i hi)
      obtain ⟨h2a, h2b⟩ := abs_le.mp h2
      obtain ⟨h3a, h3b⟩ := abs_le.mp h3
      have h4 : f (w i) - qm.eval (w i)
          = ((f (w i) - q₁.eval (w i)) + (f (w i) - q₂.eval (w i))) / 2 := by
        rw [hqmeval]
        ring
      rcases abs_eq hE0 |>.mp h1 with h5 | h5
      · rw [h4] at h5
        rw [Polynomial.eval_sub]
        linarith
      · rw [h4] at h5
        rw [Polynomial.eval_sub]
        linarith
  -- the d+2 agreement points force equality
    have hwinj : Set.InjOn w ↑(range (d + 2)) := by
      intro i hi j hj hij
      simp only [coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (ne_of_lt (chain_lt hwmono h (by omega)))
      · exact hne h
      · exact absurd hij.symm (ne_of_lt (chain_lt hwmono h (by omega)))
    have h5 : q₁ - q₂ = 0 := by
      refine eq_zero_of_forall_eval_zero _ ((range (d + 2)).image w) ?_ ?_
      · rw [Finset.card_image_of_injOn hwinj, card_range]
        exact lt_of_le_of_lt (le_trans (Polynomial.natDegree_sub_le q₁ q₂)
          (max_le h₁ h₂)) (by omega)
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact hagree i (by have := mem_range.mp hi; omega)
    exact sub_eq_zero.mp h5

end CommunicationComplexity.ApproxDegree
