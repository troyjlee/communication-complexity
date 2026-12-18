import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Best ℓ∞ polynomial approximation on a finite set: existence and sufficiency

Discrete Chebyshev theory, part 1 (see `thm:alternation` of [Lee]):

* `eq_zero_of_forall_eval_zero` — a polynomial with more distinct roots than
  its degree vanishes;
* `no_strict_alternation` — a polynomial of degree ≤ `m` cannot strictly
  alternate in sign at `m+2` increasing points (roots via the intermediate
  value theorem);
* `exists_best_approx` — a best degree-`d` approximation of `f` on a finite
  `X ⊆ ℝ` with `|X| ≥ d+1` exists (parametrize degree-`d` polynomials by
  their values at `d+1` nodes; the sup-error is continuous and coercive on
  `ℝ^{d+1}`, and a coercive continuous function attains its minimum);
* `le_of_alternation` — the sufficiency direction: if the error of `q`
  attains its maximum at `d+2` points with alternating signs, then `q` is a
  best approximation.

Ported from the approximate-degree library `approx-degree-or` (version 0.1.0,
file `ApproxDegOr/Univariate/BestApprox.lean`), for the dual witness of `ApproxDegree/CubeReduction.lean`.
Labels such as `thm:sharp` refer to the manuscript accompanying `approx-degree-or`.

**Changes from the source.** The namespace is `CommunicationComplexity.ApproxDegree` (was
`ApproxDegOr`); the option `linter.style.header` is no longer set.  `import Mathlib` is replaced by the
specific modules used.  Mechanical updates for the pinned Mathlib: the deprecated `dif_pos` and
`continuous_finset_sum` are `dite_eq_left` and `continuous_finsetSum`.  The statements and
proofs are otherwise unchanged.
-/

namespace CommunicationComplexity.ApproxDegree

open Polynomial Finset

/-- Chain a strictly increasing adjacent condition. -/
lemma chain_lt {w : ℕ → ℝ} {m : ℕ} (h : ∀ i, i < m → w i < w (i + 1)) :
    ∀ {i j : ℕ}, i < j → j ≤ m → w i < w j := by
  intro i j
  induction j with
  | zero => intro hij _; omega
  | succ k ih =>
    intro hij hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h' | h'
    · exact lt_trans (ih h' (by omega)) (h k (by omega))
    · subst h'
      exact h i (by omega)

lemma chain_le {w : ℕ → ℝ} {m : ℕ} (h : ∀ i, i < m → w i < w (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : w i ≤ w j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | h'
  · exact le_refl _
  · exact le_of_lt (chain_lt h h' hj)

/-- A polynomial with more distinct roots than its degree is zero. -/
lemma eq_zero_of_forall_eval_zero (g : ℝ[X]) (S : Finset ℝ) (hdeg : g.natDegree < S.card)
    (hz : ∀ x ∈ S, g.eval x = 0) : g = 0 := by
  by_contra hg
  have h1 : S ⊆ g.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr (Polynomial.mem_roots'.mpr ⟨hg, hz x hx⟩)
  have h2 := Finset.card_le_card h1
  have h3 := Multiset.toFinset_card_le g.roots
  have h4 := Polynomial.card_roots' g
  omega

/-- **No strict alternation**: a polynomial of degree ≤ `m` cannot alternate
in sign at `m+2` increasing points. -/
lemma no_strict_alternation {g : ℝ[X]} {m : ℕ} (hdeg : g.natDegree ≤ m)
    {w : ℕ → ℝ} (hmono : ∀ i, i < m + 1 → w i < w (i + 1))
    (halt : ∀ i, i < m + 1 → g.eval (w i) * g.eval (w (i + 1)) < 0) : False := by
  classical
  -- a root strictly between each consecutive pair
  have hroots : ∀ i, i < m + 1 → ∃ ξ, ξ ∈ Set.Ioo (w i) (w (i + 1)) ∧ g.eval ξ = 0 := by
    intro i hi
    have hle : w i ≤ w (i + 1) := le_of_lt (hmono i hi)
    have hcont : ContinuousOn (fun x => g.eval x) (Set.Icc (w i) (w (i + 1))) :=
      (Polynomial.continuous g).continuousOn
    rcases mul_neg_iff.mp (halt i hi) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Ioo' hle hcont (⟨h2, h1⟩ :
        (0 : ℝ) ∈ Set.Ioo (g.eval (w (i + 1))) (g.eval (w i)))
      exact ⟨ξ, hξ, hξ0⟩
    · obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Ioo hle hcont (⟨h1, h2⟩ :
        (0 : ℝ) ∈ Set.Ioo (g.eval (w i)) (g.eval (w (i + 1))))
      exact ⟨ξ, hξ, hξ0⟩
  have hroots' : ∃ ξ : ℕ → ℝ, ∀ i, i < m + 1 →
      ξ i ∈ Set.Ioo (w i) (w (i + 1)) ∧ g.eval (ξ i) = 0 := by
    choose ξ h1 h2 using hroots
    exact ⟨fun i => if h : i < m + 1 then ξ i h else 0,
      fun i hi => by simp only [dite_eq_left hi]; exact ⟨h1 i hi, h2 i hi⟩⟩
  obtain ⟨ξ, hξ⟩ := hroots'
  have hinj : Set.InjOn ξ ↑(range (m + 1)) := by
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    have key : ∀ {i' j' : ℕ}, i' < j' → j' < m + 1 → ξ i' < ξ j' := by
      intro i' j' hij' hj'
      have h1 : ξ i' < w (i' + 1) := (hξ i' (by omega)).1.2
      have h2 : w (i' + 1) ≤ w j' := chain_le hmono (by omega) (by omega)
      have h3 : w j' < ξ j' := (hξ j' hj').1.1
      linarith
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (ne_of_lt (key h hj))
    · exact hne h
    · exact absurd hij.symm (ne_of_lt (key h hi))
  have hg : g ≠ 0 := by
    intro h
    have := halt 0 (by omega)
    rw [h] at this
    simp at this
  refine hg (eq_zero_of_forall_eval_zero g ((range (m + 1)).image ξ) ?_ ?_)
  · rw [Finset.card_image_of_injOn hinj, card_range]
    omega
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (hξ i (mem_range.mp hi)).2

/-- Continuity of a finite sup of continuous functions. -/
lemma continuous_finset_sup'_apply {ι E : Type*} [TopologicalSpace E] {s : Finset ι}
    (hs : s.Nonempty) {g : ι → E → ℝ} (hg : ∀ i, Continuous (g i)) :
    Continuous fun e => s.sup' hs fun i => g i e := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a
  | cons a s h hs ih =>
    simp only [Finset.sup'_cons hs]
    exact (hg a).sup ih

/-- **Existence of a best approximation.**  On a finite `X ⊆ ℝ` with
`|X| ≥ d+1`, some polynomial of degree ≤ `d` minimizes the sup-error to `f`. -/
theorem exists_best_approx (X : Finset ℝ) (hX : X.Nonempty) (f : ℝ → ℝ) (d : ℕ)
    (hcard : d + 1 ≤ X.card) :
    ∃ q : ℝ[X], q.natDegree ≤ d ∧ ∀ p : ℝ[X], p.natDegree ≤ d →
      (X.sup' hX fun x => |f x - q.eval x|) ≤ X.sup' hX fun x => |f x - p.eval x| := by
  classical
  obtain ⟨t, htX, htcard⟩ := Finset.exists_subset_card_eq hcard
  set v : Fin (d + 1) → ℝ := fun i => (t.orderIsoOfFin htcard i : ℝ) with hv
  have hvX : ∀ i, v i ∈ X := fun i => htX (t.orderIsoOfFin htcard i).2
  have hvinj : Function.Injective v := fun i j hij =>
    (t.orderIsoOfFin htcard).injective (Subtype.ext hij)
  have hvInj : Set.InjOn v ↑(univ : Finset (Fin (d + 1))) := fun i _ j _ h => hvinj h
  set Φ : (Fin (d + 1) → ℝ) → ℝ := fun c =>
    X.sup' hX fun x => |f x - ∑ i, c i * (Lagrange.basis univ v i).eval x| with hΦ
  have hcont : Continuous Φ := by
    apply continuous_finset_sup'_apply hX
    intro x
    have h1 : Continuous fun c : Fin (d + 1) → ℝ =>
        ∑ i, c i * (Lagrange.basis univ v i).eval x :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
    exact (continuous_const.sub h1).abs
  have hnode : ∀ (c : Fin (d + 1) → ℝ) (j : Fin (d + 1)),
      ∑ i, c i * (Lagrange.basis univ v i).eval (v j) = c j := by
    intro c j
    rw [Finset.sum_eq_single j]
    · rw [Lagrange.eval_basis_self hvInj (mem_univ j), mul_one]
    · intro i _ hij
      rw [Lagrange.eval_basis_of_ne hij (mem_univ j), mul_zero]
    · intro hj
      exact absurd (mem_univ j) hj
  set F := X.sup' hX fun x => |f x| with hF
  have hΦ0 : ∀ c, 0 ≤ Φ c := by
    intro c
    obtain ⟨x₀, hx₀⟩ := hX
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun x => |f x - ∑ i, c i * (Lagrange.basis univ v i).eval x|) hx₀)
  have hcoer : ∀ c : Fin (d + 1) → ℝ, ‖c‖ - F ≤ Φ c := by
    intro c
    have h1 : ‖c‖ ≤ Φ c + F := by
      rw [pi_norm_le_iff_of_nonneg]
      · intro j
        have h2 : |f (v j) - c j| ≤ Φ c := by
          have h3 := Finset.le_sup'
            (f := fun x => |f x - ∑ i, c i * (Lagrange.basis univ v i).eval x|) (hvX j)
          rw [hnode c j] at h3
          exact h3
        have h4 : |f (v j)| ≤ F := Finset.le_sup' (fun x => |f x|) (hvX j)
        obtain ⟨h2a, h2b⟩ := abs_le.mp h2
        obtain ⟨h4a, h4b⟩ := abs_le.mp h4
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      · have h5 : 0 ≤ F := by
          obtain ⟨x₀, hx₀⟩ := hX
          exact le_trans (abs_nonneg _) (Finset.le_sup' (fun x => |f x|) hx₀)
        linarith [hΦ0 c]
    linarith
  have htend : Filter.Tendsto Φ (Filter.cocompact _) Filter.atTop := by
    have h1 : Filter.Tendsto (fun c : Fin (d + 1) → ℝ => ‖c‖ + -F)
        (Filter.cocompact _) Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ (-F) tendsto_norm_cocompact_atTop
    exact Filter.tendsto_atTop_mono (fun c => by have := hcoer c; linarith) h1
  obtain ⟨c₀, hc₀⟩ := hcont.exists_forall_le htend
  have hqeval : ∀ (c : Fin (d + 1) → ℝ) (x : ℝ),
      (Lagrange.interpolate univ v c).eval x
        = ∑ i, c i * (Lagrange.basis univ v i).eval x := by
    intro c x
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    exact sum_congr rfl fun i _ => by rw [Polynomial.eval_mul, Polynomial.eval_C]
  refine ⟨Lagrange.interpolate univ v c₀, ?_, ?_⟩
  · have h1 := Lagrange.degree_interpolate_lt c₀ hvInj
    rw [card_univ, Fintype.card_fin] at h1
    rw [Polynomial.natDegree_le_iff_degree_le]
    rcases eq_or_ne (Lagrange.interpolate univ v c₀) 0 with h | h
    · rw [h]
      simp
    · rw [Polynomial.degree_eq_natDegree h] at h1 ⊢
      have h2 : (Lagrange.interpolate univ v c₀).natDegree < d + 1 := by
        exact_mod_cast h1
      exact_mod_cast Nat.lt_succ_iff.mp h2
  · intro p hp
    have hdlt : p.degree < ((univ : Finset (Fin (d + 1))).card : ℕ) := by
      rw [card_univ, Fintype.card_fin]
      calc p.degree ≤ (p.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
        _ < ((d + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.lt_succ_of_le hp
    have hrep : ∀ x : ℝ, p.eval x = ∑ i, p.eval (v i) * (Lagrange.basis univ v i).eval x := by
      intro x
      conv_lhs => rw [Lagrange.eq_interpolate hvInj hdlt]
      exact hqeval _ x
    calc (X.sup' hX fun x => |f x - (Lagrange.interpolate univ v c₀).eval x|)
        = Φ c₀ := Finset.sup'_congr hX rfl fun x _ => by rw [hqeval c₀ x]
      _ ≤ Φ fun i => p.eval (v i) := hc₀ _
      _ = X.sup' hX fun x => |f x - p.eval x| :=
          Finset.sup'_congr hX rfl fun x _ => by rw [← hrep x]

/-- **Sufficiency** (`thm:alternation`, ⇐): if the error of `q` attains its
maximum at `d+2` increasing points of `X` with alternating signs, then `q` is
a best degree-`d` approximation of `f` on `X`. -/
theorem le_of_alternation (X : Finset ℝ) (hX : X.Nonempty) (f : ℝ → ℝ) (d : ℕ)
    (q : ℝ[X]) (hq : q.natDegree ≤ d) (w : ℕ → ℝ)
    (hwX : ∀ i, i ≤ d + 1 → w i ∈ X)
    (hwmono : ∀ i, i < d + 1 → w i < w (i + 1))
    (hwmax : ∀ i, i ≤ d + 1 →
      |f (w i) - q.eval (w i)| = X.sup' hX fun x => |f x - q.eval x|)
    (hwalt : ∀ i, i < d + 1 →
      (f (w i) - q.eval (w i)) * (f (w (i + 1)) - q.eval (w (i + 1))) < 0)
    (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    (X.sup' hX fun x => |f x - q.eval x|) ≤ X.sup' hX fun x => |f x - p.eval x| := by
  by_contra hcon
  push Not at hcon
  set E := X.sup' hX fun x => |f x - q.eval x| with hE
  have hg : ∀ i, i ≤ d + 1 →
      (q - p).eval (w i) * (f (w i) - q.eval (w i)) < 0 := by
    intro i hi
    have h1 : |f (w i) - p.eval (w i)| ≤ X.sup' hX fun x => |f x - p.eval x| :=
      Finset.le_sup' (fun x => |f x - p.eval x|) (hwX i hi)
    have h2 : |f (w i) - p.eval (w i)| < E := lt_of_le_of_lt h1 hcon
    have h3 : |f (w i) - q.eval (w i)| = E := hwmax i hi
    have h4 : (q - p).eval (w i) = (f (w i) - p.eval (w i)) - (f (w i) - q.eval (w i)) := by
      rw [Polynomial.eval_sub]
      ring
    obtain ⟨h5, h6⟩ := abs_lt.mp h2
    rcases lt_trichotomy (f (w i) - q.eval (w i)) 0 with h7 | h7 | h7
    · -- r < 0, so r = −E
      have h8 : f (w i) - q.eval (w i) = -E := by
        rw [abs_of_neg h7] at h3
        linarith
      rw [h4]
      have h9 : 0 < (f (w i) - p.eval (w i)) - (f (w i) - q.eval (w i)) := by
        rw [h8]
        linarith
      exact mul_neg_of_pos_of_neg h9 h7
    · rw [h7, abs_zero] at h3
      rw [← h3] at h2
      exact absurd h2 (lt_irrefl _ ∘ lt_of_le_of_lt (abs_nonneg _))
    · -- r > 0, so r = E
      have h8 : f (w i) - q.eval (w i) = E := by
        rw [abs_of_pos h7] at h3
        exact h3
      rw [h4]
      have h9 : (f (w i) - p.eval (w i)) - (f (w i) - q.eval (w i)) < 0 := by
        rw [h8]
        linarith
      exact mul_neg_of_neg_of_pos h9 h7
  have hgalt : ∀ i, i < d + 1 →
      (q - p).eval (w i) * (q - p).eval (w (i + 1)) < 0 := by
    intro i hi
    have h1 := hg i (le_of_lt hi)
    have h2 := hg (i + 1) (by omega)
    have h3 := hwalt i hi
    by_contra h4
    push Not at h4
    nlinarith [mul_pos_of_neg_of_neg h1 h2]
  exact no_strict_alternation (le_trans (Polynomial.natDegree_sub_le q p) (max_le hq hp))
    hwmono hgalt

end CommunicationComplexity.ApproxDegree
