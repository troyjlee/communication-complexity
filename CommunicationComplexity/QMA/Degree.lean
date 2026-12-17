import CommunicationComplexity.SBP.Counting
import CommunicationComplexity.Probability.BadSteps
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Extending low-degree functions across the promise gap

We work with sums of functions of at most d coordinates. Restricting the
first bit does not raise degree. Taking a difference drops it by one.
This gives a growth bound on every missing weight and a polynomial in
the bias after averaging over independent bits.
-/

namespace CommunicationComplexity.QMA
open SBP SBP.Counting Finset Polynomial
noncomputable section

abbrev Word (m : ℕ) := Bits (Fin m)
variable {m d : ℕ}

/-- A sum of arbitrary real tests on at most d fixed positions each. -/
def Low (d : ℕ) (f : Word m → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (g : J → Word m → ℝ),
    (∀ j, ∃ S : Finset (Fin m), S.card ≤ d ∧
      ∀ u v : Word m, (∀ i ∈ S, u i = v i) → g j u = g j v) ∧
    ∀ u, f u = ∑ j, g j u

def put (b : Bool) (u : Word m) : Word (m+1) := Fin.cons (α := fun _ => Bool) b u

theorem weight_put (b : Bool) (u : Word m) :
    weight (put b u) = (if b then 1 else 0) + weight u := by
  simp only [weight, card_filter]
  rw [Fin.sum_univ_succ]
  simp [put]

theorem Low.constant {f : Word m → ℝ} (hf : Low 0 f) (x y) : f x = f y := by
  obtain ⟨J, t, g, hg, he⟩ := hf
  rw [he, he]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨S, hs, h⟩ := hg j
  exact h _ _ fun i hi => absurd (card_pos.mpr ⟨i, hi⟩) (not_lt.mpr hs)

private def rest (S : Finset (Fin (m+1))) := univ.filter fun i : Fin m => i.succ ∈ S

private theorem rest_le (S : Finset (Fin (m+1))) : (rest S).card ≤ (S.erase 0).card :=
  card_le_card_of_injOn Fin.succ
    (fun _ hi => mem_erase.mpr ⟨Fin.succ_ne_zero _, (mem_filter.mp hi).2⟩)
    (Fin.succ_injective m).injOn

private theorem put_eq {S : Finset (Fin (m+1))} {u v : Word m}
    (h : ∀ i ∈ rest S, u i = v i) (b : Bool) :
    ∀ i ∈ S, put b u i = put b v i := by
  intro i hi
  cases i using Fin.cases with
  | zero => simp [put]
  | succ j => simpa [put] using h j (mem_filter.mpr ⟨mem_univ _, hi⟩)

theorem Low.fix {f : Word (m+1) → ℝ} (hf : Low d f) (b : Bool) :
    Low d (fun u => f (put b u)) := by
  obtain ⟨J, t, g, hg, he⟩ := hf
  refine ⟨J, t, fun j u => g j (put b u), fun j => ?_, fun _ => he _⟩
  obtain ⟨S, hs, h⟩ := hg j
  exact ⟨rest S, (rest_le S).trans ((card_le_card (erase_subset _ _)).trans hs),
    fun _ _ h' => h _ _ (put_eq h' b)⟩

theorem Low.diff {f : Word (m+1) → ℝ} (hf : Low (d+1) f) :
    Low d (fun u => f (put true u) - f (put false u)) := by
  obtain ⟨J, t, g, hg, he⟩ := hf
  refine ⟨J, t, fun j u => g j (put true u) - g j (put false u), fun j => ?_,
    fun u => by simp only [he, sum_sub_distrib]⟩
  obtain ⟨S, hs, h⟩ := hg j
  by_cases hz : 0 ∈ S
  · have hc := rest_le S
    rw [card_erase_of_mem hz] at hc
    exact ⟨rest S, by omega, fun u v h' => congrArg₂ (· - ·)
      (h _ _ (put_eq h' true)) (h _ _ (put_eq h' false))⟩
  have hz' (u : Word m) : g j (put true u) = g j (put false u) := by
    apply h
    intro i hi
    cases i using Fin.cases with
    | zero => contradiction
    | succ j => simp [put]
  exact ⟨∅, by simp, fun _ _ _ => by simp only [hz', sub_self]⟩

/-- A bound on the first d+1 weight layers controls all the other layers,
regardless of signs. This is used only at weights below the yes threshold. -/
theorem Low.growth {f : Word m → ℝ} (hf : Low d f) {B : ℝ} (hb : 0 ≤ B)
    (hl : ∀ u, weight u ≤ d → |f u| ≤ B) (u : Word m) :
    |f u| ≤ 3 ^ weight u * B := by
  induction m generalizing d B with
  | zero =>
    have hz : weight u = 0 := by simp [weight]
    simpa [hz] using hl u (by omega)
  | succ m ih =>
    cases d with
    | zero =>
      let z : Word (m+1) := fun _ => false
      rw [hf.constant u z]
      exact (hl z (by simp [z, weight])).trans (le_mul_of_one_le_left hb (one_le_pow₀ (by norm_num)))
    | succ d =>
      let v : Word m := Fin.tail u
      have he : u = put (u 0) v := (Fin.cons_self_tail u).symm
      have h0 := ih (hf.fix false) hb (fun x hx => hl _ (by simpa [weight_put] using hx)) v
      have hd := ih hf.diff (add_nonneg hb hb) (fun x hx => (abs_sub _ _).trans
        (add_le_add (hl _ (by simp [weight_put]; omega)) (hl _ (by simp [weight_put]; omega)))) v
      rw [he, weight_put]
      cases h : u 0
      · simpa using h0
      · rw [ite_eq_left rfl, add_comm, pow_succ]
        linarith only [hd, h0, abs_sub_abs_le_abs_sub (f (put true v)) (f (put false v))]

def coin (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : FinDist Bool where
  prob b := if b then p else 1-p
  nonneg b := by cases b; exact sub_nonneg.mpr hp.2; exact hp.1
  sum_eq_one := by rw [Fintype.sum_bool]; simp

def bias (f : Word m → ℝ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :=
  mean ((coin p hp).pi m) f

private theorem bias_step (f : Word (m+1) → ℝ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    bias f p hp = bias (fun u => f (put false u)) p hp +
      p * bias (fun u => f (put true u) - f (put false u)) p hp := by
  unfold bias mean
  rw [FinDist.sum_pi_succ, Fintype.sum_bool]
  simp only [FinDist.pi_prob_cons, mul_assoc, ← Finset.mul_sum, mul_sub, sum_sub_distrib, put]
  simp only [coin, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- On the entire bias interval the average is an ordinary polynomial. -/
theorem Low.polynomial {f : Word m → ℝ} (hf : Low d f) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ p hp, P.eval p = bias f p hp := by
  induction m generalizing d with
  | zero =>
    let z : Word 0 := fun _ => false
    have he : f = fun _ => f z := funext fun u => congrArg f (Subsingleton.elim _ _)
    refine ⟨C (f z), by simp, fun p hp => ?_⟩
    conv => rhs; rw [he]
    rw [bias, mean_const, eval_C]
  | succ m ih =>
    cases d with
    | zero =>
      let z : Word (m+1) := fun _ => false
      have he : f = fun _ => f z := funext fun u => hf.constant u z
      refine ⟨C (f z), by simp, fun p hp => ?_⟩
      conv => rhs; rw [he]
      rw [bias, mean_const, eval_C]
    | succ d =>
      obtain ⟨P, hP, he⟩ := ih (hf.fix false)
      obtain ⟨Q, hQ, he'⟩ := ih hf.diff
      refine ⟨P + X * Q, (natDegree_add_le _ _).trans (max_le hP
        (natDegree_mul_le.trans (by rw [natDegree_X]; omega))), fun p hp => ?_⟩
      rw [eval_add, eval_mul, eval_X, he p hp, he' p hp, bias_step]

end
end CommunicationComplexity.QMA
