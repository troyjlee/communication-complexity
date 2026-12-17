import CommunicationComplexity.SBP.Weight.Total

/-!
# Sharing a linear count and absorption equations

The clear equations are weight(u) = ∑ cᵢ xᵢ and xₚ x_q = x_q.
Their expansion on additive shares has a single common indexing of
sources. This is important for preserving the same probe budget across
all equations.
-/

namespace CommunicationComplexity.SBP.Weight
open Finset Counting
noncomputable section

variable {W J : Type} {l r : ℕ}

structure Spec (W J : Type) (r : ℕ) where
  coeff : W → R r
  left : J → W
  right : J → W

def Spec.Accepts [Fintype W] (P : Spec W J r) (l : ℕ) (u : Word (l^2)) (x : W → R r) : Prop :=
  (weight u : R r) = ∑ w, P.coeff w * x w ∧
  ∀ j, x (P.left j) * x (P.right j) = x (P.right j)

abbrev Source (W : Type) (l : ℕ) :=
  Fin (l^2) ⊕ (W × Fin l) ⊕ (Fin l × Fin l)

variable (P : Spec W J r) [DecidableEq W]

private def zeroTerm {M : ℕ} {V : Type} : Term M r V := ⟨false, .inl 0, .inl 0⟩

def Spec.source (l : ℕ) : Option J → Source W l → Term (l^2) r (Share W l)
  | none, .inl i => ⟨false, .inr (.inl i), .inl 1⟩
  | none, .inr (.inl (w,i)) => ⟨true, .inl (P.coeff w), .inr (.inr (w,i))⟩
  | none, .inr (.inr _) => zeroTerm
  | some _, .inl _ => zeroTerm
  | some j, .inr (.inl (w,i)) =>
      ⟨true, .inl (if w = P.right j then 1 else 0), .inr (.inr (w,i))⟩
  | some j, .inr (.inr (i,h)) =>
      ⟨false, .inr (.inr (P.left j,i)), .inr (.inr (P.right j,h))⟩

variable [Fintype W]

abbrev count (W : Type) [Fintype W] (l : ℕ) := Fintype.card (Source W l)

instance count_neZero [NeZero l] : NeZero (count W l) :=
  ⟨(Fintype.card_pos (α := Source W l)).ne'⟩

def Spec.system (l : ℕ) : System W (Option J) (l^2) r l (count W l) :=
  fun j i => P.source l j ((Fintype.equivFin _).symm i)

theorem Spec.sparse (l : ℕ) : Sparse (P.system l) := by
  constructor
  intro x
  unfold system
  generalize (Fintype.equivFin _).symm x = p
  rcases p with i | ⟨w,i⟩ | ⟨i,h⟩
  · refine ⟨{i}, ∅, by simp, by simp, fun u u' v v' hd _ j => ?_⟩
    cases j <;> simp [source, Term.eval, get, zeroTerm, hd i (by simp)]
  · refine ⟨∅, {i}, by simp, by simp, fun u u' v v' _ hi j => ?_⟩
    cases j <;> simp [source, Term.eval, get, hi i (by simp)]
  · refine ⟨∅, {i,h}, by simp, (card_insert_le _ _).trans (by simp),
      fun u u' v v' _ hi j => ?_⟩
    cases j <;> simp [source, Term.eval, get, zeroTerm, hi i (by simp), hi h (by simp)]

private theorem cast_weight (u : Word (l^2)) :
    (∑ i, ((u i).toNat : R r)) = ↑(weight u) := by
  have he (b : Bool) : (b.toNat : R r) = if b then 1 else 0 := by cases b <;> simp
  simp only [he, sum_boole, weight]

theorem Spec.balanced (l : ℕ) (u : Word (l^2)) (v : Share W l → R r) :
    Balanced (P.system l) u v ↔ P.Accepts l u (fun w => ∑ i, v (w,i)) := by
  have he (j) : ∑ i, (P.system l j i).eval u v = ∑ p, (P.source l j p).eval u v :=
    Equiv.sum_comp (Fintype.equivFin (Source W l)).symm (fun p => (P.source l j p).eval u v)
  unfold Balanced Accepts
  rw [Option.forall]
  simp only [he]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [source, Term.eval, get, zeroTerm,
    ite_true, Bool.false_eq_true, ite_false, zero_mul, mul_one, sum_const_zero, add_zero, zero_add,
    sum_neg_distrib, cast_weight]
  constructor
  · rintro ⟨h,ha⟩
    constructor
    · simpa only [← Finset.mul_sum, ← sub_eq_add_neg, sub_eq_zero] using h
    · intro j
      have hj := ha j
      simp only [← Finset.mul_sum, ← sum_mul] at hj
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at hj
      exact (neg_add_eq_zero.mp hj).symm
  · rintro ⟨h,ha⟩
    constructor
    · simp only [← Finset.mul_sum, h, add_neg_cancel]
    · intro j
      simp only [← Finset.mul_sum, ← sum_mul]
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, ha j, neg_add_cancel]

variable [Fintype J] [NeZero l]

theorem Spec.certificate {k : ℕ} (hk : count W l ≤ 2^k) (hr : 0 < r)
    (h : ∀ u, u ∈ (problem l).domain ↔ ∃ x, P.Accepts l u x) :
    Certificate l (Width W (Option J) l k (count W l) r) := by
  classical
  have hx (u) : ∃ x, u ∈ (problem l).domain → P.Accepts l u x := by
    by_cases hu : u ∈ (problem l).domain
    · obtain ⟨x,hh⟩ := (h u).mp hu
      exact ⟨x, fun _ => hh⟩
    exact ⟨0, fun hm => (hu hm).elim⟩
  choose a ha using hx
  refine compile (P.system l) a hr hk (P.sparse l) (fun u hu v hv => ?_)
    (fun u v hv => (h u).mpr ⟨_, (P.balanced l u v).mp hv⟩)
  rw [P.balanced, show (fun w => ∑ i, v (w,i)) = a u from funext hv]
  exact ha u hu

end
end CommunicationComplexity.SBP.Weight
