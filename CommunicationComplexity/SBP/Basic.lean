import CommunicationComplexity.Query.DecisionTree
import CommunicationComplexity.Probability.Events
import CommunicationComplexity.Protocol.Deterministic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small bounded-error probability in query and communication complexity

One positive threshold works simultaneously on all promised inputs. The
query model charges only depth. The public-coin communication model also
charges for the inverse threshold. All seed spaces are finite and both
depth bounds are worst-case on the support of the seed distribution.
-/

namespace CommunicationComplexity

namespace SBP

abbrev Bits (ι : Type*) := ι → Bool

/-- A partial Boolean function of bits indexed by `ι`. -/
structure QueryProblem (ι : Type*) where
  domain : Set (Bits ι)
  value : Bits ι → Bool

variable {ι : Type*} {X : Type*} [Fintype X]

def total (f : Bits ι → Bool) : QueryProblem ι := ⟨Set.univ, f⟩

/-- Intersect two independent instances, on disjoint sets of variables. -/
def both (P : QueryProblem ι) : QueryProblem (ι ⊕ ι) where
  domain := {z | (z ∘ Sum.inl) ∈ P.domain ∧ (z ∘ Sum.inr) ∈ P.domain}
  value z := P.value (z ∘ Sum.inl) && P.value (z ∘ Sum.inr)

/-- The acceptance condition at a specified threshold. -/
def gap (α : ℝ) (b : Bool) (p : ℝ) : Prop :=
  if b then α ≤ p else p ≤ α / 2

noncomputable def bit (b : Bool) : ℝ := if b then 1 else 0

noncomputable def mean (μ : FinDist X) (g : X → ℝ) : ℝ := ∑ x, μ.prob x * g x

theorem mean_const (μ : FinDist X) (c : ℝ) : mean μ (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, μ.sum_eq_one, one_mul]

theorem mean_add (μ : FinDist X) (f g : X → ℝ) :
    mean μ (fun x => f x + g x) = mean μ f + mean μ g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_scale (μ : FinDist X) (c : ℝ) (f : X → ℝ) :
    mean μ (fun x => c * f x) = c * mean μ f := by
  simp only [mean, Finset.mul_sum, mul_left_comm c]

theorem mean_mono {μ : FinDist X} {f g : X → ℝ}
    (h : ∀ x, μ.prob x ≠ 0 → f x ≤ g x) : mean μ f ≤ mean μ g := by
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : μ.prob x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (h x hx) (μ.nonneg x)

theorem mean_swap {Y : Type*} [Fintype Y] (μ : FinDist X) (ν : FinDist Y)
    (g : X → Y → ℝ) :
    mean μ (fun x => mean ν (g x)) = mean ν (fun y => mean μ (fun x => g x y)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem mean_bit (μ : FinDist X) (f : X → Bool) :
    mean μ (fun x => bit (f x)) = μ.eventMass {x | f x = true} := by
  rw [FinDist.eventMass_eq_sum_ite]
  simp [mean, bit, mul_ite]

end SBP

open SBP

/-- A depth-`d` randomized decision tree with SBP threshold `α`. -/
def HasSBPQueryAt {ι : Type*} (P : QueryProblem ι) (α : ℝ) (d : ℕ) : Prop :=
  0 < α ∧ ∃ (n : ℕ) (μ : FinDist (Fin n)) (T : Fin n → DTree ι Bool Bool),
    (∀ r, μ.prob r ≠ 0 → (T r).depth ≤ d) ∧
    ∀ x ∈ P.domain, gap α (P.value x) (mean μ fun r => bit ((T r).eval x))

/-- In query complexity the threshold may be arbitrarily small at no cost. -/
def HasSBPQuery {ι : Type*} (P : QueryProblem ι) (d : ℕ) : Prop :=
  ∃ α, HasSBPQueryAt P α d

/-- Public-coin SBP. A budget of `b` bits pays for a threshold at least
`2⁻ᵇ`, and `c` bits pay for the public-output protocol. -/
def HasSBPProtocol {X Y : Type*} (P : Problem X Y) (cost : ℕ) : Prop :=
  ∃ (b c : ℕ) (α : ℝ), b + c ≤ cost ∧ (2 ^ b : ℝ)⁻¹ ≤ α ∧
    ∃ (n : ℕ) (μ : FinDist (Fin n)) (π : Fin n → Protocol X Y Bool),
      (∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c) ∧
      ∀ x y, (x,y) ∈ P.domain →
        gap α (P.value x y) (mean μ fun r => bit ((π r).run x y))

theorem HasSBPQuery.mono {ι : Type*} {P : QueryProblem ι} {d d' : ℕ}
    (h : HasSBPQuery P d) (hd : d ≤ d') : HasSBPQuery P d' := by
  obtain ⟨α, ha, n, μ, T, ht, hg⟩ := h
  exact ⟨α, ha, n, μ, T, fun r hr => (ht r hr).trans hd, hg⟩

end CommunicationComplexity
