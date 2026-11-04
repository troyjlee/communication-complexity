import CommunicationComplexity.Probability.Events

/-!
# Conditioning on an event of positive mass

For a finite distribution `μ : FinDist Ω` and an event `E` with `0 < μ(E)`, `μ.cond E hE` is
the conditional distribution `μ(· | E)`, again a `FinDist Ω`. It gives the point `ω` the
probability `μ(ω) / μ(E)` if `ω ∈ E`, and `0` otherwise. The positivity proof `hE` is part of
the data, so the denominator is always a proven-positive number: nothing here relies on Lean's
convention `x / 0 = 0`.

## Main results

* `eventMass_cond`: `μ(S | E) = μ(S ∩ E) / μ(E)`, and its multiplied-out form
  `eventMass_cond_mul`: `μ(S | E) · μ(E) = μ(S ∩ E)`;
* `cond_prob_of_notMem`, `mem_of_cond_prob_ne_zero`: the conditional distribution is supported
  on `E`; hence `eventMass_cond_self`, `eventMass_cond_of_subset`, `eventMass_cond_inter_self`
  and `eventMass_cond_of_disjoint`;
* `eventMass_pos_iff`: an event has positive mass iff it contains a point of positive mass;
* `eventMass_cond_pos_iff`, `eventMass_cond_cond`: conditioning twice is conditioning on the
  intersection;
* rectangles (`LOVETT_RANK_PLAN.md`, §4): conditioning on a rectangle `A ×ˢ B`, the mass of a
  rectangle `A' ×ˢ B'` is the mass of the rectangle `(A' ∩ A) ×ˢ (B' ∩ B)` divided by
  `μ(A ×ˢ B)` (`eventMass_cond_prod`);
* `cond_prob_of_support`: conditioning on an event containing the support changes nothing;
* `restrictRect ν A B h`: the restriction of `ν` to a finset rectangle of positive mass, as a
  distribution on the submatrix type `A × B`. Pushed forward along the inclusion it is the
  conditional distribution (`law_restrictRect_prob`), and it is `ν` itself when `ν` is supported
  on the rectangle (`law_restrictRect_prob_of_support`). This is the restriction to positive
  supports used in plan §5.
-/

namespace CommunicationComplexity

namespace FinDist

variable {Ω : Type*} [Fintype Ω]

/-- The conditional distribution `μ(· | E)` on an event of positive mass. -/
noncomputable def cond (μ : FinDist Ω) (E : Set Ω) (hE : 0 < μ.eventMass E) : FinDist Ω where
  prob ω := E.indicator μ.prob ω / μ.eventMass E
  nonneg ω := div_nonneg (Set.indicator_nonneg (fun ω _ => μ.nonneg ω) ω) hE.le
  sum_eq_one := by
    rw [← Finset.sum_div]
    exact div_self hE.ne'

variable (μ : FinDist Ω) {E : Set Ω} (hE : 0 < μ.eventMass E)

/-- The definition of `cond`, stated as a theorem so that its text is protected. -/
theorem cond_prob (ω : Ω) : (μ.cond E hE).prob ω = E.indicator μ.prob ω / μ.eventMass E :=
  rfl

theorem cond_prob_of_mem {ω : Ω} (h : ω ∈ E) :
    (μ.cond E hE).prob ω = μ.prob ω / μ.eventMass E := by
  rw [cond_prob, Set.indicator_of_mem h]

theorem cond_prob_of_notMem {ω : Ω} (h : ω ∉ E) : (μ.cond E hE).prob ω = 0 := by
  rw [cond_prob, Set.indicator_of_notMem h, zero_div]

/-- The conditional distribution is supported on `E`. -/
theorem mem_of_cond_prob_ne_zero {ω : Ω} (h : (μ.cond E hE).prob ω ≠ 0) : ω ∈ E := by
  by_contra hω
  exact h (μ.cond_prob_of_notMem hE hω)

/-- **Conditional probability, multiplied out.** `μ(S | E) · μ(E) = μ(S ∩ E)`. -/
theorem eventMass_cond_mul (S : Set Ω) :
    (μ.cond E hE).eventMass S * μ.eventMass E = μ.eventMass (S ∩ E) := by
  classical
  rw [eventMass_eq_sum_ite (μ.cond E hE) S, eventMass_eq_sum_ite μ (S ∩ E), Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hS : ω ∈ S
  · by_cases hω : ω ∈ E
    · rw [ite_eq_left hS, ite_eq_left (Set.mem_inter hS hω), cond_prob_of_mem μ hE hω,
        div_mul_cancel₀ _ hE.ne']
    · rw [ite_eq_left hS, ite_eq_right (fun h => hω h.2), cond_prob_of_notMem μ hE hω, zero_mul]
  · rw [ite_eq_right hS, ite_eq_right (fun h => hS h.1), zero_mul]

/-- **Conditional probability.** `μ(S | E) = μ(S ∩ E) / μ(E)`, for `0 < μ(E)`. -/
theorem eventMass_cond (S : Set Ω) :
    (μ.cond E hE).eventMass S = μ.eventMass (S ∩ E) / μ.eventMass E := by
  rw [← μ.eventMass_cond_mul hE S, mul_div_cancel_right₀ _ hE.ne']

/-- Intersecting with the conditioning event does not change the conditional mass. -/
theorem eventMass_cond_inter_self (S : Set Ω) :
    (μ.cond E hE).eventMass (S ∩ E) = (μ.cond E hE).eventMass S :=
  (μ.cond E hE).eventMass_inter_of_support fun _ h => μ.mem_of_cond_prob_ne_zero hE h

@[simp] theorem eventMass_cond_self : (μ.cond E hE).eventMass E = 1 :=
  (μ.cond E hE).eventMass_eq_one_of_support fun _ h => μ.mem_of_cond_prob_ne_zero hE h

theorem eventMass_cond_of_subset {S : Set Ω} (h : E ⊆ S) : (μ.cond E hE).eventMass S = 1 :=
  le_antisymm ((μ.cond E hE).eventMass_le_one S)
    ((μ.eventMass_cond_self hE).symm.le.trans ((μ.cond E hE).eventMass_mono h))

theorem eventMass_cond_of_disjoint {S : Set Ω} (h : Disjoint S E) :
    (μ.cond E hE).eventMass S = 0 :=
  (μ.cond E hE).eventMass_eq_zero_of_support fun _ hω hS =>
    Set.disjoint_left.1 h hS (μ.mem_of_cond_prob_ne_zero hE hω)

/-- A conditional event has positive mass iff its intersection with `E` does. -/
theorem eventMass_cond_pos_iff (S : Set Ω) :
    0 < (μ.cond E hE).eventMass S ↔ 0 < μ.eventMass (S ∩ E) := by
  rw [eventMass_cond]
  exact div_pos_iff_of_pos_right hE

/-- **Conditioning twice.** Conditioning `μ(· | E)` on `F` is conditioning `μ` on `F ∩ E`. -/
theorem eventMass_cond_cond {F : Set Ω} (hF : 0 < (μ.cond E hE).eventMass F) (S : Set Ω) :
    ((μ.cond E hE).cond F hF).eventMass S =
      (μ.cond (F ∩ E) ((μ.eventMass_cond_pos_iff hE F).1 hF)).eventMass S := by
  rw [eventMass_cond (μ.cond E hE) hF S, eventMass_cond μ _ S, eventMass_cond μ hE (S ∩ F),
    eventMass_cond μ hE F, Set.inter_assoc, div_div_div_cancel_right₀ hE.ne']

omit hE in
/-- An event has positive mass iff it contains a point of positive mass. -/
theorem eventMass_pos_iff (E : Set Ω) : 0 < μ.eventMass E ↔ ∃ ω ∈ E, 0 < μ.prob ω := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have : μ.eventMass E = 0 := μ.eventMass_eq_zero_of_support fun ω hω hmem =>
      hω (le_antisymm (hne ω hmem) (μ.nonneg ω))
    linarith
  · rintro ⟨ω, hω, hpos⟩
    calc 0 < μ.prob ω := hpos
      _ = μ.eventMass ({ω} : Set Ω) := by
        rw [← Finset.coe_singleton, eventMass_coe_finset, Finset.sum_singleton]
      _ ≤ μ.eventMass E := μ.eventMass_mono (Set.singleton_subset_iff.2 hω)

/-! ### Rectangles -/

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Restriction to a rectangle.** Conditioned on the rectangle `A ×ˢ B`, a rectangle
`A' ×ˢ B'` has the mass of the rectangle `(A' ∩ A) ×ˢ (B' ∩ B)`, divided by `μ(A ×ˢ B)`. -/
theorem eventMass_cond_prod (ν : FinDist (X × Y)) {A : Set X} {B : Set Y}
    (h : 0 < ν.eventMass (A ×ˢ B)) (A' : Set X) (B' : Set Y) :
    (ν.cond (A ×ˢ B) h).eventMass (A' ×ˢ B') =
      ν.eventMass ((A' ∩ A) ×ˢ (B' ∩ B)) / ν.eventMass (A ×ˢ B) := by
  rw [eventMass_cond, Set.prod_inter_prod]

/-- The multiplied-out form of `eventMass_cond_prod`. -/
theorem eventMass_cond_prod_mul (ν : FinDist (X × Y)) {A : Set X} {B : Set Y}
    (h : 0 < ν.eventMass (A ×ˢ B)) (A' : Set X) (B' : Set Y) :
    (ν.cond (A ×ˢ B) h).eventMass (A' ×ˢ B') * ν.eventMass (A ×ˢ B) =
      ν.eventMass ((A' ∩ A) ×ˢ (B' ∩ B)) := by
  rw [eventMass_cond_mul, Set.prod_inter_prod]

/-- Conditioned on a rectangle, intersecting a rectangle with it does not change its mass; the
intersection is again a rectangle. -/
theorem eventMass_cond_prod_inter (ν : FinDist (X × Y)) {A : Set X} {B : Set Y}
    (h : 0 < ν.eventMass (A ×ˢ B)) (A' : Set X) (B' : Set Y) :
    (ν.cond (A ×ˢ B) h).eventMass ((A' ∩ A) ×ˢ (B' ∩ B)) =
      (ν.cond (A ×ˢ B) h).eventMass (A' ×ˢ B') := by
  rw [← Set.prod_inter_prod, eventMass_cond_inter_self]

omit hE in
/-- Conditioning on an event that contains the support changes no probability. -/
theorem cond_prob_of_support (hE : 0 < μ.eventMass E) (h : ∀ ω, μ.prob ω ≠ 0 → ω ∈ E) (ω : Ω) :
    (μ.cond E hE).prob ω = μ.prob ω := by
  rw [cond_prob, μ.eventMass_eq_one_of_support h, div_one]
  by_cases hω : ω ∈ E
  · rw [Set.indicator_of_mem hω]
  · rw [Set.indicator_of_notMem hω]
    by_contra hne
    exact hω (h ω (Ne.symm hne))

/-- **Restriction to a finset rectangle, as a distribution on the submatrix.** The point
`(a, b)` of `A × B` gets probability `ν(a, b) / ν(A ×ˢ B)`. -/
noncomputable def restrictRect (ν : FinDist (X × Y)) (A : Finset X) (B : Finset Y)
    (h : 0 < ν.eventMass ((A : Set X) ×ˢ (B : Set Y))) : FinDist (A × B) where
  prob p := ν.prob (p.1, p.2) / ν.eventMass ((A : Set X) ×ˢ (B : Set Y))
  nonneg _ := div_nonneg (ν.nonneg _) h.le
  sum_eq_one := by
    rw [← Finset.sum_div, div_eq_one_iff_eq h.ne', ← Finset.coe_product, eventMass_coe_finset,
      Finset.sum_product, Fintype.sum_prod_type,
      ← Finset.sum_coe_sort A (fun x => ∑ y ∈ B, ν.prob (x, y))]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_coe_sort B (fun y => ν.prob (↑a, y))

/-- The definition of `restrictRect`, stated as a theorem so that its text is protected. -/
theorem restrictRect_prob (ν : FinDist (X × Y)) (A : Finset X) (B : Finset Y)
    (h : 0 < ν.eventMass ((A : Set X) ×ˢ (B : Set Y))) (p : A × B) :
    (ν.restrictRect A B h).prob p = ν.prob (p.1, p.2) / ν.eventMass ((A : Set X) ×ˢ (B : Set Y)) :=
  rfl

/-- **Extending by zero.** Pushing the restriction to `A × B` forward along the inclusion gives
the conditional distribution on the rectangle `A ×ˢ B`. -/
theorem law_restrictRect_prob [DecidableEq X] [DecidableEq Y] (ν : FinDist (X × Y))
    (A : Finset X) (B : Finset Y) (h : 0 < ν.eventMass ((A : Set X) ×ˢ (B : Set Y)))
    (z : X × Y) :
    ((ν.restrictRect A B h).law (Prod.map Subtype.val Subtype.val)).prob z =
      (ν.cond ((A : Set X) ×ˢ (B : Set Y)) h).prob z := by
  rw [law_prob]
  by_cases hz : z ∈ (A : Set X) ×ˢ (B : Set Y)
  · rw [cond_prob_of_mem _ _ hz]
    let p : A × B := (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)
    rw [Fintype.sum_eq_single p fun p' hp' => ite_eq_right fun heq => hp' ?_]
    · have hp : Prod.map Subtype.val Subtype.val p = z := rfl
      rw [ite_eq_left hp, restrictRect_prob]
    · ext <;> simp [p, ← heq]
  · rw [cond_prob_of_notMem _ _ hz]
    refine Finset.sum_eq_zero fun p _ => ite_eq_right fun heq => absurd ?_ hz
    rw [← heq]
    exact ⟨p.1.2, p.2.2⟩

/-- If `ν` is supported on the finset rectangle `A × B`, pushing its restriction forward along
the inclusion gives back `ν`. -/
theorem law_restrictRect_prob_of_support [DecidableEq X] [DecidableEq Y] (ν : FinDist (X × Y))
    (A : Finset X) (B : Finset Y) (h : 0 < ν.eventMass ((A : Set X) ×ˢ (B : Set Y)))
    (hsupp : ∀ z, ν.prob z ≠ 0 → z ∈ (A : Set X) ×ˢ (B : Set Y)) (z : X × Y) :
    ((ν.restrictRect A B h).law (Prod.map Subtype.val Subtype.val)).prob z = ν.prob z := by
  rw [law_restrictRect_prob, cond_prob_of_support _ _ hsupp]

end FinDist

end CommunicationComplexity
