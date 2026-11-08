import CommunicationComplexity.NOF.Protocol
import CommunicationComplexity.NOF.Interfaces

/-!
# Transcripts, cylinder intersections and the NOF partition bound

`NOF_PLAN.md` §2.1, items 1–3 (Stage 2 in §4); [LS09] Theorem 8.2.

* `NOFProtocol.transcript π x`: the bits written on input `x`. The output is a function of the
  transcript (`run_eq_of_transcript_eq`).
* **The star lemma** (`transcript_eq_of_star`): if some input has transcript `τ`, and for each
  player `i` some input with transcript `τ` agrees with `y` off coordinate `i`, then `y` has
  transcript `τ`. At a node `speak i f hf next`, `f y = f x⁽ⁱ⁾` by `hf`. The hypothesis that `τ`
  is attained matters only with no players: then there is no `speak` node, every input has
  transcript `[]`, and without the hypothesis the lemma would give `π.transcript y = τ` for every
  `τ`.
* **Nonempty fibers are cylinder intersections** (`isCylIntersection_fiber`): the fiber of `τ` is
  `⋂ᵢ Sᵢ` with `Sᵢ = {y | ∃ x ∈ fiber τ, ∀ j ≠ i, x j = y j}`. Empty fibers are left out: with no
  players, `∅` is not a cylinder intersection.
* `NOFProtocol.leaves π`: the leaf transcripts, at most `2 ^ depth` of them (`card_leaves_le`);
  every transcript is a leaf. This replaces the plan's padding of transcripts to `Fin c → Bool`:
  counting leaves needs neither padding nor prefix-freeness.
* **The partition** (`NOFProtocol.exists_cylinder_partition`): the nonempty fibers, enumerated as
  `Fin r` with `r ≤ 2 ^ π.depth`, are disjoint cylinder intersections that cover the inputs, and
  `π.run` is constant on each. This handles an empty input space (`r = 0`) and the zero-player
  case (`r = 1`) without case splits.
* `nofPartitionBound : NofPartitionBound`.
* `Model.sum_eq_sum_indicator`: a sum over the inputs splits over a partition, used by the
  discrepancy method (`NOF/Randomized.lean`).
-/

namespace CommunicationComplexity.NOF

open CommunicationComplexity

universe u v w

section CylinderAPI

variable {ι : Type u} {X : ι → Type v}

/-- The whole input space is a cylinder intersection (each `Sᵢ` is everything). -/
theorem isCylIntersection_univ : IsCylIntersection (Set.univ : Set (∀ i, X i)) :=
  ⟨fun _ => Set.univ, fun _ _ _ _ => Iff.rfl, by simp⟩

end CylinderAPI

namespace NOFProtocol

variable {ι : Type u} {X : ι → Type v} {O : Type w}

/-- The transcript: the bits written on input `x`, in order. -/
def transcript : NOFProtocol X O → (∀ i, X i) → List Bool
  | output _, _ => []
  | speak _ f _ next, x => f x :: (next (f x)).transcript x

@[simp] theorem transcript_output (o : O) (x : ∀ i, X i) :
    (output o : NOFProtocol X O).transcript x = [] :=
  rfl

@[simp] theorem transcript_speak (i : ι) (f : (∀ j, X j) → Bool) (hf : Blind i f)
    (next : Bool → NOFProtocol X O) (x : ∀ j, X j) :
    (speak i f hf next).transcript x = f x :: (next (f x)).transcript x :=
  rfl

/-- The output is a function of the transcript. -/
theorem run_eq_of_transcript_eq {π : NOFProtocol X O} {x y : ∀ i, X i}
    (h : π.transcript x = π.transcript y) : π.run x = π.run y := by
  induction π with
  | output o => rfl
  | speak i f hf next ih =>
    simp only [transcript_speak, List.cons.injEq] at h
    obtain ⟨hb, ht⟩ := h
    simp only [run_speak, hb] at ht ⊢
    exact ih _ ht

/-- **The star lemma.** Suppose `x₀` has transcript `τ`, and for each player `i` some input with
transcript `τ` agrees with `y` off coordinate `i`. Then `y` has transcript `τ`. -/
theorem transcript_eq_of_star (π : NOFProtocol X O) {τ : List Bool} {y : ∀ i, X i}
    (x₀ : ∀ i, X i) (h₀ : π.transcript x₀ = τ)
    (hx : ∀ i, ∃ x, π.transcript x = τ ∧ ∀ j, j ≠ i → x j = y j) : π.transcript y = τ := by
  induction π generalizing τ x₀ with
  | output o => simpa using h₀
  | speak i f hf next ih =>
    obtain ⟨xi, hxi, hagree⟩ := hx i
    have hfy : f y = f xi := (hf xi y hagree).symm
    subst hxi
    rw [transcript_speak, transcript_speak, hfy]
    congr 1
    refine ih (f xi) xi rfl fun k => ?_
    obtain ⟨xk, hxk, hk⟩ := hx k
    simp only [transcript_speak, List.cons.injEq] at hxk
    obtain ⟨hb, ht⟩ := hxk
    refine ⟨xk, ?_, hk⟩
    rwa [hb] at ht

/-- The fiber of a transcript `τ`: the inputs on which `π` writes `τ`. -/
def fiber (π : NOFProtocol X O) (τ : List Bool) : Set (∀ i, X i) :=
  {x | π.transcript x = τ}

@[simp] theorem mem_fiber {π : NOFProtocol X O} {τ : List Bool} {x : ∀ i, X i} :
    x ∈ π.fiber τ ↔ π.transcript x = τ :=
  Iff.rfl

/-- **Nonempty fibers are cylinder intersections**: the fiber of `τ` is `⋂ᵢ Sᵢ`, where `Sᵢ` is
the set of inputs that agree off coordinate `i` with some input of the fiber. -/
theorem isCylIntersection_fiber (π : NOFProtocol X O) {τ : List Bool}
    (hne : (π.fiber τ).Nonempty) : IsCylIntersection (π.fiber τ) := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨fun i => {y | ∃ x ∈ π.fiber τ, ∀ j, j ≠ i → x j = y j}, fun i y y' hyy' => ?_, ?_⟩
  · constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, fun j hj => (hxy j hj).trans (hyy' j hj)⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, fun j hj => (hxy j hj).trans (hyy' j hj).symm⟩
  · ext y
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · exact fun hy _ => ⟨y, hy, fun _ _ => rfl⟩
    · exact fun hy => transcript_eq_of_star π x₀ hx₀ hy

/-- The leaf transcripts of `π`. -/
def leaves : NOFProtocol X O → Finset (List Bool)
  | output _ => {[]}
  | speak _ _ _ next =>
      (next false).leaves.image (List.cons false) ∪ (next true).leaves.image (List.cons true)

/-- Every transcript is a leaf transcript. -/
theorem transcript_mem_leaves (π : NOFProtocol X O) (x : ∀ i, X i) :
    π.transcript x ∈ π.leaves := by
  induction π with
  | output o => simp [leaves]
  | speak i f hf next ih =>
    simp only [transcript_speak, leaves, Finset.mem_union, Finset.mem_image]
    cases hfx : f x
    · exact Or.inl ⟨_, ih false, rfl⟩
    · exact Or.inr ⟨_, ih true, rfl⟩

/-- A protocol of depth `d` has at most `2 ^ d` leaves. -/
theorem card_leaves_le (π : NOFProtocol X O) : π.leaves.card ≤ 2 ^ π.depth := by
  induction π with
  | output o => simp [leaves]
  | speak i f hf next ih =>
    simp only [leaves, depth_speak]
    have h0 : (next false).leaves.card ≤ 2 ^ max (next false).depth (next true).depth :=
      (ih false).trans (Nat.pow_le_pow_right two_pos (le_max_left _ _))
    have h1 : (next true).leaves.card ≤ 2 ^ max (next false).depth (next true).depth :=
      (ih true).trans (Nat.pow_le_pow_right two_pos (le_max_right _ _))
    calc _ ≤ ((next false).leaves.image (List.cons false)).card +
          ((next true).leaves.image (List.cons true)).card := Finset.card_union_le _ _
      _ ≤ (next false).leaves.card + (next true).leaves.card :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 ^ (max (next false).depth (next true).depth + 1) := by rw [pow_succ]; omega

/-- **The partition into cylinder intersections.** The nonempty fibers of `π` form at most
`2 ^ π.depth` disjoint cylinder intersections covering the inputs, and `π.run` is constant on
each. -/
theorem exists_cylinder_partition (π : NOFProtocol X O) :
    ∃ (r : ℕ) (C : Fin r → Set (∀ i, X i)) (o : Fin r → O), r ≤ 2 ^ π.depth ∧
      (∀ t, IsCylIntersection (C t)) ∧ Pairwise (Function.onFun Disjoint C) ∧
        (⋃ t, C t) = Set.univ ∧ ∀ t, ∀ x ∈ C t, π.run x = o t := by
  classical
  let S : Finset (List Bool) := π.leaves.filter fun τ => (π.fiber τ).Nonempty
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  have hne : ∀ t, (π.fiber (e.symm t : List Bool)).Nonempty := fun t =>
    (Finset.mem_filter.1 (e.symm t).2).2
  refine ⟨Fintype.card S, fun t => π.fiber (e.symm t), fun t => π.run (hne t).some, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [Fintype.card_coe]
    exact (Finset.card_filter_le _ _).trans π.card_leaves_le
  · exact fun t => π.isCylIntersection_fiber (hne t)
  · intro t t' htt'
    refine Set.disjoint_left.2 fun x hx hx' => htt' ?_
    have : (e.symm t : List Bool) = e.symm t' := hx.symm.trans hx'
    exact e.symm.injective (Subtype.ext this)
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
    have hmem : π.transcript x ∈ S :=
      Finset.mem_filter.2 ⟨π.transcript_mem_leaves x, x, rfl⟩
    refine ⟨e ⟨_, hmem⟩, ?_⟩
    simp
  · intro t x hx
    exact run_eq_of_transcript_eq (hx.trans (hne t).some_mem.symm)

end NOFProtocol

/-- **The NOF partition bound** ([LS09] Theorem 8.2). -/
theorem nofPartitionBound : NofPartitionBound := by
  intro ι X P c ⟨π, hd, hπ⟩
  obtain ⟨r, C, o, hr, hC, hdisj, hcov, ho⟩ := π.exists_cylinder_partition
  exact ⟨r, C, hr.trans (Nat.pow_le_pow_right two_pos hd), hC, hdisj, hcov,
    fun t => ⟨o t, fun x hx hv => (hπ x hv).symm.trans (ho t x hx)⟩⟩

namespace Model

/-- A sum over a finite type splits over a partition into pieces `C t`. -/
theorem sum_eq_sum_indicator {α : Type*} [Fintype α] {r : ℕ} (C : Fin r → Set α)
    (hdisj : Pairwise (Function.onFun Disjoint C)) (hcov : (⋃ t, C t) = Set.univ)
    (g : α → ℝ) : ∑ x, g x = ∑ t, ∑ x, (C t).indicator g x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨t₀, ht₀⟩ := Set.mem_iUnion.1 (hcov.symm ▸ Set.mem_univ x : x ∈ ⋃ t, C t)
  rw [Finset.sum_eq_single t₀ (fun t _ ht => ?_) (fun h => absurd (Finset.mem_univ t₀) h),
    Set.indicator_of_mem ht₀]
  exact Set.indicator_of_notMem (Set.disjoint_left.1 (hdisj (Ne.symm ht)) ht₀) _

end Model

end CommunicationComplexity.NOF
