import CommunicationComplexity.Protocol.Deterministic
import CommunicationComplexity.Nondeterministic.Cover

/-!
# Transcripts are rectangles

The transcript of a protocol on `(x, y)` is the list of bits sent. Inputs with the same
transcript form a product set. The output is a function of the transcript. A tree of depth `d`
has at most `2 ^ d` root-to-leaf paths. So the leaves of a public-output protocol of depth `c`
partition the inputs into at most `2 ^ c` rectangles, each with a constant output. This gives a
`b`-cover by `2 ^ c` rectangles for each `b`, hence `N_b(P) ≤ D(P)`.

Rectangles of a protocol partition are kept distinct from arbitrary rectangle partitions: a
partition into `k` rectangles does not by itself give a protocol of depth `⌈log₂ k⌉`.

## Main results

* `Protocol.transcript_cross`, `Protocol.exists_eq_prod_transcript_fiber`: transcript fibers
  are products;
* `Protocol.run_eq_of_transcript_eq`: the output is determined by the transcript;
* `Protocol.transcript_mem_paths`, `Protocol.card_paths_le`: at most `2 ^ depth` transcripts;
* `hasCover_of_hasProtocol`, `hasCertificates_of_hasProtocol`, and
  `certComplexity_le_detComplexity : N_b(P) ≤ D(P)`.
-/

namespace CommunicationComplexity

namespace Protocol

universe u v w

variable {X : Type u} {Y : Type v} {O : Type w}

/-- The bits sent on input `(x, y)`, in order. -/
def transcript : Protocol X Y O → X → Y → List Bool
  | output _, _, _ => []
  | alice f next, x, y => f x :: (next (f x)).transcript x y
  | bob g next, x, y => g y :: (next (g y)).transcript x y

theorem length_transcript_le_depth (π : Protocol X Y O) (x : X) (y : Y) :
    (π.transcript x y).length ≤ π.depth := by
  induction π with
  | output o => simp [transcript, depth]
  | alice f next ih =>
    have := ih (f x)
    cases hf : f x <;> simp only [transcript, depth, List.length_cons, hf] at this ⊢ <;> omega
  | bob g next ih =>
    have := ih (g y)
    cases hg : g y <;> simp only [transcript, depth, List.length_cons, hg] at this ⊢ <;> omega

/-- **Rectangle property.** If `(x, y)` and `(x', y')` have the same transcript, then so does
`(x, y')`. -/
theorem transcript_cross (π : Protocol X Y O) {x x' : X} {y y' : Y}
    (h : π.transcript x y = π.transcript x' y') : π.transcript x y' = π.transcript x y := by
  induction π with
  | output o => rfl
  | alice f next ih =>
    simp only [transcript, List.cons.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [← h₁] at h₂
    simp only [transcript]
    exact congrArg (f x :: ·) (ih (f x) h₂)
  | bob g next ih =>
    simp only [transcript, List.cons.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [← h₁] at h₂
    simp only [transcript]
    rw [← h₁]
    exact congrArg (g y :: ·) (ih (g y) h₂)

/-- The output is a function of the transcript. -/
theorem run_eq_of_transcript_eq (π : Protocol X Y O) {x x' : X} {y y' : Y}
    (h : π.transcript x y = π.transcript x' y') : π.run x y = π.run x' y' := by
  induction π with
  | output o => rfl
  | alice f next ih =>
    simp only [transcript, List.cons.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [← h₁] at h₂
    simp only [run]
    rw [← h₁]
    exact ih (f x) h₂
  | bob g next ih =>
    simp only [transcript, List.cons.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [← h₁] at h₂
    simp only [run]
    rw [← h₁]
    exact ih (g y) h₂

/-- Each transcript fiber `{(x, y) | transcript x y = t}` is a product set. -/
theorem exists_eq_prod_transcript_fiber (π : Protocol X Y O) (t : List Bool) :
    ∃ (A : Set X) (B : Set Y), {p : X × Y | π.transcript p.1 p.2 = t} = A ×ˢ B := by
  rw [exists_eq_prod_iff]
  intro x y x' y' h h'
  simp only [Set.mem_ofPred_eq] at h h' ⊢
  rw [π.transcript_cross (h.trans h'.symm), h]

/-- The root-to-leaf paths of the tree, as bit lists. -/
def paths : Protocol X Y O → Finset (List Bool)
  | output _ => {[]}
  | alice _ next =>
    (next false).paths.map ⟨List.cons false, List.cons_injective⟩ ∪
      (next true).paths.map ⟨List.cons true, List.cons_injective⟩
  | bob _ next =>
    (next false).paths.map ⟨List.cons false, List.cons_injective⟩ ∪
      (next true).paths.map ⟨List.cons true, List.cons_injective⟩

theorem transcript_mem_paths (π : Protocol X Y O) (x : X) (y : Y) :
    π.transcript x y ∈ π.paths := by
  induction π with
  | output o => simp [transcript, paths]
  | alice f next ih =>
    have := ih (f x)
    cases hf : f x <;> simp_all [transcript, paths]
  | bob g next ih =>
    have := ih (g y)
    cases hg : g y <;> simp_all [transcript, paths]

/-- **At most `2 ^ depth` leaves.** -/
theorem card_paths_le (π : Protocol X Y O) : π.paths.card ≤ 2 ^ π.depth := by
  have key : ∀ (next : Bool → Protocol X Y O),
      (∀ β, (next β).paths.card ≤ 2 ^ (next β).depth) →
      ((next false).paths.map ⟨List.cons false, List.cons_injective⟩ ∪
        (next true).paths.map ⟨List.cons true, List.cons_injective⟩).card ≤
        2 ^ (max (next false).depth (next true).depth + 1) := by
    intro next ih
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_map, Finset.card_map, pow_succ, mul_two]
    exact add_le_add ((ih false).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      ((ih true).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
  induction π with
  | output o => simp [paths, depth]
  | alice f next ih => exact key next ih
  | bob g next ih => exact key next ih

end Protocol

open Protocol

variable {X Y : Type*} {P : Problem X Y}

/-- A protocol of depth at most `c` solving `P` gives a `b`-cover by `2 ^ c` rectangles. These
are its leaves with output `b`: for a path `t`, the rectangle contains the inputs whose
transcript is `t` and whose output is `b`. -/
theorem hasCover_of_hasProtocol {c : ℕ} (h : HasProtocol P c) (b : Bool) :
    HasCover P b (2 ^ c) := by
  obtain ⟨π, hd, hπ⟩ := h
  let R : π.paths → Set X × Set Y := fun t =>
    ({x | ∃ y, π.transcript x y = t.1 ∧ π.run x y = b},
      {y | ∃ x, π.transcript x y = t.1 ∧ π.run x y = b})
  refine IsCover.hasCover (R := R) ⟨?_, ?_⟩ ?_
  · rintro t x ⟨y₀, hx, hxb⟩ y ⟨x₀, hy, -⟩ hv
    rw [← hπ x y hv, π.run_eq_of_transcript_eq (π.transcript_cross (hx.trans hy.symm)), hxb]
  · intro x y hv hb
    exact ⟨⟨π.transcript x y, π.transcript_mem_paths x y⟩,
      ⟨y, rfl, (hπ x y hv).trans hb⟩, ⟨x, rfl, (hπ x y hv).trans hb⟩⟩
  · calc Fintype.card π.paths = π.paths.card := Fintype.card_coe _
      _ ≤ 2 ^ π.depth := π.card_paths_le
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hd

/-- **Nondeterminism is at most determinism.** A public-output protocol of depth at most `c`
yields `b`-certificates of length `c`, for both accepting values `b`. -/
theorem hasCertificates_of_hasProtocol {c : ℕ} (h : HasProtocol P c) (b : Bool) :
    HasCertificates P b c :=
  hasCertificates_iff_hasCover.2 (hasCover_of_hasProtocol h b)

/-- `N_b(P) ≤ D(P)` for both accepting values `b`. -/
theorem certComplexity_le_detComplexity [Finite X] [Finite Y] (P : Problem X Y) (b : Bool) :
    certComplexity P b ≤ detComplexity P :=
  certComplexity_le (hasCertificates_of_hasProtocol (hasProtocol_detComplexity P) b)

end CommunicationComplexity
