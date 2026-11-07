import CommunicationComplexity.Protocol.Transcript

/-!
# Rectangle partitions and partition numbers

A `b`-partition of a problem is a `b`-cover by pairwise disjoint rectangles: the rectangles are
`b`-monochromatic on valid inputs, every valid `b`-input lies in one of them, and no two of them
meet. For a total problem the union of the rectangles is then exactly `F⁻¹(b)`. The partition
number `χ_b(P)` is the least number of rectangles in a `b`-partition, and
`χ(P) = χ₀(P) + χ₁(P)` (`fullPartitionNumber`), as in Göös, Pitassi and Watson, *Deterministic
Communication vs. Partition Number*.

## Main definitions

* `IsPartition P b R`, `HasPartition P b k`;
* `partitionNumber P b`: `χ_b(P)`, for finite input types;
* `fullPartitionNumber P`: `χ(P) = χ₀(P) + χ₁(P)`.

## Main results

* `coverNumber_le_partitionNumber`: `C_b ≤ χ_b`, since a partition is a cover;
* `hasPartition_of_hasProtocol`: the leaves of a protocol of depth `c` give a `b`-partition by
  `2 ^ c` rectangles, so `χ_b ≤ 2 ^ D` and `χ ≤ 2 ^ (D + 1)`
  (`partitionNumber_le_two_pow_detComplexity`, `fullPartitionNumber_le_two_pow`). This is Yao's
  observation that `log₂ χ` is a lower bound on `D`, up to one bit.
-/

namespace CommunicationComplexity

variable {X Y : Type*}

/-- `R` is a `b`-partition of `P`: a `b`-cover by pairwise disjoint rectangles. -/
def IsPartition (P : Problem X Y) (b : Bool) {ι : Type*} (R : ι → Set X × Set Y) : Prop :=
  IsCover P b R ∧ Pairwise fun i j => Disjoint ((R i).1 ×ˢ (R i).2) ((R j).1 ×ˢ (R j).2)

/-- `P` has a `b`-partition by `k` rectangles. -/
def HasPartition (P : Problem X Y) (b : Bool) (k : ℕ) : Prop :=
  ∃ R : Fin k → Set X × Set Y, IsPartition P b R

theorem hasPartition_iff {P : Problem X Y} {b : Bool} {k : ℕ} :
    HasPartition P b k ↔ ∃ R : Fin k → Set X × Set Y, IsCover P b R ∧
      Pairwise fun i j => Disjoint ((R i).1 ×ˢ (R i).2) ((R j).1 ×ˢ (R j).2) :=
  Iff.rfl

variable {P : Problem X Y} {b : Bool}

/-- A partition indexed by a finite type with at most `k` elements gives a partition by `k`
rectangles: reindex into `Fin k` and fill the unused indices with empty rectangles. -/
theorem IsPartition.hasPartition {ι : Type*} [Fintype ι] {R : ι → Set X × Set Y}
    (h : IsPartition P b R) {k : ℕ} (hk : Fintype.card ι ≤ k) : HasPartition P b k := by
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hk)
  classical
  let R' : Fin k → Set X × Set Y := Function.extend e R fun _ => (∅, ∅)
  have hR' : ∀ j, (∃ i, e i = j ∧ R' j = R i) ∨ R' j = (∅, ∅) := by
    intro j
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      exact Or.inl ⟨i, rfl, e.injective.extend_apply _ _ _⟩
    · exact Or.inr (Function.extend_apply' _ _ _ hj)
  refine ⟨R', ⟨fun j => ?_, fun x y hv hb => ?_⟩, fun j j' hjj' => ?_⟩
  · rcases hR' j with ⟨i, -, hi⟩ | h0
    · rw [hi]
      exact h.1.mono i
    · rw [h0]
      exact IsMonoRect.empty_left P b ∅
  · obtain ⟨i, hx, hy⟩ := h.1.covers x y hv hb
    exact ⟨e i, by rw [show R' (e i) = R i from e.injective.extend_apply _ _ _]; exact ⟨hx, hy⟩⟩
  · rcases hR' j with ⟨i, rfl, hi⟩ | h0
    · rcases hR' j' with ⟨i', rfl, hi'⟩ | h0'
      · rw [hi, hi']
        exact h.2 fun hii' => hjj' (congrArg e hii')
      · rw [h0']
        simp
    · rw [h0]
      simp

theorem HasPartition.mono {k k' : ℕ} (h : k ≤ k') (hk : HasPartition P b k) :
    HasPartition P b k' := by
  obtain ⟨R, hR⟩ := hk
  exact hR.hasPartition (by simpa using h)

theorem HasPartition.hasCover {k : ℕ} (h : HasPartition P b k) : HasCover P b k := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R, hR.1⟩

/-- Finite problems have partitions: one singleton rectangle for each valid `b`-input. -/
theorem hasPartition_card [Fintype X] [Fintype Y] (P : Problem X Y) (b : Bool) :
    HasPartition P b (Fintype.card (X × Y)) := by
  classical
  let R : X × Y → Set X × Set Y := fun p =>
    if (p ∈ P.domain → P.value p.1 p.2 = b) then ({p.1}, {p.2}) else (∅, ∅)
  refine IsPartition.hasPartition (R := R)
    ⟨⟨fun p => ?_, fun x y hv hb => ⟨(x, y), ?_⟩⟩, fun p q hpq => ?_⟩ le_rfl
  · by_cases hp : p ∈ P.domain → P.value p.1 p.2 = b
    · simp only [R, ite_eq_left hp]
      exact IsMonoRect.singleton_iff.2 hp
    · simp only [R, ite_eq_right hp]
      exact IsMonoRect.empty_left P b ∅
  · have hxy : (x, y) ∈ P.domain → P.value x y = b := fun _ => hb
    simp only [R, ite_eq_left hxy]
    exact ⟨Set.mem_singleton x, Set.mem_singleton y⟩
  · show Disjoint _ _
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ hp hq
    simp only [R] at hp hq
    split_ifs at hp hq <;> simp_all [Prod.ext_iff]

theorem exists_hasPartition [Finite X] [Finite Y] (P : Problem X Y) (b : Bool) :
    ∃ k, HasPartition P b k := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  exact ⟨_, hasPartition_card P b⟩

open Classical in
/-- The partition number `χ_b(P)`: the least number of pairwise disjoint `b`-monochromatic
rectangles covering the valid `b`-inputs. Defined for finite input types, where
`exists_hasPartition` provides a partition. -/
noncomputable def partitionNumber [Finite X] [Finite Y] (P : Problem X Y) (b : Bool) : ℕ :=
  Nat.find (exists_hasPartition P b)

/-- The partition number `χ(P) = χ₀(P) + χ₁(P)`. -/
noncomputable def fullPartitionNumber [Finite X] [Finite Y] (P : Problem X Y) : ℕ :=
  partitionNumber P false + partitionNumber P true

section partitionNumber

variable [Finite X] [Finite Y]

theorem hasPartition_partitionNumber (P : Problem X Y) (b : Bool) :
    HasPartition P b (partitionNumber P b) := by
  classical
  exact Nat.find_spec (exists_hasPartition P b)

theorem partitionNumber_le {k : ℕ} (h : HasPartition P b k) : partitionNumber P b ≤ k := by
  classical
  exact Nat.find_min' (exists_hasPartition P b) h

theorem hasPartition_iff_partitionNumber_le {k : ℕ} :
    HasPartition P b k ↔ partitionNumber P b ≤ k :=
  ⟨partitionNumber_le, fun h => (hasPartition_partitionNumber P b).mono h⟩

/-- `C_b ≤ χ_b`: a partition is a cover. -/
theorem coverNumber_le_partitionNumber (P : Problem X Y) (b : Bool) :
    coverNumber P b ≤ partitionNumber P b :=
  coverNumber_le (hasPartition_partitionNumber P b).hasCover

end partitionNumber

open Protocol

/-- **The leaves of a protocol partition the inputs.** A protocol of depth at most `c` solving
`P` gives a `b`-partition by `2 ^ c` rectangles: for each path `t`, the inputs whose transcript is
`t` and whose output is `b`. Rectangles of different paths are disjoint because the transcript is
a function of the input. -/
theorem hasPartition_of_hasProtocol {c : ℕ} (h : HasProtocol P c) (b : Bool) :
    HasPartition P b (2 ^ c) := by
  obtain ⟨π, hd, hπ⟩ := h
  let R : π.paths → Set X × Set Y := fun t =>
    ({x | ∃ y, π.transcript x y = t.1 ∧ π.run x y = b},
      {y | ∃ x, π.transcript x y = t.1 ∧ π.run x y = b})
  refine IsPartition.hasPartition (R := R) ⟨⟨?_, ?_⟩, ?_⟩ ?_
  · rintro t x ⟨y₀, hx, hxb⟩ y ⟨x₀, hy, -⟩ hv
    rw [← hπ x y hv, π.run_eq_of_transcript_eq (π.transcript_cross (hx.trans hy.symm)), hxb]
  · intro x y hv hb
    exact ⟨⟨π.transcript x y, π.transcript_mem_paths x y⟩,
      ⟨y, rfl, (hπ x y hv).trans hb⟩, ⟨x, rfl, (hπ x y hv).trans hb⟩⟩
  · intro t t' htt'
    show Disjoint _ _
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨⟨y₀, hx, -⟩, ⟨x₀, hy, -⟩⟩ ⟨⟨y₁, hx', -⟩, ⟨x₁, hy', -⟩⟩
    apply htt'
    apply Subtype.ext
    have e₁ : π.transcript x y = t.1 := (π.transcript_cross (hx.trans hy.symm)).trans hx
    have e₂ : π.transcript x y = t'.1 := (π.transcript_cross (hx'.trans hy'.symm)).trans hx'
    exact e₁.symm.trans e₂
  · calc Fintype.card π.paths = π.paths.card := Fintype.card_coe _
      _ ≤ 2 ^ π.depth := π.card_paths_le
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hd

/-- `χ_b(P) ≤ 2 ^ D(P)`. -/
theorem partitionNumber_le_two_pow_detComplexity [Finite X] [Finite Y] (P : Problem X Y)
    (b : Bool) : partitionNumber P b ≤ 2 ^ detComplexity P :=
  partitionNumber_le (hasPartition_of_hasProtocol (hasProtocol_detComplexity P) b)

/-- `χ(P) ≤ 2 ^ (D(P) + 1)`, so `log₂ χ(P) ≤ D(P) + 1`. -/
theorem fullPartitionNumber_le_two_pow [Finite X] [Finite Y] (P : Problem X Y) :
    fullPartitionNumber P ≤ 2 ^ (detComplexity P + 1) := by
  rw [fullPartitionNumber, pow_succ, mul_two]
  exact add_le_add (partitionNumber_le_two_pow_detComplexity P false)
    (partitionNumber_le_two_pow_detComplexity P true)

end CommunicationComplexity
