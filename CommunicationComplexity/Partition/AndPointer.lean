import CommunicationComplexity.Partition.Pointer

/-!
# Query bounds for `AND ∘ pointer` (Theorem 4)

This file proves `andPointerBounds : AndPointerBounds`: for `q, k ≥ 1`, `AND_q ∘ f^q` for the
pointer function `f = pointerFn k` has `P^dt = q k²`, `UP^dt ≤ q (2k − 1)` and
`coUP^dt ≤ (q − 1)(2k − 1) + k²` (Theorem 4 of Göös, Pitassi and Watson, explicitly), following
`PARTITION_PLAN.md` §2.1 (Stage 2).

* The lower bound composes the pointer adversary with `QueryAdv.isAdversary_andAdv`.
* For a function `g` with an unambiguous family `C` of `1`-certificates of width `w`, the
  certificates of `AND_q ∘ g^q` (`QueryAdv.blockAnd q g`) are:
  - value `1` (`Ptr.andCerts1`): one member of `C` on every block, width `q w`;
  - value `0` (`Ptr.andCerts0`): for the first block `ℓ` of value `0`, members of `C` on the
    blocks before `ℓ`, the full assignment of block `ℓ`, and nothing after; width
    `(q − 1) w + |κ|`. An input consistent with two such certificates has the same first
    `0`-block (blocks before it have value `1` by soundness of `C`), the same certificates on the
    earlier blocks (by unambiguity of `C`), and the same block `ℓ`.
-/

namespace CommunicationComplexity.Partition

namespace Ptr

open PartialAssignment QueryAdv Finset

variable {κ α : Type*} [Fintype κ] [DecidableEq κ] {q : ℕ}

/-- The width of an assignment to blocks is at most the sum of the widths of its blocks. -/
theorem width_le_sum_block (ρ : Fin q × κ → Option α) : width ρ ≤ ∑ b, width (block ρ b) := by
  unfold width
  have hsub : support ρ ⊆ univ.biUnion fun b => (support (block ρ b)).image fun c => (b, c) := by
    intro x hx
    simp only [mem_biUnion, mem_univ, true_and, mem_image]
    refine ⟨x.1, x.2, ?_, rfl⟩
    simp only [support, mem_filter, mem_univ, true_and] at hx ⊢
    exact hx
  exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun b _ => card_image_le))

omit [DecidableEq κ] in
theorem width_none : width (fun _ : κ => (none : Option α)) = 0 := by
  simp [width, support]

variable [Fintype α]

open Classical in
/-- **The `1`-certificates of `AND_q ∘ g^q`**: a member of `C` on every block. -/
noncomputable def andCerts1 (q : ℕ) (C : Finset (κ → Option α)) : Finset (Fin q × κ → Option α) :=
  univ.filter fun ρ => ∀ b, block ρ b ∈ C

theorem mem_andCerts1 {C : Finset (κ → Option α)} {ρ : Fin q × κ → Option α} :
    ρ ∈ andCerts1 q C ↔ ∀ b, block ρ b ∈ C := by
  simp [andCerts1]

/-- `andCerts1 q C` is an unambiguous family of `1`-certificates of width `q w`. -/
theorem isUnambCerts_andCerts1 {g : (κ → α) → Bool} {C : Finset (κ → Option α)} {w : ℕ}
    (hC : IsUnambCerts g true C w) : IsUnambCerts (blockAnd q g) true (andCerts1 q C) (q * w) := by
  obtain ⟨hw, hs, hu⟩ := hC
  refine ⟨fun ρ hρ => ?_, fun ρ hρ z hz => ?_, fun z hz => ?_⟩
  · have hmem := mem_andCerts1.1 hρ
    refine (width_le_sum_block ρ).trans ?_
    refine (sum_le_card_nsmul univ _ w fun b _ => hw _ (hmem b)).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul]
  · have hmem := mem_andCerts1.1 hρ
    exact blockAnd_eq_true_iff.2 fun b => hs _ (hmem b) _ (consistent_block hz b)
  · have hall := blockAnd_eq_true_iff.1 hz
    choose ρs hρs using fun b => (hu (block z b) (hall b)).exists
    refine ⟨fun x => ρs x.1 x.2, ⟨mem_andCerts1.2 fun b => (hρs b).1,
      fun x a hx => (hρs x.1).2 x.2 a hx⟩, ?_⟩
    rintro ρ' ⟨hρ', hρ'z⟩
    have hb : ∀ b, block ρ' b = ρs b := fun b =>
      (hu (block z b) (hall b)).unique ⟨mem_andCerts1.1 hρ' b, consistent_block hρ'z b⟩ (hρs b)
    funext x
    exact congrFun (hb x.1) x.2

open Classical in
/-- **The `0`-certificates of `AND_q ∘ g^q`**: for the first block `ℓ` of value `0`, members of
`C` on the blocks before `ℓ`, the full assignment of block `ℓ`, and nothing after `ℓ`. -/
noncomputable def andCerts0 (q : ℕ) (g : (κ → α) → Bool) (C : Finset (κ → Option α)) :
    Finset (Fin q × κ → Option α) :=
  univ.filter fun ρ => ∃ ℓ : Fin q, (∀ b, b < ℓ → block ρ b ∈ C) ∧
    (∃ w, g w = false ∧ block ρ ℓ = fun c => some (w c)) ∧ ∀ b, ℓ < b → block ρ b = fun _ => none

theorem mem_andCerts0 {g : (κ → α) → Bool} {C : Finset (κ → Option α)}
    {ρ : Fin q × κ → Option α} :
    ρ ∈ andCerts0 q g C ↔ ∃ ℓ : Fin q, (∀ b, b < ℓ → block ρ b ∈ C) ∧
      (∃ w, g w = false ∧ block ρ ℓ = fun c => some (w c)) ∧
      ∀ b, ℓ < b → block ρ b = fun _ => none := by
  simp [andCerts0]

/-- Two `0`-certificates consistent with the same input coincide. -/
theorem andCerts0_unique {g : (κ → α) → Bool} {C : Finset (κ → Option α)} {w : ℕ}
    (hC : IsUnambCerts g true C w) {z : Fin q × κ → α} {ρ₁ ρ₂ : Fin q × κ → Option α}
    (h₁ : ρ₁ ∈ andCerts0 q g C) (hz₁ : Consistent ρ₁ z) (h₂ : ρ₂ ∈ andCerts0 q g C)
    (hz₂ : Consistent ρ₂ z) : ρ₁ = ρ₂ := by
  obtain ⟨-, hs, hu⟩ := hC
  obtain ⟨ℓ₁, ha₁, ⟨w₁, hg₁, hb₁⟩, hc₁⟩ := mem_andCerts0.1 h₁
  obtain ⟨ℓ₂, ha₂, ⟨w₂, hg₂, hb₂⟩, hc₂⟩ := mem_andCerts0.1 h₂
  have hw₁ : block z ℓ₁ = w₁ := consistent_some_iff.1 (hb₁ ▸ consistent_block hz₁ ℓ₁)
  have hw₂ : block z ℓ₂ = w₂ := consistent_some_iff.1 (hb₂ ▸ consistent_block hz₂ ℓ₂)
  have ht₁ : ∀ b, b < ℓ₁ → g (block z b) = true := fun b hb =>
    hs _ (ha₁ b hb) _ (consistent_block hz₁ b)
  have ht₂ : ∀ b, b < ℓ₂ → g (block z b) = true := fun b hb =>
    hs _ (ha₂ b hb) _ (consistent_block hz₂ b)
  have hℓ : ℓ₁ = ℓ₂ := by
    rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | heq | hgt
    · have := ht₂ ℓ₁ hlt
      rw [hw₁, hg₁] at this
      exact absurd this Bool.false_ne_true
    · exact heq
    · have := ht₁ ℓ₂ hgt
      rw [hw₂, hg₂] at this
      exact absurd this Bool.false_ne_true
  subst hℓ
  have hblock : ∀ b, block ρ₁ b = block ρ₂ b := by
    intro b
    rcases lt_trichotomy b ℓ₁ with hlt | rfl | hgt
    · exact (hu (block z b) (ht₁ b hlt)).unique ⟨ha₁ b hlt, consistent_block hz₁ b⟩
        ⟨ha₂ b hlt, consistent_block hz₂ b⟩
    · rw [hb₁, hb₂, ← hw₁, ← hw₂]
    · rw [hc₁ b hgt, hc₂ b hgt]
  funext x
  exact congrFun (hblock x.1) x.2

/-- `andCerts0 q g C` is an unambiguous family of `0`-certificates of width `(q − 1) w + |κ|`. -/
theorem isUnambCerts_andCerts0 {g : (κ → α) → Bool} {C : Finset (κ → Option α)} {w : ℕ}
    (hC : IsUnambCerts g true C w) :
    IsUnambCerts (blockAnd q g) false (andCerts0 q g C) ((q - 1) * w + Fintype.card κ) := by
  refine ⟨fun ρ hρ => ?_, fun ρ hρ z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨ℓ, ha, -, hc⟩ := mem_andCerts0.1 hρ
    refine (width_le_sum_block ρ).trans ?_
    rw [← add_sum_erase _ _ (mem_univ ℓ), add_comm]
    refine Nat.add_le_add ?_ (width_le_card _)
    refine (sum_le_card_nsmul _ _ w fun b hb => ?_).trans ?_
    · rcases lt_or_gt_of_ne (ne_of_mem_erase hb) with hlt | hgt
      · exact hC.1 _ (ha b hlt)
      · rw [hc b hgt, width_none]
        exact Nat.zero_le _
    · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
  · obtain ⟨ℓ, -, ⟨w', hg, hb⟩, -⟩ := mem_andCerts0.1 hρ
    have hw : block z ℓ = w' := consistent_some_iff.1 (hb ▸ consistent_block hz ℓ)
    rw [Bool.eq_false_iff]
    intro h
    have := blockAnd_eq_true_iff.1 h ℓ
    rw [hw, hg] at this
    exact Bool.false_ne_true this
  · have hu := hC.2.2
    have hex : (univ.filter fun b => g (block z b) = false).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hne
      have : blockAnd q g z = true :=
        blockAnd_eq_true_iff.2 fun b => by simpa using hne (mem_univ b)
      rw [hz] at this
      exact Bool.false_ne_true this
    obtain ⟨ℓ, hℓ, hmin⟩ := exists_min_image _ id hex
    have hgℓ : g (block z ℓ) = false := (mem_filter.1 hℓ).2
    have htrue : ∀ b, b < ℓ → g (block z b) = true := by
      intro b hb
      by_contra h
      have := hmin b (mem_filter.2 ⟨mem_univ _, by simpa using h⟩)
      exact absurd hb (not_lt.2 this)
    choose ρs hρs using fun b (hb : b < ℓ) => (hu (block z b) (htrue b hb)).exists
    let ρ : Fin q × κ → Option α := fun x =>
      if h : x.1 < ℓ then ρs x.1 h x.2 else if x.1 = ℓ then some (z x) else none
    have hρ : ρ ∈ andCerts0 q g C := by
      refine mem_andCerts0.2 ⟨ℓ, fun b hb => ?_, ⟨block z ℓ, hgℓ, ?_⟩, fun b hb => ?_⟩
      · have : block ρ b = ρs b hb := by
          funext c
          simp [ρ, block, hb]
        rw [this]
        exact (hρs b hb).1
      · funext c
        simp [ρ, block]
      · funext c
        simp [ρ, block, not_lt.2 hb.le, hb.ne']
    have hρz : Consistent ρ z := by
      rintro ⟨b, c⟩ a hx
      simp only [ρ] at hx
      split_ifs at hx with h1 h2
      · exact (hρs b h1).2 c a hx
      · exact Option.some_injective _ hx
    exact ⟨ρ, ⟨hρ, hρz⟩, fun ρ' ⟨hρ', hρ'z⟩ => andCerts0_unique hC hρ' hρ'z hρ hρz⟩

end Ptr

open Ptr QueryAdv

/-- **Theorem 4, explicitly**: for `q, k ≥ 1`, `AND_q ∘ f^q` for the pointer function `f` on
`Σ^{k×k}` has `P^dt = q k²`, `UP^dt ≤ q (2k − 1)` and `coUP^dt ≤ (q − 1)(2k − 1) + k²`. -/
theorem andPointerBounds : AndPointerBounds := by
  intro q k _ hk
  have hand : andPointer q k = blockAnd q (pointerFn k) := rfl
  have : Nonempty (Fin k × Fin k) := ⟨(⟨0, hk⟩, ⟨0, hk⟩)⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hand, queryComplexity_blockAnd (isAdversary_ptrAdv k), Fintype.card_prod,
      Fintype.card_fin, sq]
  · rw [hand]
    refine (unambCertWidth_le ⟨_, isUnambCerts_andCerts1 (isUnambCerts_ptrCerts k)⟩).trans ?_
    exact Nat.mul_le_mul_left q (by omega)
  · rw [hand]
    refine (unambCertWidth_le ⟨_, isUnambCerts_andCerts0 (isUnambCerts_ptrCerts k)⟩).trans ?_
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

end CommunicationComplexity.Partition
