import CommunicationComplexity

/-!
# Sanity checks for the query separations

These examples test Stage 2 of `PARTITION_PLAN.md` (`Query/Adversary.lean`,
`Query/Encoding.lean`, `Partition/Pointer.lean`, `Partition/AndPointer.lean`):

* the pointer function: `P^dt = k²` at `k = 0, 1, 2`; for `k = 1` the bound `UP^dt ≤ 2k − 1 = 1`
  is attained (a nonconstant function needs width `≥ 1`); for `k = 2` the certificate of a concrete
  `1`-input belongs to the family `ptrCerts 2` and has width exactly `3 = 2k − 1`; the pointer
  adversary holds for a nonempty assignment (a full column with its critical cell);
* `AND ∘ pointer`: the bounds at `q = 1` (general `k`) and at `q = 2, k = 1`; `coUP^dt` at
  `q = k = 1` is attained; the certificate families are nonempty;
* the Boolean encoding: `bitEncode` on concrete inputs, `exists_surjective_bits` for the pointer
  alphabet `Σ` with `k = 2` (`⌈log₂ 10⌉ = 4` bits) and for a one-element alphabet (`0` bits), and
  the bounds through the encoding as Stage 7 uses them (`k² ≤ P^dt` and `UP^dt ≤ s (2k − 1)`).
-/

namespace CommunicationComplexityChecks.PartitionQuery

open CommunicationComplexity CommunicationComplexity.Partition CommunicationComplexity.Partition.Ptr
  CommunicationComplexity.QueryAdv PartialAssignment

/-- A function with a `1`-input and a `0`-input needs certificates of width at least `1`: a
certificate of width `0` is consistent with every input. -/
theorem one_le_unambCertWidth {ι α : Type} [Fintype ι] [Fintype α] {f : (ι → α) → Bool}
    {b : Bool} {z z' : ι → α} (hz : f z = b) (hz' : f z' ≠ b) : 1 ≤ unambCertWidth f b := by
  by_contra h
  obtain ⟨C, hw, hs, hu⟩ := hasUnambCerts_unambCertWidth f b
  obtain ⟨ρ, ⟨hρ, -⟩, -⟩ := hu z hz
  have h0 : width ρ = 0 := by have := hw ρ hρ; omega
  have hnone : ∀ i, ρ i = none := by
    intro i
    by_contra hi
    have : i ∈ support ρ := by simpa [support, Option.isSome_iff_ne_none] using hi
    rw [width, Finset.card_eq_zero] at h0
    simp [h0] at this
  exact hz' (hs ρ hρ z' fun i a h => by simp [hnone i] at h)

/-! ### The pointer function -/

/-- `k = 0`: no variable, no query. -/
example : queryComplexity (pointerFn 0) = 0 := queryComplexity_pointerFn 0

/-- `k = 1`: one cell, one query, and `UP^dt = 1 = 2k − 1` is attained. -/
example : queryComplexity (pointerFn 1) = 1 := (pointerBounds 1 le_rfl).1

example : unambCertWidth (pointerFn 1) true = 1 :=
  le_antisymm (pointerBounds 1 le_rfl).2
    (one_le_unambCertWidth (z := fun _ => (true, some (0, 0))) (z' := fun _ => (true, none))
      (by decide) (by decide))

/-- `k = 2`: four cells, `P^dt = 4`, `UP^dt ≤ 3`. -/
example : queryComplexity (pointerFn 2) = 4 ∧ unambCertWidth (pointerFn 2) true ≤ 3 :=
  pointerBounds 2 (by norm_num)

/-- Column `0` is all ones, its first non-null pointer points to `(1, 1)`, of bit `0`, in the
other column. -/
def ptrYes : Fin 2 × Fin 2 → PtrSym 2 := fun c =>
  if c = (0, 0) then (true, some (1, 1)) else if c = (1, 1) then (false, none) else (true, none)

theorem accWith_ptrYes : AccWith ptrYes 0 0 (1, 1) := by
  unfold AccWith
  decide

/-- The certificate of `ptrYes` belongs to the family and has width exactly `3 = 2k − 1`: column
`0` and the cell `(1, 1)`. -/
example : restrictTo (readSet 0 ptrYes (1, 1)) ptrYes ∈ ptrCerts 2 ∧
    width (restrictTo (readSet 0 ptrYes (1, 1)) ptrYes) = 3 := by
  refine ⟨?_, ?_⟩
  · rw [mem_ptrCerts]
    exact ⟨ptrYes, 0, 0, (1, 1), accWith_ptrYes, rfl⟩
  rw [width_restrictTo]
  have : readSet 0 ptrYes (1, 1) = {(0, 0), (1, 0), (1, 1)} := by
    ext d
    rw [mem_readSet]
    obtain ⟨i, j⟩ := d
    fin_cases i <;> fin_cases j <;> simp [ptrWalk]
  rw [this]
  decide

/-- `k = 1`: the family is nonempty. -/
example : (ptrCerts 1).Nonempty :=
  ⟨_, mem_ptrCerts.2 ⟨fun _ => (true, some (0, 0)), 0, 0, (0, 0), by unfold AccWith; decide, rfl⟩⟩

/-- The adversary after the queries `(0, 0) ↦ (1, ⊥)` and `(1, 0) ↦ (0, ⊥)` (column `0` full,
with critical cell `(1, 0)`). -/
example : ptrAdv (k := 2) fun c =>
    if c = (0, 0) then some (true, none) else if c = (1, 0) then some (false, none) else none := by
  refine ⟨[(1, 0)], by decide, fun r d hd => ?_, fun j => ?_, fun d hd v hv => ?_⟩
  · match r, hd with
    | 0, hd =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hd
      subst hd
      decide
  · fin_cases j <;> decide
  · obtain ⟨i, j⟩ := d
    fin_cases i <;> fin_cases j <;> simp_all

/-! ### `AND ∘ pointer` -/

/-- `q = 1`: the bounds of the pointer function, with `coUP^dt ≤ k²`. -/
example (k : ℕ) (hk : 1 ≤ k) : queryComplexity (andPointer 1 k) = k ^ 2 ∧
    unambCertWidth (andPointer 1 k) true ≤ 2 * k - 1 ∧
    unambCertWidth (andPointer 1 k) false ≤ k ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := andPointerBounds 1 k le_rfl hk
  simp only [one_mul, Nat.sub_self, zero_mul, zero_add] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- `q = 2`, `k = 1`: two cells. -/
example : queryComplexity (andPointer 2 1) = 2 ∧ unambCertWidth (andPointer 2 1) true ≤ 2 ∧
    unambCertWidth (andPointer 2 1) false ≤ 2 :=
  andPointerBounds 2 1 (by norm_num) le_rfl

/-- `q = k = 1`: `coUP^dt = (q − 1)(2k − 1) + k² = 1` is attained. -/
example : unambCertWidth (andPointer 1 1) false = 1 :=
  le_antisymm (andPointerBounds 1 1 le_rfl le_rfl).2.2
    (one_le_unambCertWidth (z := fun _ => (true, none)) (z' := fun _ => (true, some (0, 0)))
      (by decide) (by decide))

/-- The `AND` certificate families are nonempty for `q = 2`, `k = 1`. -/
example : (andCerts1 2 (ptrCerts 1)).Nonempty ∧
    (andCerts0 2 (pointerFn 1) (ptrCerts 1)).Nonempty := by
  have h1 : (fun _ => some (true, some (0, 0))) ∈ ptrCerts 1 := by
    refine mem_ptrCerts.2 ⟨fun _ => (true, some (0, 0)), 0, 0, (0, 0),
      by unfold AccWith; decide, ?_⟩
    have : readSet 0 (fun _ => (true, some (0, 0))) (0, 0) = Finset.univ :=
      Finset.eq_univ_of_forall fun d => mem_readSet.2 (Or.inl (Fin.fin_one_eq_zero _))
    funext d
    simp [restrictTo_apply, this]
  refine ⟨⟨fun _ => some (true, some (0, 0)), mem_andCerts1.2 fun _ => h1⟩,
    ⟨fun x => if x.1 = 0 then some (true, none) else none,
      mem_andCerts0.2 ⟨0, fun b hb => absurd hb (Fin.not_lt_zero b),
        ⟨fun _ => (true, none), by decide, ?_⟩, fun b hb => ?_⟩⟩⟩
  · funext c
    simp [block]
  · funext c
    simp [block, hb.ne']

/-! ### The Boolean encoding -/

/-- Two bits per symbol, decoded by `AND`: the encoded dictator is `AND` of the two bits. -/
example : bitEncode (fun u : Fin 2 → Bool => u 0 && u 1) (fun x : Fin 1 → Bool => x 0)
    (fun _ => true) = true := rfl

example : bitEncode (fun u : Fin 2 → Bool => u 0 && u 1) (fun x : Fin 1 → Bool => x 0)
    (fun p => decide (p.2 = 0)) = false := rfl

/-- A surjective decoding of two bits onto a three-letter alphabet. -/
def dec3 (u : Fin 2 → Bool) : Fin 3 := if u 0 then (if u 1 then 2 else 1) else 0

theorem dec3_surjective : Function.Surjective dec3 := by
  intro a
  fin_cases a
  · exact ⟨fun _ => false, rfl⟩
  · exact ⟨fun t => decide (t = 0), rfl⟩
  · exact ⟨fun _ => true, rfl⟩

/-- `bitEncode dec3` on concrete bits: the symbols decoded are `(2, 0)`. -/
example : bitEncode dec3 (fun x : Fin 2 → Fin 3 => decide (x 0 = 2 ∧ x 1 = 0))
    (fun p => decide (p.1 = 0)) = true := by decide

example (f : (Fin 2 → Fin 3) → Bool) : queryComplexity f ≤ queryComplexity (bitEncode dec3 f) :=
  queryComplexity_le_bitEncode dec3_surjective f

/-- The pointer alphabet for `k = 2` has `2 · (4 + 1) = 10` letters, encoded in `4` bits. -/
example : Nat.clog 2 (Fintype.card (PtrSym 2)) = 4 := by
  simp only [PtrSym, Fintype.card_prod, Fintype.card_bool, Fintype.card_option, Fintype.card_fin]
  decide

example : ∃ h : (Fin 4 → Bool) → PtrSym 2, Function.Surjective h := by
  have : Nat.clog 2 (Fintype.card (PtrSym 2)) = 4 := by
    simp only [PtrSym, Fintype.card_prod, Fintype.card_bool, Fintype.card_option,
      Fintype.card_fin]
    decide
  rw [← this]
  exact exists_surjective_bits (PtrSym 2)

/-- A one-letter alphabet needs no bits. -/
example : Nat.clog 2 (Fintype.card Unit) = 0 := by simp

example : ∃ h : (Fin (Nat.clog 2 (Fintype.card Unit)) → Bool) → Unit, Function.Surjective h :=
  exists_surjective_bits Unit

/-- **The encoded pointer function**, as Stage 7 uses it: with `s = ⌈log₂ |Σ|⌉` bits per symbol,
`k² ≤ P^dt` and `UP^dt ≤ s (2k − 1)`. -/
example (k : ℕ) (hk : 1 ≤ k) : ∃ h : (Fin (Nat.clog 2 (Fintype.card (PtrSym k))) → Bool) →
    PtrSym k, k ^ 2 ≤ queryComplexity (bitEncode h (pointerFn k)) ∧
      unambCertWidth (bitEncode h (pointerFn k)) true ≤
        Nat.clog 2 (Fintype.card (PtrSym k)) * (2 * k - 1) := by
  obtain ⟨h, hh⟩ := exists_surjective_bits (PtrSym k)
  refine ⟨h, ?_, ?_⟩
  · rw [← (pointerBounds k hk).1]
    exact queryComplexity_le_bitEncode hh _
  · exact (unambCertWidth_bitEncode_le h _ true).trans
      (Nat.mul_le_mul_left _ (pointerBounds k hk).2)

/-- The same for `AND_q ∘ pointer`, with both certificate widths. -/
example (q k : ℕ) (hq : 1 ≤ q) (hk : 1 ≤ k) {s : ℕ} (h : (Fin s → Bool) → PtrSym k)
    (hh : Function.Surjective h) :
    q * k ^ 2 ≤ queryComplexity (bitEncode h (andPointer q k)) ∧
      unambCertWidth (bitEncode h (andPointer q k)) true ≤ s * (q * (2 * k - 1)) ∧
      unambCertWidth (bitEncode h (andPointer q k)) false ≤
        s * ((q - 1) * (2 * k - 1) + k ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := andPointerBounds q k hq hk
  refine ⟨h1 ▸ queryComplexity_le_bitEncode hh _, ?_, ?_⟩
  · exact (unambCertWidth_bitEncode_le h _ true).trans (Nat.mul_le_mul_left _ h2)
  · exact (unambCertWidth_bitEncode_le h _ false).trans (Nat.mul_le_mul_left _ h3)

end CommunicationComplexityChecks.PartitionQuery
