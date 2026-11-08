import CommunicationComplexity.Query.Certificate
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log

/-!
# Boolean encoding of a function on a larger alphabet

For `f : (ι → α) → Bool` and a decoding map `h : (Fin s → Bool) → α`, the Boolean encoding
`bitEncode h f : (ι × Fin s → Bool) → Bool` reads symbol `i` as the `s` bits `z (i, ·)`, decoded
by `h` (`PARTITION_PLAN.md` §2.1, "Boolean encoding"; Section 2 of Göös, Pitassi and Watson).

* `queryComplexity_le_bitEncode`: for surjective `h`, `P^dt(f) ≤ P^dt(bitEncode h f)`. Fix a
  section `e` of `h` and replace each query of the bit `(i, t)` by a query of the symbol `i`,
  branching to the child for the bit `e(σ)_t` (`QueryAdv.simBits`). The new tree evaluates the old
  one on the bits `e ∘ y`, whose decoding is `y`.
* `unambCertWidth_bitEncode_le`: `UP^dt(bitEncode h f) ≤ s · UP^dt(f)`, and the same for
  `coUP^dt` (any accepting value `b`). Each symbol certificate `ρ` and each choice of preimages
  `u_i ∈ h⁻¹(ρ i)` give the bit certificate fixing block `i` to `u_i` (`QueryAdv.bitCerts`).
  These are sound and unambiguous; surjectivity of `h` is not needed.
* `exists_surjective_bits`: a surjection `(Fin ⌈log₂ |α|⌉ → Bool) → α` for nonempty finite `α`.
-/

namespace CommunicationComplexity

open PartialAssignment Finset

/-- The Boolean encoding of `f`: symbol `i` is given by the `s` bits `z (i, ·)`, decoded by `h`. -/
def bitEncode {ι α : Type*} {s : ℕ} (h : (Fin s → Bool) → α) (f : (ι → α) → Bool) :
    (ι × Fin s → Bool) → Bool :=
  fun z => f fun i => h fun t => z (i, t)

namespace QueryAdv

variable {ι α : Type*} {s : ℕ}

/-! ### Simulating bit queries by symbol queries -/

/-- Simulate a decision tree on bits by a decision tree on symbols: a query of the bit `(i, t)`
becomes a query of the symbol `i`, branching to the child for the bit `e (σ) t`. -/
def simBits (e : α → Fin s → Bool) : DTree (ι × Fin s) Bool Bool → DTree ι α Bool
  | .leaf o => .leaf o
  | .query p next => .query p.1 fun a => simBits e (next (e a p.2))

theorem eval_simBits (e : α → Fin s → Bool) (T : DTree (ι × Fin s) Bool Bool) (y : ι → α) :
    (simBits e T).eval y = T.eval fun p => e (y p.1) p.2 := by
  induction T with
  | leaf o => rfl
  | query p next ih => exact ih _

theorem depth_simBits_le [Fintype α] (e : α → Fin s → Bool) (T : DTree (ι × Fin s) Bool Bool) :
    (simBits e T).depth ≤ T.depth := by
  induction T with
  | leaf o => exact le_rfl
  | query p next ih =>
    rw [DTree.depth_query]
    exact DTree.depth_query_le fun a => (ih _).trans
      (Finset.le_sup (f := fun b => (next b).depth) (Finset.mem_univ _))

/-! ### Lifting certificates to bits -/

/-- `σ` lifts the symbol assignment `ρ` along `h`: block `i` of `σ` is empty where `ρ` leaves `i`
unassigned, and is a full preimage under `h` of `a` where `ρ i = some a`. -/
def LiftsTo (h : (Fin s → Bool) → α) (ρ : ι → Option α) (σ : ι × Fin s → Option Bool) : Prop :=
  ∀ i, (ρ i = none → ∀ t, σ (i, t) = none) ∧
    ∀ a, ρ i = some a → ∃ u, h u = a ∧ ∀ t, σ (i, t) = some (u t)

open Classical in
/-- The bit certificates: all lifts of the members of a family `C` of symbol certificates. -/
noncomputable def bitCerts [Fintype ι] (h : (Fin s → Bool) → α) (C : Finset (ι → Option α)) :
    Finset (ι × Fin s → Option Bool) :=
  univ.filter fun σ => ∃ ρ ∈ C, LiftsTo h ρ σ

theorem mem_bitCerts [Fintype ι] {h : (Fin s → Bool) → α} {C : Finset (ι → Option α)}
    {σ : ι × Fin s → Option Bool} : σ ∈ bitCerts h C ↔ ∃ ρ ∈ C, LiftsTo h ρ σ := by
  simp [bitCerts]

/-- A lift fixes at most `s` bits per fixed symbol. -/
theorem width_le_of_liftsTo [Fintype ι] {h : (Fin s → Bool) → α} {ρ : ι → Option α}
    {σ : ι × Fin s → Option Bool} (hσ : LiftsTo h ρ σ) : width σ ≤ s * width ρ := by
  classical
  have hsub : support σ ⊆ support ρ ×ˢ (univ : Finset (Fin s)) := by
    intro p hp
    simp only [support, mem_filter, mem_univ, true_and] at hp
    simp only [support, mem_product, mem_filter, mem_univ, true_and, and_true]
    rw [Option.isSome_iff_ne_none]
    intro hn
    rw [(hσ p.1).1 hn p.2] at hp
    exact Bool.false_ne_true hp
  calc width σ ≤ (support ρ ×ˢ (univ : Finset (Fin s))).card := card_le_card hsub
    _ = s * width ρ := by rw [card_product, card_univ, Fintype.card_fin, mul_comm]; rfl

/-- The decoding of an input consistent with a lift of `ρ` is consistent with `ρ`. -/
theorem consistent_decode {h : (Fin s → Bool) → α} {ρ : ι → Option α}
    {σ : ι × Fin s → Option Bool} (hσ : LiftsTo h ρ σ) {z : ι × Fin s → Bool}
    (hz : Consistent σ z) : Consistent ρ fun i => h fun t => z (i, t) := by
  intro i a hi
  obtain ⟨u, hu, hσu⟩ := (hσ i).2 a hi
  have : (fun t => z (i, t)) = u := funext fun t => hz (i, t) (u t) (hσu t)
  change h (fun t => z (i, t)) = a
  rw [this, hu]

/-- A lift of `ρ` consistent with `z` is determined by `ρ` and `z`. -/
theorem eq_of_liftsTo {h : (Fin s → Bool) → α} {ρ : ι → Option α}
    {σ : ι × Fin s → Option Bool} (hσ : LiftsTo h ρ σ) {z : ι × Fin s → Bool}
    (hz : Consistent σ z) : σ = fun p => if (ρ p.1).isSome then some (z p) else none := by
  funext ⟨i, t⟩
  cases hi : ρ i with
  | none => simp [(hσ i).1 hi t]
  | some a =>
    obtain ⟨u, -, hσu⟩ := (hσ i).2 a hi
    simp only [hσu t, Option.isSome_some, ite_true]
    rw [hz (i, t) (u t) (hσu t)]

/-- The lifts of an unambiguous family of `b`-certificates for `f` are an unambiguous family of
`b`-certificates for `bitEncode h f`, of `s` times the width. -/
theorem isUnambCerts_bitCerts [Fintype ι] {h : (Fin s → Bool) → α} {f : (ι → α) → Bool}
    {b : Bool} {C : Finset (ι → Option α)} {w : ℕ} (hC : IsUnambCerts f b C w) :
    IsUnambCerts (bitEncode h f) b (bitCerts h C) (s * w) := by
  classical
  obtain ⟨hw, hs, hu⟩ := hC
  refine ⟨fun σ hσ => ?_, fun σ hσ z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨ρ, hρ, hl⟩ := mem_bitCerts.1 hσ
    exact (width_le_of_liftsTo hl).trans (Nat.mul_le_mul_left s (hw ρ hρ))
  · obtain ⟨ρ, hρ, hl⟩ := mem_bitCerts.1 hσ
    exact hs ρ hρ _ (consistent_decode hl hz)
  · obtain ⟨ρ, ⟨hρ, hρz⟩, hρu⟩ := hu _ hz
    let σ : ι × Fin s → Option Bool := fun p => if (ρ p.1).isSome then some (z p) else none
    have hl : LiftsTo h ρ σ := by
      intro i
      refine ⟨fun hi t => by simp [σ, hi], fun a hi => ⟨fun t => z (i, t), ?_, fun t => ?_⟩⟩
      · exact (hρz i a hi)
      · simp [σ, hi]
    refine ⟨σ, ⟨mem_bitCerts.2 ⟨ρ, hρ, hl⟩, ?_⟩, ?_⟩
    · intro p a hp
      simp only [σ] at hp
      split_ifs at hp with h'
      exact Option.some_injective _ hp
    · rintro σ' ⟨hσ', hσ'z⟩
      obtain ⟨ρ', hρ', hl'⟩ := mem_bitCerts.1 hσ'
      have : ρ' = ρ := hρu ρ' ⟨hρ', consistent_decode hl' hσ'z⟩
      subst this
      exact eq_of_liftsTo hl' hσ'z

end QueryAdv

open QueryAdv

/-- **Bit queries are no cheaper**: for a surjective decoding `h`, `P^dt(f) ≤ P^dt(f ∘ h^ι)`. -/
theorem queryComplexity_le_bitEncode {ι α : Type*} [Fintype ι] [Fintype α] {s : ℕ}
    {h : (Fin s → Bool) → α} (hh : Function.Surjective h) (f : (ι → α) → Bool) :
    queryComplexity f ≤ queryComplexity (bitEncode h f) := by
  obtain ⟨T, hT, hc⟩ := hasDTree_queryComplexity (bitEncode h f)
  refine queryComplexity_le ⟨simBits (Function.surjInv hh) T,
    (depth_simBits_le _ T).trans hT, fun y => ?_⟩
  rw [eval_simBits, hc]
  change (f fun i => h (Function.surjInv hh (y i))) = f y
  simp only [Function.surjInv_eq]

/-- **Certificates through the encoding**: `UP^dt(f ∘ h^ι) ≤ s · UP^dt(f)`, and the same for
`coUP^dt`. -/
theorem unambCertWidth_bitEncode_le {ι α : Type*} [Fintype ι] [Fintype α] {s : ℕ}
    (h : (Fin s → Bool) → α) (f : (ι → α) → Bool) (b : Bool) :
    unambCertWidth (bitEncode h f) b ≤ s * unambCertWidth f b := by
  obtain ⟨C, hC⟩ := hasUnambCerts_unambCertWidth f b
  exact unambCertWidth_le ⟨bitCerts h C, isUnambCerts_bitCerts hC⟩

/-- A surjective decoding of `⌈log₂ |α|⌉` bits onto a nonempty finite alphabet `α`. -/
theorem exists_surjective_bits (α : Type*) [Fintype α] [Nonempty α] :
    ∃ h : (Fin (Nat.clog 2 (Fintype.card α)) → Bool) → α, Function.Surjective h := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := α) (β := Fin (Nat.clog 2 (Fintype.card α)) → Bool) (by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.le_pow_clog (Nat.lt_succ_self 1) _)
  exact ⟨Function.invFun e, Function.invFun_surjective e.injective⟩

end CommunicationComplexity
