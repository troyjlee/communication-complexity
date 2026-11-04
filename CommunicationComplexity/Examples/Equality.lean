import CommunicationComplexity.Bounds.DetFoolingSet

/-!
# Equality

`equality m` asks whether Alice's and Bob's `m`-bit strings are equal. It checks the rectangle
foundation end to end, using only the public APIs:

* `equality_certComplexity`: `N₁(EQ_m) = m`. The upper bound uses Alice's input as the
  certificate. The lower bound applies the counting bound (`card_le_two_pow_mul_of_hasCertificates`)
  to the `2 ^ m` diagonal inputs, each `1`-rectangle containing at most one of them.
* `le_certComplexity_equality_of_foolingSet`: the same lower bound from the fooling-set API, and
  `coverNumber_equality`: `C₁(EQ_m) = 2 ^ m`.
* `equality_hasCertificates_false`: `N₀(EQ_m) ≤ ⌈log₂ (2m)⌉`. A certificate names a coordinate
  `i` and Alice's bit `x i`, and Bob checks that `y i` differs. It goes through the
  certificate/cover equivalence, using a `0`-cover by `2m` rectangles.
* `equality_le_detComplexity`, `equality_detComplexity_le`: `m ≤ D(EQ_m) ≤ m + 1`.
* `equality_detComplexity`: `D(EQ_m) = m + 1` for `m ≥ 1`. The diagonal together with the
  `0`-input `(0…0, 1…1)` needs `2 ^ m + 1` leaves (`IsFoolingSet.card_add_one_le_two_pow`).
-/

namespace CommunicationComplexity.Examples

open CommunicationComplexity

/-- Equality on `m`-bit strings: a total problem with value `true` iff `x = y`. -/
def equality (m : ℕ) : Problem (Fin m → Bool) (Fin m → Bool) :=
  Problem.total fun x y => decide (x = y)

variable {m : ℕ}

@[simp] theorem equality_domain : (equality m).domain = Set.univ := rfl

@[simp] theorem equality_value (x y : Fin m → Bool) : (equality m).value x y = decide (x = y) :=
  rfl

/-- Upper bound: the certificate is Alice's input, and both parties check equality with it. -/
theorem equality_hasCertificates (m : ℕ) : HasCertificates (equality m) true m :=
  ⟨{ checkA := fun x w => w = x
     checkB := fun y w => w = y
     correct := fun x y _ => by simp }⟩

/-- The diagonal inputs `(x, x)`: the `2 ^ m` inputs with value `true`. -/
def diagonal (m : ℕ) : Finset ((Fin m → Bool) × (Fin m → Bool)) :=
  Finset.univ.map ⟨fun x => (x, x), fun _ _ h => congrArg Prod.fst h⟩

theorem card_diagonal (m : ℕ) : (diagonal m).card = 2 ^ m := by
  simp [diagonal]

theorem mem_diagonal {p : (Fin m → Bool) × (Fin m → Bool)} : p ∈ diagonal m ↔ p.1 = p.2 := by
  constructor
  · intro hp
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hp
    rfl
  · obtain ⟨x, y⟩ := p
    rintro (rfl : x = y)
    exact Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩

/-- A `1`-rectangle of equality contains at most one diagonal input. -/
theorem card_le_one_of_subset_diagonal {A B : Set (Fin m → Bool)}
    (hR : IsMonoRect (equality m) true A B) {T : Finset ((Fin m → Bool) × (Fin m → Bool))}
    (hTS : T ⊆ diagonal m) (hT : ∀ p ∈ T, p.1 ∈ A ∧ p.2 ∈ B) : T.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  have hp' := mem_diagonal.1 (hTS hp)
  have hq' := mem_diagonal.1 (hTS hq)
  have hpq : p.1 = q.2 := by
    simpa using hR p.1 (hT p hp).1 q.2 (hT q hq).2 (Set.mem_univ _)
  exact Prod.ext (hpq.trans hq'.symm) (hp'.symm.trans (hpq.trans rfl))

theorem diagonal_valid :
    ∀ p ∈ diagonal m, p ∈ (equality m).domain ∧ (equality m).value p.1 p.2 = true :=
  fun p hp => ⟨Set.mem_univ _, by simpa using mem_diagonal.1 hp⟩

/-- **Lower bound** from the counting bound: `1`-certificates for equality need `m` bits. -/
theorem le_of_hasCertificates_equality {c : ℕ} (h : HasCertificates (equality m) true c) :
    m ≤ c := by
  have hcount := card_le_two_pow_mul_of_hasCertificates (M := 1)
    (fun _ _ hAB _ hTS hT => card_le_one_of_subset_diagonal hAB hTS hT) diagonal_valid h
  rw [card_diagonal, mul_one] at hcount
  exact (Nat.pow_le_pow_iff_right (by decide)).1 hcount

/-- **`N₁(EQ_m) = m`.** -/
theorem equality_certComplexity (m : ℕ) : certComplexity (equality m) true = m :=
  le_antisymm (certComplexity_le (equality_hasCertificates m))
    (le_of_hasCertificates_equality (hasCertificates_certComplexity _ _))

/-- The diagonal is a `1`-fooling set for equality. -/
theorem isFoolingSet_diagonal (m : ℕ) : IsFoolingSet (equality m) true (diagonal m) where
  mem := diagonal_valid
  fool p hp q hq hne := by
    have hp' := mem_diagonal.1 hp
    have hq' := mem_diagonal.1 hq
    refine Or.inl ⟨Set.mem_univ _, ?_⟩
    have : p.1 ≠ q.2 := fun h => hne (Prod.ext (h.trans hq'.symm) (hp'.symm.trans (h.trans rfl)))
    simpa using this

/-- The same lower bound from the fooling-set API: `m = ⌈log₂ 2 ^ m⌉ ≤ N₁(EQ_m)`. -/
theorem le_certComplexity_equality_of_foolingSet (m : ℕ) :
    m ≤ certComplexity (equality m) true := by
  have := (isFoolingSet_diagonal m).clog_card_le_certComplexity
  rwa [card_diagonal, Nat.clog_pow 2 m Nat.one_lt_two] at this

/-- **`C₁(EQ_m) = 2 ^ m`**: the diagonal singletons form an optimal `1`-cover. -/
theorem coverNumber_equality (m : ℕ) : coverNumber (equality m) true = 2 ^ m := by
  apply le_antisymm
  · exact coverNumber_le (hasCertificates_iff_hasCover.1 (equality_hasCertificates m))
  · obtain ⟨R, hR⟩ := hasCover_coverNumber (equality m) true
    simpa [card_diagonal] using (isFoolingSet_diagonal m).card_le_of_isCover hR

/-- A `0`-cover of equality by `2m` rectangles: `{x | x i = β} × {y | y i = !β}`. -/
theorem equality_hasCover_false (m : ℕ) : HasCover (equality m) false (2 * m) := by
  let R : Fin m × Bool → Set (Fin m → Bool) × Set (Fin m → Bool) := fun iβ =>
    ({x | x iβ.1 = iβ.2}, {y | y iβ.1 = !iβ.2})
  refine IsCover.hasCover (R := R) ⟨?_, ?_⟩ (by simp [mul_comm])
  · rintro ⟨i, β⟩ x (hx : x i = β) y (hy : y i = !β) -
    have hne : x ≠ y := fun h => by
      rw [h, hy] at hx
      exact Bool.not_ne_self β hx
    simpa using hne
  · intro x y _ hb
    have hne : x ≠ y := by simpa using hb
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    refine ⟨(i, x i), rfl, ?_⟩
    show y i = !x i
    cases hx : x i <;> cases hy : y i <;> simp_all

/-- **`N₀(EQ_m) ≤ ⌈log₂ (2m)⌉`**, via the certificate/cover equivalence. -/
theorem equality_hasCertificates_false (m : ℕ) :
    HasCertificates (equality m) false (Nat.clog 2 (2 * m)) :=
  hasCertificates_iff_hasCover.2
    ((equality_hasCover_false m).mono (Nat.le_pow_clog Nat.one_lt_two _))

/-- Deterministic lower bound through `N₁ ≤ D`: `m ≤ D(EQ_m)`. -/
theorem equality_le_detComplexity (m : ℕ) : m ≤ detComplexity (equality m) :=
  (equality_certComplexity m).symm.le.trans (certComplexity_le_detComplexity _ true)

/-- Deterministic upper bound: Alice sends `x` and Bob announces the answer, so
`D(EQ_m) ≤ m + 1`. -/
theorem equality_detComplexity_le (m : ℕ) : detComplexity (equality m) ≤ m + 1 :=
  detComplexity_le (hasProtocol_of_card_le _ (by simp))

/-- **Deterministic lower bound.** For `m ≥ 1`, every protocol solving `EQ_m` has depth at least
`m + 1`. -/
theorem le_of_hasProtocol_equality (hm : 0 < m) {c : ℕ} (h : HasProtocol (equality m) c) :
    m + 1 ≤ c := by
  have hz : (equality m).value (fun _ => false) (fun _ => true) = !true := by
    rw [equality_value, Bool.not_true, decide_eq_false_iff_not]
    exact fun h => Bool.false_ne_true (congrFun h ⟨0, hm⟩)
  have := (isFoolingSet_diagonal m).card_add_one_le_two_pow
    (z := (fun _ => false, fun _ => true)) (Set.mem_univ _) hz h
  rw [card_diagonal, Nat.add_one_le_iff] at this
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 this

/-- **`D(EQ_m) = m + 1`** for `m ≥ 1`. -/
theorem equality_detComplexity (hm : 0 < m) : detComplexity (equality m) = m + 1 :=
  le_antisymm (equality_detComplexity_le m)
    (le_of_hasProtocol_equality hm (hasProtocol_detComplexity _))

end CommunicationComplexity.Examples
