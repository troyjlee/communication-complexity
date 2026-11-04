import CommunicationComplexity.Bounds.DetFoolingSet

/-!
# Disjointness

`disjointness n` asks whether Alice's and Bob's subsets of `Fin n` are disjoint. The value
`true` means disjoint.

* `le_of_hasProtocol_disjointness`, `disjointness_detComplexity`: `D(DISJ_n) = n + 1` for
  `n ≥ 1`. The complementary pairs `(A, Aᶜ)` form a `1`-fooling set of size `2 ^ n`
  (`isFoolingSet_complementPairs`). The input `(univ, univ)` has value `0`, so a protocol needs
  `2 ^ n + 1` leaves (`IsFoolingSet.card_add_one_le_two_pow`). For the upper bound Alice sends
  her set in `n` bits and Bob announces the answer. For `n = 0` the problem is constant and
  `D(DISJ_0) = 0`; `le_detComplexity_disjointness` gives `n ≤ D(DISJ_n)` for every `n`.
* `disjointness_certComplexity`: `N₁(DISJ_n) = n`, and `coverNumber_disjointness`:
  `C₁(DISJ_n) = 2 ^ n`.
* `disjointness_certComplexity_false`: `N₀(DISJ_n) = ⌈log₂ n⌉`. The certificate names a common
  element, using the `0`-cover by the `n` rectangles `{x | i ∈ x} × {y | i ∈ y}`. The lower
  bound uses the `0`-fooling set of pairs `({i}, {i})`.
-/

namespace CommunicationComplexity.Examples

open CommunicationComplexity Finset

/-- Disjointness of subsets of `Fin n`: a total problem with value `true` iff `x` and `y` are
disjoint. -/
def disjointness (n : ℕ) : Problem (Finset (Fin n)) (Finset (Fin n)) :=
  Problem.total fun x y => decide (Disjoint x y)

variable {n : ℕ}

@[simp] theorem disjointness_domain : (disjointness n).domain = Set.univ := rfl

@[simp] theorem disjointness_value (x y : Finset (Fin n)) :
    (disjointness n).value x y = decide (Disjoint x y) :=
  rfl

theorem card_finset_fin (n : ℕ) : Fintype.card (Finset (Fin n)) = 2 ^ n := by
  simp

/-! ### The `1`-side: complementary pairs -/

/-- The complementary pairs `(A, Aᶜ)`: `2 ^ n` inputs with value `true`. -/
def complementPairs (n : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  univ.map ⟨fun A => (A, Aᶜ), fun _ _ h => congrArg Prod.fst h⟩

theorem card_complementPairs (n : ℕ) : (complementPairs n).card = 2 ^ n := by
  simp [complementPairs]

theorem mem_complementPairs {p : Finset (Fin n) × Finset (Fin n)} :
    p ∈ complementPairs n ↔ p.2 = p.1ᶜ := by
  constructor
  · intro hp
    obtain ⟨A, -, rfl⟩ := Finset.mem_map.1 hp
    rfl
  · obtain ⟨A, B⟩ := p
    rintro (rfl : B = Aᶜ)
    exact Finset.mem_map.2 ⟨A, Finset.mem_univ _, rfl⟩

/-- The complementary pairs form a `1`-fooling set. For `A ≠ B`, say `A ⊄ B`; then the cross
pair `(A, Bᶜ)` intersects. -/
theorem isFoolingSet_complementPairs (n : ℕ) :
    IsFoolingSet (disjointness n) true (complementPairs n) where
  mem p hp := ⟨Set.mem_univ _, by
    rw [disjointness_value, mem_complementPairs.1 hp, decide_eq_true_iff]
    exact disjoint_compl_right⟩
  fool p hp q hq hne := by
    have hp' := mem_complementPairs.1 hp
    have hq' := mem_complementPairs.1 hq
    by_cases hpq : p.1 ⊆ q.1
    · have hqp : ¬ q.1 ⊆ p.1 := fun hqp => by
        have h1 : p.1 = q.1 := subset_antisymm hpq hqp
        exact hne (Prod.ext h1 (by rw [hp', hq', h1]))
      refine Or.inr ⟨Set.mem_univ _, ?_⟩
      rw [disjointness_value, hp', Bool.not_true, decide_eq_false_iff_not, disjoint_compl_right_iff]
      exact hqp
    · refine Or.inl ⟨Set.mem_univ _, ?_⟩
      rw [disjointness_value, hq', Bool.not_true, decide_eq_false_iff_not, disjoint_compl_right_iff]
      exact hpq

/-- Upper bound: the certificate is Alice's set, written in `n` bits. -/
theorem disjointness_hasCertificates (n : ℕ) : HasCertificates (disjointness n) true n :=
  hasCertificates_of_card_le _ _ (card_finset_fin n).le

/-- **`N₁(DISJ_n) = n`.** -/
theorem disjointness_certComplexity (n : ℕ) : certComplexity (disjointness n) true = n := by
  apply le_antisymm (certComplexity_le (disjointness_hasCertificates n))
  have := (isFoolingSet_complementPairs n).clog_card_le_certComplexity
  rwa [card_complementPairs, Nat.clog_pow 2 n Nat.one_lt_two] at this

/-- **`C₁(DISJ_n) = 2 ^ n`.** -/
theorem coverNumber_disjointness (n : ℕ) : coverNumber (disjointness n) true = 2 ^ n := by
  apply le_antisymm
  · exact coverNumber_le (hasCertificates_iff_hasCover.1 (disjointness_hasCertificates n))
  · obtain ⟨R, hR⟩ := hasCover_coverNumber (disjointness n) true
    simpa [card_complementPairs] using (isFoolingSet_complementPairs n).card_le_of_isCover hR

/-! ### The deterministic complexity -/

/-- The full sets intersect when `n ≥ 1`. -/
theorem not_disjoint_univ (hn : 0 < n) : ¬ Disjoint (univ : Finset (Fin n)) univ := fun hd =>
  Finset.disjoint_left.1 hd (Finset.mem_univ ⟨0, hn⟩) (Finset.mem_univ _)

/-- **Deterministic lower bound.** For `n ≥ 1`, every protocol solving `DISJ_n` has depth at least
`n + 1`. -/
theorem le_of_hasProtocol_disjointness (hn : 0 < n) {c : ℕ}
    (h : HasProtocol (disjointness n) c) : n + 1 ≤ c := by
  have hz : (disjointness n).value univ univ = !true := by
    rw [disjointness_value, Bool.not_true, decide_eq_false_iff_not]
    exact not_disjoint_univ hn
  have := (isFoolingSet_complementPairs n).card_add_one_le_two_pow (z := (univ, univ))
    (Set.mem_univ _) hz h
  rw [card_complementPairs, Nat.add_one_le_iff] at this
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 this

/-- Deterministic upper bound: Alice sends her set and Bob announces the answer, so
`D(DISJ_n) ≤ n + 1`. -/
theorem disjointness_detComplexity_le (n : ℕ) : detComplexity (disjointness n) ≤ n + 1 :=
  detComplexity_le (hasProtocol_of_card_le _ (card_finset_fin n).le)

/-- **`D(DISJ_n) = n + 1`** for `n ≥ 1`. -/
theorem disjointness_detComplexity (hn : 0 < n) : detComplexity (disjointness n) = n + 1 :=
  le_antisymm (disjointness_detComplexity_le n)
    (le_of_hasProtocol_disjointness hn (hasProtocol_detComplexity _))

/-- `n ≤ D(DISJ_n)` for every `n`, through `N₁ ≤ D`. -/
theorem le_detComplexity_disjointness (n : ℕ) : n ≤ detComplexity (disjointness n) :=
  (disjointness_certComplexity n).symm.le.trans (certComplexity_le_detComplexity _ true)

/-- `DISJ_0` is constant, so `D(DISJ_0) = 0`: the hypothesis `n ≥ 1` above is needed. -/
theorem disjointness_zero_detComplexity : detComplexity (disjointness 0) = 0 := by
  have : disjointness 0 = Problem.total fun _ _ => true := by
    ext ⟨x, y⟩ <;> simp [disjointness, Subsingleton.elim x ∅]
  rw [this]
  exact Nat.le_zero.1 (detComplexity_le (hasProtocol_total_const true))

/-! ### The `0`-side: a common element -/

/-- A `0`-cover by `n` rectangles: `{x | i ∈ x} × {y | i ∈ y}`. -/
theorem disjointness_hasCover_false (n : ℕ) : HasCover (disjointness n) false n := by
  let R : Fin n → Set (Finset (Fin n)) × Set (Finset (Fin n)) := fun i =>
    ({x | i ∈ x}, {y | i ∈ y})
  refine IsCover.hasCover (R := R) ⟨?_, ?_⟩ (by simp)
  · rintro i x (hx : i ∈ x) y (hy : i ∈ y) -
    rw [disjointness_value, decide_eq_false_iff_not]
    exact fun hd => Finset.disjoint_left.1 hd hx hy
  · intro x y _ hb
    rw [disjointness_value, decide_eq_false_iff_not, Finset.not_disjoint_iff] at hb
    obtain ⟨i, hx, hy⟩ := hb
    exact ⟨i, hx, hy⟩

/-- `N₀(DISJ_n) ≤ ⌈log₂ n⌉`, via the certificate/cover equivalence. -/
theorem disjointness_hasCertificates_false (n : ℕ) :
    HasCertificates (disjointness n) false (Nat.clog 2 n) :=
  hasCertificates_iff_hasCover.2
    ((disjointness_hasCover_false n).mono (Nat.le_pow_clog Nat.one_lt_two _))

/-- The pairs `({i}, {i})`: `n` inputs with value `false`. -/
def singletonPairs (n : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  univ.map ⟨fun i => ({i}, {i}), fun _ _ h => Finset.singleton_injective (congrArg Prod.fst h)⟩

theorem card_singletonPairs (n : ℕ) : (singletonPairs n).card = n := by
  simp [singletonPairs]

/-- The pairs `({i}, {i})` form a `0`-fooling set: for `i ≠ j`, `{i}` and `{j}` are
disjoint. -/
theorem isFoolingSet_singletonPairs (n : ℕ) :
    IsFoolingSet (disjointness n) false (singletonPairs n) where
  mem p hp := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hp
    refine ⟨Set.mem_univ _, ?_⟩
    show decide (Disjoint ({i} : Finset (Fin n)) {i}) = false
    simp
  fool p hp q hq hne := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hq
    have hij : i ≠ j := fun h => hne (by rw [h])
    refine Or.inl ⟨Set.mem_univ _, ?_⟩
    show decide (Disjoint ({i} : Finset (Fin n)) {j}) = !false
    simpa using hij

/-- **`N₀(DISJ_n) = ⌈log₂ n⌉`.** -/
theorem disjointness_certComplexity_false (n : ℕ) :
    certComplexity (disjointness n) false = Nat.clog 2 n := by
  apply le_antisymm (certComplexity_le (disjointness_hasCertificates_false n))
  have := (isFoolingSet_singletonPairs n).clog_card_le_certComplexity
  rwa [card_singletonPairs] at this

end CommunicationComplexity.Examples
