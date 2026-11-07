import CommunicationComplexity.GreaterThan.Interfaces
import CommunicationComplexity.Bounds.DetFoolingSet

/-!
# Greater-than: deterministic and nondeterministic complexity

This file proves Stage 2 of `GREATER_THAN_PLAN.md` (§2.1), following the template of
`Examples/Disjointness.lean` and `Examples/Equality.lean`.

* `Det.isFoolingSet_diagonal`: the diagonal `{(x, x)}` is a `false`-fooling set of size `2 ^ n`.
  For `x ≠ y` one of the cross pairs `(x, y)`, `(y, x)` has value `true`.
* `Det.isFoolingSet_succPairs`: the pairs `(x + 1, x)` with `x + 1 < 2 ^ n` form a `true`-fooling
  set of size `2 ^ n - 1`. For `a < b` the cross pair `(a + 1, b)` has value `false`.
* `gtDetComplexity`: `D(GT_n) = n + 1` for `n ≥ 1` (plan §2.1, item 2). The diagonal together
  with the input `(1, 0)` of value `true` needs `2 ^ n + 1` leaves
  (`IsFoolingSet.card_add_one_le_two_pow`); Alice sends her number and Bob announces the answer.
  `Det.detComplexity_zero`: `D(GT_0) = 0`, so the hypothesis `n ≥ 1` is needed.
* `gtCoverNumber`: `C₀(GT_n) = 2 ^ n` by the rectangles `{x | x ≤ y} × {y}`, and
  `C₁(GT_n) = 2 ^ n - 1` by the rectangles `{x | y < x} × {y}` for `y + 1 < 2 ^ n` (item 3). The
  lower bounds are the fooling sets (`IsFoolingSet.card_le_of_isCover`).
* `gtCertComplexity`: `N₀(GT_n) = ⌈log₂ 2 ^ n⌉ = n` and `N₁(GT_n) = ⌈log₂ (2 ^ n - 1)⌉`
  (`Det.certComplexity_true`), which is `n` for `n ≥ 2` since `2 ^ (n - 1) < 2 ^ n - 1 ≤ 2 ^ n`
  (item 4, via `certComplexity_eq_clog_coverNumber`).
-/

namespace CommunicationComplexity.GreaterThan

open CommunicationComplexity

namespace Det

variable {n : ℕ}

/-! ### Fooling sets -/

/-- The diagonal inputs `(x, x)`, of value `false`. -/
def diagonal (n : ℕ) : Finset (Fin (2 ^ n) × Fin (2 ^ n)) :=
  Finset.univ.map ⟨fun x => (x, x), fun _ _ h => congrArg Prod.fst h⟩

theorem card_diagonal (n : ℕ) : (diagonal n).card = 2 ^ n := by
  simp [diagonal]

/-- The diagonal is a `false`-fooling set: for `x ≠ y`, either `(x, y)` or `(y, x)` has value
`true`. -/
theorem isFoolingSet_diagonal (n : ℕ) : IsFoolingSet (greaterThan n) false (diagonal n) where
  mem p hp := by
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hp
    exact ⟨Set.mem_univ _, show decide (x < x) = false by simp⟩
  fool p hp q hq hne := by
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hp
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hq
    have hxy : (x : ℕ) ≠ y := fun h => hne (by rw [Fin.ext h])
    rcases Nat.lt_or_gt_of_ne hxy with h | h
    · exact Or.inr ⟨Set.mem_univ _, show decide (x < y) = true from decide_eq_true h⟩
    · exact Or.inl ⟨Set.mem_univ _, show decide (y < x) = true from decide_eq_true h⟩

/-- The pairs `(i + 1, i)` for `i < 2 ^ n - 1`, of value `true`. -/
def succPairs (n : ℕ) : Finset (Fin (2 ^ n) × Fin (2 ^ n)) :=
  Finset.univ.map ⟨fun i : Fin (2 ^ n - 1) => (⟨i + 1, by omega⟩, ⟨i, by omega⟩),
    fun i j h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Fin.ext h.2⟩

theorem card_succPairs (n : ℕ) : (succPairs n).card = 2 ^ n - 1 := by
  simp [succPairs]

theorem mem_succPairs {p : Fin (2 ^ n) × Fin (2 ^ n)} :
    p ∈ succPairs n ↔ (p.1 : ℕ) = p.2 + 1 := by
  constructor
  · intro hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hp
    rfl
  · intro h
    have := p.1.isLt
    exact Finset.mem_map.2 ⟨⟨p.2, by omega⟩, Finset.mem_univ _, Prod.ext (Fin.ext h.symm) rfl⟩

/-- The pairs `(i + 1, i)` form a `true`-fooling set: for `a < b`, the cross pair `(a + 1, b)` has
value `false`. -/
theorem isFoolingSet_succPairs (n : ℕ) : IsFoolingSet (greaterThan n) true (succPairs n) where
  mem p hp := by
    refine ⟨Set.mem_univ _, ?_⟩
    simp only [greaterThan_value, decide_eq_true_eq, Fin.lt_def, mem_succPairs.1 hp]
    omega
  fool p hp q hq hne := by
    have hp' := mem_succPairs.1 hp
    have hq' := mem_succPairs.1 hq
    have hpq : (p.2 : ℕ) ≠ q.2 := fun h => hne (Prod.ext (Fin.ext (by omega)) (Fin.ext h))
    simp only [greaterThan_domain, Set.mem_univ, true_and, greaterThan_value, Bool.not_true,
      decide_eq_false_iff_not, Fin.lt_def, hp', hq']
    omega

/-! ### Covers -/

/-- A `false`-cover by the `2 ^ n` rectangles `{x | x ≤ y} × {y}`. -/
theorem hasCover_false (n : ℕ) : HasCover (greaterThan n) false (2 ^ n) := by
  let R : Fin (2 ^ n) → Set (Fin (2 ^ n)) × Set (Fin (2 ^ n)) := fun y => ({x | x ≤ y}, {y})
  refine IsCover.hasCover (R := R) ⟨?_, ?_⟩ (by simp)
  · rintro y x (hx : x ≤ y) y' (rfl : y' = y) -
    simpa using hx
  · intro x y _ hb
    exact ⟨y, show x ≤ y by simpa using hb, rfl⟩

/-- A `true`-cover by the `2 ^ n - 1` rectangles `{x | y < x} × {y}` for `y + 1 < 2 ^ n`. -/
theorem hasCover_true (n : ℕ) : HasCover (greaterThan n) true (2 ^ n - 1) := by
  let R : Fin (2 ^ n - 1) → Set (Fin (2 ^ n)) × Set (Fin (2 ^ n)) := fun i =>
    ({x | (i : ℕ) < x}, {y | (y : ℕ) = i})
  refine IsCover.hasCover (R := R) ⟨?_, ?_⟩ (by simp)
  · rintro i x (hx : (i : ℕ) < x) y (hy : (y : ℕ) = i) -
    simp only [greaterThan_value, decide_eq_true_eq, Fin.lt_def]
    omega
  · intro x y _ hb
    simp only [greaterThan_value, decide_eq_true_eq, Fin.lt_def] at hb
    exact ⟨⟨y, by omega⟩, hb, rfl⟩

/-- **`C₀(GT_n) = 2 ^ n`.** -/
theorem coverNumber_false (n : ℕ) : coverNumber (greaterThan n) false = 2 ^ n := by
  apply le_antisymm (coverNumber_le (hasCover_false n))
  obtain ⟨R, hR⟩ := hasCover_coverNumber (greaterThan n) false
  simpa [card_diagonal] using (isFoolingSet_diagonal n).card_le_of_isCover hR

/-- **`C₁(GT_n) = 2 ^ n - 1`.** -/
theorem coverNumber_true (n : ℕ) : coverNumber (greaterThan n) true = 2 ^ n - 1 := by
  apply le_antisymm (coverNumber_le (hasCover_true n))
  obtain ⟨R, hR⟩ := hasCover_coverNumber (greaterThan n) true
  simpa [card_succPairs] using (isFoolingSet_succPairs n).card_le_of_isCover hR

/-! ### Certificate complexity -/

/-- **`N₀(GT_n) = n`.** -/
theorem certComplexity_false (n : ℕ) : certComplexity (greaterThan n) false = n := by
  rw [certComplexity_eq_clog_coverNumber, coverNumber_false, Nat.clog_pow 2 n Nat.one_lt_two]

/-- **`N₁(GT_n) = ⌈log₂ (2 ^ n - 1)⌉`**, for every `n`. -/
theorem certComplexity_true (n : ℕ) :
    certComplexity (greaterThan n) true = Nat.clog 2 (2 ^ n - 1) := by
  rw [certComplexity_eq_clog_coverNumber, coverNumber_true]

/-- `⌈log₂ (2 ^ n - 1)⌉ = n` for `n ≥ 2`, since `2 ^ (n - 1) < 2 ^ n - 1 ≤ 2 ^ n`. -/
theorem clog_two_pow_sub_one (hn : 2 ≤ n) : Nat.clog 2 (2 ^ n - 1) = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  apply le_antisymm (Nat.clog_le_of_le_pow (Nat.sub_le _ _))
  rw [Nat.add_one_le_iff, Nat.lt_clog_iff_pow_lt Nat.one_lt_two, pow_succ]
  have : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-! ### Deterministic complexity -/

/-- **Deterministic lower bound.** For `n ≥ 1`, every protocol solving `GT_n` has depth at least
`n + 1`: the diagonal and the input `(1, 0)`, of value `true`, need `2 ^ n + 1` leaves. -/
theorem le_of_hasProtocol (hn : 0 < n) {c : ℕ} (h : HasProtocol (greaterThan n) c) :
    n + 1 ≤ c := by
  have h1 : 1 < 2 ^ n := Nat.one_lt_two_pow hn.ne'
  have hz : (greaterThan n).value ⟨1, h1⟩ ⟨0, by omega⟩ = !false := by
    simp [Fin.lt_def]
  have := (isFoolingSet_diagonal n).card_add_one_le_two_pow
    (z := (⟨1, h1⟩, ⟨0, by omega⟩)) (Set.mem_univ _) hz h
  rw [card_diagonal, Nat.add_one_le_iff] at this
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 this

/-- Deterministic upper bound: Alice sends her number and Bob announces the answer, so
`D(GT_n) ≤ n + 1`. -/
theorem detComplexity_le (n : ℕ) : detComplexity (greaterThan n) ≤ n + 1 :=
  CommunicationComplexity.detComplexity_le (hasProtocol_of_card_le _ (by simp))

/-- `GT_0` is constant, so `D(GT_0) = 0`: the hypothesis `n ≥ 1` of `gtDetComplexity` is
needed. -/
theorem detComplexity_zero : detComplexity (greaterThan 0) = 0 := by
  have : greaterThan 0 = Problem.total fun _ _ => false := by
    have h0 : ∀ x y : Fin (2 ^ 0), ¬ y < x := by decide
    refine Problem.ext rfl ?_
    funext x y
    simp [greaterThan, h0 x y]
  rw [this]
  exact Nat.le_zero.1 (CommunicationComplexity.detComplexity_le (hasProtocol_total_const false))

end Det

/-- **`D(GT_n) = n + 1`** for `n ≥ 1`. -/
theorem gtDetComplexity : GtDetComplexity := fun _ hn =>
  le_antisymm (Det.detComplexity_le _) (Det.le_of_hasProtocol hn (hasProtocol_detComplexity _))

/-- **`C₀(GT_n) = 2 ^ n` and `C₁(GT_n) = 2 ^ n - 1`**, for every `n`. -/
theorem gtCoverNumber : GtCoverNumber := fun n =>
  ⟨Det.coverNumber_false n, Det.coverNumber_true n⟩

/-- **`N₀(GT_n) = n`** for every `n`, and **`N₁(GT_n) = n`** for `n ≥ 2`. -/
theorem gtCertComplexity : GtCertComplexity := fun n =>
  ⟨Det.certComplexity_false n, fun hn => by
    rw [Det.certComplexity_true, Det.clog_two_pow_sub_one hn]⟩

end CommunicationComplexity.GreaterThan
