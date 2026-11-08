import CommunicationComplexity.NOF.TwoParty
import CommunicationComplexity.Examples.Equality

/-!
# Equality in the NOF model

`NOF_PLAN.md` §2.1, item 7 (Stage 2 in §4); [LS09] Chapter 8 introduction.

* **Three or more players, two bits** (`nofEq_hasNOFProtocol_two`): player `0` writes whether
  all the strings `x i` with `i ≠ 0` are equal, player `1` whether all `x i` with `i ≠ 1` are,
  and the output is the AND. If both bits are `1`, every string equals `x 2`, which both players
  see.
* **Two players, at least `n` bits** (`le_of_hasNOFProtocol_nofEq_two`): through the two-party
  bridge (`NOF/TwoParty.lean`), `nofEq 2 n` is the two-party equality problem, and
  `Examples.equality_le_detComplexity` gives `n ≤ D(EQ_n)`.
* `nofEquality : NofEquality`.
-/

namespace CommunicationComplexity.NOF

open CommunicationComplexity

namespace Model

/-- Player `p` writes whether all the strings it sees are equal. -/
def eqBit {k n : ℕ} (p : Fin k) (x : Fin k → Fin n → Bool) : Bool :=
  decide (∀ i j, i ≠ p → j ≠ p → x i = x j)

theorem blind_eqBit {k n : ℕ} (p : Fin k) :
    Blind (X := fun _ : Fin k => Fin n → Bool) p (eqBit p) :=
  fun x y h => by
    unfold eqBit
    refine decide_eq_decide.2 (forall_congr' fun i => forall_congr' fun j => ?_)
    exact imp_congr_right fun hi => imp_congr_right fun hj => by rw [h i hi, h j hj]

end Model

open Model

/-- **Equality with three or more players in two bits.** -/
theorem nofEq_hasNOFProtocol_two (k n : ℕ) (hk : 3 ≤ k) : HasNOFProtocol (nofEq k n) 2 := by
  let p0 : Fin k := ⟨0, by omega⟩
  let p1 : Fin k := ⟨1, by omega⟩
  let p2 : Fin k := ⟨2, by omega⟩
  have h20 : p2 ≠ p0 := fun h => by simp [p0, p2, Fin.ext_iff] at h
  have h21 : p2 ≠ p1 := fun h => by simp [p1, p2, Fin.ext_iff] at h
  have h01 : p0 ≠ p1 := fun h => by simp [p0, p1, Fin.ext_iff] at h
  refine ⟨.speak p0 (eqBit p0) (blind_eqBit p0) fun b₀ =>
      .speak p1 (eqBit p1) (blind_eqBit p1) fun b₁ => .output (b₀ && b₁),
    by simp [NOFProtocol.depth], fun x _ => ?_⟩
  show (eqBit p0 x && eqBit p1 x) = decide (∀ i j, x i = x j)
  rw [Bool.eq_iff_iff]
  simp only [eqBit, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h₀, h₁⟩
    -- every string equals `x p2`
    have hall : ∀ i, x i = x p2 := fun i => by
      by_cases hi : i = p0
      · exact h₁ i p2 (hi ▸ h01) h21
      · exact h₀ i p2 hi h20
    exact fun i j => (hall i).trans (hall j).symm
  · intro h
    exact ⟨fun i j _ _ => h i j, fun i j _ _ => h i j⟩

/-- `nofEq 2 n`, read as a two-party problem, is two-party equality. -/
def Model.equalityReduction (n : ℕ) : (Examples.equality n).Reduction (nofEq 2 n).toTwoParty where
  mapA := id
  mapB := id
  valid _ _ _ := Set.mem_univ _
  value_eq a b _ := by
    rw [toTwoParty_value_mk2, nofEq_value, Examples.equality_value, id, id]
    refine decide_eq_decide.2 ⟨fun h => by simpa using h 0 1, fun h i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [h]

/-- **Equality with two players costs at least `n` bits.** -/
theorem le_of_hasNOFProtocol_nofEq_two {n c : ℕ} (h : HasNOFProtocol (nofEq 2 n) c) : n ≤ c :=
  (Examples.equality_le_detComplexity n).trans <| detComplexity_le <|
    ((hasNOFProtocol_iff_hasProtocol _ c).1 h).of_reduction (Model.equalityReduction n)

/-- **Equality** ([LS09] Chapter 8): two bits for `k ≥ 3` players, at least `n` for two. -/
theorem nofEquality : NofEquality :=
  ⟨nofEq_hasNOFProtocol_two, fun _ _ h => le_of_hasNOFProtocol_nofEq_two h⟩

end CommunicationComplexity.NOF
