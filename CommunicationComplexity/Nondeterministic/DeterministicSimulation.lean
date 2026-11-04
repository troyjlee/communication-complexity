import CommunicationComplexity.Nondeterministic.Cover
import CommunicationComplexity.Protocol.Compose

/-!
# Deterministic protocols from two-sided certificates

**Aho–Ullman–Yannakakis.** For a total problem with `0`-certificates of length `a` and
`1`-certificates of length `b`, there is a deterministic protocol of depth `(a + 1) (b + 2)`
(`hasProtocol_of_hasCertificates_false_true`). So `D(P) ≤ (N₀(P) + 1)(N₁(P) + 2)`
(`detComplexity_le_certComplexity_mul`).

**Protocol.** Certificates index rectangles: the `0`-rectangle `u` is
`{x | S₀.checkA x u} × {y | S₀.checkB y u}`, and similarly the `1`-rectangles `w`. A `0`-rectangle
and a `1`-rectangle are disjoint, because the problem is total. So they share no row
(`RowDisj`) or share no column (`ColDisj`). The parties keep a public set `s` of `0`-rectangles,
initially all `2^a` of them. Every `0`-rectangle containing the input stays in `s`. In a round:
* Alice looks for a `1`-rectangle `w` containing her row such that at least half of `s` shares no
  row with `w`. If she finds one, she sends `1` and the name of `w` (`b` bits). Both then drop
  the rectangles sharing no row with `w`; none of them contains the input.
* Otherwise she sends `0`, and Bob does the same with columns.
* If neither finds one, the input is in no `1`-rectangle, and the answer is `0`.
* If `s` becomes empty, the input is in no `0`-rectangle, and the answer is `1`.

Each successful round halves `s`, so there are at most `a + 1` rounds of at most `b + 2` bits.

The theorem needs totality. For promise problems a `0`-rectangle and a `1`-rectangle can overlap
on invalid inputs, and the argument fails.
-/

namespace CommunicationComplexity

open Protocol

variable {X Y : Type*} {P : Problem X Y} {a b : ℕ}

namespace AUY

variable (S₀ : CertificateSystem P false a) (S₁ : CertificateSystem P true b)

/-- The `0`-rectangle `u` and the `1`-rectangle `w` share no row. -/
def RowDisj (u : Fin a → Bool) (w : Fin b → Bool) : Prop :=
  ∀ x, ¬ (S₀.checkA x u ∧ S₁.checkA x w)

/-- The `0`-rectangle `u` and the `1`-rectangle `w` share no column. -/
def ColDisj (u : Fin a → Bool) (w : Fin b → Bool) : Prop :=
  ∀ y, ¬ (S₀.checkB y u ∧ S₁.checkB y w)

/-- For a total problem, a `0`-rectangle and a `1`-rectangle share no row or share no column. -/
theorem rowDisj_or_colDisj (hP : P.domain = Set.univ) (u : Fin a → Bool) (w : Fin b → Bool) :
    RowDisj S₀ S₁ u w ∨ ColDisj S₀ S₁ u w := by
  by_contra h
  rw [not_or] at h
  obtain ⟨hr, hc⟩ := h
  simp only [RowDisj, ColDisj, not_forall, not_not] at hr hc
  obtain ⟨x, hx0, hx1⟩ := hr
  obtain ⟨y, hy0, hy1⟩ := hc
  have hv : (x, y) ∈ P.domain := hP ▸ Set.mem_univ _
  have h0 := (S₀.correct x y hv).2 ⟨u, hx0, hy0⟩
  have h1 := (S₁.correct x y hv).2 ⟨w, hx1, hy1⟩
  rw [h0] at h1
  exact absurd h1 (by decide)

open Classical in
/-- Alice can name `w`: her row lies in the `1`-rectangle `w`, and at least half of `s` shares no
row with `w`. -/
def GoodA (s : Finset (Fin a → Bool)) (x : X) (w : Fin b → Bool) : Prop :=
  S₁.checkA x w ∧ s.card ≤ 2 * (s.filter fun u => RowDisj S₀ S₁ u w).card

open Classical in
/-- Bob can name `w`: his column lies in the `1`-rectangle `w`, and at least half of `s` shares
no column with `w`. -/
def GoodB (s : Finset (Fin a → Bool)) (y : Y) (w : Fin b → Bool) : Prop :=
  S₁.checkB y w ∧ s.card ≤ 2 * (s.filter fun u => ColDisj S₀ S₁ u w).card

open Classical in
/-- The protocol with `r` rounds left and remaining `0`-rectangles `s`. -/
noncomputable def proto : ℕ → Finset (Fin a → Bool) → Protocol X Y Bool
  | 0, _ => output true
  | r + 1, s =>
    if s = ∅ then output true else
    alice (fun x => decide (∃ w, GoodA S₀ S₁ s x w)) fun β =>
      if β then
        aliceSends b (fun x => if h : ∃ w, GoodA S₀ S₁ s x w then h.choose else fun _ => false)
          fun w => proto r (s.filter fun u => ¬ RowDisj S₀ S₁ u w)
      else
        bob (fun y => decide (∃ w, GoodB S₀ S₁ s y w)) fun β' =>
          if β' then
            bobSends b (fun y => if h : ∃ w, GoodB S₀ S₁ s y w then h.choose else fun _ => false)
              fun w => proto r (s.filter fun u => ¬ ColDisj S₀ S₁ u w)
          else output false

theorem depth_proto_le (r : ℕ) (s : Finset (Fin a → Bool)) :
    (proto S₀ S₁ r s).depth ≤ r * (b + 2) := by
  classical
  induction r generalizing s with
  | zero => simp [proto, depth]
  | succ r ih =>
    simp only [proto]
    split_ifs with hs
    · simp [depth]
    · have hA := depth_aliceSends_le (O := Bool) (Y := Y) b
        (fun x => if h : ∃ w, GoodA S₀ S₁ s x w then h.choose else fun _ => false)
        (fun w => proto S₀ S₁ r (s.filter fun u => ¬ RowDisj S₀ S₁ u w)) (fun w => ih _)
      have hB := depth_bobSends_le (O := Bool) (X := X) b
        (fun y => if h : ∃ w, GoodB S₀ S₁ s y w then h.choose else fun _ => false)
        (fun w => proto S₀ S₁ r (s.filter fun u => ¬ ColDisj S₀ S₁ u w)) (fun w => ih _)
      simp only [depth, Bool.false_eq_true, ite_false, ite_true]
      rw [Nat.succ_mul]
      omega

/-- If no `0`-rectangle contains `(x, y)`, the answer is `true`. -/
theorem value_eq_true (hP : P.domain = Set.univ) {x : X} {y : Y}
    (h : ∀ u, ¬ (S₀.checkA x u ∧ S₀.checkB y u)) : P.value x y = true := by
  have hv : (x, y) ∈ P.domain := hP ▸ Set.mem_univ _
  by_contra hne
  obtain ⟨u, hu⟩ := (S₀.correct x y hv).1 (by simpa using hne)
  exact h u hu

theorem run_proto (hP : P.domain = Set.univ) (x : X) (y : Y) (r : ℕ)
    (s : Finset (Fin a → Bool)) (hinv : ∀ u, S₀.checkA x u → S₀.checkB y u → u ∈ s)
    (hcard : s.card < 2 ^ r) : (proto S₀ S₁ r s).run x y = P.value x y := by
  classical
  induction r generalizing s with
  | zero =>
    have hs : s = ∅ := Finset.card_eq_zero.1 (by simpa using hcard)
    rw [value_eq_true S₀ hP fun u hu => by simpa [hs] using hinv u hu.1 hu.2]
    simp [proto, run]
  | succ r ih =>
    by_cases hs : s = ∅
    · rw [value_eq_true S₀ hP fun u hu => by simpa [hs] using hinv u hu.1 hu.2]
      simp [proto, run, hs]
    have halve : ∀ (p : (Fin a → Bool) → Prop) [DecidablePred p],
        s.card ≤ 2 * (s.filter p).card → (s.filter fun u => ¬ p u).card < 2 ^ r := by
      intro p _ hp
      have := Finset.card_filter_add_card_filter_not (s := s) p
      rw [pow_succ] at hcard
      omega
    by_cases hA : ∃ w, GoodA S₀ S₁ s x w
    · -- Alice names a `1`-rectangle containing her row.
      simp only [proto, hs, ite_false, run, hA, decide_true, ite_true, run_aliceSends]
      refine ih _ (fun u hu₀ hu₁ => ?_) (halve _ hA.choose_spec.2)
      refine Finset.mem_filter.2 ⟨hinv u hu₀ hu₁, fun hdisj => ?_⟩
      exact hdisj x ⟨hu₀, hA.choose_spec.1⟩
    by_cases hB : ∃ w, GoodB S₀ S₁ s y w
    · -- Bob names a `1`-rectangle containing his column.
      simp only [proto, hs, ite_false, run, hA, decide_false, Bool.false_eq_true, hB,
        decide_true, ite_true, run_bobSends]
      refine ih _ (fun u hu₀ hu₁ => ?_) (halve _ hB.choose_spec.2)
      refine Finset.mem_filter.2 ⟨hinv u hu₀ hu₁, fun hdisj => ?_⟩
      exact hdisj y ⟨hu₁, hB.choose_spec.1⟩
    · -- Neither can: the input lies in no `1`-rectangle.
      simp only [proto, hs, ite_false, run, hA, decide_false, Bool.false_eq_true, hB]
      have hv : (x, y) ∈ P.domain := hP ▸ Set.mem_univ _
      by_contra hne
      have hval : P.value x y = true := by simpa using Ne.symm hne
      obtain ⟨w, hwx, hwy⟩ := (S₁.correct x y hv).1 hval
      have hcover : s.card ≤ (s.filter fun u => RowDisj S₀ S₁ u w).card +
          (s.filter fun u => ColDisj S₀ S₁ u w).card := by
        refine (Finset.card_le_card fun u hu => ?_).trans (Finset.card_union_le _ _)
        rcases rowDisj_or_colDisj S₀ S₁ hP u w with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, h⟩)
      by_cases hrow : s.card ≤ 2 * (s.filter fun u => RowDisj S₀ S₁ u w).card
      · exact hA ⟨w, hwx, hrow⟩
      · exact hB ⟨w, hwy, by omega⟩

end AUY

/-- **Aho–Ullman–Yannakakis.** A total problem with `0`-certificates of length `a` and
`1`-certificates of length `b` has a deterministic protocol of depth `(a + 1)(b + 2)`. -/
theorem hasProtocol_of_hasCertificates_false_true (hP : P.domain = Set.univ)
    (h₀ : HasCertificates P false a) (h₁ : HasCertificates P true b) :
    HasProtocol P ((a + 1) * (b + 2)) := by
  classical
  obtain ⟨S₀⟩ := h₀
  obtain ⟨S₁⟩ := h₁
  refine ⟨AUY.proto S₀ S₁ (a + 1) Finset.univ, AUY.depth_proto_le S₀ S₁ _ _,
    fun x y _ => AUY.run_proto S₀ S₁ hP x y _ _ (fun u _ _ => Finset.mem_univ u) ?_⟩
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self a)

/-- **Aho–Ullman–Yannakakis**, as complexities: `D(P) ≤ (N₀(P) + 1)(N₁(P) + 2)` for total `P`. -/
theorem detComplexity_le_certComplexity_mul [Finite X] [Finite Y] (hP : P.domain = Set.univ) :
    detComplexity P ≤ (certComplexity P false + 1) * (certComplexity P true + 2) :=
  detComplexity_le (hasProtocol_of_hasCertificates_false_true hP
    (hasCertificates_certComplexity P false) (hasCertificates_certComplexity P true))

end CommunicationComplexity
