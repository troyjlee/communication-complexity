import CommunicationComplexity.Bounds.SubpolyRank.Construct.Stages.Fits

/-!
# The variable layout of the stage process (§4.1–§4.2, §4.7)

The names of all coordinates of Luo's stage process are fixed in advance: they depend only on the
stage, the cycle and the grade, never on the values (§4.7, lines 853–855: "The coordinate names
depend only on the base and earlier rounds of their own cycle"). A `Layout` on a finite type `τ`
records them:

* `ι : Fin r → τ`, the `r` initial variables, of grade one (line 509);
* `old j c`, the variables present at the start of cycle `c` of stage `j` (`2 ≤ j ≤ m`,
  `c ≤ N_*`); `old j 0` is the base of stage `j`, i.e. the final variables of stage `j - 1`, and
  `old 2 0` consists of the initial variables (no appends at stage one, line 534);
* `room j c`, the fresh names on which cycle `c` of stage `j` appends, disjoint from `old j c`;
* the coordinate counts of `CycleHyps`: at most `r^{C_j g}` base variables of grade `g`, and at
  least `r^{(C_j + cK E) g}` room names of each grade `g ≤ G_j`;
* `old (m + 1) 0`, the final variables, is everything.

The stages with cycles are indexed `j = jp + 1` with `1 ≤ jp` and `jp + 1 ≤ m`, as in
`CycleOutcome`. `Layout.map` transports a layout along an equivalence of types.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Stages

open Heat

/-- **The variable layout** of the stage process: the names, grades and the per-stage and
per-cycle variable sets, with the coordinate counts of `CycleHyps`. -/
structure Layout (cs : ℝ) (r : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] where
  /-- The grades. -/
  gr : τ → ℕ
  /-- The initial variables. -/
  ι : Fin r → τ
  /-- The variables at the start of cycle `c` of stage `j`. -/
  old : ℕ → ℕ → Finset τ
  /-- The fresh names of cycle `c` of stage `j`. -/
  room : ℕ → ℕ → Finset τ
  /-- The exponent of the base counts at stage `j`. -/
  C : ℕ → ℕ
  gr_pos : ∀ v, 1 ≤ gr v
  ι_inj : Function.Injective ι
  gr_ι : ∀ c, gr (ι c) = 1
  old_init : ∀ v, v ∈ old 2 0 ↔ ∃ c, ι c = v
  old_succ : ∀ jp c, 1 ≤ jp → jp + 1 ≤ pm cs r → c < nStar (pE cs r) →
    old (jp + 1) (c + 1) = old (jp + 1) c ∪ room (jp + 1) c
  room_disj : ∀ jp c, 1 ≤ jp → jp + 1 ≤ pm cs r → c < nStar (pE cs r) →
    Disjoint (room (jp + 1) c) (old (jp + 1) c)
  old_next : ∀ jp, 1 ≤ jp → jp + 1 ≤ pm cs r →
    old (jp + 2) 0 = old (jp + 1) (nStar (pE cs r))
  base_grade : ∀ jp, 1 ≤ jp → jp + 1 ≤ pm cs r → ∀ v ∈ old (jp + 1) 0, gr v ≤ pG cs r jp
  base_card : ∀ jp, 1 ≤ jp → jp + 1 ≤ pm cs r → ∀ g : ℕ, 1 ≤ g →
    ((old (jp + 1) 0).filter (gr · = g)).card ≤ r ^ (C (jp + 1) * g)
  room_card : ∀ jp c, 1 ≤ jp → jp + 1 ≤ pm cs r → c < nStar (pE cs r) → ∀ g : ℕ, 1 ≤ g →
    g ≤ pG cs r (jp + 1) →
    r ^ ((C (jp + 1) + cK (pE cs r)) * g) ≤ ((room (jp + 1) c).filter (gr · = g)).card
  old_final : old (pm cs r + 1) 0 = Finset.univ

namespace Layout

variable {cs : ℝ} {r : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] (Λ : Layout cs r τ)

/-- Within a stage the variable sets increase. -/
theorem old_mono {jp : ℕ} (hjp : 1 ≤ jp) (hjm : jp + 1 ≤ pm cs r) :
    ∀ c, c ≤ nStar (pE cs r) → Λ.old (jp + 1) 0 ⊆ Λ.old (jp + 1) c := by
  intro c
  induction c with
  | zero => intro _; exact le_rfl
  | succ c ih =>
    intro hc
    rw [Λ.old_succ jp c hjp hjm (by omega)]
    exact (ih (by omega)).trans Finset.subset_union_left

/-- **Transport** of a layout along an equivalence of types. -/
def map {τ' : Type} [Fintype τ'] [DecidableEq τ'] (e : τ ≃ τ') : Layout cs r τ' where
  gr := Λ.gr ∘ e.symm
  ι := e ∘ Λ.ι
  old j c := (Λ.old j c).map e.toEmbedding
  room j c := (Λ.room j c).map e.toEmbedding
  C := Λ.C
  gr_pos v := Λ.gr_pos _
  ι_inj := e.injective.comp Λ.ι_inj
  gr_ι c := by simp [Λ.gr_ι]
  old_init v := by
    rw [Finset.mem_map_equiv, Λ.old_init]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, by simp [hc]⟩
    · rintro ⟨c, hc⟩; exact ⟨c, by simp [← hc]⟩
  old_succ jp c h1 h2 h3 := by rw [Λ.old_succ jp c h1 h2 h3, Finset.map_union]
  room_disj jp c h1 h2 h3 := (Finset.disjoint_map _).2 (Λ.room_disj jp c h1 h2 h3)
  old_next jp h1 h2 := by rw [Λ.old_next jp h1 h2]
  base_grade jp h1 h2 v hv := by
    rw [Finset.mem_map_equiv] at hv
    exact Λ.base_grade jp h1 h2 _ hv
  base_card jp h1 h2 g hg := by
    rw [Finset.filter_map, Finset.card_map]
    convert Λ.base_card jp h1 h2 g hg using 3
    simp
  room_card jp c h1 h2 h3 g hg hgG := by
    rw [Finset.filter_map, Finset.card_map]
    convert Λ.room_card jp c h1 h2 h3 g hg hgG using 3
    simp
  old_final := by rw [Λ.old_final]; exact Finset.map_univ_equiv e

end Layout

end CommunicationComplexity.SubpolyRank.Construct.Stages
