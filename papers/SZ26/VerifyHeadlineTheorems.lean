import CommunicationComplexity.Bounds.CubeRootRank.ProductRectangle
import CommunicationComplexity.Bounds.CubeRootRank.SingularRank
import CommunicationComplexity.Bounds.CubeRootRank.InformationIdentities
import CommunicationComplexity.Bounds.CubeRootRank.GaussianFock

/-! # Song–Zhang, the cube-root rank bound: checking the headline statements

Each `check_…` theorem below restates a statement shown in `README.md` in this folder word for
word and proves it by citing the library. If this file compiles, the library proves exactly
these statements. After each theorem, `#print axioms`, guarded by `#guard_msgs`, confirms that
the proof uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`): no
`sorry` and no extra assumption.

The last sections prove the small facts that the reader relies on: the two targets with their
definitions unfolded, the rectangle lemma in the general form and in the paper's form (rank
equal to the parameter), that the hypotheses `Nonempty X`, `Nonempty Y` follow from `1 ≤ r`,
that a probability law lives on a nonempty type, that `rate r > 0` for `r ≥ 1`, that the depth
of a protocol bounds the bits it sends on every input, and the example protocol of the reading
guide.

Run from the root of the repository, after building the library (see `README.md` in this
folder):

    lake env lean papers/SZ26/VerifyHeadlineTheorems.lean
-/

set_option autoImplicit false

namespace SZ26HeadlineVerification

open CommunicationComplexity CommunicationComplexity.CubeRootRank

universe u v

/-! ## `Bounds/CubeRootRank/ProductRectangle.lean` -/

section ProductRectangle

open Matrix
open scoped MatrixOrder InnerProductSpace

theorem check_mainBound : MainBound.{u, v} := CommunicationComplexity.CubeRootRank.mainBound

/-- info: 'SZ26HeadlineVerification.check_mainBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SZ26HeadlineVerification.check_mainBound

theorem check_preparedRectBound : PreparedRectBound.{u, v} :=
  CommunicationComplexity.CubeRootRank.preparedRectBound

/-- info: 'SZ26HeadlineVerification.check_preparedRectBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SZ26HeadlineVerification.check_preparedRectBound

/-- `MainBound` with its definition unfolded. -/
theorem check_mainBound_unfolded :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y]
        [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
        let r := (boolMatrix ℝ f).rank
        1 ≤ r →
          (detComplexity (Problem.total f) : ℝ) ≤ C * rate r ∧
          ∀ (μ : FinDist X) (ν : FinDist Y),
            ∃ (A : Set X) (B : Set Y) (b : Bool),
              IsMonoRect (Problem.total f) b A B ∧
              Real.exp (-(C * rate r)) ≤ μ.eventMass A * ν.eventMass B :=
  CommunicationComplexity.CubeRootRank.mainBound

/-- info: 'SZ26HeadlineVerification.check_mainBound_unfolded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SZ26HeadlineVerification.check_mainBound_unfolded

/-- `PreparedRectBound` with its definition unfolded. -/
theorem check_preparedRectBound_unfolded :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool) (n : ℕ),
        n₀ ≤ n → (boolMatrix ℝ f).rank ≤ n →
          Function.Injective f → Function.Injective (fun y x => f x y) →
            ∀ (μ : FinDist X) (ν : FinDist Y),
              (∀ x, 0 < μ.prob x) → (∀ y, 0 < ν.prob y) →
                HasWeightedMonoRect f μ ν (Real.exp (-(C * rate n))) :=
  CommunicationComplexity.CubeRootRank.preparedRectBound

/-- info: 'SZ26HeadlineVerification.check_preparedRectBound_unfolded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SZ26HeadlineVerification.check_preparedRectBound_unfolded

end ProductRectangle

/-! ## `Bounds/CubeRootRank/Reduction.lean` -/

section Reduction

open Matrix SqrtRank

theorem check_weightedRectBound_of_preparedRectBound (h : PreparedRectBound.{u, v}) :
    WeightedRectBound.{u, v} :=
  CommunicationComplexity.CubeRootRank.weightedRectBound_of_preparedRectBound h

/-- info: 'SZ26HeadlineVerification.check_weightedRectBound_of_preparedRectBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SZ26HeadlineVerification.check_weightedRectBound_of_preparedRectBound

theorem check_mainBound_of_weightedRectBound (h : WeightedRectBound.{u, v}) : MainBound.{u, v} :=
  CommunicationComplexity.CubeRootRank.mainBound_of_weightedRectBound h

/-- info: 'SZ26HeadlineVerification.check_mainBound_of_weightedRectBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SZ26HeadlineVerification.check_mainBound_of_weightedRectBound

end Reduction

/-! ## `Protocol/Deterministic.lean` -/

section Deterministic

variable {X Y : Type*} {P : Problem X Y} [Finite X]

theorem check_hasProtocol_iff_detComplexity_le {c : ℕ} : HasProtocol P c ↔ detComplexity P ≤ c :=
  CommunicationComplexity.hasProtocol_iff_detComplexity_le

/-- info: 'SZ26HeadlineVerification.check_hasProtocol_iff_detComplexity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SZ26HeadlineVerification.check_hasProtocol_iff_detComplexity_le

end Deterministic

/-! ## Small facts used in the reader -/

section Facts

open Matrix

/-- **Lemma 3.13 in the general form**: `WeightedRectBound` holds. -/
theorem weightedRectBound_holds : WeightedRectBound.{u, v} :=
  weightedRectBound_of_preparedRectBound preparedRectBound

/-- info: 'SZ26HeadlineVerification.weightedRectBound_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SZ26HeadlineVerification.weightedRectBound_holds

/-- Lemma 3.13 in the general form, with `WeightedRectBound` and `HasWeightedMonoRect`
unfolded. -/
theorem weightedRectBound_unfolded :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool) (n : ℕ),
        n₀ ≤ n → (boolMatrix ℝ f).rank ≤ n →
          ∀ (μ : FinDist X) (ν : FinDist Y),
            ∃ (A : Set X) (B : Set Y) (b : Bool),
              IsMonoRect (Problem.total f) b A B ∧
              Real.exp (-(C * rate n)) ≤ μ.eventMass A * ν.eventMass B :=
  weightedRectBound_holds

/-- info: 'SZ26HeadlineVerification.weightedRectBound_unfolded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SZ26HeadlineVerification.weightedRectBound_unfolded

/-- **Lemma 3.13 in the paper's form**: the parameter is the rank itself. For every matrix of
rank `n ≥ n₀`, under every product law, a monochromatic rectangle of mass at least
`exp(-C · rate n)`. -/
theorem lemma313_paper_form :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        n₀ ≤ (boolMatrix ℝ f).rank → ∀ (μ : FinDist X) (ν : FinDist Y),
          HasWeightedMonoRect f μ ν (Real.exp (-(C * rate (boolMatrix ℝ f).rank))) := by
  obtain ⟨C, n₀, hC, h⟩ := weightedRectBound_holds.{u, v}
  exact ⟨C, n₀, hC, fun X Y _ _ f hn μ ν => h X Y f _ hn le_rfl μ ν⟩

/-- info: 'SZ26HeadlineVerification.lemma313_paper_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SZ26HeadlineVerification.lemma313_paper_form

/-- A matrix of rank at least one has a row and a column: the hypotheses `Nonempty X` and
`Nonempty Y` of `MainBound` follow from `1 ≤ r`. -/
theorem nonempty_of_one_le_rank {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (h : 1 ≤ (boolMatrix ℝ f).rank) : Nonempty X ∧ Nonempty Y := by
  have hX := (boolMatrix ℝ f).rank_le_card_height
  have hY := (boolMatrix ℝ f).rank_le_card_width
  exact ⟨Fintype.card_pos_iff.1 (by omega), Fintype.card_pos_iff.1 (by omega)⟩

/-- info: 'SZ26HeadlineVerification.nonempty_of_one_le_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SZ26HeadlineVerification.nonempty_of_one_le_rank

/-- For a total function, a monochromatic rectangle is one on which `f` is constant, at every
point of `A × B`. -/
theorem isMonoRect_total_iff {X Y : Type*} (f : X → Y → Bool) (b : Bool) (A : Set X)
    (B : Set Y) : IsMonoRect (Problem.total f) b A B ↔ ∀ x ∈ A, ∀ y ∈ B, f x y = b := by
  simp [IsMonoRect]

/-- info: 'SZ26HeadlineVerification.isMonoRect_total_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SZ26HeadlineVerification.isMonoRect_total_iff

/-- The `0/1` matrix has rank `0` exactly when `f` is `false` everywhere, so the hypothesis
`1 ≤ r` excludes only the all-zero matrix. -/
theorem rank_eq_zero_iff_all_false {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    (boolMatrix ℝ f).rank = 0 ↔ ∀ x y, f x y = false := by
  rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
  constructor
  · intro h x y
    have := congrFun (h _ ⟨y, rfl⟩) x
    simpa [boolMatrix] using this
  · rintro h _ ⟨y, rfl⟩
    funext x
    simp [boolMatrix, h]

/-- info: 'SZ26HeadlineVerification.rank_eq_zero_iff_all_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SZ26HeadlineVerification.rank_eq_zero_iff_all_false

/-- A rectangle of positive mass has both sides nonempty. -/
theorem nonempty_of_mass_pos {X Y : Type*} [Fintype X] [Fintype Y] (μ : FinDist X)
    (ν : FinDist Y) (A : Set X) (B : Set Y) (h : 0 < μ.eventMass A * ν.eventMass B) :
    A.Nonempty ∧ B.Nonempty := by
  constructor
  · by_contra hA
    rw [Set.not_nonempty_iff_eq_empty] at hA
    simp [hA, FinDist.eventMass] at h
  · by_contra hB
    rw [Set.not_nonempty_iff_eq_empty] at hB
    simp [hB, FinDist.eventMass] at h

/-- info: 'SZ26HeadlineVerification.nonempty_of_mass_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SZ26HeadlineVerification.nonempty_of_mass_pos

/-- The elementary bound: every matrix of rank `r` has, under every product law, a monochromatic
rectangle of mass at least `2^{-(r+1)}` (the library's `hasWeightedMonoRect_of_rank`). -/
theorem elementary_rect {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (μ : FinDist X) (ν : FinDist Y) :
    HasWeightedMonoRect f μ ν ((1 / 2 : ℝ) ^ ((boolMatrix ℝ f).rank + 1)) :=
  hasWeightedMonoRect_of_rank f μ ν

/-- info: 'SZ26HeadlineVerification.elementary_rect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SZ26HeadlineVerification.elementary_rect

/-- A probability law lives on a nonempty type: its weights sum to one. -/
theorem nonempty_of_finDist {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := μ.sum_eq_one
  simp at this

/-- info: 'SZ26HeadlineVerification.nonempty_of_finDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SZ26HeadlineVerification.nonempty_of_finDist

/-- The rate is positive at every rank `r ≥ 1`: no junk value of `Real.log` or of the real power
makes the bounds trivial. -/
theorem rate_pos {r : ℕ} (hr : 1 ≤ r) : 0 < rate r := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog : 0 < Real.log (2 * (r : ℝ)) := Real.log_pos (by linarith)
  rw [rate]
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (pow_pos hlog 7)

/-- info: 'SZ26HeadlineVerification.rate_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SZ26HeadlineVerification.rate_pos

/-- The number of bits a protocol sends on input `(x, y)`: the length of the path it follows. -/
def bitsSent {X Y O : Type*} : Protocol X Y O → X → Y → ℕ
  | .output _, _, _ => 0
  | .alice f next, x, y => bitsSent (next (f x)) x y + 1
  | .bob g next, x, y => bitsSent (next (g y)) x y + 1

/-- The depth of a protocol is at least the number of bits it sends on every input, so a bound
on `detComplexity` bounds the paper's cost. -/
theorem bitsSent_le_depth {X Y O : Type*} (π : Protocol X Y O) (x : X) (y : Y) :
    bitsSent π x y ≤ π.depth := by
  induction π with
  | output o => simp [bitsSent]
  | alice f next ih =>
    have h1 := ih (f x)
    have h2 : (next (f x)).depth ≤ max (next false).depth (next true).depth := by
      cases f x <;> simp
    simp only [bitsSent, Protocol.depth]
    omega
  | bob g next ih =>
    have h1 := ih (g y)
    have h2 : (next (g y)).depth ≤ max (next false).depth (next true).depth := by
      cases g y <;> simp
    simp only [bitsSent, Protocol.depth]
    omega

/-- info: 'SZ26HeadlineVerification.bitsSent_le_depth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SZ26HeadlineVerification.bitsSent_le_depth

/-- The example protocol of the reading guide: Alice sends her bit, Bob sends his, and both
output their AND. -/
example : Protocol Bool Bool Bool :=
  Protocol.alice (fun x => x) fun a => Protocol.bob (fun y => y) fun b => Protocol.output (a && b)

/-- The example protocol has depth `2` and computes `x AND y` on every input. -/
theorem and_protocol_example :
    (Protocol.alice (fun x => x) fun a => Protocol.bob (fun y => y) fun b =>
        Protocol.output (a && b) : Protocol Bool Bool Bool).depth = 2 ∧
      (Protocol.alice (fun x => x) fun a => Protocol.bob (fun y => y) fun b =>
        Protocol.output (a && b) : Protocol Bool Bool Bool).Solves
        (Problem.total fun x y => x && y) := by
  refine ⟨rfl, fun x y _ => ?_⟩
  cases x <;> cases y <;> rfl

/-- info: 'SZ26HeadlineVerification.and_protocol_example' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms SZ26HeadlineVerification.and_protocol_example

end Facts

/-! ## The other results named in the reader

The reader lists the Lean counterparts of the paper's other lemmas by name. These checks fail to
compile if a name does not exist; their output is dropped. -/

section Others

open CommunicationComplexity.CubeRootRank

#guard_msgs (drop info) in #check @exists_isRegularMarginal
#guard_msgs (drop info) in #check @exists_singularCoords
#guard_msgs (drop info) in #check @SingularCoords.mixed_identity
#guard_msgs (drop info) in #check @exists_goodAnchors
#guard_msgs (drop info) in #check @condVar_binCoupling_le
#guard_msgs (drop info) in #check @mutualInfo_dyadic_le
#guard_msgs (drop info) in #check @recursivePrediction
#guard_msgs (drop info) in #check @interp
#guard_msgs (drop info) in #check @interp_anchor_bounds
#guard_msgs (drop info) in #check @scaleProj_overlap_ge
#guard_msgs (drop info) in #check @exists_transport_rectangle
#guard_msgs (drop info) in #check @gramExpansion
#guard_msgs (drop info) in #check @SingularCoords.le_rank
#guard_msgs (drop info) in #check @IsRegularMarginal.trace_le
#guard_msgs (drop info) in #check @klSum_prod_chain
#guard_msgs (drop info) in #check @klSum_prod_eq
#guard_msgs (drop info) in #check @mutualInfo_eq_entropy_sub
#guard_msgs (drop info) in #check @mutualInfo_law_eq
#guard_msgs (drop info) in #check @Terminal.klSum_nonneg
#guard_msgs (drop info) in #check @mutualInfo_fiberCompose
#guard_msgs (drop info) in #check @mutualInfo_signObs_le
#guard_msgs (drop info) in #check @exists_singularCoords_rank
#guard_msgs (drop info) in #check @SingularCoords.eq_rank
#guard_msgs (drop info) in #check @IsGaussFeat
#guard_msgs (drop info) in #check @featSpan
#guard_msgs (drop info) in #check @IsMinNormInterp
#guard_msgs (drop info) in #check @exists_isGaussFeat
#guard_msgs (drop info) in #check @IsGaussFeat.inner_eq
#guard_msgs (drop info) in #check @isMinNormInterp_interpH
#guard_msgs (drop info) in #check @IsMinNormInterp.eq_interpH
#guard_msgs (drop info) in #check @IsMinNormInterp.inner_eq
#guard_msgs (drop info) in #check @interpH_anchor_bounds
#guard_msgs (drop info) in #check @interp_factor
#guard_msgs (drop info) in #check @interp_gram_antitone
#guard_msgs (drop info) in #check @norm_sq_interpH_antitone

end Others

end SZ26HeadlineVerification
