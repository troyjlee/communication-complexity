import CommunicationComplexity.Bounds.SubpolyRank.Main
import CommunicationComplexity.Bounds.SubpolyRank.BrouwerBall
import CommunicationComplexity.Bounds.SubpolyRank.FeatureForm

/-! # Luo, the subpolynomial log-rank bound: checking the headline statements

Each `check_…` theorem in the sections on `Main.lean`, `Reduction.lean` and `Interfaces.lean`
restates a statement shown in `README.md` in this folder word for word and proves it by citing
the library; the last section cites the paper's intermediate results by name (the reader
describes them in words without displaying them). If this file compiles, the library proves exactly
these statements. After each theorem, `#print axioms`, guarded by `#guard_msgs`, confirms that
the proof uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`): no
`sorry` and no extra assumption.

The section on small facts proves what the reader relies on beyond the statements shown: every
`±1` matrix is the sign matrix of a Boolean function, and monochromatic rectangles of `f` are
those of its sign matrix; the hypotheses `Nonempty X`, `Nonempty Y` say exactly that the rank of
the sign matrix is at least one; the `0/1` matrix has rank `0` only for the all-`false` function;
the convention `ℓ = max 1 ln` agrees with the paper's formula from `r = e^e` on, does not depend
on how it is applied to `ln ln r` (for `r ≥ 2`), and gives `H_C ≥ e^C`; at `0/1` rank zero the
conclusions hold with any budget, so `H_C(0)` does not matter; a mass bound `exp(-H) ≤ μ(A) ν(B)` is
the paper's cost bound `-ln(μ(A) ν(B)) ≤ H`; Theorem 1.1 in the paper's own terms (a `±1` matrix
of rank `r ≥ 1`, rectangle costs); for large rank, Theorem 1.1 implies Song–Zhang's cube-root
bound; the depth of a protocol bounds the bits it sends on every input; and the example protocol
of the reading guide.

The last section cites Lemma 2.1, Proposition 2.2, Proposition 3.1, Lemma 4.1 and the
fixed-point theorem of Brouwer with their axioms, and checks the axioms of the other library
theorems the reader names.

Run from the root of the repository, after building the library (see `README.md` in this
folder):

    lake env lean papers/Luo26/VerifyHeadlineTheorems.lean
-/

set_option autoImplicit false

namespace Luo26HeadlineVerification

open CommunicationComplexity CommunicationComplexity.SubpolyRank

universe u v

/-! ## `Bounds/SubpolyRank/Main.lean`

The file opens `Matrix SqrtRank CubeRootRank`. `CubeRootRank` is not opened here: it has a
`MainBound` and a `mainBound` of its own (Song–Zhang's), and outside the namespace `SubpolyRank`
the unqualified names would be ambiguous. None of the statements below uses a name from
`CubeRootRank` unqualified. -/

section Main

open Matrix SqrtRank

theorem check_mainBound : MainBound.{u, v} := CommunicationComplexity.SubpolyRank.mainBound

/-- info: 'Luo26HeadlineVerification.check_mainBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.check_mainBound

/-- `MainBound` with its definition unfolded. -/
theorem check_mainBound_unfolded :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y]
        [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
        let r := (signMatrix f).rank
        (detComplexity (Problem.total f) : ℝ) ≤ subRate C r ∧
        ∀ (μ : FinDist X) (ν : FinDist Y),
          ∃ (A : Set X) (B : Set Y) (b : Bool),
            IsMonoRect (Problem.total f) b A B ∧
            Real.exp (-(subRate C r)) ≤ μ.eventMass A * ν.eventMass B :=
  CommunicationComplexity.SubpolyRank.mainBound

/-- info: 'Luo26HeadlineVerification.check_mainBound_unfolded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.check_mainBound_unfolded

theorem check_mainBound_boolMatrix :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y]
        [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
        let r := (boolMatrix ℝ f).rank
        (detComplexity (Problem.total f) : ℝ) ≤ subRate C r ∧
        ∀ (μ : FinDist X) (ν : FinDist Y),
          ∃ (A : Set X) (B : Set Y) (b : Bool),
            IsMonoRect (Problem.total f) b A B ∧
            Real.exp (-(subRate C r)) ≤ μ.eventMass A * ν.eventMass B :=
  CommunicationComplexity.SubpolyRank.mainBound_boolMatrix

/-- info: 'Luo26HeadlineVerification.check_mainBound_boolMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Luo26HeadlineVerification.check_mainBound_boolMatrix

theorem check_detComplexity_le_mul_rpow {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r₀ : ℕ, ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y]
      [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
      r₀ ≤ (signMatrix f).rank →
        (detComplexity (Problem.total f) : ℝ) ≤ δ * ((signMatrix f).rank : ℝ) ^ ε :=
  CommunicationComplexity.SubpolyRank.detComplexity_le_mul_rpow hε hδ

/-- info: 'Luo26HeadlineVerification.check_detComplexity_le_mul_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Luo26HeadlineVerification.check_detComplexity_le_mul_rpow

end Main

/-! ## `Bounds/SubpolyRank/Reduction.lean` (the file opens `Matrix SqrtRank CubeRootRank`) -/

section Reduction

open Matrix SqrtRank

theorem check_subRate_le_rpow (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in Filter.atTop, subRate C r ≤ (r : ℝ) ^ ε :=
  CommunicationComplexity.SubpolyRank.subRate_le_rpow C ε hε

/-- info: 'Luo26HeadlineVerification.check_subRate_le_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.check_subRate_le_rpow

theorem check_subRate_le_rate (C : ℝ) :
    ∀ᶠ r : ℕ in Filter.atTop, subRate C r ≤ CubeRootRank.rate r :=
  CommunicationComplexity.SubpolyRank.subRate_le_rate C

/-- info: 'Luo26HeadlineVerification.check_subRate_le_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.check_subRate_le_rate

end Reduction

/-! ## `LinearAlgebra/SignMatrix.lean` -/

section SignMatrix

open Matrix

variable {X Y : Type*}

theorem check_one_le_rank_signMatrix [Fintype Y] [Nonempty X] [Nonempty Y] (f : X → Y → Bool) :
    1 ≤ (signMatrix f).rank :=
  CommunicationComplexity.one_le_rank_signMatrix f

/-- info: 'Luo26HeadlineVerification.check_one_le_rank_signMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Luo26HeadlineVerification.check_one_le_rank_signMatrix

theorem check_rank_signMatrix_le_rank_boolMatrix_add_one [Fintype Y] (f : X → Y → Bool) :
    (signMatrix f).rank ≤ (boolMatrix ℝ f).rank + 1 :=
  CommunicationComplexity.rank_signMatrix_le_rank_boolMatrix_add_one f

/-- info: 'Luo26HeadlineVerification.check_rank_signMatrix_le_rank_boolMatrix_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Luo26HeadlineVerification.check_rank_signMatrix_le_rank_boolMatrix_add_one

theorem check_rank_boolMatrix_le_rank_signMatrix_add_one [Fintype Y] (f : X → Y → Bool) :
    (boolMatrix ℝ f).rank ≤ (signMatrix f).rank + 1 :=
  CommunicationComplexity.rank_boolMatrix_le_rank_signMatrix_add_one f

/-- info: 'Luo26HeadlineVerification.check_rank_boolMatrix_le_rank_signMatrix_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Luo26HeadlineVerification.check_rank_boolMatrix_le_rank_signMatrix_add_one

end SignMatrix

/-! ## `Protocol/Deterministic.lean` -/

section Deterministic

variable {X Y : Type*} {P : Problem X Y} [Finite X]

theorem check_hasProtocol_iff_detComplexity_le {c : ℕ} : HasProtocol P c ↔ detComplexity P ≤ c :=
  CommunicationComplexity.hasProtocol_iff_detComplexity_le

/-- info: 'Luo26HeadlineVerification.check_hasProtocol_iff_detComplexity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Luo26HeadlineVerification.check_hasProtocol_iff_detComplexity_le

end Deterministic

/-! ## Small facts used in the reader -/

section Facts

open Matrix

/-- Every matrix with entries `±1` is the sign matrix of a Boolean function: `true` where the
entry is `1`. -/
theorem exists_signMatrix_eq {X Y : Type*} (F : Matrix X Y ℝ)
    (hF : ∀ x y, F x y = 1 ∨ F x y = -1) : ∃ f : X → Y → Bool, signMatrix f = F := by
  classical
  refine ⟨fun x y => decide (F x y = 1), ?_⟩
  ext x y
  rcases hF x y with h | h <;> norm_num [signMatrix, h]

/-- info: 'Luo26HeadlineVerification.exists_signMatrix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.exists_signMatrix_eq

/-- For a total function, a monochromatic rectangle is one on which `f` is constant, at every
point of `A × B`. -/
theorem isMonoRect_total_iff {X Y : Type*} (f : X → Y → Bool) (b : Bool) (A : Set X)
    (B : Set Y) : IsMonoRect (Problem.total f) b A B ↔ ∀ x ∈ A, ∀ y ∈ B, f x y = b := by
  simp [IsMonoRect]

/-- info: 'Luo26HeadlineVerification.isMonoRect_total_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.isMonoRect_total_iff

/-- The same in terms of the sign matrix: `A × B` is `b`-monochromatic for `f` exactly when the
sign matrix is constant on `A × B`, equal to `1` if `b` is `true` and to `-1` otherwise. -/
theorem isMonoRect_total_iff_signMatrix {X Y : Type*} (f : X → Y → Bool) (b : Bool)
    (A : Set X) (B : Set Y) :
    IsMonoRect (Problem.total f) b A B ↔
      ∀ x ∈ A, ∀ y ∈ B, signMatrix f x y = if b then 1 else -1 := by
  rw [isMonoRect_total_iff]
  refine forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
  cases h : f x y <;> cases b <;> norm_num [signMatrix, h]

/-- info: 'Luo26HeadlineVerification.isMonoRect_total_iff_signMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Luo26HeadlineVerification.isMonoRect_total_iff_signMatrix

/-- The rank of the sign matrix is at least one exactly when the matrix has a row and a column: the hypotheses
`Nonempty X`, `Nonempty Y` are the paper's `r ≥ 1`. -/
theorem one_le_rank_iff_nonempty {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    1 ≤ (signMatrix f).rank ↔ Nonempty X ∧ Nonempty Y := by
  constructor
  · intro h1
    by_contra hne
    rw [not_and_or, not_nonempty_iff, not_nonempty_iff] at hne
    have := (rank_signMatrix_eq_zero_iff f).2 hne
    omega
  · rintro ⟨_, _⟩
    exact one_le_rank_signMatrix f

/-- info: 'Luo26HeadlineVerification.one_le_rank_iff_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.one_le_rank_iff_nonempty

/-- The `0/1` matrix has rank `0` exactly when `f` is `false` everywhere. -/
theorem rank_boolMatrix_eq_zero_iff {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    (boolMatrix ℝ f).rank = 0 ↔ ∀ x y, f x y = false := by
  rw [Matrix.rank_eq_finrank_span_cols, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
  constructor
  · intro h x y
    have := congrFun (h _ ⟨y, rfl⟩) x
    simpa [boolMatrix] using this
  · rintro h _ ⟨y, rfl⟩
    funext x
    simp [boolMatrix, h]

/-- info: 'Luo26HeadlineVerification.rank_boolMatrix_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Luo26HeadlineVerification.rank_boolMatrix_eq_zero_iff

/-- Applying "at least one" to `ln ln r` or to the inner logarithm first gives the same number:
`ℓ(ℓ(r)) = max(1, ln ln r)` for every natural number `r ≥ 2`. (At `r = 1`, `ln ln 1 = ln 0` is
undefined, while `ℓ(ℓ(1)) = ℓ(1) = 1`.) -/
theorem logOne_logOne_eq {r : ℕ} (hr : 2 ≤ r) :
    logOne (logOne r) = max 1 (Real.log (Real.log r)) := by
  have h0 : 0 ≤ Real.log (r : ℝ) :=
    (Real.log_pos (by exact_mod_cast (show 1 < r by omega))).le
  rcases le_or_gt 1 (Real.log (r : ℝ)) with h | h
  · rw [logOne_def (r : ℝ), max_eq_right h, logOne_def]
  · have h1 : logOne (r : ℝ) = 1 := max_eq_left h.le
    have h2 : Real.log (Real.log (r : ℝ)) ≤ 0 := Real.log_nonpos h0 h.le
    rw [h1, logOne_def, Real.log_one, max_eq_left zero_le_one, max_eq_left (h2.trans zero_le_one)]

/-- info: 'Luo26HeadlineVerification.logOne_logOne_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.logOne_logOne_eq

/-- From `r = e^e` (about `15.2`) on, `subRate C r` is the paper's `exp(C √(ln r · ln ln r))`
with no convention involved. -/
theorem subRate_eq_paper (C : ℝ) {r : ℕ} (h : Real.exp (Real.exp 1) ≤ r) :
    subRate C r = Real.exp (C * Real.sqrt (Real.log r * Real.log (Real.log r))) := by
  rw [subRate_eq_exp, sqrtLogLog_eq h]

/-- info: 'Luo26HeadlineVerification.subRate_eq_paper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.subRate_eq_paper

/-- `H_C(r) ≥ e^C` at every rank, for `C ≥ 0`, since both factors under the root are at least
one (the library's `exp_le_subRate`). -/
theorem exp_le_subRate_all {C : ℝ} (hC : 0 ≤ C) (r : ℕ) : Real.exp C ≤ subRate C r :=
  exp_le_subRate hC r

/-- info: 'Luo26HeadlineVerification.exp_le_subRate_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.exp_le_subRate_all

/-- At rank `1` the bound is `H_C(1) = e^C`: there `ℓ(1) = max(1, ln 1) = 1`. -/
theorem subRate_one_eq (C : ℝ) : subRate C 1 = Real.exp C :=
  subRate_one C

/-- info: 'Luo26HeadlineVerification.subRate_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.subRate_one_eq

/-- **At `0/1` rank zero the value of `H_C(0)` does not matter.** If the `0/1` matrix of `f` has
rank `0`, both conclusions of `mainBound_boolMatrix` hold with any budget `H ≥ 0` in place of
`H_C(0)`: `f` is `false` everywhere, so `D(f) = 0` and the whole matrix is a monochromatic
rectangle of mass one. In particular they do not depend on Lean's value of `Real.log 0`. -/
theorem boolRank_zero_any_budget {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (hz : (boolMatrix ℝ f).rank = 0) {H : ℝ} (hH : 0 ≤ H) (μ : FinDist X) (ν : FinDist Y) :
    (detComplexity (Problem.total f) : ℝ) ≤ H ∧
      IsMonoRect (Problem.total f) false Set.univ Set.univ ∧
      Real.exp (-H) ≤ μ.eventMass Set.univ * ν.eventMass Set.univ := by
  have hf : f = fun _ _ => false := funext fun x => funext fun y =>
    (rank_boolMatrix_eq_zero_iff f).1 hz x y
  subst hf
  have hD : detComplexity (Problem.total fun (_ : X) (_ : Y) => false) = 0 :=
    Nat.le_zero.1 (detComplexity_le (hasProtocol_total_const false))
  refine ⟨by rw [hD, Nat.cast_zero]; exact hH, fun _ _ _ _ _ => rfl, ?_⟩
  simp [neg_nonpos.mpr hH]

/-- info: 'Luo26HeadlineVerification.boolRank_zero_any_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.boolRank_zero_any_budget

/-- A mass bound `exp(-H) ≤ m` says exactly that `m > 0` and the cost `-ln m` is at most `H`. -/
theorem mass_iff_cost (H m : ℝ) : Real.exp (-H) ≤ m ↔ 0 < m ∧ -Real.log m ≤ H := by
  constructor
  · intro h
    have hm : 0 < m := lt_of_lt_of_le (Real.exp_pos _) h
    refine ⟨hm, ?_⟩
    have := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp] at this
    linarith
  · rintro ⟨hm, h⟩
    calc Real.exp (-H) ≤ Real.exp (Real.log m) := Real.exp_le_exp.2 (by linarith)
      _ = m := Real.exp_log hm

/-- info: 'Luo26HeadlineVerification.mass_iff_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.mass_iff_cost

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

/-- info: 'Luo26HeadlineVerification.nonempty_of_mass_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.nonempty_of_mass_pos

/-- A probability law lives on a nonempty type: its weights sum to one. -/
theorem nonempty_of_finDist {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := μ.sum_eq_one
  simp at this

/-- info: 'Luo26HeadlineVerification.nonempty_of_finDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.nonempty_of_finDist

/-- **Theorem 1.1 in the paper's terms.** One constant `C > 0` such that for every finite matrix
`F` with entries `±1` and real rank `r ≥ 1` (no nonemptiness hypothesis), `F` is the sign
matrix of a Boolean function `f` with `D(f) ≤ H_C(r)`, and under every product law there is a
rectangle on which `F` is constant, of positive mass and of cost `-ln(μ(A) ν(B)) ≤ H_C(r)`. -/
theorem theorem11_paper_form :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (F : Matrix X Y ℝ),
        (∀ x y, F x y = 1 ∨ F x y = -1) → 1 ≤ F.rank →
        ∃ f : X → Y → Bool, signMatrix f = F ∧
          (detComplexity (Problem.total f) : ℝ) ≤ subRate C F.rank ∧
          ∀ (μ : FinDist X) (ν : FinDist Y),
            ∃ (A : Set X) (B : Set Y) (s : ℝ),
              (∀ x ∈ A, ∀ y ∈ B, F x y = s) ∧ 0 < μ.eventMass A * ν.eventMass B ∧
              -Real.log (μ.eventMass A * ν.eventMass B) ≤ subRate C F.rank := by
  obtain ⟨C, hC, H⟩ := CommunicationComplexity.SubpolyRank.mainBound.{u, v}
  refine ⟨C, hC, fun X Y _ _ F hF hr => ?_⟩
  obtain ⟨f, rfl⟩ := exists_signMatrix_eq F hF
  obtain ⟨hX, hY⟩ := (one_le_rank_iff_nonempty f).1 hr
  obtain ⟨hdet, hrect⟩ := H X Y f
  refine ⟨f, rfl, hdet, fun μ ν => ?_⟩
  obtain ⟨A, B, b, hmono, hmass⟩ := hrect μ ν
  exact ⟨A, B, if b then 1 else -1, (isMonoRect_total_iff_signMatrix f b A B).1 hmono,
    (mass_iff_cost _ _).1 hmass⟩

/-- info: 'Luo26HeadlineVerification.theorem11_paper_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.theorem11_paper_form

/-- **For large rank, Theorem 1.1 implies Song–Zhang's protocol bound**, with constant one: above some
`0/1` rank `r₀`, `D(f) ≤ r^{1/3} ln⁷(2r)` for the rank `r` of the `0/1` matrix, by
`mainBound_boolMatrix` and `subRate_le_rate`. -/
theorem cube_root_bound_for_large_rank :
    ∃ r₀ : ℕ, ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      (f : X → Y → Bool), r₀ ≤ (boolMatrix ℝ f).rank →
        (detComplexity (Problem.total f) : ℝ) ≤ CubeRootRank.rate (boolMatrix ℝ f).rank := by
  obtain ⟨C, -, H⟩ := CommunicationComplexity.SubpolyRank.mainBound_boolMatrix.{u, v}
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (subRate_le_rate C)
  exact ⟨N, fun X Y _ _ _ _ f hr => (H X Y f).1.trans (hN _ hr)⟩

/-- info: 'Luo26HeadlineVerification.cube_root_bound_for_large_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Luo26HeadlineVerification.cube_root_bound_for_large_rank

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

/-- info: 'Luo26HeadlineVerification.bitsSent_le_depth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.bitsSent_le_depth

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

/-- info: 'Luo26HeadlineVerification.and_protocol_example' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.and_protocol_example

/-- **Every rank threshold is met**: the identity pattern on `r₀ + 1` points has sign-matrix rank
at least `r₀`, so the thresholds `r₀ ≤ rank` of `detComplexity_le_mul_rpow` and
`cube_root_bound_for_large_rank` are not vacuous. -/
theorem rank_unbounded (r₀ : ℕ) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (f : X → Y → Bool),
      r₀ ≤ (signMatrix f).rank := by
  refine ⟨Fin (r₀ + 1), Fin (r₀ + 1), inferInstance, inferInstance,
    fun x y => decide (x = y), ?_⟩
  have h1 : (boolMatrix ℝ fun (x y : Fin (r₀ + 1)) => decide (x = y)) = 1 := by
    ext x y
    by_cases h : x = y <;> simp [boolMatrix, Matrix.one_apply, h]
  have h2 := rank_boolMatrix_le_rank_signMatrix_add_one
    (fun (x y : Fin (r₀ + 1)) => decide (x = y))
  rw [h1, Matrix.rank_one, Fintype.card_fin] at h2
  omega

/-- info: 'Luo26HeadlineVerification.rank_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.rank_unbounded

end Facts

/-! ## The other results named in the reader

The reader lists the Lean counterparts of the paper's other results by name. Lemma 2.1,
Proposition 2.2, Proposition 3.1, Lemma 4.1 and Brouwer's theorem are cited here with their
axioms; for the other names, the `#check`s fail to compile if a name does not exist (their output
is dropped). -/

section Others

theorem check_localInterpBound : LocalInterpBound.{u, v} :=
  CommunicationComplexity.SubpolyRank.localInterpBound

/-- info: 'Luo26HeadlineVerification.check_localInterpBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.check_localInterpBound

theorem check_commonRowRepr : CommonRowRepr.{u, v} :=
  CommunicationComplexity.SubpolyRank.commonRowRepr

/-- info: 'Luo26HeadlineVerification.check_commonRowRepr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.check_commonRowRepr

theorem check_heatEstimate : Heat.HeatEstimate :=
  CommunicationComplexity.SubpolyRank.Heat.heatEstimate

/-- info: 'Luo26HeadlineVerification.check_heatEstimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.check_heatEstimate

theorem check_twoSamples : TwoSamples :=
  CommunicationComplexity.SubpolyRank.twoSamples

/-- info: 'Luo26HeadlineVerification.check_twoSamples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.check_twoSamples

theorem check_brouwerBall : BrouwerBall :=
  CommunicationComplexity.SubpolyRank.brouwerBall

/-- info: 'Luo26HeadlineVerification.check_brouwerBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Luo26HeadlineVerification.check_brouwerBall

/-- info: 'CommunicationComplexity.SubpolyRank.mainBound_of_local_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.mainBound_of_local_common

/-- info: 'CommunicationComplexity.SubpolyRank.mainBound_boolRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.mainBound_boolRank

/-- info: 'CommunicationComplexity.SqrtRank.nisanWigdersonBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SqrtRank.nisanWigdersonBound

/-- info: 'CommunicationComplexity.SubpolyRank.Heat.lemma32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Heat.lemma32

/-- info: 'CommunicationComplexity.SubpolyRank.Construct.Bridge.hasExpFit_of_feature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.Construct.Bridge.hasExpFit_of_feature

/-- info: 'CommunicationComplexity.SubpolyRank.hasExpFit_iff_feature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.SubpolyRank.hasExpFit_iff_feature

/-- info: 'CommunicationComplexity.Brouwer.exists_fixedPoint_closedBall_of_normedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.Brouwer.exists_fixedPoint_closedBall_of_normedSpace

/-- info: 'CommunicationComplexity.CubeRootRank.hasWeightedMonoRect_of_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CommunicationComplexity.CubeRootRank.hasWeightedMonoRect_of_rank

end Others

end Luo26HeadlineVerification
