import CommunicationComplexity.Bounds.Discrepancy

/-!
# The number-on-the-forehead model

The `k`-party number-on-the-forehead (NOF) model of `NOF_PLAN.md` (Lee–Shraibman, *Lower Bounds
in Communication Complexity*, Chapter 8). The players are indexed by a type `ι`, and the input is
a dependent tuple `x : ∀ i, X i`. Player `i` sees every `x j` with `j ≠ i`: the coordinate `x i`
is on its forehead. The players write bits on a blackboard that everyone sees, and the transcript
determines the output (public output, as in the core two-party model).

* `NOFProblem X`: a promise `domain` and an answer `value`, as for two-party `Problem`.
* `Blind i f`: `f` does not depend on coordinate `i`, so player `i` can compute it. Stated by
  agreement off `i`, so it needs no decidable equality on `ι`.
* `NOFProtocol X O`: blackboard protocol trees. A node `speak i f hf next` lets player `i` write
  the bit `f x`; the proof `hf : Blind i f` says that player `i` can compute it.
* `HasNOFProtocol P c`: some protocol of depth at most `c` computes `P.value` on every valid input.
* `HasNOFPublicCoinProtocol P ε c`: public coins, as in [LS09] ("we will only deal with the public
  coin model"): one protocol per seed, every supported seed of depth at most `c`, and error
  probability at most `ε` on every valid input.
* `IsCylinder i S`: membership in `S` does not depend on coordinate `i`. `IsCylIntersection C`:
  `C` is an intersection of one cylinder in each direction. These play the role of rectangles.
* `cylBias P ν C`: the signed `ν`-mass of `P` on `C`; `CylDiscBound P ν γ` bounds it on every
  cylinder intersection. `cylMass ψ C` is the mass of a signed weight `ψ` on `C`, for the
  generalized discrepancy method.
-/

namespace CommunicationComplexity.NOF

open CommunicationComplexity

universe u v w

/-- A multiparty problem: inputs `x : ∀ i, X i` with a promise `domain` and an answer `value`.
`value` is arbitrary outside `domain`. Player `i` sees `x j` for every `j ≠ i`. -/
structure NOFProblem {ι : Type u} (X : ι → Type v) where
  /-- The promise: the inputs on which an answer is required. -/
  domain : Set (∀ i, X i)
  /-- The required answer on valid inputs. -/
  value : (∀ i, X i) → Bool

namespace NOFProblem

variable {ι : Type u} {X : ι → Type v}

/-- The total problem with answer `f`. -/
def total (f : (∀ i, X i) → Bool) : NOFProblem X where
  domain := Set.univ
  value := f

@[simp] theorem total_domain (f : (∀ i, X i) → Bool) : (total f).domain = Set.univ :=
  rfl

@[simp] theorem total_value (f : (∀ i, X i) → Bool) : (total f).value = f :=
  rfl

/-- The complement: the same promise with negated answers. -/
def compl (P : NOFProblem X) : NOFProblem X where
  domain := P.domain
  value x := !P.value x

end NOFProblem

section Blind

variable {ι : Type u} {X : ι → Type v} {α : Sort w}

/-- `f` does not depend on coordinate `i`: it takes equal values on inputs that agree off `i`.
Player `i`, who sees every coordinate except `i`, can compute such an `f`. -/
def Blind (i : ι) (f : (∀ j, X j) → α) : Prop :=
  ∀ x y : ∀ j, X j, (∀ j, j ≠ i → x j = y j) → f x = f y

theorem blind_iff (i : ι) (f : (∀ j, X j) → α) :
    Blind i f ↔ ∀ x y : ∀ j, X j, (∀ j, j ≠ i → x j = y j) → f x = f y :=
  Iff.rfl

end Blind

/-- **Blackboard protocols with public output.** `output o` stops with `o`. `speak i f hf next`
lets player `i` write the bit `f x`, which it can compute because `f` is blind to coordinate `i`
(`hf`), and continues with `next (f x)`. -/
inductive NOFProtocol {ι : Type u} (X : ι → Type v) (O : Type w) : Type (max u v w) where
  /-- Stop with output `o`. -/
  | output (o : O)
  /-- Player `i` writes the bit `f x`; the protocol continues with `next (f x)`. -/
  | speak (i : ι) (f : (∀ j, X j) → Bool) (hf : Blind i f) (next : Bool → NOFProtocol X O)

namespace NOFProtocol

variable {ι : Type u} {X : ι → Type v} {O : Type w}

/-- The output of the protocol on input `x`. -/
def run : NOFProtocol X O → (∀ i, X i) → O
  | output o, _ => o
  | speak _ f _ next, x => (next (f x)).run x

/-- The depth of the tree: the worst-case number of bits written. -/
def depth : NOFProtocol X O → ℕ
  | output _ => 0
  | speak _ _ _ next => max (next false).depth (next true).depth + 1

@[simp] theorem run_output (o : O) (x : ∀ i, X i) : (output o : NOFProtocol X O).run x = o :=
  rfl

@[simp] theorem run_speak (i : ι) (f : (∀ j, X j) → Bool) (hf : Blind i f)
    (next : Bool → NOFProtocol X O) (x : ∀ j, X j) :
    (speak i f hf next).run x = (next (f x)).run x :=
  rfl

@[simp] theorem depth_output (o : O) : (output o : NOFProtocol X O).depth = 0 :=
  rfl

@[simp] theorem depth_speak (i : ι) (f : (∀ j, X j) → Bool) (hf : Blind i f)
    (next : Bool → NOFProtocol X O) :
    (speak i f hf next).depth = max (next false).depth (next true).depth + 1 :=
  rfl

end NOFProtocol

section Models

variable {ι : Type u} {X : ι → Type v}

/-- `P` has a deterministic NOF protocol of cost at most `c`. -/
def HasNOFProtocol (P : NOFProblem X) (c : ℕ) : Prop :=
  ∃ π : NOFProtocol X Bool, π.depth ≤ c ∧ ∀ x ∈ P.domain, π.run x = P.value x

theorem hasNOFProtocol_iff (P : NOFProblem X) (c : ℕ) :
    HasNOFProtocol P c ↔
      ∃ π : NOFProtocol X Bool, π.depth ≤ c ∧ ∀ x ∈ P.domain, π.run x = P.value x :=
  Iff.rfl

/-- `1` if the output `o` is wrong on `x`, else `0`. -/
def nofWrong (P : NOFProblem X) (o : Bool) (x : ∀ i, X i) : ℝ :=
  if o = P.value x then 0 else 1

theorem nofWrong_def (P : NOFProblem X) (o : Bool) (x : ∀ i, X i) :
    nofWrong P o x = if o = P.value x then 0 else 1 :=
  rfl

/-- The error probability of the public-coin protocol `π` on `x`: the `μ`-probability of a seed
`r` with `(π r).run x ≠ P.value x`. -/
noncomputable def nofErrProb (P : NOFProblem X) {n : ℕ} (μ : FinDist (Fin n))
    (π : Fin n → NOFProtocol X Bool) (x : ∀ i, X i) : ℝ :=
  ∑ r, μ.prob r * nofWrong P ((π r).run x) x

theorem nofErrProb_def (P : NOFProblem X) {n : ℕ} (μ : FinDist (Fin n))
    (π : Fin n → NOFProtocol X Bool) (x : ∀ i, X i) :
    nofErrProb P μ π x = ∑ r, μ.prob r * nofWrong P ((π r).run x) x :=
  rfl

/-- `P` has a public-coin NOF protocol of cost at most `c` and worst-case error at most `ε`: a
deterministic protocol for each seed of a finite distribution `μ`, every supported seed of depth
at most `c`, and error probability at most `ε` on every valid input. -/
def HasNOFPublicCoinProtocol (P : NOFProblem X) (ε : ℝ) (c : ℕ) : Prop :=
  ∃ (n : ℕ) (μ : FinDist (Fin n)) (π : Fin n → NOFProtocol X Bool),
    (∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c) ∧ ∀ x ∈ P.domain, nofErrProb P μ π x ≤ ε

theorem hasNOFPublicCoinProtocol_iff (P : NOFProblem X) (ε : ℝ) (c : ℕ) :
    HasNOFPublicCoinProtocol P ε c ↔
      ∃ (n : ℕ) (μ : FinDist (Fin n)) (π : Fin n → NOFProtocol X Bool),
        (∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c) ∧ ∀ x ∈ P.domain, nofErrProb P μ π x ≤ ε :=
  Iff.rfl

end Models

section Cylinders

variable {ι : Type u} {X : ι → Type v}

/-- A cylinder in direction `i`: membership does not depend on coordinate `i`. -/
def IsCylinder (i : ι) (S : Set (∀ j, X j)) : Prop :=
  ∀ x y : ∀ j, X j, (∀ j, j ≠ i → x j = y j) → (x ∈ S ↔ y ∈ S)

theorem isCylinder_iff (i : ι) (S : Set (∀ j, X j)) :
    IsCylinder i S ↔ ∀ x y : ∀ j, X j, (∀ j, j ≠ i → x j = y j) → (x ∈ S ↔ y ∈ S) :=
  Iff.rfl

/-- A cylinder intersection: the intersection of one cylinder in each direction. -/
def IsCylIntersection (C : Set (∀ j, X j)) : Prop :=
  ∃ S : ι → Set (∀ j, X j), (∀ i, IsCylinder i (S i)) ∧ C = ⋂ i, S i

theorem isCylIntersection_iff (C : Set (∀ j, X j)) :
    IsCylIntersection C ↔ ∃ S : ι → Set (∀ j, X j), (∀ i, IsCylinder i (S i)) ∧ C = ⋂ i, S i :=
  Iff.rfl

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]

/-- The signed `ν`-mass of `P` on `C`: `∑_{x ∈ C} ν(x) sgn(P x)`. -/
noncomputable def cylBias (P : NOFProblem X) (ν : FinDist (∀ i, X i)) (C : Set (∀ i, X i)) : ℝ :=
  ∑ x, ν.prob x * C.indicator (fun x => sgn (P.value x)) x

theorem cylBias_def (P : NOFProblem X) (ν : FinDist (∀ i, X i)) (C : Set (∀ i, X i)) :
    cylBias P ν C = ∑ x, ν.prob x * C.indicator (fun x => sgn (P.value x)) x :=
  rfl

/-- The mass of a signed weight `ψ` on `C`: `∑_{x ∈ C} ψ(x)`. -/
noncomputable def cylMass (ψ : (∀ i, X i) → ℝ) (C : Set (∀ i, X i)) : ℝ :=
  ∑ x, C.indicator ψ x

theorem cylMass_def (ψ : (∀ i, X i) → ℝ) (C : Set (∀ i, X i)) :
    cylMass ψ C = ∑ x, C.indicator ψ x :=
  rfl

/-- Every cylinder intersection has `ν`-bias at most `γ` in absolute value. -/
def CylDiscBound (P : NOFProblem X) (ν : FinDist (∀ i, X i)) (γ : ℝ) : Prop :=
  ∀ C : Set (∀ i, X i), IsCylIntersection C → |cylBias P ν C| ≤ γ

theorem cylDiscBound_iff (P : NOFProblem X) (ν : FinDist (∀ i, X i)) (γ : ℝ) :
    CylDiscBound P ν γ ↔ ∀ C : Set (∀ i, X i), IsCylIntersection C → |cylBias P ν C| ≤ γ :=
  Iff.rfl

end Cylinders

end CommunicationComplexity.NOF
