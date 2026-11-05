import CommunicationComplexity.Probability.ConditioningEntropy
import CommunicationComplexity.Probability.SubsetEntropy
import CommunicationComplexity.Protocol.Transcript
import CommunicationComplexity.Protocol.Output
import CommunicationComplexity.Randomized.Basic
import CommunicationComplexity.Examples.Disjointness
import Mathlib.Data.Set.Finite.List

/-!
# Target statements for information-theoretic lower bounds

This file fixes the definitions and states, but does not prove, the results of
`INFORMATION_COMPLEXITY_PLAN.md`. They cover:

1. information-theoretic foundations;
2. transcripts as random variables;
3. the one-way lower bound for INDEX;
4. the Bar-Yossef–Jayram–Kumar–Sivakumar (BJKS) information-complexity lower bound for
   Disjointness.

## Definitions

* `FinDist.mutualInfo μ X Y = H(X) − H(X | Y)` and
  `FinDist.condMutualInfo μ X Y Z = H(X | Z) − H(X | (Y, Z))`, in bits.
* `FinDist.hellingerSq p q = 1 − ∑ √(p q)`, the squared Hellinger distance, and
  `FinDist.tvDist p q = (∑ |p − q|) / 2`.
* `FinDist.bitMix p q`: a uniform bit `B` together with a sample from `p` if `B = false` and from
  `q` if `B = true`. Its mutual information is the Jensen–Shannon divergence of `p` and `q`.
* `Transcript c`: lists of at most `c` bits.
* `fullTranscript π c r x y`: the seed `r` of a public-coin protocol `π` together with the
  first `c` bits sent on `(x, y)`. For every seed of depth at most `c`, which includes every
  supported seed of a cost-`c` protocol, nothing is cut.
* `index n`: Alice holds `x : Fin n → Bool`, Bob holds `i : Fin n`, and the answer is `x i`.
* `oneWayErrProb` and `HasOneWayPublicCoinProtocol`: public-coin protocols in which, for every
  supported seed, only Alice speaks and Bob outputs (`LProtocol.IsOneWay`).

## Targets

Each target is a `Prop`-valued definition with an `Iff.rfl` pin, as in
`GraphConnectivity/Interfaces.lean`, so nothing here is assumed.

* `TranscriptRectangle`: for every public-coin protocol, `Pr[T = τ | x, y]` factors as
  `a(x, τ) · b(y, τ)` with `a, b ≥ 0`. This is the rectangle property behind cut-and-paste.
* `InfoLeCommunication`: for inputs drawn independently of the seed, together with any
  auxiliary variable `D`, `I((X, Y); T | D) ≤ c` for a protocol of cost `c`.
* `AndInfoBound`: the single-coordinate estimate of BJKS. Take a factored family `P u v` of
  distributions with `P 0 0 (S) ≥ 1 − ε` and `P 1 1 (S) ≤ ε` for some event `S`, and
  `ε ≤ 1/2`. Then the average of `I(B; P_{0,B})` and `I(B; P_{B,0})` is at least
  `(1 − 2ε)² / 16`.
* `IndexOneWayLowerBound`: a one-way public-coin protocol for `index n` with error
  `ε ∈ [0, 1/2]` has cost at least `n (1 − h(ε))`, where `h` is the binary entropy in bits.
* `DisjInformationLowerBound`: a public-coin protocol for `disjointness n` with error
  `ε ≤ 1/2` has cost at least `n (1 − 2ε)² / 16`.

Logarithms are in base two. No statement relies on `x / 0 = 0`, on `logb 2 0` or on `√` of a
negative number. The arguments of `√` in `hellingerSq` are products of probabilities, which
are nonnegative.
-/

namespace CommunicationComplexity

/-! ### Information quantities -/

namespace FinDist

section Information

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- The mutual information `I(X; Y) = H(X) − H(X | Y)`, in bits. -/
noncomputable def mutualInfo (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  (μ.law X).entropy - condEntropy μ X Y

theorem mutualInfo_eq (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfo μ X Y = (μ.law X).entropy - condEntropy μ X Y :=
  rfl

/-- The conditional mutual information `I(X; Y | Z) = H(X | Z) − H(X | (Y, Z))`, in bits. -/
noncomputable def condMutualInfo (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  condEntropy μ X Z - condEntropy μ X (fun ω => (Y ω, Z ω))

theorem condMutualInfo_eq (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo μ X Y Z = condEntropy μ X Z - condEntropy μ X (fun ω => (Y ω, Z ω)) :=
  rfl

end Information

variable {α : Type*} [Fintype α]

/-- The squared Hellinger distance `h²(p, q) = 1 − ∑ₐ √(p a · q a)`. -/
noncomputable def hellingerSq (p q : FinDist α) : ℝ :=
  1 - ∑ a, Real.sqrt (p.prob a * q.prob a)

theorem hellingerSq_eq (p q : FinDist α) :
    hellingerSq p q = 1 - ∑ a, Real.sqrt (p.prob a * q.prob a) :=
  rfl

/-- The total variation distance `(∑ₐ |p a − q a|) / 2`. -/
noncomputable def tvDist (p q : FinDist α) : ℝ :=
  (∑ a, |p.prob a - q.prob a|) / 2

theorem tvDist_eq (p q : FinDist α) : tvDist p q = (∑ a, |p.prob a - q.prob a|) / 2 :=
  rfl

/-- A uniform bit `B` together with a sample from `p` if `B = false` and from `q` if
`B = true`. -/
noncomputable def bitMix (p q : FinDist α) : FinDist (Bool × α) where
  prob z := (if z.1 then q.prob z.2 else p.prob z.2) / 2
  nonneg z := by
    split_ifs
    · exact div_nonneg (q.nonneg _) (by norm_num)
    · exact div_nonneg (p.nonneg _) (by norm_num)
  sum_eq_one := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, ← Finset.sum_div, q.sum_eq_one,
      p.sum_eq_one]
    norm_num

theorem bitMix_prob (p q : FinDist α) (z : Bool × α) :
    (bitMix p q).prob z = (if z.1 then q.prob z.2 else p.prob z.2) / 2 :=
  rfl

end FinDist

/-! ### Transcripts -/

/-- Transcripts of at most `c` bits. -/
abbrev Transcript (c : ℕ) : Type :=
  {t : List Bool // t.length ≤ c}

theorem transcript_type_eq (c : ℕ) : Transcript c = {t : List Bool // t.length ≤ c} :=
  rfl

noncomputable instance (c : ℕ) : Fintype (Transcript c) :=
  have : Finite (Transcript c) := (List.finite_length_le Bool c).to_subtype
  Fintype.ofFinite _

/-- The full transcript of the public-coin protocol `π` with seed `r` on `(x, y)`: the seed
together with the first `c` bits sent. When `(π r).depth ≤ c` the list is not cut. -/
def fullTranscript {X Y : Type*} {m : ℕ} (π : Fin m → Protocol X Y Bool) (c : ℕ) (r : Fin m)
    (x : X) (y : Y) : Fin m × Transcript c :=
  (r, ⟨((π r).transcript x y).take c, List.length_take_le c _⟩)

theorem fullTranscript_eq {X Y : Type*} {m : ℕ} (π : Fin m → Protocol X Y Bool) (c : ℕ)
    (r : Fin m) (x : X) (y : Y) :
    fullTranscript π c r x y =
      (r, ⟨((π r).transcript x y).take c, List.length_take_le c _⟩) :=
  rfl

/-! ### INDEX and one-way public-coin protocols -/

/-- INDEX: Alice holds `x : Fin n → Bool`, Bob holds `i : Fin n`, and the answer is `x i`. -/
def index (n : ℕ) : Problem (Fin n → Bool) (Fin n) :=
  Problem.total fun x i => x i

theorem index_eq (n : ℕ) : index n = Problem.total fun x i => x i :=
  rfl

variable {X Y : Type*}

/-- The error probability of the public-coin protocol `π` with local outputs on `(x, y)`. -/
noncomputable def oneWayErrProb (P : Problem X Y) {m : ℕ} (μ : FinDist (Fin m))
    (π : Fin m → LProtocol X Y Bool) (x : X) (y : Y) : ℝ :=
  ∑ r, μ.prob r * wrong P ((π r).run x y) x y

theorem oneWayErrProb_eq (P : Problem X Y) {m : ℕ} (μ : FinDist (Fin m))
    (π : Fin m → LProtocol X Y Bool) (x : X) (y : Y) :
    oneWayErrProb P μ π x y = ∑ r, μ.prob r * wrong P ((π r).run x y) x y :=
  rfl

/-- `P` has a one-way public-coin protocol of cost `≤ c` and worst-case error `≤ ε`. For every
supported seed, only Alice speaks, Bob outputs, and at most `c` bits are sent. -/
def HasOneWayPublicCoinProtocol (P : Problem X Y) (ε : ℝ) (c : ℕ) : Prop :=
  ∃ (m : ℕ) (μ : FinDist (Fin m)) (π : Fin m → LProtocol X Y Bool),
    (∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c ∧ (π r).IsOneWay) ∧
      ∀ x y, (x, y) ∈ P.domain → oneWayErrProb P μ π x y ≤ ε

theorem hasOneWayPublicCoinProtocol_iff (P : Problem X Y) (ε : ℝ) (c : ℕ) :
    HasOneWayPublicCoinProtocol P ε c ↔
      ∃ (m : ℕ) (μ : FinDist (Fin m)) (π : Fin m → LProtocol X Y Bool),
        (∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c ∧ (π r).IsOneWay) ∧
          ∀ x y, (x, y) ∈ P.domain → oneWayErrProb P μ π x y ≤ ε :=
  Iff.rfl

/-! ### Target statements -/

/-- **Rectangle property of transcripts.** For every public-coin protocol `(μ, π)` and every
`c`, `Pr_r[fullTranscript π c r x y = τ]` factors as `a(x, τ) · b(y, τ)` with `a, b ≥ 0`. -/
def TranscriptRectangle : Prop :=
  ∀ {X Y : Type} (m c : ℕ) (μ : FinDist (Fin m)) (π : Fin m → Protocol X Y Bool),
    ∃ a : X → Fin m × Transcript c → ℝ, ∃ b : Y → Fin m × Transcript c → ℝ,
      (∀ x τ, 0 ≤ a x τ) ∧ (∀ y τ, 0 ≤ b y τ) ∧
        ∀ x y τ, (μ.law fun r => fullTranscript π c r x y).prob τ = a x τ * b y τ

theorem transcriptRectangle_iff :
    TranscriptRectangle ↔
      ∀ {X Y : Type} (m c : ℕ) (μ : FinDist (Fin m)) (π : Fin m → Protocol X Y Bool),
        ∃ a : X → Fin m × Transcript c → ℝ, ∃ b : Y → Fin m × Transcript c → ℝ,
          (∀ x τ, 0 ≤ a x τ) ∧ (∀ y τ, 0 ≤ b y τ) ∧
            ∀ x y τ, (μ.law fun r => fullTranscript π c r x y).prob τ = a x τ * b y τ :=
  Iff.rfl

/-- **Information is at most communication.** Let `(μ, π)` be a public-coin protocol of cost
`c`, and let the inputs, with an auxiliary variable `D`, be drawn from `ζ` independently of the
seed. Then `I((X, Y); T | D) ≤ c` for the full transcript `T`. -/
def InfoLeCommunication : Prop :=
  ∀ {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq X]
    [DecidableEq Y] (m c : ℕ) (μ : FinDist (Fin m)) (π : Fin m → Protocol X Y Bool),
    (∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c) → ∀ ζ : FinDist (A × X × Y),
      FinDist.condMutualInfo (μ.prod ζ) (fun ω => (ω.2.2.1, ω.2.2.2))
        (fun ω => fullTranscript π c ω.1 ω.2.2.1 ω.2.2.2) (fun ω => ω.2.1) ≤ c

theorem infoLeCommunication_iff :
    InfoLeCommunication ↔
      ∀ {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq X]
        [DecidableEq Y] (m c : ℕ) (μ : FinDist (Fin m)) (π : Fin m → Protocol X Y Bool),
        (∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c) → ∀ ζ : FinDist (A × X × Y),
          FinDist.condMutualInfo (μ.prod ζ) (fun ω => (ω.2.2.1, ω.2.2.2))
            (fun ω => fullTranscript π c ω.1 ω.2.2.1 ω.2.2.2) (fun ω => ω.2.1) ≤ c :=
  Iff.rfl

/-- **The single-coordinate estimate (BJKS, AND).** Let `P u v` be distributions on a finite
type that factor as `a(u, τ) · b(v, τ)`. Suppose some event `S` has `P 0 0 (S) ≥ 1 − ε` and
`P 1 1 (S) ≤ ε`, with `ε ≤ 1/2`. Then the average of the mutual informations of `P 0 0` with
`P 0 1` and of `P 0 0` with `P 1 0`, each with a uniform selector bit, is at least
`(1 − 2ε)² / 16`. -/
def AndInfoBound : Prop :=
  ∀ {T : Type} [Fintype T] [DecidableEq T] (P : Bool → Bool → FinDist T) (ε : ℝ),
    (∃ a b : Bool → T → ℝ, (∀ u τ, 0 ≤ a u τ) ∧ (∀ v τ, 0 ≤ b v τ) ∧
      ∀ u v τ, (P u v).prob τ = a u τ * b v τ) →
    ε ≤ 1 / 2 →
    (∃ S : Set T, 1 - ε ≤ (P false false).eventMass S ∧ (P true true).eventMass S ≤ ε) →
    (1 - 2 * ε) ^ 2 / 16 ≤
      (FinDist.mutualInfo (FinDist.bitMix (P false false) (P false true)) Prod.fst Prod.snd +
        FinDist.mutualInfo (FinDist.bitMix (P false false) (P true false)) Prod.fst
          Prod.snd) / 2

theorem andInfoBound_iff :
    AndInfoBound ↔
      ∀ {T : Type} [Fintype T] [DecidableEq T] (P : Bool → Bool → FinDist T) (ε : ℝ),
        (∃ a b : Bool → T → ℝ, (∀ u τ, 0 ≤ a u τ) ∧ (∀ v τ, 0 ≤ b v τ) ∧
          ∀ u v τ, (P u v).prob τ = a u τ * b v τ) →
        ε ≤ 1 / 2 →
        (∃ S : Set T, 1 - ε ≤ (P false false).eventMass S ∧ (P true true).eventMass S ≤ ε) →
        (1 - 2 * ε) ^ 2 / 16 ≤
          (FinDist.mutualInfo (FinDist.bitMix (P false false) (P false true)) Prod.fst
              Prod.snd +
            FinDist.mutualInfo (FinDist.bitMix (P false false) (P true false)) Prod.fst
              Prod.snd) / 2 :=
  Iff.rfl

/-- **INDEX, one-way.** A one-way public-coin protocol for `index n` with error
`ε ∈ [0, 1/2]` has cost at least `n (1 − h(ε))`, where `h` is the binary entropy in bits. -/
def IndexOneWayLowerBound : Prop :=
  ∀ (n : ℕ) (ε : ℝ) (c : ℕ), 0 ≤ ε → ε ≤ 1 / 2 → HasOneWayPublicCoinProtocol (index n) ε c →
    (n : ℝ) * (1 - binEntropyBits ε) ≤ c

theorem indexOneWayLowerBound_iff :
    IndexOneWayLowerBound ↔
      ∀ (n : ℕ) (ε : ℝ) (c : ℕ), 0 ≤ ε → ε ≤ 1 / 2 →
        HasOneWayPublicCoinProtocol (index n) ε c → (n : ℝ) * (1 - binEntropyBits ε) ≤ c :=
  Iff.rfl

/-- **Disjointness by information complexity (BJKS).** A public-coin protocol for
`disjointness n` with error `ε ≤ 1/2` has cost at least `n (1 − 2ε)² / 16`. -/
def DisjInformationLowerBound : Prop :=
  ∀ (n : ℕ) (ε : ℝ) (c : ℕ), ε ≤ 1 / 2 → HasPublicCoinProtocol (Examples.disjointness n) ε c →
    (n : ℝ) * (1 - 2 * ε) ^ 2 / 16 ≤ c

theorem disjInformationLowerBound_iff :
    DisjInformationLowerBound ↔
      ∀ (n : ℕ) (ε : ℝ) (c : ℕ), ε ≤ 1 / 2 → HasPublicCoinProtocol (Examples.disjointness n) ε c →
        (n : ℝ) * (1 - 2 * ε) ^ 2 / 16 ≤ c :=
  Iff.rfl

end CommunicationComplexity
