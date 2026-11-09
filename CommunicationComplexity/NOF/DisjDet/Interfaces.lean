import CommunicationComplexity.NOF.Interfaces

/-!
# Target statements for the deterministic disjointness bound

This file states, but does not prove, the results of `NOF_DISJ_DET_PLAN.md`: the Rao–Yehudayoff
lower bound `Ω(n / 4^k)` for deterministic number-on-the-forehead protocols computing
disjointness. Sources: [RY15] A. Rao and A. Yehudayoff, *Simplified lower bounds on the
multiparty communication complexity of disjointness*, CCC 2015 (ECCC TR14-060, revision 1,
Appendix B); [She12] A. Sherstov, *The multiparty communication complexity of set disjointness*,
STOC 2012, Theorem 4.2.

## Block-structured inputs

The discrepancy bound is stated for players `Option (Fin p)`: player `none` is the *free*
player and players `some j` are the `p` *constrained* players, so there are `p + 1` players.
Each player holds a subset of a finite universe `U`, as a function `U → Bool` (`Inp p U`). The
universe contains pairwise disjoint blocks `B i`; outside the blocks every input equals a fixed
default `y`.

* `common x B`: the elements of `B` in every constrained player's set.
* `validSet B y`: the inputs equal to `y` off the blocks with exactly one common element in each
  block. The uniform distribution on it is the distribution `µ` of [RY15] Figure 1 on every
  block, independently: the constrained players' sets are uniform subject to having exactly one
  common element, and the free player's set is uniform.
* `blockSign B x`: `(−1)^{d}`, where `d` is the number of blocks on which the `p + 1` sets are
  disjoint, i.e. on which no element lies in every player's set. This is
  `(−1)^{Σᵢ Disjoint(Fᵢ)}` in [RY15].

## The per-block estimate

For the induction step of [RY15] Appendix B, with `p + 1` constrained players and a block `B`:

* `restCommon x B`: the elements of `B` in the sets of the constrained players other than
  `some 0` (all of `B` when `p = 0`); this is `w` in the plan.
* `withFirst x s`: `x` with player `some 0`'s set replaced by `s`.
* `firstChoices x B`: the replacements `s ⊆ B` that keep exactly one common element on `B`, that
  is, that meet `restCommon x B` in exactly one point. The weight `1 / |firstChoices x B|`
  resamples player `some 0` given the other players.
* `blockValid B`: the configurations supported in `B` (every set inside `B`) with exactly one
  common element.
* `pairFactor p B x s`: `1` when `x` and `withFirst x s` have the same common element, and
  otherwise `(2^p − 1)² (1/|Q| + 1/|Q'|) / 2`, where `Q = B ∩ (S_{some 0} ∖ s)` and
  `Q' = B ∩ (s ∖ S_{some 0})`. On the pairs summed in `BlockPairEstimate` (`x ∈ blockValid B`,
  `s ∈ firstChoices x B`), the second case has both `Q` and `Q'` nonempty: they contain the two
  different common elements. So no division by zero occurs where the definition is used.

## Targets

* `DisjBlockDiscBound` ([She12] Theorem 4.2; [RY15] (7)): for every cylinder intersection `C`,
  `(Σ_{x ∈ V} 1_C(x) σ(x))² · ∏ᵢ |Bᵢ| ≤ |V|² (2^p − 1)^{2|I|}`, with `V = validSet B y` and
  `σ = blockSign B`. When `V` is nonempty (so every block is nonempty), dividing by
  `|V|² ∏ᵢ |Bᵢ|` and taking square roots gives [RY15] (7): `|𝔼_V 1_C σ| ≤ ∏ᵢ (2^p − 1)/√|Bᵢ|`.
  For `p ≥ 1`, `V` is nonempty exactly when every block is nonempty; for `p = 0` (where the
  common part of no sets is the whole block), exactly when every block has one element. When `V`
  is empty there is no distribution to average over, and both sides of the squared form are `0`.
  The squared form needs neither square roots nor divisions.
* `BlockPairEstimate` ([RY15] (10)–(13)): for every block `B` of size `ℓ`,
  `ℓ · Σ_{x ∈ blockValid B} Σ_{s ∈ firstChoices x B} pairFactor p B x s / |firstChoices x B|
  ≤ (2^{p+1} − 1)² · |blockValid B|`.
* `NofDisjDetLowerBound` ([RY15] Theorem 1): for `k ≥ 2`, a deterministic protocol for
  `nofDisj k n` costs at least `n / 4^{k+1}`.

Each target is a `Prop`-valued definition, so nothing here is assumed; the `*_iff` theorems
restate the definitions by `Iff.rfl` so that `lean-loop` protects their texts. The unfolding
theorems `common_def`, `mem_validSet`, `blockSign_def`, `restCommon_def`, `withFirst_def`,
`mem_firstChoices`, `blockValid_def` and `pairFactor_def` protect the definitions the targets
depend on.
-/

namespace CommunicationComplexity.NOF

open Finset
open scoped BigOperators

namespace DisjDet

/-- Inputs with `p` constrained players `some j` and the free player `none`: each player holds a
subset of `U`. -/
abbrev Inp (p : ℕ) (U : Type) : Type := Option (Fin p) → U → Bool

variable {p : ℕ} {U I : Type}

/-- The elements of `B` that lie in every constrained player's set. -/
def common (x : Inp p U) (B : Finset U) : Finset U :=
  B.filter fun u => ∀ j : Fin p, x (some j) u = true

theorem common_def (x : Inp p U) (B : Finset U) :
    common x B = B.filter fun u => ∀ j : Fin p, x (some j) u = true :=
  rfl

/-- **The valid inputs**: equal to `y` off the blocks, with exactly one common element of the
constrained players in each block. The free player's sets are unconstrained. -/
def validSet [Fintype U] [DecidableEq U] [Fintype I] (B : I → Finset U) (y : Inp p U) :
    Finset (Inp p U) :=
  univ.filter fun x => (∀ u, (∀ i, u ∉ B i) → ∀ j, x j u = y j u) ∧
    ∀ i, (common x (B i)).card = 1

theorem mem_validSet [Fintype U] [DecidableEq U] [Fintype I] (B : I → Finset U) (y : Inp p U)
    (x : Inp p U) :
    x ∈ validSet B y ↔ (∀ u, (∀ i, u ∉ B i) → ∀ j, x j u = y j u) ∧
      ∀ i, (common x (B i)).card = 1 := by
  simp [validSet]

/-- **The block sign** `(−1)^{d}`, where `d` is the number of blocks on which the players' sets
are disjoint: no element of the block lies in every player's set. -/
noncomputable def blockSign [Fintype I] (B : I → Finset U) (x : Inp p U) : ℝ :=
  ∏ i, if ∃ u ∈ B i, ∀ j, x j u = true then 1 else -1

theorem blockSign_def [Fintype I] (B : I → Finset U) (x : Inp p U) :
    blockSign B x = ∏ i, if ∃ u ∈ B i, ∀ j, x j u = true then 1 else -1 :=
  rfl

/-- The elements of `B` in the sets of the constrained players other than `some 0`. With
`p + 1` constrained players these are players `some 1, …, some p`; for `p = 0` it is all of
`B`. -/
def restCommon (x : Inp (p + 1) U) (B : Finset U) : Finset U :=
  B.filter fun u => ∀ j : Fin p, x (some j.succ) u = true

theorem restCommon_def (x : Inp (p + 1) U) (B : Finset U) :
    restCommon x B = B.filter fun u => ∀ j : Fin p, x (some j.succ) u = true :=
  rfl

/-- `x` with player `some 0`'s set replaced by `s`. -/
def withFirst (x : Inp (p + 1) U) (s : U → Bool) : Inp (p + 1) U :=
  Function.update x (some 0) s

theorem withFirst_def (x : Inp (p + 1) U) (s : U → Bool) :
    withFirst x s = Function.update x (some 0) s :=
  rfl

/-- The replacements `s ⊆ B` for player `some 0` that keep exactly one common element on `B`. -/
def firstChoices [Fintype U] [DecidableEq U] (x : Inp (p + 1) U) (B : Finset U) :
    Finset (U → Bool) :=
  univ.filter fun s => (∀ u, u ∉ B → s u = false) ∧ (common (withFirst x s) B).card = 1

theorem mem_firstChoices [Fintype U] [DecidableEq U] (x : Inp (p + 1) U) (B : Finset U)
    (s : U → Bool) :
    s ∈ firstChoices x B ↔ (∀ u, u ∉ B → s u = false) ∧ (common (withFirst x s) B).card = 1 := by
  simp [firstChoices]

/-- The valid configurations of one block: every set inside `B`, and exactly one common element
of the constrained players. -/
def blockValid [Fintype U] [DecidableEq U] (B : Finset U) : Finset (Inp p U) :=
  validSet (fun _ : Unit => B) fun _ _ => false

theorem blockValid_def [Fintype U] [DecidableEq U] (B : Finset U) :
    (blockValid B : Finset (Inp p U)) = validSet (fun _ : Unit => B) fun _ _ => false :=
  rfl

/-- **The factor of one block** in the induction step of [RY15] Appendix B (inequality (10)):
`1` when `x` and `withFirst x s` have the same common element in `B`, and otherwise
`(2^p − 1)² (1/|Q| + 1/|Q'|) / 2` with `Q = B ∩ (S_{some 0} ∖ s)` and `Q' = B ∩ (s ∖ S_{some 0})`.
-/
noncomputable def pairFactor [DecidableEq U] (p : ℕ) (B : Finset U) (x : Inp (p + 1) U)
    (s : U → Bool) : ℝ :=
  if common x B = common (withFirst x s) B then 1
  else ((2 : ℝ) ^ p - 1) ^ 2 *
    (1 / ((B.filter fun u => x (some 0) u = true ∧ s u = false).card : ℝ) +
      1 / ((B.filter fun u => s u = true ∧ x (some 0) u = false).card : ℝ)) / 2

theorem pairFactor_def [DecidableEq U] (p : ℕ) (B : Finset U) (x : Inp (p + 1) U) (s : U → Bool) :
    pairFactor p B x s =
      if common x B = common (withFirst x s) B then 1
      else ((2 : ℝ) ^ p - 1) ^ 2 *
        (1 / ((B.filter fun u => x (some 0) u = true ∧ s u = false).card : ℝ) +
          1 / ((B.filter fun u => s u = true ∧ x (some 0) u = false).card : ℝ)) / 2 :=
  rfl

end DisjDet

/-! ### Targets -/

/-- **The block discrepancy bound** ([She12] Theorem 4.2; [RY15] Appendix B, inequality (7)),
squared and without divisions. For `p` constrained players and pairwise disjoint blocks `B`,
every cylinder intersection `C` satisfies
`(Σ_{x ∈ V} 1_C(x) σ(x))² · ∏ᵢ |Bᵢ| ≤ |V|² (2^p − 1)^{2|I|}`, where `V = validSet B y` and
`σ = blockSign B`. That is, `|𝔼_V 1_C σ| ≤ ∏ᵢ (2^p − 1)/√|Bᵢ|` when `V` is nonempty (for
`p ≥ 1`: every block nonempty; for `p = 0`: every block a singleton). When `V` is empty both sides
are `0`.
-/
def DisjBlockDiscBound : Prop :=
  ∀ (p : ℕ) {U I : Type} [Fintype U] [DecidableEq U] [Fintype I] (B : I → Finset U)
    (y : DisjDet.Inp p U) (C : Set (DisjDet.Inp p U)),
    Pairwise (fun i i' => Disjoint (B i) (B i')) → IsCylIntersection C →
      (∑ x ∈ DisjDet.validSet B y, C.indicator (DisjDet.blockSign B) x) ^ 2 *
          ∏ i, ((B i).card : ℝ) ≤
        ((DisjDet.validSet B y).card : ℝ) ^ 2 * ((2 : ℝ) ^ p - 1) ^ (2 * Fintype.card I)

theorem disjBlockDiscBound_iff :
    DisjBlockDiscBound ↔ ∀ (p : ℕ) {U I : Type} [Fintype U] [DecidableEq U] [Fintype I]
      (B : I → Finset U) (y : DisjDet.Inp p U) (C : Set (DisjDet.Inp p U)),
      Pairwise (fun i i' => Disjoint (B i) (B i')) → IsCylIntersection C →
        (∑ x ∈ DisjDet.validSet B y, C.indicator (DisjDet.blockSign B) x) ^ 2 *
            ∏ i, ((B i).card : ℝ) ≤
          ((DisjDet.validSet B y).card : ℝ) ^ 2 * ((2 : ℝ) ^ p - 1) ^ (2 * Fintype.card I) :=
  Iff.rfl

/-- **The per-block estimate** ([RY15] Appendix B, inequalities (10)–(13)). For `p + 1`
constrained players and a block `B` of size `ℓ`, the weighted sum of `pairFactor` over valid
configurations `x` and replacements `s` for player `some 0`, with weight
`1 / |firstChoices x B|`, is at most `(2^{p+1} − 1)² |blockValid B| / ℓ`. -/
def BlockPairEstimate : Prop :=
  ∀ (p : ℕ) {U : Type} [Fintype U] [DecidableEq U] (B : Finset U),
    (B.card : ℝ) * ∑ x ∈ (DisjDet.blockValid B : Finset (DisjDet.Inp (p + 1) U)),
        ∑ s ∈ DisjDet.firstChoices x B,
          DisjDet.pairFactor p B x s / ((DisjDet.firstChoices x B).card : ℝ) ≤
      ((2 : ℝ) ^ (p + 1) - 1) ^ 2 *
        ((DisjDet.blockValid B : Finset (DisjDet.Inp (p + 1) U)).card : ℝ)

theorem blockPairEstimate_iff :
    BlockPairEstimate ↔ ∀ (p : ℕ) {U : Type} [Fintype U] [DecidableEq U] (B : Finset U),
      (B.card : ℝ) * ∑ x ∈ (DisjDet.blockValid B : Finset (DisjDet.Inp (p + 1) U)),
          ∑ s ∈ DisjDet.firstChoices x B,
            DisjDet.pairFactor p B x s / ((DisjDet.firstChoices x B).card : ℝ) ≤
        ((2 : ℝ) ^ (p + 1) - 1) ^ 2 *
          ((DisjDet.blockValid B : Finset (DisjDet.Inp (p + 1) U)).card : ℝ) :=
  Iff.rfl

/-- **Deterministic disjointness is hard** ([RY15] Theorem 1): for `k ≥ 2` players, a
deterministic protocol for `nofDisj k n` costs at least `n / 4^{k+1}`. -/
def NofDisjDetLowerBound : Prop :=
  ∀ k n c : ℕ, 2 ≤ k → HasNOFProtocol (nofDisj k n) c → (n : ℝ) / 4 ^ (k + 1) ≤ c

theorem nofDisjDetLowerBound_iff :
    NofDisjDetLowerBound ↔
      ∀ k n c : ℕ, 2 ≤ k → HasNOFProtocol (nofDisj k n) c → (n : ℝ) / 4 ^ (k + 1) ≤ c :=
  Iff.rfl

end CommunicationComplexity.NOF
