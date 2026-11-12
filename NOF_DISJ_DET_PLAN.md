# Deterministic NOF disjointness: formalization plan

Prove the Rao–Yehudayoff lower bound: **every deterministic `k`-party number-on-the-forehead
protocol for disjointness on `n` bits costs `Ω(n / 4^k)` bits.** Explicitly, `n / 4^{k+1} ≤ c`.
This is linear in `n`. The library's current disjointness bound (`nofDisjLowerBound`, NOF_PLAN.md
Stage 10) is randomized and gives `n^{1/(k+1)} / (5 · 10⁶ · 2^{2^k}) − 4`. For deterministic
protocols the new bound is stronger for every `k ≥ 2`. Grolmusz's protocol for disjointness costs
`O(log² n + k² n / 2^k)`, so the dependence on `n` is optimal.

The proof has two parts:
1. **A discrepancy bound** ([She12] Theorem 4.2, proved in [RY15] Appendix B). Split the universe
   into `m` blocks of size `ℓ`. In each block, the first `k − 1` players' sets share exactly one
   element, chosen at random, and the last player's set is uniform. Then every cylinder
   intersection has correlation at most `((2^{k−1} − 1)/√ℓ)^m` with the parity of the number of
   disjoint blocks. The proof is an induction on `k` that removes one player per step.
2. **A counting step** ([RY15] Theorem 1). On valid inputs a correct protocol answers "disjoint"
   only when every block is disjoint, which has probability `2^{−m}`. Generalized discrepancy then
   gives `2^{1−m} ≤ 2^c ((2^{k−1} − 1)/√ℓ)^m`. Take `ℓ = 16 (2^{k−1} − 1)²`, so the factor is
   `1/4`, and `c ≥ m + 1`.

**Status.** Complete. All three targets of `NOF/DisjDet/Interfaces.lean` are proved without
hypotheses in `NOF/DisjDet/Main.lean`, and `disjDetTargets` collects them: `blockPairEstimate`
(Stage 3), `disjBlockDiscBound` (Stage 4, from `blockPairEstimate`) and `nofDisjDetLowerBound`
(Stage 5, from `disjBlockDiscBound`). The explicit form `nofDisjDet_lowerBound_explicit` gives
`c ≥ ⌊n / (16 (2^{k−1} − 1)²)⌋ + 1` for `k ≥ 2` and `n ≥ 1`. `nofDisj_explicit_lt_det` shows that
the target form `n / 4^{k+1}` exceeds the right-hand side of the randomized bound
`nofDisj_lowerBound_explicit` for every `k` and `n`, so for deterministic protocols the new bound is
the stronger one. The development is about 3,800 lines in `NOF/DisjDet/` and 1,350 lines of checks
in `CommunicationComplexityChecks/DisjDet*.lean`. Each stage's subsection in §4 ends with an
**As built** paragraph recording its files, its main declarations and its departures from this plan.

**Sources.**
- [RY15] A. Rao and A. Yehudayoff, *Simplified lower bounds on the multiparty communication
  complexity of disjointness*, CCC 2015 (LIPIcs 33, 88–101); ECCC TR14-060, revision 1
  (`~/TEX/FAMOUS/papers/rao-yehudayoff-disj.pdf`). Uses: Figure 1 (the distribution `µ`),
  Theorem 5 and its proof in Appendix B (inequalities (7)–(14)), and the proof of Theorem 1.
- [She12] A. Sherstov, *The multiparty communication complexity of set disjointness*, STOC 2012,
  Theorem 4.2: the original discrepancy bound. Not local; [RY15] Appendix B is self-contained.
- The library: `NOF/Basic.lean`, `NOF/Interfaces.lean` (`nofDisj`, `IsCylIntersection`,
  `cylMass`, `sgn`), `NofGeneralizedDiscrepancy` (`NOF/Randomized.lean`), and the relabeling
  lemmas of `NOF/Protocol.lean`.

**Scope.** Only the deterministic bound. Sherstov's randomized `Ω(√n / (k 2^k))` ([RY15]
Theorem 2) needs a different distribution, the harder discrepancy bound ([She13], [RY15]
Theorem 6) and approximation theory ([RY15] Theorem 3). It is out of scope (§9).

## 1. Target statements

### 1.1 Block-structured inputs

The discrepancy bound uses a different set of players from `nofDisj`, and arbitrary blocks:
- **Players** `Option (Fin p)`. Player `none` is the *free* player. Players `some j` are the `p`
  *constrained* players, so there are `k = p + 1` players. The induction step removes player
  `some 0` and renames `some (j + 1)` to `some j`.
- **Inputs** `Inp p U := Option (Fin p) → U → Bool`, player-major as in `NOF/`. `U` is a finite
  universe with decidable equality.
- **Blocks** `B : I → Finset U`, pairwise disjoint. They may have different sizes, because the
  induction step creates blocks of arbitrary size inside the old ones. Coordinates outside the
  blocks are fixed to a default `y : Inp p U`.

```lean
namespace CommunicationComplexity.NOF.DisjDet

/-- The elements of `B` that lie in every constrained player's set. -/
def common (x : Inp p U) (B : Finset U) : Finset U :=
  B.filter fun u => ∀ j : Fin p, x (some j) u = true

/-- The support of `µ^I`: equal to `y` off the blocks, with exactly one common element in each
block. The free player's sets are unconstrained. -/
def validSet (B : I → Finset U) (y : Inp p U) : Finset (Inp p U) :=
  univ.filter fun x => (∀ u, (∀ i, u ∉ B i) → ∀ j, x j u = y j u) ∧
    ∀ i, (common x (B i)).card = 1

/-- `(−1)^{number of blocks on which the sets are disjoint}`. -/
def blockSign (B : I → Finset U) (x : Inp p U) : ℝ :=
  ∏ i, if ∃ u ∈ B i, ∀ j, x j u = true then 1 else -1
```

`µ^I` is the uniform distribution on `validSet B y`. On one block it is [RY15] Figure 1: the
constrained players' sets are uniform subject to having exactly one common element, and the free
player's set is uniform and independent. A block is disjoint exactly when its common element is
not in the free player's set, which happens for half of the free player's choices.

### 1.2 The targets

| Target | Statement | Source |
| --- | --- | --- |
| `DisjBlockDiscBound` | for every cylinder intersection `C`: `(Σ_{x ∈ V} 1_C(x) σ(x))² · ∏ᵢ |Bᵢ| ≤ |V|² (2^p − 1)^{2|I|}`, where `V = validSet B y` and `σ = blockSign B` | [She12] Thm 4.2; [RY15] (7) |
| `BlockPairEstimate` | the per-block estimate of §2.5: `ℓ · W(B) ≤ (2^{p+1} − 1)² · |𝒱(B)|` | [RY15] (10)–(13) |
| `NofDisjDetLowerBound` | for `k ≥ 2`: `HasNOFProtocol (nofDisj k n) c → n / 4^{k+1} ≤ c` | [RY15] Thm 1 |

```lean
def DisjBlockDiscBound : Prop :=
  ∀ (p : ℕ) {U I : Type} [Fintype U] [DecidableEq U] [Fintype I] (B : I → Finset U)
    (y : DisjDet.Inp p U) (C : Set (DisjDet.Inp p U)),
    Pairwise (fun i i' => Disjoint (B i) (B i')) → IsCylIntersection C →
      (∑ x ∈ DisjDet.validSet B y, C.indicator (DisjDet.blockSign B) x) ^ 2 *
          ∏ i, ((B i).card : ℝ) ≤
        ((DisjDet.validSet B y).card : ℝ) ^ 2 * ((2 : ℝ) ^ p - 1) ^ (2 * Fintype.card I)

def NofDisjDetLowerBound : Prop :=
  ∀ k n c : ℕ, 2 ≤ k → HasNOFProtocol (nofDisj k n) c → (n : ℝ) / 4 ^ (k + 1) ≤ c
```

`BlockPairEstimate` is stated in Stage 1 with its auxiliary definitions (§2.5). It is pinned so
that Stages 3 and 4 can run in parallel against one fixed statement. Every target gets a `*_iff`
restatement by `Iff.rfl`, and `disjDetTargets` collects the three at the end.

### 1.3 Design decisions

- **Squared form, no square roots or divisions.** [RY15] (7) bounds an expectation by
  `∏ (2^{k−1} − 1)/√ℓᵢ`. `DisjBlockDiscBound` squares it and multiplies through by `|V|²` and
  `∏ |Bᵢ|`. The two are equivalent when `V = validSet B y` is nonempty, which forces every
  block to be nonempty. For `p ≥ 1` that is exactly the condition; for `p = 0`, where the common
  part of no sets is the whole block, `V` is nonempty exactly when every block is a singleton.
  When `V` is empty there is nothing to average over, and both sides of the pinned form are
  `0`.
- **The induction starts at one player.** At `p = 0` the only player is the free one. A
  cylinder intersection is `∅` or everything. A valid block has exactly one element (the common
  part of zero sets is the whole block), and `Σ_V σ = 0` once there is a block, which matches
  the factor `2^0 − 1 = 0`. So the paper's base case `k = 2` becomes the first induction step and
  needs no separate proof. The per-block estimate (13) is stated without dividing by `2^p − 1`,
  so it holds at `p = 0` as well.
- **Ambient universe.** Blocks are `Finset`s of one fixed `U`, and coordinates outside the blocks
  are fixed. The induction step's new blocks `Qᵢ` and `Q'ᵢ` are again `Finset`s of `U`, so the
  inductive hypothesis applies with no change of type. The price is one factorization lemma that
  splits sums over `validSet` into products over blocks (§2.4).
- **Finite sums, not probability.** Every expectation in [RY15] is a weighted finite sum. The one
  non-uniform measure, which resamples player `some 0` given the others, appears as the weight
  `1 / |A(x)|`, where `A(x)` is a nonempty set of replacement sets. Weights are divided only by
  quantities proved positive.
- **Reuse generalized discrepancy.** The final step applies `nofGeneralizedDiscrepancy` at error
  `0` to `ψ = (−1)^m 1_V σ / |V|`. That avoids re-deriving the decomposition of a protocol into
  cylinder intersections.
- **Relabeling.** `nofDisj k n` has players `Fin k`. Stage 5 transfers the bound along an
  equivalence `Fin k ≃ Option (Fin (k − 1))` with `hasNOFProtocol_relabel_iff`, as Stage 10 of
  NOF_PLAN.md did.

## 2. Mathematical route

Notation for the induction step: `p + 1` constrained players `some 0, …, some p` and the free
player. For `x ∈ V` and block `i`:
- `cᵢ(x)` is the unique common element of block `i`;
- `wᵢ(x) = Bᵢ ∩ S_{some 1} ∩ … ∩ S_{some p}` (all of `Bᵢ` when `p = 0`) does not depend on
  player `some 0`;
- `Aᵢ(x) = {s ⊆ Bᵢ : |s ∩ wᵢ(x)| = 1}`, so `|Aᵢ| = |wᵢ| 2^{ℓᵢ − |wᵢ|}`;
- `A(x)` is the set of replacements `s : U → Bool` for player `some 0`, equal to `y` off the
  blocks and in `Aᵢ(x)` on every block, so `|A(x)| = ∏ᵢ |Aᵢ(x)|`;
- `x^s` is `x` with player `some 0`'s set replaced by `s`.

Then `x ∈ V` exactly when `x` matches `y` off the blocks and player `some 0`'s set lies in
`A(x)`.

### 2.1 Cauchy–Schwarz over player `some 0` ([RY15] (8))

Write `C = ⋂ⱼ Sⱼ`. The indicator of `S_{some 0}` does not depend on player `some 0`'s input; call
it `g`, and let `G = ∏_{j ≠ some 0} 1_{Sⱼ}`. Group `Σ_{x ∈ V} 1_C σ` by the other players' inputs
`x_r`. Weighted Cauchy–Schwarz, with weight `|A(x_r)|` (the number of valid choices for player
`some 0`) and `g² ≤ 1`, gives

`(Σ_{x ∈ V} 1_C σ)² ≤ |V| · Σ_{x ∈ V} Σ_{s ∈ A(x)} G(x) G(x^s) σ(x) σ(x^s) / |A(x)|.`

A generic lemma covers this: for a finite family of nonempty fibers, a `[0, 1]`-valued `g`
constant on fibers, and any real `h`,
`(Σ_r g_r Σ_{a ∈ F_r} h)² ≤ (Σ_r |F_r|) Σ_r (Σ_{a, a' ∈ F_r} h(a) h(a')) / |F_r|`.

### 2.2 One pair `(x, s)`

Fix `x ∈ V` and `s ∈ A(x)`, and set:
- `Zᵢ = [cᵢ(x) ≠ cᵢ(x^s)]`;
- `Qᵢ = Bᵢ ∩ (S_{some 0} ∖ s)` and `Q'ᵢ = Bᵢ ∩ (s ∖ S_{some 0})`.

Then:
- **`Zᵢ = 0`:** block `i` is disjoint in `x` exactly when it is disjoint in `x^s`, since the
  common element and the free player's set are the same. Its factor of `σ(x) σ(x^s)` is `1`.
- **`Zᵢ = 1`:** `cᵢ(x) ∈ Qᵢ` and `cᵢ(x^s) ∈ Q'ᵢ`. Block `i` of `x` is disjoint exactly when no
  `u ∈ Qᵢ` lies in every set of the players other than `some 0`; the same holds for `x^s` with
  `Q'ᵢ`. Restricted to `Qᵢ`, the remaining constrained players `some 1, …, some p` have exactly
  one common element, `cᵢ(x)`. The free player's set is unconstrained there; it may miss
  `cᵢ(x)`, or be empty. So `Qᵢ` is a valid block for the instance with `p` constrained players,
  in the sense of `validSet`, which constrains only those players. The same holds on `Q'ᵢ`, with
  `cᵢ(x^s)`.

### 2.3 Decomposition and the induction ([RY15] (9))

Fix player `some 0`'s set `x₀`, the replacement `s`, and a pattern `Z : I → Bool`. Consider the
inputs `x_r` of the other players with `(x₀, x_r) ∈ V`, `s ∈ A(x₀, x_r)`, and pattern `Z`. Split
them by their values off `D_Z = ⋃_{Zᵢ = 1} (Qᵢ ∪ Q'ᵢ)`. Each part is exactly
`validSet B' o` for:
- the instance with `p` constrained players (players renamed by `Option.map Fin.succ`);
- blocks `B'_{(i, b)} = Qᵢ` or `Q'ᵢ`, for `i` with `Zᵢ = 1` and `b : Bool`;
- default `o`, the part's values off `D_Z`.

Proving this equality is the delicate step. Off `D_Z` nothing varies. On each `Qᵢ` and `Q'ᵢ`,
validity for the new instance is equivalent to `x₀` and `s` meeting `wᵢ` in exactly one point
each. That uses the fact that `wᵢ` misses `S_{some 0} ∩ s`, which the fixed values determine.

On each part:
- `|A(x_r)|` is constant: `|wᵢ|` is `2` plus a fixed number when `Zᵢ = 1`, and fixed when
  `Zᵢ = 0`;
- `G(x) G(x^s) = 1_{C'}(x_r)`, where `C' = ⋂_{j ≠ some 0} {x_r : (x₀, x_r) ∈ Sⱼ ∧ (s, x_r) ∈ Sⱼ}`
  is a cylinder intersection of the smaller game;
- `σ(x) σ(x^s)` is the new instance's `blockSign`, by §2.2.

The inductive hypothesis bounds each part by `|part| · ∏_{Zᵢ = 1} (2^p − 1)² / √(|Qᵢ| |Q'ᵢ|)`.
Then `√(ab) ≤ (a + b)/2` ([RY15] (10)) gives the factor `φᵢ(x, s)`:
- `1` when `Zᵢ = 0`;
- `(2^p − 1)² (1/|Qᵢ| + 1/|Q'ᵢ|) / 2` when `Zᵢ = 1`, where both sets are nonempty.

Reassembling the parts:

`(Σ_{x ∈ V} 1_C σ)² ≤ |V| · Σ_{x ∈ V} Σ_{s ∈ A(x)} ∏ᵢ φᵢ(x, s) / |A(x)|.`

### 2.4 Independence of blocks ([RY15] (11))

The summand is a product over blocks of functions of that block's coordinates. The pairs `(x, s)`
range over a product of per-block sets, because coordinates off the blocks are fixed. So the
double sum is `∏ᵢ Wᵢ`, the product of per-block sums, and `|V| = ∏ᵢ |𝒱(Bᵢ)|`, where
`𝒱(B)` is the set of valid configurations supported in `B`. `BlockPairEstimate` bounds each
factor: `ℓᵢ Wᵢ ≤ (2^{p+1} − 1)² |𝒱(Bᵢ)|`. Multiplying gives `DisjBlockDiscBound` at `p + 1`.

The factorization lemma: for pairwise disjoint `Bᵢ`, a default off `⋃ Bᵢ`, and functions `Fᵢ`
that depend only on coordinates in `Bᵢ`, the sum of `∏ᵢ Fᵢ` over functions equal to the default
off the blocks is `∏ᵢ` (the sum of `Fᵢ` over functions equal to the default off `Bᵢ`). It is
proved once, element-major (`U → (players → Bool)`, via `Function.swap`), from
`Finset.prod_univ_sum`, and used for `|V|`, for `Σ_V σ = 0` and for the count of all-disjoint
inputs in Stage 5.

### 2.5 The per-block estimate ([RY15] (12)–(14))

Fix a block `B` with `ℓ = |B| ≥ 1` and `p + 1` constrained players, all sets inside `B`.
- `|𝒱(B)| = ℓ (2^{p+1} − 1)^{ℓ−1} 2^ℓ`: choose the common element; each other element has a
  membership vector in `{0,1}^{p+1}` other than all ones; the free player's set is arbitrary.
- `W(B) = Σ_{x ∈ 𝒱(B)} Σ_{s ∈ A(x)} φ(x, s) / |A(x)| ≤ W₀ + (2^p − 1)² (W₁ + W'₁)/2`, where:
  - `W₀` is the weighted count of pairs with `Z = 0`;
  - `W₁` is the weighted sum of `[Z = 1] / |Q|`, and `W'₁` the same with `Q'`.
- **Symmetry:** `(x, s) ↦ (x^s, S_{some 0})` is an involution that preserves the weight
  (`A` depends only on the other players), preserves `Z` and swaps `Q` and `Q'`. So `W'₁ = W₁`.
- **(12):** `ℓ W₀ ≤ (2^{p+1} − 1) |𝒱(B)|`. Group by `w = B ∩ S_{some 1} ∩ … ∩ S_{some p}`.
  Exactly `(2^p − 1)^{ℓ−|w|}` choices of those players give `w`. For each choice of the
  players other than `some 0`, the `|w| 2^{2(ℓ−|w|)}` pairs with `Z = 0`, weighted by
  `1/|A| = 1/(|w| 2^{ℓ−|w|})`, contribute `2^{ℓ−|w|}`. So
  `W₀ = 2^ℓ Σ_{∅ ≠ w ⊆ B} (2^{p+1} − 2)^{ℓ−|w|} ≤ 2^ℓ (2^{p+1} − 1)^ℓ`, by the binomial theorem
  (`Finset.prod_add`).
- **(14), the key count:** for `v ∈ B` and `q' ⊆ B ∖ {v}`, the weighted count of pairs with
  `c(x) = v` and `Q ∖ {v} = q'` is
  `(|𝒱(B)| / ℓ) π^{|q'|} (1 − π)^{ℓ−1−|q'|}`, where `π = (2^p − 1) / (2 (2^{p+1} − 1))`.
  - Summing over the replacement `s` first gives `[q' ⊆ S_{some 0} ∖ {v}] 2^{−|S_{some 0} ∖ {v}|}`.
  - The rest is a product over the elements `e ≠ v` (`Finset.prod_univ_sum`): `(2^p − 1)/2` if
    `e ∈ q'`, and `(2^p − 1)/2 + 2^p` otherwise.
- **(13):** `(2^p − 1) ℓ W₁ ≤ 2 (2^{p+1} − 1) |𝒱(B)|`. On `Z = 1`, `v ∈ Q`, so
  `|Q| = 1 + |q'|`. Regroup `Σ_v Σ_{q ∋ v} f(q) / |q| = Σ_{q ≠ ∅} f(q)`, and use
  `Σ_{q ⊆ B} π^{|q|} (1 − π)^{ℓ−|q|} = 1`. This is stated without dividing by `π`, so `p = 0`
  (`π = 0`) needs no special case.
- **Together:** `(2^{p+1} − 1) + 2 (2^p − 1)(2^{p+1} − 1) = (2^{p+1} − 1)²`.

### 2.6 The lower bound ([RY15] Theorem 1)

- **Parameters.** Let `k ≥ 2`, `p = k − 1`, `ℓ = 16 (2^{k−1} − 1)²`, `m = ⌊n / ℓ⌋`. Take
  `U = Fin n` and blocks `B_t = {tℓ, …, tℓ + ℓ − 1}` for `t < m`. Set the default to `false`
  everywhere, so padding columns are never all ones.
- **The witness.** `ψ(x) = (−1)^m 1_V(x) σ(x) / |V|`, transferred to `nofDisj k n` by relabeling.
  - `Σ |ψ| = 1`.
  - On `V`, `nofDisj` is `true` exactly when every block is disjoint, which holds for
    `|V| / 2^m` inputs (§2.4, half per block). `Σ_V σ = 0` for `m ≥ 1`, so the correlation
    with `sgn nofDisj` is `δ = 2^{1−m}`.
  - `DisjBlockDiscBound` gives `|cylMass ψ C| ≤ ((2^{k−1} − 1)² / ℓ)^{m/2} = 4^{−m}`.
- **Bound.** `nofGeneralizedDiscrepancy` at error `0` gives `2^{1−m} ≤ 2^c 4^{−m}`, that is,
  `c ≥ m + 1`. For `m = 0` and `n ≥ 1`, a protocol of cost `0` has one leaf, so its output is
  constant (`card_leaves_le`, `run_eq_of_transcript_eq`), while `nofDisj k n` takes both values.
  So `c ≥ ⌊n / ℓ⌋ + 1` for `n ≥ 1`. Since `ℓ < 4^{k+1}`, this gives `n / 4^{k+1} ≤ c`.

## 3. Existing foundations to reuse

- `IsCylIntersection`, `IsCylinder`, `cylMass`, `sgn` (`NOF/Basic.lean`); `nofDisj`
  (`NOF/Interfaces.lean`).
- `nofGeneralizedDiscrepancy` and `HasNOFProtocol.hasNOFPublicCoin` (`NOF/Randomized.lean`).
- `hasNOFProtocol_relabel_iff`, `NOFProblem.relabel` (`NOF/Protocol.lean`);
  `NOFProtocol.card_leaves_le`, `run_eq_of_transcript_eq` (`NOF/Cylinder.lean`).
- The relabeling `Fin (p + 1) ≃ Option (Fin p)` from Stage 10 (`finSuccEquiv`).
- Mathlib: `Finset.prod_univ_sum`, `Finset.prod_add`, `Fintype.piFinset`, `Finset.sum_fiberwise`,
  `Finset.sum_mul_sq_le_sq_mul_sq` (Cauchy–Schwarz), and `√(ab) ≤ (a + b)/2` (from
  `(√a − √b)² ≥ 0`, or `Real.geom_mean_le_arith_mean2_weighted`).

## 4. Stages

### Stage 1: plan, definitions and target statements

- **Files:** `NOF/DisjDet/Interfaces.lean`: `Inp`, `common`, `validSet`, `blockSign`, the
  definitions behind `BlockPairEstimate` (`restCommon`, `firstChoices`, `pairFactor`,
  `blockValid`), and the three targets with their `*_iff`.
- **Checks** (`CommunicationComplexityChecks/DisjDetInterfaces.lean`):
  - `|validSet| = 8` for one block of size `2` with `p = 1`, and `= 0` when a block is empty;
  - `Σ_V σ = 0` on one block;
  - the hypothesis `IsCylIntersection C` matters: at `p = 1`, one block of size `5`, the
    all-disjoint set (not a cylinder intersection) violates the inequality
    (`(|V|/2)² · 5 > |V|²`);
  - `firstChoices` is nonempty on valid inputs, so `pairFactor / |firstChoices|` never divides
    by `0`;
  - at `k = 2, n = 16` the target reads `16/64 ≤ c`; the trivial protocol of cost `n + 1`
    satisfies its hypothesis.
- Add the targets to `.lean-loop/config.toml` and a section to the brief.

**As built.** `NOF/DisjDet/Interfaces.lean` defines, in namespace `DisjDet`, `Inp`, `common`,
`validSet`, `blockSign`, `restCommon`, `withFirst`, `firstChoices`, `blockValid` and
`pairFactor`, each with an unfolding theorem (`common_def`, `mem_validSet`, `blockSign_def`,
`restCommon_def`, `withFirst_def`, `mem_firstChoices`, `blockValid_def`, `pairFactor_def`), and
states `DisjBlockDiscBound`, `BlockPairEstimate` and `NofDisjDetLowerBound` in
`CommunicationComplexity.NOF`, each with its `*_iff`. Departures: `BlockPairEstimate` has no
nonemptiness hypothesis on `B` (an empty block has no valid configuration, so both sides are
`0`); `firstChoices` fixes replacements to `false` off `B`, matching `blockValid`'s default.
Before pinning, both bounds were checked by exhaustive enumeration outside Lean:
`BlockPairEstimate` for `p ≤ 2` and `ℓ ≤ 4` (equality at `p = 0`), and `DisjBlockDiscBound` at
`p = 1` over all rectangles for one or two blocks of total size at most `4`. Checks
(`CommunicationComplexityChecks/DisjDetInterfaces.lean`): `|validSet| = 8` (one block of size
`2`), `160` (size `5`) and `0` (empty block); `Σ_V blockSign = 0` on one block; the hypothesis
`IsCylIntersection C` matters at `p = 0` (a non-cylinder set with sum `1` against the factor `0`)
and at `p = 1` (the disjoint inputs of a block of size `5`: `80² · 5 > 160²`);
`self_mem_firstChoices` and `pairFactor_sets_nonempty`, so no division by zero occurs on the
summed pairs; `firstChoices` at `p = 0`; and `NofDisjDetLowerBound` at `k = 2, n = 16` against
the trivial protocol. The counts use `decide`, with a local `maxRecDepth` for the block of size
`5`.

### Stage 2: the block toolkit

- **File:** `NOF/DisjDet/Blocks.lean` (namespace `DisjDet`).
- **Content:**
  - the factorization lemma of §2.4, and the element-wise product count
    (`Finset.prod_univ_sum` over membership vectors);
  - `|𝒱(B)| = ℓ (2^{p+1} − 1)^{ℓ−1} 2^ℓ`, the half count of disjoint configurations,
    `|V| = ∏ᵢ |𝒱(Bᵢ)|`, `Σ_V σ = 0` for `I` nonempty, and the count of all-disjoint inputs
    `|V| / 2^{|I|}`;
  - the weighted Cauchy–Schwarz lemma of §2.1;
  - the cylinder API: splitting `C = S_{some 0} ∩ ⋂_{j ≠ some 0} Sⱼ`; fixing player `some 0` to
    two values and pulling back along `Option.map Fin.succ`, which gives a cylinder intersection
    of the smaller game; a one-player cylinder intersection is `∅` or `univ`.
- **Checks:** the counts at `ℓ ∈ {1, 2, 3}` and `p ∈ {0, 1, 2}`; the factorization on two
  blocks; the pullback on a concrete rectangle.

**As built.** `NOF/DisjDet/Blocks.lean` (namespace `DisjDet`; helpers in `DisjDet.Blocks`).
Factorization: `boxSet` and `sum_boxSet_prod`, proved by induction on the set of blocks over any
commutative semiring (`Blocks.sum_boxSet_prod'`); `sum_validSet_prod` and `card_validSet`, with
inputs written element-major (`Function.swap`), validity of each block as an indicator factor,
and `Blocks.sum_boxSet_unit_congr` to change the default off a block. One block:
`card_blockValid` (`|𝒱(B)| = ℓ (2^p − 1)^{ℓ−1} 2^ℓ`, split by the common element, each part a
`Fintype.piFinset` of per-element sets of membership vectors), `two_mul_card_blockValid_disjoint`
(toggling the free player at the common element), `sum_validSet_blockSign` and
`card_validSet_allDisjoint`. Player `some 0`: `drop` and `insert0` with `drop_insert0`,
`insert0_drop`, `insert0_some_zero` (simp) and `withFirst_eq_insert0`; `globalChoices` (`A(x)`)
with `globalChoices_withFirst`, `self_mem_globalChoices`, `withFirst_mem_validSet`,
`card_globalChoices` (`|A(x)| = ∏ᵢ |firstChoices x (B i)|`) and `sum_validSet_eq_sum_drop`;
`sum_pairs_prod`, the pair sum of §2.4 as a product of per-block sums over `blockValid` and
`firstChoices` (pairs `(x, s)` as element-major functions into `(Option (Fin (p + 1)) → Bool) ×
Bool`; every denominator is positive on the summed pairs, `Blocks.card_firstChoices_pos`).
`sq_sum_fiber_le` (§2.1) follows from `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`. Cylinders:
`isCylIntersection_split` (`C = S₀ ∩ R`, membership in `S₀` read on `drop x`; fixing player
`some 0` to `a` and to `b` in `R` gives a cylinder intersection of the game with players
`Option (Fin p)`) and `isCylIntersection_zero`. Departures: the counts are stated for `p`
constrained players (`(2^p − 1)^{ℓ−1}`, the plan's formula with `p + 1` shifted); the element-wise
count uses `Fintype.card_piFinset` instead of `Finset.prod_univ_sum`; `sum_validSet_blockSign`
assumes `[Nonempty I]` (with no block the sum is `1`). Checks
(`CommunicationComplexityChecks/DisjDetBlocks.lean`): `card_blockValid` against `decide` for
`p ≤ 2`, `ℓ ≤ 3` and for a block inside a larger universe; the half count; two blocks
(`|V| = 16 = 8 · 2`, a concrete factorization `24 = 8 · 3`, `Σ_V σ = 0` counted, `4` all-disjoint
inputs); `card_globalChoices` (`4 = 4 · 1`, and `0` when a block has no replacement); the
regrouping by fibers; `sum_pairs_prod` at `Φ ≡ 1` gives back `card_validSet`; `I` empty; `p = 0`;
`sq_sum_fiber_le` at concrete values; the pullback on a three-player rectangle; and
`isCylIntersection_zero`.

### Stage 3: the per-block estimate

- **File:** `NOF/DisjDet/BlockPair.lean`. Proves `blockPairEstimate : BlockPairEstimate`
  (§2.5). It is self-contained counting and needs only the element-wise product count, which it
  may prove locally.
- **Checks:** (12) and the key count (14) at `p = 1, ℓ = 2` and `p = 2, ℓ = 3`, by `decide` on
  the counts; `p = 0`, where `W₁` has coefficient `0`; and the strengthened form of (13),
  `π ℓ W₁ ≤ (1 − (1 − π)^ℓ) |𝒱(B)|` (the sum over nonempty `q` is `1 − (1 − π)^ℓ`), with exact
  values. At `p = 1, ℓ = 2`: `|𝒱| = 24` and `W₁ = 4`, while the bound gives `W₁ ≤ 22`. It is
  far from tight, because (14) drops the condition `Z = 1`; the checks test the inequality, not
  equality.

**As built.** `NOF/DisjDet/BlockPair.lean` proves `blockPairEstimate : BlockPairEstimate` in
`CommunicationComplexity.NOF`, with helpers in `DisjDet.BlockPair`; it imports only
`Interfaces` and uses nothing from Stage 2. The split and the symmetry are as in §2.5:
`pairFactor / |A| = f₀ + (2^p − 1)² (f₁ + f₁')/2`, and the involution
`(x, s) ↦ (withFirst x s, x (some 0))` (`sum_swap`) gives `W'₁ = W₁`. Per configuration,
`firstChoices x B` is parametrized by `c' ∈ w` and `P ⊆ B ∖ w` (`sum_firstChoices_decomp`), so
`|A(x)| = |w| 2^{|B ∖ w|}` (`card_firstChoices`), the `Z = 0` part of `x` is `1/|w(x)|`
(`sum_same_div`), and the `Z = 1` part is at most `2/|S₀ ∩ B|` (`sum_diff_div_le`): for
`c' ≠ c(x)`, `Q = insert c(x) (T ∖ P)` with `T = (S₀ ∩ B) ∖ w`, and
`(|T| + 1) Σ_{P ⊆ D} 1/(|T ∖ P| + 1) ≤ 2 · 2^{|D|}` for `T ⊆ D`
(`card_add_one_mul_sum_sdiff_le`, from `(t + 1) C(t, m) = C(t + 1, m + 1)(m + 1)`).
**Departure from §2.5:** the global counts neither group by `w` nor use the key count (14), and
`|𝒱(B)|` is never computed. One bijection (`transport`) replaces the membership vector of the
common element by a vector of `P ∖ fullVec` and relates `𝒱(B)` to `𝒩 = noCommon B`, the
configurations inside `B` with no common element. Three choices of `P` give
`ℓ |𝒩| = (2^{p+1} − 1) |𝒱(B)|` (`card_mul_card_noCommon`), `Σ_{𝒱} 1/|w| ≤ |𝒩|`
(`sum_inv_card_restCommon_le`, hence (12)) and `(2^p − 1) Σ_{𝒱} 1/|S₀ ∩ B| ≤ |𝒩|`
(`sum_inv_card_first_le`, hence (13) without dividing by `2^p − 1`). So neither `p = 0` nor
`B = ∅` is a special case. Checks (`CommunicationComplexityChecks/DisjDetBlockPair.lean`):
`|𝒱| = 24`, `|𝒩| = 36` at `p = 1, ℓ = 2` and `56`, `196` at `p = 2, ℓ = 2`; the vector counts
behind `transport`; the `|w|` and `|S₀ ∩ B|` splits at `p = 1, ℓ = 2` (`Σ 1/|w| = W₀ = 20 ≤ 36`);
the per-configuration lemmas on one configuration at `p = 1, ℓ = 3`; and `blockPairEstimate` at
`p = 1, ℓ = 2`, at `B = ∅` (both sides `0`) and at `p = 0, ℓ = 1`, where both sides equal `2`.
The checks of (14) and of the strengthened (13) listed above were dropped with that route.

### Stage 4: the discrepancy bound

- **File:** `NOF/DisjDet/Discrepancy.lean`. Proves
  `disjBlockDiscBound_of (h : BlockPairEstimate) : DisjBlockDiscBound` by induction on `p`
  (§2.1–2.4). The base case `p = 0` uses the one-player cylinder lemma and `Σ_V σ = 0`.
- **Checks:** the decomposition of §2.3 on a concrete instance (`p = 1`, one block of size `3`,
  fixed `x₀` and `s`): the part equals the predicted `validSet`; at `p = 1` (two players) a
  rectangle with nonzero correlation (`−1/(2ℓ)` on one block of size `ℓ`), so the bound is not
  `0 ≤ 0`.

**As built.** `NOF/DisjDet/Discrepancy.lean` proves
`disjBlockDiscBound_of (h : BlockPairEstimate) : DisjBlockDiscBound` in
`CommunicationComplexity.NOF` by induction on `p` (`Disc.BoundAt`, `Disc.boundAt_zero`,
`Disc.boundAt_succ`), with helpers in `DisjDet.Disc`. It uses `h` only in the factorization step
and takes from Stage 3 only `BlockPair.card_firstChoices` and basic lemmas, not
`blockPairEstimate`. Cauchy–Schwarz is `Disc.sq_sum_le` (summand `Disc.pairL`). The
decomposition is `Disc.sum_pairL_le`: the summed pairs (`Disc.pairs`) are grouped by
`Disc.classKey`, that is player `some 0`'s set, the replacement, the pattern `Disc.zPat` and the
normal form `Disc.normal` of `drop x` (forgetting `D`). The key lemma `Disc.fiber_eq_image`
states that a class is exactly the image of `validSet (Disc.newBlocks B a s Z) o` under
`z' ↦ (insert0 a z', s)`; its inclusions are `Disc.drop_mem_of_classKey_eq` and
`Disc.mem_pairs_of_mem_validSet`, and its core is `Disc.common_insert0_eq`. On a class, `|A|`
(`Disc.card_globalChoices_insert0`) and `∏ᵢ pairFactor` (`Disc.pairFactor_congr`) are constant,
and `L = 1_{C'} σ'` (`Disc.pairL_eq`, `Disc.blockSign_mul_blockSign`). `Disc.class_bound` applies
the inductive hypothesis and compares squares through `Disc.amgm_block`, so no square root is
taken. The factorization is Stage 2's `sum_pairs_prod` and `card_validSet`. Departures: the class
key is a structure `Disc.ClassKey`, because the `DecidableEq` instance of the 4-tuple exceeds the
default instance-search size; `Disc.pairs` is `@[irreducible]`, so that concrete instances do not
make the elaborator evaluate it. Checks (`CommunicationComplexityChecks/DisjDetDiscrepancy.lean`):
the key lemma at `p = 1` on one block of size `3`, with `S₀ = {0, 1}`, `S₁ = {0, 2}` and
`s = {1, 2}` (`Z = 1`, `Q = {0}`, `Q' = {2}`). The class, counted from the definitions by
`decide +kernel`, has `4` pairs, as does the predicted `validSet`; with `s = {0}` (`Z = 0`) the
class is one pair. At `p = 1` on one block of size `2`, the rectangle "the free set is empty"
has `Σ_V 1_C σ = −2` (correlation `−1/4`), so the instance reads `8 ≤ 64`. Edge cases: `p = 0`
(one block of size `1`: both sides `0`; no block: both sides `1`), `I` empty at `p = 1` (both
sides `1`) and an empty block (both sides `0`).

### Stage 5: the lower bound

- **File:** `NOF/DisjDet/LowerBound.lean`. Proves
  `nofDisjDet_lowerBound_of (h : DisjBlockDiscBound) : NofDisjDetLowerBound` and the explicit
  `n / (16 (2^{k−1} − 1)²) + 1 ≤ c` for `n ≥ 1` (§2.6).
- **Checks:** `ℓ = 16, 144` at `k = 2, 3`; the blocks at `n = 33, k = 2` (`m = 2`, one padding
  column); `δ = 2^{1−m}` at `m = 1, 2`; `n = 0`; no deterministic protocol of cost `2` for
  `nofDisj 2 32` given `h`.

**As built.** `NOF/DisjDet/LowerBound.lean` proves `nofDisjDet_lowerBound_explicit_of` and
`nofDisjDet_lowerBound_of` in `CommunicationComplexity.NOF`, with helpers in `DisjDet.Lower`; it
imports `NOF/Randomized.lean` and Stage 2 only. Layout: `blockLen p = 16 (2^p − 1)²`
(`cast_blockLen`, `sixteen_le_blockLen`, `blockLen_lt : ℓ < 4^{p+2}`); `block n ℓ m t`, the
`u : Fin n` with `tℓ ≤ u < tℓ + ℓ`, with `pairwise_disjoint_block`, `card_block` (for `mℓ ≤ n`)
and `notMem_block_of_le` (padding); `valid p n ℓ m`, the `validSet` with default `false`, with
`card_valid` and `card_valid_pos`. `relDisj p n` is `nofDisj (p + 1) n` relabeled along
`(finSuccEquiv p).symm` (`relDisj_value`; on `V`, `relDisj_value_of_mem` via
`exists_allOnes_iff`: a padding column is never all ones). The witness `witness p n ℓ m`
(`ψ = (−1)^m 1_V σ / |V|`) has `sum_abs_witness`, `sum_witness_mul_sgn` (`δ`, from
`two_pow_mul_sum_blockSign_mul_sgn`, which holds for any `|I| ≥ 1` pairwise disjoint blocks and
any default) and `abs_cylMass_witness_le` (`|cylMass ψ C| ≤ 1/4^m` from `DisjBlockDiscBound`,
comparing squares). `add_one_le` applies `nofGeneralizedDiscrepancy` at error `0` for any
`m ≥ 1` with `mℓ ≤ n`; `one_le_of_hasNOFProtocol` covers `m = 0`. Departures: `δ` is stated as
`2 / 2^m`, so no exponent uses natural subtraction; the `m = 0` case uses `cases` on the protocol
(`value_eq_of_hasNOFProtocol_zero`) instead of `card_leaves_le`; the relabeling lemma
`forall_relabel_iff` is re-proved locally instead of importing `NOF/Disjointness.lean`. Checks
(`CommunicationComplexityChecks/DisjDetLowerBound.lean`): `ℓ = 16, 144` and `ℓ < 4^{k+1}`; the
blocks at `n = 33, k = 2` (`m = 2`, the blocks by `decide`, column `32` the one padding column);
`card_valid` against `decide` for blocks of size `1` and for `m = 0`; `relDisj` on concrete
inputs, one of them in `V`; `δ = 1` at `m = 1` and `1/2` at `m = 2` (blocks of size `16` and
`1`); `Σ |ψ| = 1`; the mass bound at `C = univ`; `n = 0` (where the explicit form fails without
`n ≥ 1`); `n < ℓ` (no protocol of cost `0`, unconditionally); the trivial protocol of cost
`n + 1` for `nofDisj 2 32`; and, given `h`, no protocol of cost `2` for `nofDisj 2 32` or
`nofDisj 3 288`.

### Stage 6: integration

- **File:** `NOF/DisjDet/Main.lean`: `disjBlockDiscBound`, `nofDisjDetLowerBound` without
  hypotheses, `disjDetTargets`, and a comparison with `nofDisjLowerBound`: for deterministic
  protocols the new bound is the larger one for every `k ≥ 2` and `n ≥ 1`.
- Update the README, `docs/CONVENTIONS.md` and this plan.

**As built.** `NOF/DisjDet/Main.lean` proves `disjBlockDiscBound`
(`disjBlockDiscBound_of blockPairEstimate`), `nofDisjDetLowerBound`, the explicit
`nofDisjDet_lowerBound_explicit` and `disjDetTargets`, all without hypotheses. The comparison is
`nofDisj_explicit_lt_det`: for every `k` and `n`, the right-hand side of
`nofDisj_lowerBound_explicit`, `n^{1/(k+1)} / (5 · 10⁶ · 2^{2^k}) − 4`, is strictly below
`n / 4^{k+1}`. Its leading term alone is at most `n / 4^{k+1}`, since `n^{1/(k+1)} ≤ n` and
`4^{k+1} ≤ 5 · 10⁶ · 2^{2^k}`. Departure: the comparison holds for every `k` and `n`, not only
`k ≥ 2` and `n ≥ 1`; it compares the two bounds' expressions, and both bounds apply to a
deterministic protocol when `k ≥ 2`. Checks (`CommunicationComplexityChecks/DisjDetMain.lean`): no
protocol of cost `2` for `nofDisj 2 32` or `nofDisj 3 288`, none of cost `0` for `nofDisj 2 15`;
the explicit and target forms at `k = 2`, `n = 10⁴⁰`; the trivial protocol of cost `33` for
`nofDisj 2 32`; both bounds and their comparison for one deterministic protocol; and
`disjDetTargets` unpacked. The README and `docs/CONVENTIONS.md` describe the result and its
conventions.

## 5. Schedule and parallel tracks

```
Stage 1 ─┬─ Stage 2 (toolkit) ─────┬─ Stage 4 (discrepancy) ─┬─ Stage 6
         └─ Stage 3 (block est.) ──┤                         │
                                   └─ Stage 5 (lower bound) ─┘
```

- **Wave 1** runs Stages 2 and 3 in parallel, one worktree each.
- **Wave 2** runs Stages 4 and 5 in parallel. Stage 4 uses Stage 2 and the proved
  `BlockPairEstimate`; Stage 5 uses Stage 2 and takes `DisjBlockDiscBound` as a hypothesis.
- **Stage 6** follows.
- Shared files are append-only: the umbrella imports, the checks imports, and the `.lean-loop`
  targets and brief.

## 6. Constants

| Quantity | Value |
| --- | --- |
| block discrepancy | `|Σ_V 1_C σ| ≤ |V| ∏ᵢ (2^p − 1)/√|Bᵢ|`, with `p = k − 1` |
| `Pr[Z = 0]` per block | `≤ (2^{p+1} − 1)/ℓ` |
| `𝔼[Z/|Q|]` per block | `(2^p − 1) ℓ 𝔼[Z/|Q|] ≤ 2(2^{p+1} − 1)`, denominator-free so that it holds at `p = 0` (there `𝔼[Z/|Q|] = Pr[Z = 1] = 1 − 1/ℓ`); for `p ≥ 1`, `𝔼[Z/|Q|] ≤ 2(2^{p+1} − 1)/(ℓ (2^p − 1))` |
| block size | `ℓ = 16 (2^{k−1} − 1)²`, so `(2^{k−1} − 1)/√ℓ = 1/4`; `ℓ < 4^{k+1}` |
| correlation | `δ = 2^{1−m}` for `m ≥ 1` blocks |
| lower bound | `c ≥ ⌊n/ℓ⌋ + 1` for `n ≥ 1`; `c ≥ n / 4^{k+1}` |

## 7. Validation and completion gates

- `lake build --wfail` passes with no warnings.
- Every target uses only `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry`, no `native_decide`. No proof relies on `x / 0 = 0`, `√` of a negative number or
  natural-subtraction underflow: `1 / |A(x)|` only for `x ∈ V`, `1 / |Q|` only when `Z = 1`, and
  `2^{ℓ − |w|}` only with `w ⊆ B`.
- The pinned statements, and those of NOF_PLAN.md, do not change.
- Each stage adds checks in `CommunicationComplexityChecks/DisjDet*.lean`, covering `p = 0`,
  empty blocks, blocks of size `1`, `I` empty, and `n < ℓ`.

## 8. Risks

- **The decomposition of §2.3.** Showing that each part is exactly a `validSet` of the smaller
  instance, with constant weight, is the heart of the formalization.
  - Mitigation: state it as its own lemma, as a `Finset` equality between the filtered set and
    `validSet B' o`. Prove the two inclusions separately, and use `Finset.sum_fiberwise` for the
    regrouping. Test it on a concrete instance first (Stage 4 checks).
- **Factorization over blocks.** Dependent plumbing between `Inp p U`, element-major functions
  and per-block restrictions.
  - Mitigation: one general lemma in Stage 2 for functions that depend only on one block's
    coordinates; every other use goes through it.
- **Renaming players in the induction.** `Option (Fin (p + 1))` against `Option (Fin p)` through
  `Fin.cases`. Pulling cylinders back must handle player `some 0` separately.
  - Mitigation: a single "insert player `some 0`" map with `simp` lemmas, used in both the
    Cauchy–Schwarz step and the cylinder pullback.
- **Real arithmetic with `π`.** The key count has `π = (2^p − 1)/(2(2^{p+1} − 1))` and
  `1 − π = (3 · 2^p − 1)/(2(2^{p+1} − 1))`.
  - Mitigation: keep the counts in `ℕ` (multiply through by `2^ℓ (2^{p+1} − 1)^{ℓ−1}`) and pass
    to `ℝ` only for the final inequality.
- **Size.** About 2,000 lines over Stages 2–5, comparable to Stages 3, 9 and 10 of NOF_PLAN.md
  together.

## 9. Out of scope

- Sherstov's randomized bound `Ω(√n / (k 2^k))` ([RY15] Theorem 2, [She13]): it needs the
  distribution `γ` of [RY15] Figure 2, its discrepancy bound (Theorem 6), Theorem 3 (low-degree
  approximation of polynomials uncorrelated with parities) and the Ehlich–Zeller–Rivlin–Cheney
  bound (Theorem 7).
- Grolmusz's `O(log² n + k² n / 2^k)` protocol for disjointness, which would show the bound
  tight up to the factor `k² 2^k`.
- Nondeterministic and Merlin–Arthur bounds ([She12]).
- Optimizing the constant: `ℓ = t² (2^{k−1} − 1)²` gives `c ≳ (log₂ t − 1) n / ℓ`, and `t = 4`
  is within 6% of the optimum.
