# Deterministic communication vs. partition number: formalization plan

Formalize Theorems 1 and 2 of Mika Göös, Toniann Pitassi and Thomas Watson, *Deterministic
Communication vs. Partition Number* (FOCS 2015; ECCC TR15-050). For a two-party function
`F : X × Y → {0,1}`, `χ_b(F)` is the least number of rectangles partitioning `F⁻¹(b)`, and
`χ(F) = χ₀(F) + χ₁(F)`. Yao observed that `log₂ χ(F) ≤ D(F)` (up to one bit here, since the
library's protocols announce their output).

- **Theorem 1:** some `F` has `D(F) ≥ Ω̃(log^{1.5} χ(F))`. So `log χ` does not characterize `D` up
  to constant factors (Kushilevitz–Nisan, Open Problem 2.10).
- **Theorem 2:** some `F` has `D(F) ≥ Ω̃(log² χ₁(F))` (Clique vs. Independent Set, log-rank).

The paper's route, followed here:
1. **Query separations.** The pointer function `f` on `Σ^{k×k}` has `UP^dt(f) ≤ 2k − 1` and
   `P^dt(f) = k²` (Theorem 5); `AND_q ∘ f^q` has `2UP^dt = O(qk + k²)` and `P^dt = q k²`
   (Theorem 4).
2. **Bits.** Encode `Σ` in `⌈log₂ |Σ|⌉` bits; `P^dt` does not drop and `UP^dt` grows by that factor.
3. **Lifting.** With the index gadget `g : [m] × {0,1}^m → {0,1}` and `m = N^20`:
   `UP^cc(f ∘ g^N) ≤ UP^dt(f) · O(log N)` and the same for `coUP` (easy, (2) of the paper), and
   `D(f ∘ g^N) ≥ P^dt(f) · Ω(log N)` (Theorem 3, the Raz–McKenzie simulation, Section 3).

**Status (2026-11-08): complete.** All seven targets of
`CommunicationComplexity/Partition/Interfaces.lean` are proved without hypotheses; the last three
(`simulationTheorem`, `gpwTheorem1`, `gpwTheorem2`) are in `Partition/Main.lean`, and
`partitionTargets` collects all seven. The targets rest on decision trees
(`Query/DecisionTree.lean`), unambiguous certificates (`Query/Certificate.lean`) and partition
numbers (`Rectangle/Partition.lean`). Theorem 3 holds with `N₀ = 5` and `c = 1/2`, Theorem 2 with
`c = 1/200000` and Theorem 1 with `c = 1/20000`. Each stage's sanity checks are in
`CommunicationComplexityChecks/Partition*.lean`; the **As built.** notes of §4 record the
departures from this plan.

**Out of scope.**
- The upper bounds `D(F) ≤ O(log² χ(F))` (Aho–Ullman–Yannakakis) and `O(log² χ₁(F))`
  (Yannakakis). The brief's rule against code from the AUY83 Lean development stands; nothing here
  needs those bounds.
- The improvement of Section 4 to `Ω(UP^cc(F)² / log² UP^cc(F))` by an error-correcting decoder.
- Sharp constants, and the conjectured lower bounds for the nondeterministic simulations.

The repository APIs named below were inspected on 2026-11-08.

## 1. Target statements

As in the earlier plans, each target is a `Prop`-valued definition with an `Iff.rfl` pin, so
nothing is assumed. The definitions the targets depend on have unfolding pins
(`pointerFn_eq_true_iff`, `andPointer_eq_true_iff`, `liftIndex_value`, `restrictTo_apply`,
`proj_def`, `mem_fiberVals`, `avgDeg_def`, `minDegGe_iff`, `isThick_iff`, `hasPartition_iff`,
`isUnambCerts_iff`, `DTree.computes_iff`).

### 1.1 Models

- **Decision trees** (`Query/DecisionTree.lean`). `DTree ι α O` has leaves and query nodes; a query
  of variable `i` branches on its value in `α`, so one query reveals one symbol (Section 2 of the
  paper). `depth` is the worst-case number of queries, `Computes T f` is `∀ z, T.eval z = f z`, and
  `queryComplexity f` (`P^dt`) is the least depth of a tree computing `f : (ι → α) → Bool`.
- **Unambiguous certificates** (`Query/Certificate.lean`). A partial assignment is
  `ρ : ι → Option α`; `Consistent ρ z` says `z` agrees with `ρ` where `ρ` is defined; `width ρ`
  counts the fixed variables. `IsUnambCerts f b C w`: every member of the finite family `C` has
  width `≤ w` and forces `f = b`, and every `b`-input is consistent with exactly one member. This
  is the paper's unambiguous nondeterministic decision tree (Section 1.1): a family of
  certificates that accepts every `b`-input, at most once. `unambCertWidth f true = UP^dt(f)` and
  `unambCertWidth f false = coUP^dt(f)`.
- **Partitions** (`Rectangle/Partition.lean`). `IsPartition P b R` is a `b`-cover (`IsCover`:
  `b`-monochromatic on valid inputs, covering the valid `b`-inputs) by pairwise disjoint rectangles.
  For a total problem the union is exactly `F⁻¹(b)`. `partitionNumber P b = χ_b(P)`,
  `fullPartitionNumber P = χ₀ + χ₁`. Proved in Stage 1: `C_b ≤ χ_b` and Yao's `χ_b ≤ 2^D`, so
  `log₂ χ ≤ D + 1`.
- **Communication.** `detComplexity` is the library's `D` (public output, so `D(EQ_m) = m + 1`).
- **The gadget.** `liftIndex m f : Problem (ι → Fin m) (ι → Fin m → Bool)` is total with value
  `f (i ↦ y i (x i))`: Alice holds `x ∈ [m]^ι`, Bob holds `y ∈ ({0,1}^m)^ι`, and `g(x_i, y_i) = y_i(x_i)`.
- **The pointer function** (Section 2.1). `PtrSym k = Bool × Option (Fin k × Fin k)` is
  `Σ = {0,1} × ([k]×[k] ∪ {⊥})`, and a matrix is `M : Fin k × Fin k → PtrSym k` indexed by
  `(row, column)`. `ptrWalk M c s` follows `s` pointers from the cell `c` (`none` after a null
  pointer). `PtrAccepts M j` is the check of the paper's unambiguous decision tree for column `j`:
  all bits of column `j` are `1`; the first entry of column `j` with a non-null pointer points to
  `c = c₁`; the cells `c₁, …, c_{k−1}` reached by following pointers exist and have bit `0`; their
  columns are exactly `[k] ∖ {j}`. `pointerFn k M = decide (∃ j, PtrAccepts M j)`.
  `andPointer q k` is `1` iff all `q` blocks have value `1`.
- **The vocabulary of Section 3.2**, for `A : Finset (ι → β)` and `I : Finset ι`:
  - `restrictTo I x` is `x|_I` as a partial assignment, and `proj I A = A_I` is the image of `A`;
  - `fiberVals I i A x` is the set of values `x'_i` over `x' ∈ A` agreeing with `x` on `I ∖ {i}`.
    For `i ∈ I` and `x ∈ A` its size is the degree of the right node `x|_{I∖{i}}` of `Graph_i(A_I)`;
  - `avgDeg I i A = |A_I| / |A_{I∖{i}}|`;
  - `MinDegGe τ I i A` is `∀ x ∈ A, τ ≤ |fiberVals I i A x|`, i.e. `MinDeg_i(A_I) ≥ τ`;
  - `IsThick τ I A` is `∀ i ∈ I, MinDegGe τ I i A`.

  Points are total functions, and projections are partial assignments, so sets on different
  coordinate sets live in one type and no dependent types are needed. The paper's sets `A_I` are
  always handled through a full set `A` and its projection.

### 1.2 The targets

- `ThicknessLemma` (Lemma 6): for every `I`, `A` and `d > 0` with `d ≤ avgDeg I i A` for all
  `i ∈ I`, some `A' ⊆ A` has `IsThick (d / (2|I|)) I A'` and `|A_I| ≤ 2 |A'_I|`.
- `ProjectionLemma` (Lemma 7): there is `N₀` such that for `N ≥ N₀`, `m = N^20`, `|I| ≤ N`,
  nonempty `A ⊆ [m]^ι` with `IsThick (N^17) I A`, and `B ⊆ ({0,1}^m)^ι` with
  `(2^m)^{|I|} ≤ 2^{N²} |B_I|`: for every `i ∈ I` and `b` there are `U ⊆ [m]` and
  `V ⊆ {0,1}^m` with `w a = b` on `U × V`, `A^{i,U}_{I∖{i}} = A_{I∖{i}}`,
  `IsThick (N^17) (I ∖ {i}) A^{i,U}`, and `|B_I| ≤ 2 · 2^m · |B^{i,V}_{I∖{i}}|`. Here
  `A^{i,U} = A.filter (x i ∈ U)` and `B^{i,V} = B.filter (y i ∈ V)`.
- `SimulationTheorem` (Theorem 3): there are `N₀` and `c > 0` such that for every finite `ι` with
  `N = |ι| ≥ N₀` and every `f : (ι → Bool) → Bool`,
  `c · P^dt(f) · log₂ N ≤ D(liftIndex (N^20) f) ≤ P^dt(f) · (⌈log₂ N^20⌉ + 1)`.
- `PointerBounds` (Theorem 5, explicit): for `k ≥ 1`, `P^dt(pointerFn k) = k²` and
  `UP^dt(pointerFn k) ≤ 2k − 1`.
- `AndPointerBounds` (Theorem 4, explicit): for `q, k ≥ 1`, `P^dt(andPointer q k) = q k²`,
  `UP^dt ≤ q (2k − 1)`, `coUP^dt ≤ (q − 1)(2k − 1) + k²`.
- `GpwTheorem1`: `∃ c > 0, ∀ K, ∃ X Y (finite) F, K ≤ log₂ χ(F) ∧
  c (log₂ χ(F))^{3/2} ≤ D(F) · (log₂ log₂ χ(F))²`.
- `GpwTheorem2`: `∃ c > 0, ∀ K, ∃ X Y F, K ≤ log₂ χ₁(F) ∧
  c (log₂ χ₁(F))² ≤ D(F) · (log₂ log₂ χ₁(F))³`.

### 1.3 Departures from the paper's statements

- **`Ω̃` is explicit.** The paper's `Ω̃(m)` hides factors polylogarithmic in `m`. The targets fix
  the exponents the proof gives: `(log log χ)²` in Theorem 1 and `(log log χ₁)³` in Theorem 2 (the
  paper's Section 4 states `Ω(UP^cc(F)² / log³ UP^cc(F))` for Theorem 2). The condition
  `K ≤ log₂ χ` makes the family infinite and keeps every logarithm positive. Since
  `log₂ χ ≤ D + 1` for every `F`, an exponent-`1` version would be trivial; the targets need
  exponents `3/2` and `2`.
- **Lemmas 6 and 7 use cardinalities.** `α(A') ≤ α(A) + 1` becomes `|A_I| ≤ 2|A'_I|`, and
  `β(B') ≤ β(B) + 1` becomes `|B_I| ≤ 2 · 2^m · |B'_{I∖{i}}|`. Written with `log₂`, an empty `A'`
  would satisfy Lemma 6 (2) and Lemma 7 (2) through `log₂ 0 = 0`; the cardinality forms exclude
  it when `A` is nonempty. The hypotheses force `A` (and `B`) to be nonempty except in one case:
  at `I = ∅` Lemma 6 allows `A = ∅`, and then `A' = ∅` satisfies it. Lemma 7 (2) is replaced by the stronger property (0) of its proof,
  `A^{i,U}_{I∖{i}} = A_{I∖{i}}`, from which (2) holds with equality.
- **`n ≥ 2` is dropped** from both lemmas. For `n = 1` the Thickness Lemma is trivial (`A' = A`)
  and the proof of the Projection Lemma goes through (§2.4). This lets the correctness argument
  run until no coordinate is left (§2.5).
- **Theorems 4 and 5 are explicit.** The paper states `Ω̃` separations; the targets state the
  bounds its proofs give. Their `Ω̃` forms would need a lower bound on `UP^dt`, which Theorems 1
  and 2 do not use.
- **Theorem 3** is stated for every finite set `ι` of variables (`N = |ι|`), so that the composed
  functions of Stage 7 need no reindexing.

## 2. Mathematical route

### 2.1 Query separations (Stage 2)

**Adversary framework** (`Query/Adversary.lean`). For `f : (ι → α) → Bool` and a predicate `P` on
partial assignments with
- (a) `P ⊥` (the empty assignment);
- (b) if `P ρ` and `i` is unassigned, then `P (ρ[i ↦ a])` for some `a`;
- (c) if `P ρ` and `ρ` is not total, then two total extensions of `ρ` have different values,

every tree computing `f` has depth `≥ |ι|`. Proof by induction on the tree: for `P ρ`, a tree that
is correct on the extensions of `ρ` has depth at least the number of unassigned variables. At a
leaf, (c) forces `ρ` total. At a query of an assigned variable, follow its value. At a query of an
unassigned variable, follow the answer from (b). So `queryComplexity f = |ι|` (with
`queryComplexity_le_card`).

**The pointer adversary.** `Pptr ρ`: the full columns of `ρ` can be ordered `c₁, …, c_t` so that
column `c_r` has exactly one cell with bit `0`, its critical cell `(i_r, c_r)`, whose pointer is
`⊥` for `r = 1` and `(i_{r−1}, c_{r−1})` for `r > 1`; every other assigned cell is `(1, ⊥)`.
- (a) holds with `t = 0`.
- (b): answer `(1, ⊥)` unless the queried cell is the last unassigned cell of its column. In that
  case answer `(0, ⊥)` if `t = 0`, else `(0, (i_t, c_t))`.
- (c) by induction on the number of unassigned cells. With two or more, assign one by (b) and
  recurse. With exactly one, the cell `(i, j)` is the last of column `j` and the other `k − 1`
  columns are full. Answering `(0, ⊥)` gives value `0`: every column has a `0`. Answering
  `(1, (i_{k−1}, c_{k−1}))` gives value `1`: column `j` is all ones, its only non-null pointer is
  at row `i`, and the walk visits `c_{k−1}, c_{k−2}, …, c₁`, all with bit `0`, in the `k − 1` other
  columns. For `k = 1` the walk is empty and `(1, (0, 0))` has value `1`.

So `P^dt(pointerFn k) = k²`.

**AND composition.** From a witness `P_g` for `g` (on a nonempty set of variables), take
`P ρ`: each block is either not total and satisfies `P_g`, or total with `g = 1`.
- (b): a query in a block with two or more unassigned cells uses (b) for `g`. For the last cell,
  (c) for `g` gives an answer making the block's value `1`.
- (c): extend every other non-total block to value `1` by (c) for `g`, and one non-total block both
  ways.

So `P^dt(andPointer q k) = q k²`.

**Certificates of the pointer function.** For a `1`-input `M` accepted by column `j`, the
certificate is `M` restricted to column `j` and to the cells `c₁, …, c_{k−1}` (width
`≤ k + (k − 1)`). The family is the set of these restrictions over all `1`-inputs.
- Soundness: an input consistent with the restriction passes the same check for column `j`.
  Every value the check reads lies in the restriction: column `j`, the walk, and the bits of the
  walk cells.
- Uniqueness: at most one column passes. If columns `j ≠ j'` both pass, the walk from column `j`
  visits column `j'` at a cell with bit `0`, but column `j'` is all ones. And given `j`, the cells
  read are determined by `M`. A second certificate consistent with `M` comes from some input `M'`
  accepted by a column `j''`. Its restriction agrees with `M`, so `M` passes the check for `j''`
  too. Hence `j'' = j` and the two restrictions coincide.

**Certificates of `AND ∘`.** `UP^dt`: combine one certificate per block (width `q(2k − 1)`).
`coUP^dt`: for a `0`-input with first `0`-block `ℓ`, take certificates of value `1` for blocks
`< ℓ` and the full assignment of block `ℓ`. An input consistent with two such certificates has
the same first `0`-block, the same block certificates (by uniqueness for `pointerFn`), and the same
block `ℓ`. Width `(ℓ − 1)(2k − 1) + k² ≤ (q − 1)(2k − 1) + k²`.

**Boolean encoding** (`Query/Encoding.lean`). Let `h : (Fin s → Bool) → α` be surjective with
`s = ⌈log₂ |α|⌉`, and `f' = f ∘ h^ι` on `ι × Fin s`.
- `P^dt(f') ≥ P^dt(f)`: fix a section `e` of `h`. Replace each query of bit `(i, t)` by a query of
  symbol `i` that branches to the child for bit `e(σ)_t`. The tree evaluates the original tree on
  `e ∘ z`, whose decoding is `z`.
- `UP^dt(f') ≤ s · UP^dt(f)`, and the same for `coUP`: each symbol certificate `ρ` and each choice
  of preimages `u_i ∈ h⁻¹(ρ i)` give the bit certificate fixing block `i` to `u_i`. These are
  disjoint and cover.

### 2.2 Lifting upper bounds (Stage 3)

- **`D(liftIndex m f) ≤ P^dt(f) · (⌈log₂ m⌉ + 1)`.** Simulate the tree. At a query of `i`, Alice
  sends `x_i` in `⌈log₂ m⌉` bits (`aliceSends` with an injection `Fin m ↪ (Fin c → Bool)`). Bob,
  who now knows `x_i` from the branch, sends `y_i(x_i)`. Leaves output the tree's leaf. This is
  the easy half of Theorem 3.
- **`χ_b(liftIndex m f) ≤ (2Nm + 1)^{w}`** for an unambiguous `b`-family of width `w`, `N = |ι|`.
  - For each certificate `ρ` and each `a : supp ρ → [m]`, take the rectangle
    `{x | x_i = a_i on supp ρ} × {y | y_i(a_i) = ρ_i on supp ρ}`.
  - These rectangles are `b`-monochromatic (soundness), cover (`z = g^N(x, y)` is consistent with
    one `ρ`, and `a = x|_{supp ρ}`), and are pairwise disjoint (uniqueness for `ρ`; `a` is
    determined by `x`).
  - They are indexed injectively by partial maps `ι → Option (Bool × Fin m)` of support `≤ w`,
    and there are at most `(2Nm + 1)^w` of those.
- **`m ≤ χ_b(liftIndex m f)` for nonconstant `f`**, for both `b`.
  - A nonconstant `f` has a sensitive `b`-input `z*`: some `z*` with `f z* = b` and a coordinate
    `i₀` with `f(z* ⊕ e_{i₀}) ≠ b`. Walk from a `b`-input to a `(!b)`-input one coordinate at a
    time.
  - For `a ∈ [m]`, let `x^a` have `x_{i₀} = a` and `x_i = 0` otherwise. Let `y^a` have
    `y_{i₀}(a) = z*_{i₀}`, `y_{i₀}(a') = ¬z*_{i₀}` for `a' ≠ a`, and `y_i ≡ z*_i` otherwise.
  - Then `{(x^a, y^a)}` is a `b`-fooling set of size `m`: `(x^a, y^{a'})` gives `z* ⊕ e_{i₀}`.
  - So `m ≤ C_b ≤ χ_b` (`IsFoolingSet.card_le_of_isCover`, `coverNumber_le_partitionNumber`).
    This makes `log₂ χ` grow in Stage 7.

### 2.3 The Thickness Lemma (Stage 4)

Let `n = |I|` and `τ = d / (2n)`, and write `S(A') = ∑_{i ∈ I} |A'_{I∖{i}}|`.

**Claim.** Every `A' ⊆ A` contains a `τ`-thick `A''` with
`|A'_I| − |A''_I| ≤ τ (S(A') − S(A''))`.

Proof by strong induction on `S(A')`.
- If `A'` is thick, take `A'' = A'`.
- Otherwise some `i ∈ I` and `x ∈ A'` have `|fiberVals I i A' x| < τ`. Delete the right node
  `r = x|_{I∖{i}}`: `A'₁ = {x' ∈ A' | x'|_{I∖{i}} ≠ r}`.
- Then `A'₁_I = A'_I ∖ {r[i ↦ a] | a ∈ fiberVals}`, so `|A'_I| − |A'₁_I| = |fiberVals| < τ`.
- `A'₁_{I∖{i}} = A'_{I∖{i}} ∖ {r}`, and the other projections do not grow. So `S` drops by at
  least `1`.

Apply the claim to `A' = A`. Then
`|A_I| − |A''_I| ≤ τ S(A) = τ ∑_i |A_I| / avgDeg_i ≤ (d / 2n) · n |A_I| / d = |A_I| / 2`.
For `I = ∅` the hypotheses and thickness are vacuous, and `A' = A`.

This is the paper's Algorithm 2, with its termination count turned into the potential `S`.

### 2.4 The Projection Lemma (Stage 5)

Fix `N ≥ N₀`, `m = N^20`, `s = N^7`, and `b`. **The sampling is with replacement:** a sample is
`j : Fin s → Fin m`, uniform over the `m^s` sequences, with `U = image j` and
`V = {w | ∀ a ∈ U, w a = b}`. The paper samples a uniform `m^{7/20}`-subset; the lemma only needs
`U × V` to be `b`-monochromatic, which holds for every `U`. Sampling with replacement makes
`Fin (s + 1) → Fin m ≃ Fin m × (Fin s → Fin m)` (`Fin.consEquiv`) the only probabilistic structure,
and all probabilities are counts over `Fin s → Fin m`.

- **Claim 10.** For nonempty `W ⊆ {0,1}^m`, let `W^j = {w ∈ W | w j = b}` and
  `Bad(W) = {j | 4|W^j| < |W|}`. Then `|Bad(W)| ≤ 6 (m − log₂ |W|)`. Apply
  `entropyGap_mul_card_rare_le` (`Probability/SubsetEntropy.lean`) to the family of sets
  `{j | w j = b}`, `w ∈ W`; `w ↦ {j | w j = b}` is injective. Then use
  `entropyGap = 1 − h(1/4) ≥ 1/6`, i.e. `h(1/4) = 2 − (3/4) log₂ 3 ≤ 5/6`, i.e.
  `3^9 ≥ 2^14`.
- **Claim 9.** For nonempty `W` with `m − log₂ |W| ≤ B`,
  `#{j : Fin r → Fin m | V_j ∩ W ≠ ∅} ≥ m^r (1 − ∑_{t<r} 6(B + 2t)/m)`.
  - Induction on `r`, generalizing `W` and `B`, with `V_{cons j₀ j'} ∩ W = V_{j'} ∩ W^{j₀}`.
  - For `j₀ ∉ Bad(W)`: `|W^{j₀}| ≥ |W|/4`, so `W^{j₀}` is nonempty with deficiency `≤ B + 2`.
  - There are at least `m − 6B` such `j₀`. Combine with `(1 − a)(1 − b) ≥ 1 − a − b`.
  - At `r = s` and `B = N^11`: `∑ ≤ 6/N² + 6/N^6 ≤ 1/4` for `N ≥ 5`, so the fraction is `≥ 3/4`.
    The paper's sequential argument without replacement is replaced by this induction.
- **Property (0)**, `A^{i,U}_{I∖{i}} = A_{I∖{i}}`, fails only if some right node
  `r ∈ A_{I∖{i}}` has `U ∩ L_r = ∅`, where `L_r = fiberVals` has `|L_r| ≥ N^17` by thickness.
  - For fixed `r`: `#{j | image j ∩ L_r = ∅} = (m − |L_r|)^s ≤ m^s (1 − N^{−3})^{N^7} ≤ m^s e^{−N^4}`.
  - There are `≤ m^{|I|−1} ≤ N^{20N}` right nodes. So at most `N^{20N} e^{−N^4} m^s` samples
    fail (0).
- **Property (1)** holds for every `U` satisfying (0).
  - `fiberVals (I∖{i}) j A^{i,U} x` depends only on `A^{i,U}_{I∖{i}} = A_{I∖{i}}`.
  - It contains `fiberVals I j A x`, since agreeing on `I ∖ {j}` implies agreeing on
    `I ∖ {i, j}`.
- **Property (3).**
  - For a right node `r` of `({0,1}^m)^{I∖{i}}`, let `W_r = {w | r[i ↦ w] ∈ B_I}`. Then
    `∑_r |W_r| = |B_I|`, and `r ∈ B^{i,V}_{I∖{i}}` iff `V ∩ W_r ≠ ∅`.
  - By Claim 9 for the `r` with `|W_r| ≥ 2^{m − N^11}`, and `|W_r| ≤ 2^m` for the others:
    `∑_j |B^{i,V_j}_{I∖{i}}| ≥ (3/4) m^s (|B_I| / 2^m − (2^m)^{n−1} 2^{−N^11})
    ≥ (5/8) m^s |B_I| / 2^m`. The last step uses `|B_I| ≥ (2^m)^n 2^{−N²}`.
  - Each term is at most `(2^m)^{n−1}`. So the samples with `2 · 2^m |B^{i,V_j}_{I∖{i}}| ≥ |B_I|`
    number at least `(1/8) m^s |B_I| / (2^m)^n ≥ (1/8) 2^{−N²} m^s`.
- **Union.** `N^{20N} e^{−N^4} < (1/8) 2^{−N²}` for `N ≥ N₀`, so some sample satisfies (0) and (3).
- **`n = 1`.** `I ∖ {i} = ∅`, `A_∅` is one point, and (0) says that `U` meets `A`'s values at `i`.
  This is the case `|A_∅| = 1` of the count above. (3) says `B^{i,V} ≠ ∅`.

The plumbing between `I` and `I ∖ {i}`: the restriction to `I` is determined by the restriction
to `I ∖ {i}` and the value at `i`, so `A_I` is in bijection with the edges `(r, a)` of
`Graph_i(A_I)`.

### 2.5 The simulation (Stage 6)

Fix a protocol `π` for `liftIndex m f` of depth `k`, with `m = N^20` and `N = |ι| ≥ N₀`. If
`k > N² − N + 1`, then `P^dt(f) log₂ N ≤ N log₂ N ≤ 2k` and there is nothing to do. Otherwise the
paper's Algorithm 1 becomes an existence proof by strong induction on `depth v + |I|`, for states
`(v, I, A, B, ρ)` with `v` a subtree of `π` and `ρ : ι → Option Bool`. The invariants are:
- (i) `A`, `B` nonempty and `IsThick (N^17) I A`;
- (ii) `π.run x y = v.run x y` for `x ∈ A`, `y ∈ B`;
- (iii) `ρ i = some (y i (x i))` for `i ∉ I`, `x ∈ A`, `y ∈ B`, and `ρ i = none` for `i ∈ I`;
- the budget `(2^m)^{|I|} ≤ 2^{k + N − depth v − |I|} |B_I|`, i.e. `β(B_I) ≤ k + N − depth v − |I|`.

The claim: there is a tree `T` such that `T.eval z = f z` for every `z` consistent with `ρ`, and
`N^{depth T} · |A_I| ≤ 4^{depth v} · m^{|I|}`.

- **Leaf** `v = output o`: `T = leaf o`. Correctness is the *extended execution*.
  - Repeatedly apply the Projection Lemma, without its condition (2), for each remaining
    coordinate `i` with `b = z_i`. The budget keeps `β ≤ N²` at each step, since
    `k + N − N² ≤ 1 ≤ |I|`.
  - The result is `x ∈ A`, `y ∈ B` with `g(x_i, y_i) = z_i` for all `i`. So
    `f z = π.run x y = o`.
  - The paper stops at `|I| = 1` and argues directly. With `n = 1` allowed it runs to `I = ∅`.
- **Communication** (`AvgDeg_i(A_I) ≥ N^19` for all `i ∈ I`, `v = alice g next`):
  - Choose `b` with `|(A ∩ {g = b})_I| ≥ |A_I|/2`; then `AvgDeg_i ≥ N^19/2`.
  - Apply the Thickness Lemma with `d = N^19/2`. Here `I ≠ ∅` (the case `I = ∅` is the base case,
    treated first), so `1 ≤ |I| ≤ N` and `d/(2|I|) ≥ N^18/4 ≥ N^17` for `N ≥ 4`; and
    `|A'_I| ≥ |A_I|/4`. For `I = ∅` the quotient has denominator `2|I| = 0`; it is not used.
  - Recurse at `next b`. The potential absorbs the factor `4` into `4^{depth v}`.
  - For Bob, choose `b` with `|(B ∩ {g = b})_I| ≥ |B_I|/2`. The budget absorbs the factor `2`
    because `depth v` drops.
- **Query** (`AvgDeg_i(A_I) < N^19` for some `i ∈ I`):
  - Apply the Projection Lemma for each `b ∈ Bool` and recurse with `I ∖ {i}`,
    `A^{i,U_b}`, `B^{i,V_b}` and `ρ[i ↦ b]`. Put `T = query i (b ↦ T_b)`.
  - The potential holds because `|A^{i,U}_{I∖{i}}| = |A_{I∖{i}}| > |A_I| / N^19` and
    `m^{|I|} = N^20 m^{|I∖{i}|}`. The budget gains `1` because `|I|` drops.

At the root, `N^{depth T} m^N ≤ 4^k m^N`, so `P^dt(f) log₂ N ≤ 2k`. The potential is the paper's
`α(A_I)` in multiplicative form. Communication raises `α` by `≤ 2`, a query lowers it by
`≥ log m / 20 = log₂ N`, and `α ≥ 0` (`|A_I| ≤ m^{|I|}`). The result is
`simulation_lowerBound_of : ThicknessLemma → ProjectionLemma →` the lower half of
`SimulationTheorem` with `c = 1/2`.

### 2.6 Theorems 1 and 2 (Stage 7)

Let `s_k = ⌈log₂ |PtrSym k|⌉ = ⌈log₂ (2k² + 2)⌉ ≤ 2 log₂ k + 4`.

- **Theorem 2.** `f₂ = pointerFn k ∘ h` on `N = k² s_k` bits, `F₂ = liftIndex (N^20) f₂`.
  - `D(F₂) ≥ (1/2) k² log₂ N`.
  - `log₂ χ₁(F₂) ≤ (2k − 1) s_k log₂ (2N^21 + 1) ≤ 44 k s_k log₂ N`.
  - `log₂ χ₁(F₂) ≥ log₂ m = 20 log₂ N`.
  - `t ↦ t² / (log₂ t)³` increases for `ln t ≥ 3/2`. So with `t = log₂ χ₁ ≤ T = 44 k s_k log₂ N`,
    `log₂ T ≥ log₂ k`, `s_k ≤ 4 log₂ k` and `log₂ N ≤ 3 log₂ k`:
    `t² / (log₂ t)³ ≤ 44² · 144 · k² log₂ k ≤ 44² · 144 · D(F₂)`.
- **Theorem 1.** `f₁ = andPointer k k ∘ h` on `N = k³ s_k` bits, `F₁ = liftIndex (N^20) f₁`.
  - `D(F₁) ≥ (1/2) k³ log₂ N`.
  - `log₂ χ(F₁) ≤ 1 + 3k² s_k · 22 log₂ N ≤ 67 k² s_k log₂ N`.
  - `t^{3/2} / (log₂ t)²` increases for `ln t ≥ 4/3`, and gives
    `t^{3/2} / (log₂ t)² ≤ 16 · 67^{3/2} · k³ log₂ k`.
- `k` is large enough that `N ≥ N₀`, `s_k ≤ k`, and `log₂ T` is positive. The constants are not
  optimized.

## 3. Existing foundations to reuse

- `Problem.total`, `Protocol` (`run`, `depth`, `aliceSends`, `run_aliceSends`,
  `depth_aliceSends_le`), `HasProtocol`, `detComplexity`, `detComplexity_le`,
  `hasProtocol_detComplexity`.
- Rectangles: `IsMonoRect`, `IsCover`, `IsCover.hasCover`, `coverNumber`, `IsFoolingSet`,
  `IsFoolingSet.card_le_of_isCover`, transcripts (`Protocol/Transcript.lean`).
- `Probability/SubsetEntropy.lean`: `entropyGap`, `rare`, `entropyGap_mul_card_rare_le`,
  `binEntropyBits`. Claim 10 is a corollary.
- Mathlib: `Fin.consEquiv`, `Fintype.card_fun`, `Finset.card_image_of_injOn`,
  `Real.add_one_le_exp`, `Real.one_sub_le_exp_neg`, `Nat.clog`, `Real.logb`.

## 4. Stages

### Stage 1: plan and interfaces (this loop)

This plan; `Query/DecisionTree.lean`, `Query/Certificate.lean`, `Rectangle/Partition.lean`
(definitions, existence, `C_b ≤ χ_b`, `χ_b ≤ 2^D`); `Partition/Interfaces.lean` (definitions and
targets); `CommunicationComplexityChecks/PartitionInterfaces.lean`:
- small values of `pointerFn` and `andPointer`, and of `queryComplexity` and `partitionNumber`;
- the unambiguity requirement excludes overlapping certificates;
- the Projection Lemma's hypotheses are satisfiable (`A`, `B` the full sets, `I = univ`);
- the conclusion of the Thickness Lemma is nonempty when `A` is;
- `log₂ χ ≤ D + 1`, which makes exponent-`1` versions of Theorems 1 and 2 trivial.

### Stage 2: query separations

`Query/Adversary.lean`, `Query/Encoding.lean`, `Partition/Pointer.lean`, `Partition/AndPointer.lean`:
`pointerBounds : PointerBounds`, `andPointerBounds : AndPointerBounds`, and the encoding lemmas
(`queryComplexity_le_encode`, `unambCertWidth_encode_le`) (§2.1).

**As built.** `Query/Adversary.lean`: `QueryAdv.IsAdversary` (properties (a)–(c)),
`QueryAdv.card_unassigned_le_depth`, `QueryAdv.queryComplexity_eq_card`. Property (c) is derived
from (b) and its case of one unassigned variable (`QueryAdv.IsAdversary.of_last`), which is all
the pointer and `AND` adversaries prove. `AND` composition: `QueryAdv.blockAnd`,
`QueryAdv.andAdv`, `QueryAdv.queryComplexity_blockAnd` (for `Nonempty κ`). `Query/Encoding.lean`:
`bitEncode`, `queryComplexity_le_bitEncode` (simulation `QueryAdv.simBits` through a section
`Function.surjInv`), `unambCertWidth_bitEncode_le` (lifts `QueryAdv.bitCerts`; no surjectivity),
`exists_surjective_bits`. The plan's names `queryComplexity_le_encode` and
`unambCertWidth_encode_le` became `queryComplexity_le_bitEncode` and `unambCertWidth_bitEncode_le`.
`Partition/Pointer.lean`: the adversary `Ptr.ptrAdv` keeps the critical cells as a list, newest
first, with the chain condition `Ptr.ChainOK`; `Ptr.queryComplexity_pointerFn` holds for every
`k` (including `0` and `1`). The certificates `Ptr.ptrCerts` are the restrictions `restrictTo
(Ptr.readSet j M c) M` for `Ptr.AccWith M j i₀ c` (the check with the first-pointer row and target
explicit); `Ptr.isUnambCerts_ptrCerts` gives width `k + (k − 1)`, which is `2k − 1` for `k ≥ 1`.
`Partition/AndPointer.lean`: generic `AND` certificates `Ptr.andCerts1` (width `q w`) and
`Ptr.andCerts0` (width `(q − 1) w + |κ|`), then `andPointerBounds` (its hypothesis `1 ≤ q` is not
used). Checks: `CommunicationComplexityChecks/PartitionQuery.lean`.

### Stage 3: lifting upper bounds

`Partition/LiftUpper.lean`: `liftIndex_detComplexity_le`, `liftIndex_partitionNumber_le`,
`le_liftIndex_partitionNumber` (§2.2).

**As built.** `Partition/LiftUpper.lean` proves the three statements as specified, with helpers in
`CommunicationComplexity.Partition.LiftUp`. The simulation `LiftUp.simTree` decodes Alice's
message with `Function.partialInv` of an embedding `Fin m ↪ (Fin ⌈log₂ m⌉ → Bool)` and outputs
`false` on a non-code (`run_simTree`, `depth_simTree_le`). The partition is indexed by the
subtype of lifted certificates `p : ι → Option (Bool × Fin m)` whose underlying certificate
`certOf p` lies in the family (`isPartition_certRect`). They are counted by listing their graphs
in `w` slots, an injection into `Fin w → Option (ι × (Bool × Fin m))` (`card_width_le_le`). The
fooling set takes `x^a ≡ a` in every coordinate (not `0` off `i₀`), so `m = 0` needs no case
split (`exists_sensitive`, `isFoolingSet_fool`). The checks are in
`CommunicationComplexityChecks/PartitionLift.lean`; they also derive `⌈log₂ m⌉ ≤ D(f ∘ g^ι)` for
nonconstant `f`.

### Stage 4: the Thickness Lemma

`Partition/Thickness.lean`: `thicknessLemma : ThicknessLemma` (§2.3).

**As built.** `Partition/Thickness.lean` proves `thicknessLemma : ThicknessLemma` by the route of
§2.3. Helpers in `Partition.Thick`: the potential `potential I A = ∑_{i ∈ I} |A_{I∖{i}}|`, the
deletion `deleteNode I i A x` (a filter), `restrictTo_eq_of_subset`, `restrictTo_eq_update`, the
edge bijection `card_proj_filter_eq_card_fiberVals` (points of `A_I` over a right node ↔
`fiberVals`), `card_proj_eq_card_proj_deleteNode_add`, `potential_deleteNode_lt`, and the claim
`exists_thick_subset` (for every `τ`, by strong induction on the potential, in the
subtraction-free form `|A_I| ≤ |A''_I| + τ (S(A) − S(A''))` with the difference in `ℝ`). The cases
`I = ∅` and `A = ∅` take `A' = A` explicitly; for `A ≠ ∅` every `|A_{I∖{i}}|` is positive, so
`d ≤ avgDeg` is unfolded by `le_div_iff₀` and no `x / 0` is used. No departure from the plan;
`proj_proj` and `card_proj_le` were not needed. Checks in
`CommunicationComplexityChecks/PartitionThickness.lean`: `[2]^2`; a non-thick set (`[5]^2` plus a
point, where `A' = A` fails and one deletion step is computed); `I = ∅`; `|I| = 1` (`A` is thick
at the full average degree); non-vacuity (`A ≠ ∅ → A' ≠ ∅`).

### Stage 5: the Projection Lemma

`Partition/Projection.lean` (Claims 9 and 10 may go in `Partition/Sampling.lean`):
`projectionLemma : ProjectionLemma` (§2.4).

**As built.** `N₀ = 5`. `Partition/Sampling.lean` (namespace `Partition.Proj`) has Claim 10
(`card_badSet_le_real`, the plan's `|Bad(W)| ≤ 6 (m − log₂ |W|)`, via
`one_sixth_le_entropyGap`; and `card_badSet_le`, `|Bad(W)| ≤ 6K` when `2^m ≤ 2^K |W|`), Claim 9
(`card_hitSet_succ` by `Fin.consEquiv`; `pow_succ_le_hitSet`,
`m^{r+1} ≤ m · #hits + 6r(K + 2r) m^r`; `three_mul_pow_le_four_mul_card_hitSet`), the miss
count (`two_pow_mul_card_fail_le`) and the constants (`twentyfour_mul_le`,
`eight_mul_two_pow_mul_lt`, `eight_mul_two_pow_le`). `Partition/Projection.lean` has the averaging
for property (3) (`pow_le_card_goodSamples`), the abstract one-coordinate lemma
(`exists_good_sample`), the transport (`rightFiber`, `card_proj_eq_sum`, `card_proj_le`,
`proj_filter_eq`, `isThick_erase_of_proj_eq`, `proj_erase_filter_eq`),
`Proj.projectionLemma_of_five_le` (explicit `N ≥ 5`; `A` need not be nonempty) and
`projectionLemma`. Checks: `CommunicationComplexityChecks/PartitionProjection.lean`. Departures:
deficiencies are natural numbers (`2^m ≤ 2^K |W|` instead of `m − log₂ |W| ≤ B`); Claim 9 bounds
each term of `∑_{t<r} 6(B + 2t)` by `6(B + 2r)`; all counting is in `ℕ`, with
`(1 − N^{−3})^{N^7} ≤ 2^{−N^4}` (from `2 (k − 1)^k ≤ k^k`, i.e. `(1 − 1/k)^k ≤ e^{−1}`) in place
of `e^{−N^4}`, and the union bound `8 · 2^{N²} (N^20)^N < 2^{N^4}`. `N = 5` is the least value
for which Claim 9's threshold `24 N^7 (N^11 + 2N^7) ≤ N^20` holds. `|I| = 1` needs no separate
case.

### Stage 6: the simulation

`Partition/Simulation.lean`: `simulation_lowerBound_of` from the two pinned lemmas (§2.5).

**As built.** `Partition/Simulation.lean` proves `simulation_lowerBound_of` with
`N₀ = max N₀(Lemma 7) 4` and `c = 1/2`; checks in
`CommunicationComplexityChecks/PartitionSimulation.lean`. Helpers live in `Partition.Sim`: the
state invariants `Sim.Inv` (fields (i)–(iii) and the multiplicative budget
`(2^m)^{|I|} 2^{depth v + |I|} ≤ 2^{k+N} |B_I|`), the claim `Sim.Goal` (correctness on inputs
consistent with `ρ`, potential `N^{depth T} |A_I| ≤ 4^{depth v} m^{|I|}`), the cases
`goal_of_empty` (`I = ∅`, no thickness used), `goal_of_output` (via `extended_execution`, by
induction on `|I|` with budget `(2^m)^{|I|} 2^{|I|} ≤ 2^{N²+1} |B_I|`), `goal_of_query`,
`goal_of_alice` (Thickness Lemma at `d = N^19/2`, `pow_seventeen_le`), `goal_of_bob`, the
induction `exists_tree` (strong induction on `depth v + |I|`, no recursive definitions), the root
`inv_root`, and the final arithmetic `half_mul_logb_le_of_pow_le` and `half_mul_logb_le_of_deep`
(`k + N > N² + 1`). The Projection Lemma is used through `Sim.ProjAt ι N`, its body at one `N`
and `ι` (`projectionLemma_iff_projAt : … := Iff.rfl`). `k` is `D(liftIndex m f)` and the
protocol has depth `≤ k`. Small departures: the cases are tried in the order `I = ∅`, leaf,
query, Alice/Bob, so (as in Algorithm 1) Bob also speaks only when no coordinate has
`AvgDeg < N^19`; the invariant `ρ i = none` on `I` is maintained but not used.

### Stage 7: Theorems 1 and 2

`Partition/Main.lean`: `simulationTheorem : SimulationTheorem`, the explicit families and bounds,
`gpwTheorem1 : GpwTheorem1`, `gpwTheorem2 : GpwTheorem2`, and `partitionTargets` (all seven
targets). Also: README, a `docs/CONVENTIONS.md` section, this status block, and checks.

**As built.** `Partition/Main.lean` proves `simulationTheorem`, `gpwTheorem1`, `gpwTheorem2` and
`partitionTargets`; checks in `CommunicationComplexityChecks/PartitionMain.lean`.
- **Theorem 3**, `N₀ = 5`, `c = 1/2`. The lower half is `simulation_lowerBound` (`N ≥ 5`), which
  runs `Sim.lowerBound_core` with `thicknessLemma` and `Proj.projectionLemma_of_five_le`, so the
  threshold is explicit (`simulation_lowerBound_of thicknessLemma projectionLemma` hides the same
  `N₀ = max 5 4` in an existential). The upper half is `liftIndex_detComplexity_le`.
- **The families.** `ptrBits k = ⌈log₂ |PtrSym k|⌉ = ⌈log₂ (2k² + 2)⌉` (`card_ptrSym`), with
  `ptrBits_le : ptrBits k ≤ 2⌈log₂ k⌉ + 2` and `two_le_ptrBits` (`k ≥ 1`). For any surjective
  `h : (Fin s_k → Bool) → PtrSym k`, `pointerLift k h` is `F₂ = (bitEncode h (pointerFn k)) ∘ g^N`
  on `PtrBitIdx k` (`N = k² s_k`, `m = N^20`), and `andPointerLift k h` is `F₁` for
  `bitEncode h (andPointer k k)` on `AndBitIdx k` (`N = k³ s_k`); both are `Problem.total` of the
  target's form by `rfl`. For `k ≥ 2` (so `N ≥ 5`):
  - `D(F₂) ≥ (1/2) k² log₂ N`; `χ₁(F₂) ≤ (2N·N^20 + 1)^{s_k(2k−1)}`;
    `log₂ χ₁(F₂) ≤ s_k(2k − 1) · 22 log₂ N`; `20 log₂ N ≤ log₂ χ₁(F₂)`;
  - `D(F₁) ≥ (1/2) k³ log₂ N`; `χ_b(F₁) ≤ (2N·N^20 + 1)^{3k² s_k}` for both `b` (both widths are
    at most `3k² s_k`); `log₂ χ(F₁) ≤ 1 + 3k² s_k · 22 log₂ N`; `20 log₂ N ≤ log₂ χ(F₁)`.

  Nonconstancy of `f₁`, `f₂`, hence `χ₁ ≥ N^20 > 0` before any logarithm, comes from
  `P^dt ≥ 1` (`Final.exists_ne_of_queryComplexity_pos`: a constant function is a leaf), and
  `2N·N^20 + 1 ≤ N^22` for `N ≥ 3`.
- **Departures in the final step.**
  - Only `k = 2^j` with `j ≥ 3` is used (`pointerLift_explicit`, `andPointerLift_explicit`). Then
    `log₂ k = j` exactly and `s_k ≤ 2j + 2 ≤ min(4j, 2^j)`, so `2j ≤ log₂ N ≤ 3j` for `F₂` and
    `3j ≤ log₂ N ≤ 4j` for `F₁`. For a given `K` the proof takes `j = max 3 ⌈K⌉₊`, and
    `K ≤ j ≤ 40j ≤ log₂ χ₁(F₂)` (resp. `60j ≤ log₂ χ(F₁)`).
  - The monotonicity of `t²/(log t)³` and `t^{3/2}/(log t)²` is replaced by a case split on
    `t = log₂ χ₁` (resp. `log₂ χ`) (`Final.pointer_arith`, `Final.andPointer_arith`). If `t ≤ k`
    (resp. `t ≤ k²`), then `t² ≤ k² ≤ D` (resp. `t^{3/2} = (√t)³ ≤ k³ ≤ D`), since `log₂ N ≥ 2`,
    and `log₂ t ≥ 1` since `t ≥ 2`. Otherwise `log₂ t ≥ j` (resp. `2j`), and `t ≤ 176 j k log₂ N`
    (resp. `t ≤ 1072 j² k²`, so `√t ≤ 33 j k`). This gives `c = 1/200000` for Theorem 2 and
    `c = 1/20000` for Theorem 1, in place of `1/(44² · 144)` and `3/(32 · 67^{3/2})`.
- **Deduplication (§8).** The only literal duplicate among the projection helpers was
  `Proj.card_proj_le` = `Sim.card_proj_le_pow` (`|A_J| ≤ |β|^{|J|}`). It is now `card_proj_le` in
  `Partition/Projections.lean`, imported by `Partition/Projection.lean` and
  `Partition/Simulation.lean`; those two files changed only by the import, the deleted copy and
  one renamed use. The other helpers (`Thick.*`, the `Proj` transport lemmas, the `Sim`
  projection lemmas) have no duplicate statements and remain per-module.

## 5. Schedule and parallel tracks

```
                ┌─ Stage 2 (query separations) ─┐
                ├─ Stage 3 (lifting upper)  ────┤
Stage 1 (plan) ─┼─ Stage 4 (thickness)  ────────┼─ Stage 7 (Theorems 1, 2)
                ├─ Stage 5 (projection)  ───────┤
                └─ Stage 6 (simulation) ────────┘
```

Wave 1 runs Stages 2–6 in parallel, one worktree and branch each. Stage 6 uses the pinned
`ThicknessLemma` and `ProjectionLemma` as hypotheses, so it does not wait for Stages 4 and 5. The
tracks touch disjoint new files. The shared files are append-only: the umbrella imports, the
checks imports, and `.lean-loop` targets. Stages 5 and 6 are the long poles. Wave 2 is Stage 7.

## 6. Constants

| Quantity | Value |
| --- | --- |
| gadget size | `m = N^20`, `⌈log₂ m⌉ + 1` bits per simulated query |
| thickness | `MinDeg ≥ N^17 = m^{17/20}` |
| query threshold | `AvgDeg < N^19 = m^{19/20}` |
| Thickness Lemma | `d = N^19/2`, `d/(2|I|) ≥ N^18/4 ≥ N^17` for `N ≥ 4` and `I ≠ ∅` |
| samples | `s = N^7 = m^{7/20}`, with replacement |
| Claim 10 | `|Bad(W)| ≤ 6 β(W)` (`1 − h(1/4) ≥ 1/6`) |
| Claim 9 | `β(W) ≤ N^11`: `Pr[V ∩ W ≠ ∅] ≥ 1 − 6/N² − 6/N^6 ≥ 3/4` (`N ≥ 5`) |
| budget | `β(B_I) ≤ N² = m^{2/20}`; protocols with `k ≤ N² − N + 1` |
| potential | `N^{depth T} |A_I| ≤ 4^{depth v} m^{|I|}`, so `P^dt(f) log₂ N ≤ 2 D` (`c = 1/2`) |
| `N₀` | expected `8`; the target states `∃ N₀` (as built: `5`) |
| bits per symbol | `s_k = ⌈log₂ (2k² + 2)⌉ ≤ 2 log₂ k + 4` |
| partitions | `χ_b(f ∘ g^N) ≤ (2Nm + 1)^{w_b}`, `≥ m` for nonconstant `f` |
| Theorem 2 | `c = 1/(44² · 144)` (as built: `1/200000`) |
| Theorem 1 | `c = 3/(32 · 67^{3/2})` (as built: `1/20000`) |

## 7. Validation and completion gates

- `lake build --wfail` passes with no warnings.
- Every target uses only `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry`, and no proof relies on `x / 0 = 0` or `logb 2 0`.
- The pinned statements do not change.
- Each stage adds checks in `CommunicationComplexityChecks/`. They exercise its hypotheses at small
  sizes, including `k = 1`, `I = ∅` and `|I| = 1`, and show that its statements are not vacuous.

## 8. Risks

- **The Projection Lemma's counting** is the largest piece. It sums over samples, right nodes and
  fibers.
  - Mitigation: prove an abstract one-coordinate version first, for
    `A ⊆ R_A × Fin m` and `B ⊆ R_B × (Fin m → Bool)` with `R_A`, `R_B` finite. Then transport it
    along the bijection between `A_I` and the edges of `Graph_i(A_I)`.
  - Keep every probability as a count over `Fin s → Fin m`.
- **Real inequalities at `N ≥ N₀`**: `N^{20N} e^{−N^4} < 2^{−N²−3}`,
  `(1 − N^{−3})^{N^7} ≤ e^{−N^4}`, and `6/N² + 6/N^6 ≤ 1/4`.
  - Mitigation: state each as a lemma with an explicit threshold, and prove it through `Real.log`
    and `Real.add_one_le_exp`.
- **The simulation's induction** carries dependent invariants.
  - Mitigation: prove existence of the tree by strong induction on `depth v + |I|`, so no
    recursive definition through `Classical.choose` is needed.
  - Keep the potential and the budget multiplicative (natural numbers and `ℝ`), with no `log₂`
    until the last step.
- **Projections.** The paper's spaces `[m]^n` for varying `n` become partial assignments on a fixed
  `ι`.
  - Mitigation: lemmas `proj_proj` (`(A_I)_J = A_J` for `J ⊆ I`), `card_proj_le`
    (`|A_I| ≤ |β|^{|I|}`), and the edge bijection, proved once in Stage 4 or 5. A track that needs
    them first proves them in its own file. Stage 7 removes any duplication.
- **Edge cases**: `k = 1` (single-cell pointer function, empty walk), `I = ∅` and `|I| = 1` in the
  lemmas, `N` small (handled by `N₀`), and constant `f` (no growth; the families of Stage 7 are
  nonconstant).
