# Number-on-the-forehead communication: formalization plan

Add the `k`-party number-on-the-forehead (NOF) model to the library. In this model the input is
`x = (x₁, …, x_k)`, and player `i` sees every `x_j` except its own `x_i`. The players write on a
blackboard that everyone sees. For `k = 2` this is the two-party model with the players' roles
swapped. Before this plan, the library was two-party only.

The plan covers four things:
1. **The model.** Deterministic and public-coin protocols, and cylinder intersections, which play
   the role of rectangles. A two-party bridge ties the model to the existing library.
2. **The general lower-bound technique.** Discrepancy over cylinder intersections, and the
   Babai–Nisan–Szegedy cube bound, applied to generalized inner product: `Ω(n / 4^k)`. Grolmusz's
   protocol shows the bound is close to tight: `O(k n / 2^k)`.
3. **Disjointness** ([LS09] Theorem 8.9): `R(DISJ_{k,n}) ≥ Ω(n^{1/(k+1)} / 2^{2^k})`, through
   pattern tensors. The dual polynomial for `OR` is ported from the local approximate-degree
   library `~/TEX/APPROX/lean` (§2.7).
4. **Exact-`N` (Chandra–Furst–Lipton), optional.** Three players hold numbers in `{0, …, N}` and
   decide whether they sum to `N`. The cost tends to infinity, by Mathlib's corners theorem, and it
   is `O(√log N)`, by Mathlib's Behrend construction.

**Status: complete.** All eleven stages are done; each subsection of §4 ends with an **As built**
paragraph naming its files and main declarations. The thirteen targets of `NOF/Interfaces.lean`
are proved without hypotheses, and `nofTargets` (`NOF/Main.lean`) collects them; each uses only
the axioms `propext`, `Classical.choice` and `Quot.sound`. The headline constants are:
- generalized inner product, for `k ≥ 2` players: `c ≥ n / 4^{k−1} + log₂ (1 − 2ε)` for public
  coins with error `ε < 1/2` (`gipLowerBound`), and Grolmusz's protocol of cost
  `(k − 1)(⌈n / (2^{k−1} − 1)⌉ + 1)` (`gipUpperBound`);
- disjointness: `c ≥ n^{1/(k+1)} / (5 · 10⁶ · 2^{2^k}) − 4` at error `1/3`, for every `k ≥ 2`
  and `n` (`nofDisj_lowerBound_explicit`);
- Exact-`N`: no protocol of cost `c` once `N + 1 ≥ cornersTheoremBound (2^{−(c+1)} / 9)`
  (`not_hasNOFProtocol_exactN`), and at most `35 √(log₂ N)` bits for `N ≥ 2` (`exactNUpperBound`);
- equality: `2` bits for `k ≥ 3`, and at least `n` for `k = 2` (`nofEquality`).

**Sources.**
- [LS09] T. Lee and A. Shraibman, *Lower Bounds in Communication Complexity*, Foundations and
  Trends in TCS 3(4), 2009, Chapters 8–9 (`~/TEX/FAMOUS/papers/adi-book.pdf`). Uses:
  - the model and Theorem 8.2 (the NOF partition bound);
  - Theorem 8.4 in its dual form (generalized discrepancy);
  - Theorem 8.6 (the cube bound, the variant of [Cha07]);
  - Lemma 8.2 (the pattern-tensor bound) and Theorem 8.9 (disjointness);
  - Theorem 9.4, Lemma 9.1 and Remark 9.1 (Grolmusz's protocol).
- [BNS92] L. Babai, N. Nisan and M. Szegedy, *Multiparty protocols, pseudorandom generators for
  logspace, and time-space trade-offs*, JCSS 45 (1992): the generalized inner product bound.
- [Gro94] V. Grolmusz, *The BNS lower bound for multi-party protocols is nearly optimal*,
  Information and Computation 112 (1994).
- [CFL83] A. Chandra, M. Furst and R. Lipton, *Multi-party protocols*, STOC 1983: Exact-`N`.
- [Cha07] A. Chattopadhyay, *Discrepancy and the power of bottom fan-in in depth-three circuits*,
  FOCS 2007: the form of the cube bound used here.
- [LS09a] T. Lee and A. Shraibman, *Disjointness is hard in the multiparty number-on-the-forehead
  model*, Computational Complexity 18 (2009); [CA08] A. Chattopadhyay and A. Ada, *Multiparty
  communication complexity of disjointness*, ECCC TR08-002.
- **APPROX:** `~/TEX/APPROX/lean` (Lake project `ApproxDegOr`, Lean `v4.32.0`, HEAD `22c5777`; the
  files used were last changed in `2a78e54`). It contains a sorry-free proof that `OR_m` has
  approximate degree `Ω(√m)`, through an explicit dual witness (`or_approx.tex`).
- Mathlib: `corners_theorem_nat` (`Combinatorics/Additive/Corner/Roth.lean`) and
  `Behrend.roth_lower_bound` (`Combinatorics/Additive/AP/Three/Behrend.lean`).

[BNS92], [Gro94] and [CFL83] are not in `~/TEX/FAMOUS/papers`. The routes in §2 are
self-contained and follow [LS09] where it covers the material.

**Scope choices.**
- The core is Stages 1–4 and 6.
- Disjointness is Stages 8–10.
- Exact-`N` (Stages 5 and 7) is independent of everything else and can be dropped.

The repository, APPROX and Mathlib APIs named below were inspected on 2026-11-08.

## 1. Target statements

### 1.1 The model

New files `NOF/Basic.lean` and `NOF/Interfaces.lean`, in namespace
`CommunicationComplexity.NOF`.

```lean
variable {ι : Type*} {X : ι → Type*}

/-- A multiparty problem: inputs `x : ∀ i, X i` with a promise. Player `i` sees `x j` for `j ≠ i`. -/
structure NOFProblem (X : ι → Type*) where
  domain : Set (∀ i, X i)
  value : (∀ i, X i) → Bool

/-- `f` does not depend on coordinate `i`, so player `i` can compute it. -/
def Blind (i : ι) (f : (∀ j, X j) → α) : Prop :=
  ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y

/-- Blackboard protocols with public output. -/
inductive NOFProtocol (X : ι → Type u) (O : Type v)
  | output (o : O)
  | speak (i : ι) (f : (∀ j, X j) → Bool) (hf : Blind i f) (next : Bool → NOFProtocol X O)

def HasNOFProtocol (P : NOFProblem X) (c : ℕ) : Prop :=
  ∃ π : NOFProtocol X Bool, π.depth ≤ c ∧ ∀ x ∈ P.domain, π.run x = P.value x

def HasNOFPublicCoinProtocol (P : NOFProblem X) (ε : ℝ) (c : ℕ) : Prop :=
  ∃ (n : ℕ) (μ : FinDist (Fin n)) (π : Fin n → NOFProtocol X Bool),
    (∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c) ∧ ∀ x ∈ P.domain, nofErrProb P μ π x ≤ ε

/-- A cylinder in direction `i`: membership does not depend on `x i`. -/
def IsCylinder (i : ι) (S : Set (∀ j, X j)) : Prop :=
  ∀ x y, (∀ j, j ≠ i → x j = y j) → (x ∈ S ↔ y ∈ S)

def IsCylIntersection (C : Set (∀ j, X j)) : Prop :=
  ∃ S : ι → Set (∀ j, X j), (∀ i, IsCylinder i (S i)) ∧ C = ⋂ i, S i

/-- The signed `ν`-mass of `P` on `C`. -/
noncomputable def cylBias (P : NOFProblem X) (ν : FinDist (∀ i, X i)) (C : Set (∀ i, X i)) : ℝ :=
  ∑ x, ν.prob x * C.indicator (fun x => sgn (P.value x)) x

def CylDiscBound (P : NOFProblem X) (ν : FinDist (∀ i, X i)) (γ : ℝ) : Prop :=
  ∀ C, IsCylIntersection C → |cylBias P ν C| ≤ γ

/-- The mass of a signed weight `ψ` on `C`, for generalized discrepancy. -/
noncomputable def cylMass (ψ : (∀ i, X i) → ℝ) (C : Set (∀ i, X i)) : ℝ :=
  ∑ x, C.indicator ψ x
```

`nofErrProb` mirrors the two-party `errProb`: the `μ`-probability that `π r` gives a wrong answer
at `x`, through `nofWrong P o x = if o = P.value x then 0 else 1`. `cylBias`, `cylMass` and `CylDiscBound` take `[Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]`.
`NOFProblem.compl` negates the answers, as for two-party problems.

### 1.2 The problems

```lean
/-- Generalized inner product: is the number of all-ones columns odd? -/
def gip (k n : ℕ) : NOFProblem (fun _ : Fin k => Fin n → Bool) :=
  NOFProblem.total fun x => decide (Odd (univ.filter fun j => ∀ i, x i j = true).card)

/-- Disjointness: no column is all ones. `true` means disjoint, as in `Examples.disjointness`. -/
def nofDisj (k n : ℕ) : NOFProblem (fun _ : Fin k => Fin n → Bool) :=
  NOFProblem.total fun x => decide (¬ ∃ j, ∀ i, x i j = true)

/-- Equality of `k` strings of `n` bits. -/
def nofEq (k n : ℕ) : NOFProblem (fun _ : Fin k => Fin n → Bool) :=
  NOFProblem.total fun x => decide (∀ i j, x i = x j)

/-- Exact-`N`: three numbers in `{0, …, N}` that sum to `N`. -/
def exactN (N : ℕ) : NOFProblem (fun _ : Fin 3 => Fin (N + 1)) :=
  NOFProblem.total fun x => decide ((x 0 : ℕ) + x 1 + x 2 = N)

/-- A two-player NOF problem as a two-party problem: Alice holds `x 0` and Bob holds `x 1`. -/
def NOFProblem.toTwoParty {X : Fin 2 → Type*} (P : NOFProblem X) : Problem (X 0) (X 1)
  -- domain and value transported along `piFinTwoEquiv X`
```

**Pattern tensors** ([LS09] §8.3), with `p` pointer players, so `k = p + 1` players in all:

```lean
/-- Player `none` holds an `m × M^p` table; player `some i` holds pointers `Fin m → Fin M`. -/
def PatIn (p m M : ℕ) : Option (Fin p) → Type
  | none => Fin m → (Fin p → Fin M) → Bool
  | some _ => Fin m → Fin M

/-- The `m` bits of the table selected by the pointers. -/
def select (w : ∀ i, PatIn p m M i) : Fin m → Bool := fun t => w none t (fun i => w (some i) t)

/-- The pattern tensor of `OR_m`. -/
def patternOR (p m M : ℕ) : NOFProblem (PatIn p m M) :=
  NOFProblem.total fun w => decide (∃ t, select w t = true)

/-- Walsh characters on `{0,1}^m`. -/
def chi (T : Finset (Fin m)) (z : Fin m → Bool) : ℝ := ∏ t ∈ T, if z t then -1 else 1
```

**Dual witnesses**, from APPROX's `Cube.lean`, are moved into the library in Stage 1 so that the
targets can mention them:

```lean
def toReal (x : Fin n → Bool) : Fin n → ℝ := fun i => if x i then 1 else 0
noncomputable def evalB (q : MvPolynomial (Fin n) ℝ) (x : Fin n → Bool) : ℝ := MvPolynomial.eval (toReal x) q
def ORf (x : Fin n → Bool) : ℝ := if ∃ i, x i then 1 else 0

/-- A certificate that no polynomial of degree `≤ d` `ε`-approximates `f`. -/
structure DualWitness (f : (Fin n → Bool) → ℝ) (ε : ℝ) (d : ℕ) where
  ψ : (Fin n → Bool) → ℝ
  orth : ∀ q : MvPolynomial (Fin n) ℝ, q.totalDegree ≤ d → ∑ x, ψ x * evalB q x = 0
  wellCorrelated : ε * (∑ x, |ψ x|) < ∑ x, ψ x * f x
```

### 1.3 The targets

| Target | Statement | Source |
| --- | --- | --- |
| `NofTwoParty` | for two players, `HasNOFProtocol P c ↔ HasProtocol P.toTwoParty c`, and the same for public coins at every `ε` | §8 intro of [LS09] |
| `NofPartitionBound` | a correct protocol of depth `c` partitions the inputs into at most `2^c` cylinder intersections, each monochromatic on valid inputs | [LS09] Thm 8.2 |
| `NofDiscrepancyMethod` | if `ν` is supported on valid inputs and `CylDiscBound P ν γ` holds, then a public-coin protocol of cost `c` and error `ε` gives `1 − 2ε ≤ 2^c γ` | [LS09] §8.1 |
| `NofGeneralizedDiscrepancy` | for `ψ` supported on valid inputs with `∑ |ψ| = 1`, `∑ ψ · sgn P ≥ δ`, and `|∑_{x ∈ C} ψ x| ≤ γ` on every cylinder intersection: `δ − 2ε ≤ 2^c γ` | [LS09] Thm 8.4, dual form |
| `CubeBound` | the cube bound, below | [LS09] Thm 8.6 |
| `NofEquality` | `HasNOFProtocol (nofEq k n) 2` for `k ≥ 3`; for `k = 2` every protocol costs at least `n` | [LS09] §8 intro |
| `GipLowerBound` | for `k ≥ 2` and `ε ≤ 1/2`: `(1 − 2ε)^{2^{k−1}} ≤ 2^{c·2^{k−1}} (1 − 2^{1−k})^n`, and `n / 4^{k−1} + log₂ (1 − 2ε) ≤ c` when `ε < 1/2` | [BNS92] |
| `GipUpperBound` | for `k ≥ 2`: `HasNOFProtocol (gip k n) ((k − 1)(⌈n / (2^{k−1} − 1)⌉ + 1))`, the ceiling written `(n + 2^{k−1} − 2) / (2^{k−1} − 1)` | [Gro94], [LS09] Remark 9.1 |
| `OrDualWitness` | for `m ≥ 1` and `0 < ε < 1/2`: `Nonempty (DualWitness ORf ε ⌊(1 − 2ε)/(10(1 − ε)) · √m⌋₊)` | APPROX, `or_approx.tex` |
| `PatternTensorBound` | the pattern-tensor bound, below | [LS09] Lemma 8.2 |
| `NofDisjLowerBound` | `∃ c₀ > 0, ∃ C₀, ∀ k ≥ 2, ∀ n`, error `≤ 1/3` and cost `c` give `c₀ n^{1/(k+1)} / 2^{2^k} − C₀ ≤ c` | [LS09] Thm 8.9 |
| `ExactNLowerBound` | `∀ c, ∃ N₀, ∀ N ≥ N₀, ¬ HasNOFProtocol (exactN N) c` | [CFL83] |
| `ExactNUpperBound` | `∃ C, ∀ N ≥ 2, ∃ c, c ≤ C √(log₂ N) ∧ HasNOFProtocol (exactN N) c` | [CFL83] |

The cube bound, for any player `i₀`, any real `M`, and the uniform average `𝔼`
(`Finset.expect`):

```lean
def CubeBound : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] (i₀ : ι) (M : (∀ i, X i) → ℝ) (C : Set (∀ i, X i)),
    IsCylIntersection C →
    |𝔼 x, C.indicator M x| ^ 2 ^ (Fintype.card ι - 1) ≤
      𝔼 a, 𝔼 b, |𝔼 z, ∏ U ∈ (univ.erase i₀).powerset, M (Function.update (U.piecewise b a) i₀ z)|
```

Coordinate `i₀` is the book's `x`. The other `k − 1` coordinates are doubled: corner `U` of the
cube takes `b` on `U` and `a` elsewhere.

The pattern-tensor bound, in normalized form. The book's `µ*(Q) ≤ size(Q) / 2^{m + d/2^{k−1}}`
is the same statement with the sum over `C` in place of the average:

```lean
def PatternTensorBound : Prop :=
  ∀ (p m M d : ℕ) (v : (Fin m → Bool) → ℝ), 1 ≤ p → 1 ≤ d → ∑ z, |v z| ≤ 1 →
    (∀ T : Finset (Fin m), T.card ≤ d → ∑ z, v z * chi T z = 0) →
    2 * Real.exp 1 * p * 2 ^ 2 ^ p * m ≤ d * M →
    ∀ C, IsCylIntersection C →
      |𝔼 w, C.indicator (fun w => v (select w)) w| ≤ 2 ^ (-(m : ℝ)) * 2 ^ (-(d : ℝ) / 2 ^ p)
```

Every target gets a `*_iff` restatement by `Iff.rfl` so that `lean-loop` protects its text, and
`nofTargets` collects all thirteen at the end.

### 1.4 Design decisions and departures

- **Players are an arbitrary type `ι`.** Inputs are dependent, `X : ι → Type`. GIP, equality and
  disjointness use `Fin k`, and Exact-`N` uses `Fin 3`. Pattern tensors use `Option (Fin p)`,
  because the table holder's input type differs from the pointer holders'. A relabeling lemma
  moves protocols along `Fin (p + 1) ≃ Option (Fin p)`.
- **A speaker's bit is a function of the whole input together with a proof of `Blind i`.** The
  alternative, a function on `{j // j ≠ i}`-tuples, would make protocols awkward to build.
  `Blind` is stated by agreement off `i`, not by `Function.update`, so the inductive type needs no
  `DecidableEq ι`.
- **Public output at the leaves**, as in the core two-party model, and blackboard communication,
  as in [LS09]. A one-player protocol can compute only problems that are constant on their domain;
  this is a check, not a target.
- **Public coins only**, as in [LS09]: "We will only deal with the public coin model".
- **Discrepancy is a predicate over all cylinder intersections**, like the two-party `DiscBound`.
  The ordinary form is weighted by a `FinDist`; the generalized form by a signed `ψ` of total mass
  1. The ordinary form is the case `ψ = ν · sgn P`, but it is pinned separately because GIP uses
  it directly.
- **The cube bound is stated for an arbitrary real `M`**, not only sign tensors, because Lemma 8.2
  applies it to pattern tensors. The `2^{k−1}` corners are written with `Finset.piecewise` over
  subsets of `univ.erase i₀`, not as explicit tuples.
- **The dual witness is ported, not rederived.**
  - The library's conventions forbid dependencies on sibling directories, and APPROX uses a
    different toolchain (`v4.32.0` against `v4.35.0-rc2`).
  - So Stage 8 copies the chain into `CommunicationComplexity/ApproxDegree/` and adapts it to the
    pinned Mathlib. It records the provenance and changes the mathematics only to export the dual
    witness.
  - The gate and Codex audit the ported code like any other.
  - `OrDualWitness` pins APPROX's degree bound `⌊(1 − 2ε)/(10(1 − ε)) √m⌋₊`, extended to the case
    where that degree is `0`.
- **The disjointness bound needs no amplification.** The dual witness at `ε = 2/5` has
  correlation `δ > 4/5` with `±OR`, which leaves `δ − 2/3 > 2/15` at error `1/3`. The constants
  `c₀`, `C₀` are uniform in `k` and are pinned only existentially; Stage 10 records their values.
- **GIP is Boolean.** Its value is `true` when the number of all-ones columns is odd. The book's
  sign tensor differs by a global sign, which no discrepancy bound sees.
- **Numerical results start as predicates**, as `docs/CONVENTIONS.md` asks:
  `∀ c, Has… c → L ≤ c`, and `Has… U`. Stage 2 defines `nofDetComplexity` for `[Nontrivial ι]`
  and finite inputs, where the trivial protocol shows that some protocol exists.
- **Exact-`N` uses `Fin (N + 1)`.** The lower bound is pinned qualitatively, as `D → ∞`. Its
  explicit threshold, `N + 1 ≥ cornersTheoremBound (1 / (9 · 2^{c+1}))`, is proved but not pinned,
  because it names a Mathlib-internal bound. The upper bound pins an existential constant `C`;
  Stage 7 records the value it gets.
- **The Grolmusz count is exact and differs from [LS09, Remark 9.1].** The book's count is
  `k ⌈n / (2^{k−1} − 1)⌉`. Here each player XORs its bits from all blocks into one bit, which
  gives `(k − 1)(⌈n / (2^{k−1} − 1)⌉ + 1)`. That is at most the book's count once there are at
  least `k − 1` blocks.
- **The GIP bound is stated in two forms.** The exponential form is the sharp one: at `k = 2` it
  is exactly the library's `(1 − 2ε)² 2^n ≤ 4^c` for inner product. The logarithmic form is a
  clean weakening.

## 2. Mathematical route

### 2.1 Model basics (Stage 2)

1. **Transcripts and the star lemma.** Let `transcript π x : List Bool`. Suppose that some input
   has transcript `τ`, and that for each player `i` some `x⁽ⁱ⁾` has transcript `τ` and agrees with
   `y` off coordinate `i`. Then `y` has transcript `τ`.
   - Proof, by induction on `π`: at `speak i f hf next`, `f y = f x⁽ⁱ⁾` by `hf`, and all the
     `x⁽ʲ⁾` give the same bit. There is no `speak` node without a player, so with no players
     every protocol is an output and every input has the transcript `[]`.
   - The first hypothesis matters only with no players. Then the input space has at most one
     point and `y` is that input; without the hypothesis the lemma would be false.
2. **Nonempty fibers are cylinder intersections.** A nonempty fiber of `τ` is `⋂ᵢ Sᵢ`, where
   `Sᵢ = {y | ∃ x ∈ fiber τ, ∀ j ≠ i, x j = y j}`.
   - Each `Sᵢ` is a cylinder in direction `i` by construction. The fiber is contained in `⋂ Sᵢ`
     trivially, and the reverse inclusion is the star lemma.
   - This needs no per-node bookkeeping.
   - Empty fibers are left out. With no players, `∅` is not a cylinder intersection: the empty
     intersection is everything.
3. **Partition bound.** Leaf transcripts have length at most the depth and are prefix-free.
   - So padding them to `Fin c → Bool` is injective, and there are at most `2^c` nonempty fibers.
   - Enumerate the nonempty fibers as `Fin r` with `r ≤ 2^c`. They are disjoint, and they cover
     the inputs.
   - Fibers are monochromatic because the output is a function of the transcript.
   - The discrepancy method and the Exact-`N` count use only `r ≤ 2^c`.
4. **Combinators, reductions and relabeling.**
   - Combinators, modeled on `Protocol/Compose.lean`: `bind`, `seqAll`, and
     `sendBits i enc hblind cont`, which costs `m` bits plus the depth of `cont`.
   - `NOFProblem.Reduction` maps each coordinate separately by `map i : X i → X' i`;
     `HasNOFProtocol.of_reduction` holds because coordinatewise maps preserve blindness.
   - The public-coin model is invariant under complementing the answer and under relabeling the
     players along an equivalence of player types.
5. **Two-party bridge.** Translate `speak 1 f` to `alice` (`f` reads only `x 0`) and `speak 0 f`
   to `bob`, and back. Depth and output are preserved. Public coins translate seed by seed.
6. **Trivial protocol.** Pick players `j ≠ i`. Player `j` announces `x i` in
   `⌈log₂ |X i|⌉` bits, as in `hasProtocol_of_card_le`, and player `i` announces the answer. This
   gives `nofDetComplexity` for `[Nontrivial ι]` and finite inputs.
7. **Equality.**
   - For `k ≥ 3`: players 0 and 1 each announce whether all the strings they see are equal, and
     the output is the AND. This is correct because both see `x 2`.
   - For `k = 2`: the bridge and `equality_le_detComplexity` give the lower bound `n`.
8. **Randomized model and discrepancy.**
   - Define `nofErrProb`, `HasNOFDistributionalProtocol` and coin fixing.
   - **Generalized discrepancy.** For a deterministic `π` of depth `≤ c`, summing over the leaves
     with step 3 gives `∑ₓ ψ(x) sgn(π x) ≤ r γ ≤ 2^c γ`. Here `γ ≥ 0`, because `univ` is a
     cylinder intersection. Also
     `∑ₓ ψ(x)(sgn(P x) − sgn(π x)) ≤ 2 ∑ₓ |ψ(x)| [π x ≠ P x]`. Averaging over the seeds bounds
     the second sum by `2ε`, so `δ − 2ε ≤ 2^c γ`.
   - The ordinary method is the case `ψ = ν · sgn P`, with `δ = 1`. The two-party proof
     (`Bounds/Discrepancy.lean`) inducts on the protocol; summing over the leaves is shorter here.

### 2.2 The cube bound (Stage 3)

**Notation.**
- Write `1_C = ∏ᵢ φᵢ`, with `φᵢ` the indicator of the cylinder `Sᵢ`. Each `φᵢ` is blind to `i`
  and takes values in `[0, 1]`.
- For `T ⊆ univ.erase i₀` and `U ⊆ T`, let `mix_T(x, a, b, U)` take `b` on `U`, `a` on `T ∖ U`,
  and `x` elsewhere.
- Let `F_T = M · ∏_{i ∉ T} φᵢ`.

**Claim(T):** `|𝔼ₓ M 1_C|^{2^{|T|}} ≤ |R(T)|`, where
`R(T) = 𝔼_{a,b} 𝔼ₓ ∏_{U ⊆ T} F_T(mix_T(x, a, b, U))`.

- **Base, `T = ∅`:** the two sides are equal.
- **Step, `j ∉ T`, `j ≠ i₀`:**
  1. `F_T = φⱼ · F_{T∪{j}}`, and the factor `∏_U φⱼ(mix_T(…))` is blind to `x j`, because
     `mix_T` leaves coordinate `j` alone. It lies in `[0, 1]`.
  2. Write `𝔼ₓ G = 𝔼ₓ 𝔼_z G(update x j z)`.
  3. Cauchy–Schwarz over `(a, b, x)` gives `R(T)² ≤ 𝔼_{a,b,x} (𝔼_z G(update x j z))²`.
  4. Expand the square and rename `z, z'` as `a j, b j`. This uses
     `mix_{T∪{j}}(x, a, b, U) = mix_T(update x j (a j), a, b, U)` for `j ∉ U`, and the same with
     `b j` and `U ∖ {j}` for `j ∈ U`. The result is `R(T ∪ {j})`, which is `≥ 0`.
- **End, `T = univ.erase i₀`:**
  - Then `F_T = M φ_{i₀}`. The factor `∏_U φ_{i₀}(…)` lies in `[0, 1]` and does not depend on
    `x i₀`.
  - Every `mix_T(x, …)` depends on `x` only through `x i₀`.
  - So `|R(T)| ≤ 𝔼_{a,b} |𝔼_z ∏_U M(update (U.piecewise b a) i₀ z)|`, the right side of
    `CubeBound`.

All averages are over full tuples, so no type changes with `T`. That is why this formulation is
chosen over an induction on `k` with `Fin.cons`. The tools are Cauchy–Schwarz for finite sums
(`Finset.sum_mul_sq_le_sq_mul_sq`) and one averaging identity for `Function.update`, proved once.

### 2.3 Generalized inner product (Stage 4)

Take `i₀ = 0` and `M = sgn ∘ gip`. Write `T = univ.erase 0`.

1. **The corner product.** `sgn (decide (Odd m)) = −(−1)^m`, and there are `2^{k−1}` corners, an
   even number for `k ≥ 2`. So the product over the corners `U` is `∏ⱼ (−1)^{zⱼ · Nⱼ}`, where
   `Nⱼ = ∏_{i ∈ T} ([a i j] + [b i j])` counts the corners at which column `j` of rows `T` is
   all ones.
2. **The average over `z`.** `𝔼_z ∏ⱼ (−1)^{zⱼ Nⱼ} = ∏ⱼ [Nⱼ even]`, because the columns of `z`
   are independent (`Finset.prod_univ_sum`).
3. **The average over `a, b`.**
   - `Nⱼ` is odd exactly when `a i j ≠ b i j` for every `i ∈ T`, which has probability
     `2^{1−k}`.
   - The columns are independent, so `𝔼_{a,b} ∏ⱼ [Nⱼ even] = (1 − 2^{1−k})^n`.
4. **Discrepancy.** Under the uniform `ν`, every cylinder intersection has
   `|cylBias|^{2^{k−1}} ≤ (1 − 2^{1−k})^n`. So `CylDiscBound` holds with
   `γ = ((1 − 2^{1−k})^n)^{1/2^{k−1}}`.
5. **The lower bound.** `NofDiscrepancyMethod` gives `1 − 2ε ≤ 2^c γ`. Raising both sides to the
   power `2^{k−1}`, which needs `ε ≤ 1/2`, gives the exponential form. For the logarithmic form,
   `log₂ (1 − t) ≤ −t`, and `(n / 2^{k−1}) · 2^{1−k} = n / 4^{k−1}`.

**Check:** at `k = 2`, the bridge turns `gip 2 n` into inner product, and the bound becomes
`innerProduct_publicCoin_lowerBound`.

Stage 4 proves `gip_lowerBound_of (hD : NofDiscrepancyMethod) (hC : CubeBound) : GipLowerBound`
first, so that it runs in parallel with Stages 2 and 3.

### 2.4 Colorings without monochromatic 3-term progressions (Stage 5)

This is pure combinatorics, in `Combinatorics/APFreeColoring.lean`, with no communication
notions.

**Statement.** For `L ≥ 1` there are `K` and `χ : ℕ → Fin K` such that:
- each color class within `range L` is `ThreeAPFree`;
- `K ≤ ⌈((2L − 1) / r(L)) (ln L + 1)⌉`, where `r = rothNumberNat`.

**Proof.**
1. **A progression-free set.** `rothNumberNat_spec` gives `A ⊆ range L` with `|A| = r(L)` and
   `A` free of 3-term progressions.
2. **Translates.** The translates of `A` are indexed by shifts `u ∈ Fin (2L − 1)`, standing for
   the translation `u − (L − 1)`.
   - The point `z ∈ range L` lies in the translates indexed by
     `S_z = {z + L − 1 − a | a ∈ A}`, and `|S_z| = |A|`.
   - `exists_hitting_tuple` (`Probability/HittingSet.lean`) gives a tuple `w` of
     `t ≥ ((2L − 1) / |A|)(ln L + 1)` shifts that meets every `S_z`.
3. **The coloring.** Color `z` by the first `j` with `wⱼ ∈ S_z`, and by `0` if there is none.
   Within `range L`, each class lies in a translate of `A`. Translating a set in `ℤ` does not
   create 3-term progressions.
4. **Behrend.** `Behrend.roth_lower_bound` gives `r(L) ≥ L e^{−4√(ln L)}`. Hence
   `K ≤ 2 e^{4√(ln L)} (ln L + 1) + 1`.

### 2.5 Grolmusz's protocol (Stage 6)

**Setup.**
- View the input as a `k × n` matrix whose rows are the `x i`.
- Cut the columns into `B = ⌈n / (2^{k−1} − 1)⌉` blocks of at most `2^{k−1} − 1` columns.

**The protocol.**
1. **Player 0** sees rows `1 … k−1`. In each block `β` some string `r_β ∈ {0,1}^{k−1}` is missing
   from those rows, by pigeonhole. Player 0 announces every `r_β`, in `(k − 1)B` bits.
2. **The chain in block `β`.**
   - Let `Z_β = {i ≥ 1 : r_β(i) = 0}`, listed as `z₁ < … < z_ℓ`.
   - Let `p_t` be the column with zeros exactly at `z₁, …, z_t` and ones elsewhere, row 0
     included. Let `E_t` be the number of columns of the block equal to `p_t`.
   - On rows `≥ 1`, `p_ℓ` equals `r_β`, so `E_ℓ = 0`.
   - Player `z_t` sees every row except `z_t`, where `p_{t−1}` and `p_t` differ. So it can compute
     `E_{t−1} + E_t mod 2`.
   - The telescoping sum gives `E₀ ≡ Σ_t (E_{t−1} + E_t) mod 2`.
   - If `Z_β = ∅`, then no column of the block is all ones, and `E₀ = 0`.
3. **Players `1 … k−1`.** Each announces one bit: the XOR, over the blocks `β` with `i ∈ Z_β`, of
   its chain bits.
4. **Output.** The output is the XOR of these `k − 1` bits. It equals the parity of the number of
   all-ones columns, because the order of the XORs does not matter.

The cost is `(k − 1)B + (k − 1)`. At `k = 2` this is `n + 1`, the trivial bound.

Stage 6 proves the per-block identity first (Lemma 9.1, parity case), then sums it over the
blocks. Player 0's choice of `r_β` may be classical.

### 2.6 Exact-`N` (Stage 7)

**Lower bound.**
1. **Coloring the triangle.** Color each point `(a, b)` of the triangle
   `T = {(a, b) : a + b ≤ N}` by the transcript of the 1-input `(a, b, N − a − b)`.
2. **Every color class is corner-free**, in Mathlib's sense, which allows either sign of the
   side `d`.
   - Take a corner `(a, b)`, `(a + d, b)`, `(a, b + d)` with one transcript `τ`. The input
     `z = (a, b, N − a − b − d)` is valid for either sign of `d`: its last entry is at most `N`
     because `a + d ≥ 0`, and at least `0` because `(a + d, b)` lies in the triangle.
   - `z` agrees with the 1-input of `(a + d, b)` off coordinate 0, with that of `(a, b + d)` off
     coordinate 1, and with that of `(a, b)` off coordinate 2.
   - So `z` has transcript `τ`, by the star lemma, and output `1`. But its sum is `N − d`, so
     `d = 0`.
3. **Counting.** `|T| ≥ (N + 1)² / 2`, so some class has at least `(N + 1)² / 2^{c+1}` points.
4. **The corners theorem.** `corners_theorem_nat` with `ε = 2^{−(c+1)}` gives a contradiction once
   `N + 1 ≥ cornersTheoremBound (ε / 9)`.

**Upper bound.**
1. **Three points.** Let `d = N − x₀ − x₁ − x₂`. Player 0 can compute
   `p⁰ = (N − x₁ − x₂, x₁) = (x₀ + d, x₁)`, player 1 can compute `p¹ = (x₀, x₁ + d)`, and player 2
   can compute `p² = (x₀, x₁)`.
2. **The map to integers.** `φ(a, b) = a + 2b + 2N` sends them into `[0, 5N]`, to `s + d`,
   `s + 2d` and `s`. That is a 3-term progression with difference `d`.
3. **The protocol.**
   - Color `[0, 5N]` by Stage 5 with `L = 5N + 1`.
   - Player 2 announces the color of `φ(p²)`, in `⌈log₂ K⌉` bits.
   - Players 0 and 1 each announce whether their point has that color.
   - The output is the AND of the two bits.
4. **Correctness.** If `d = 0`, the three points coincide. If `d ≠ 0`, the progression is not
   monochromatic, so some bit is 0.
5. **Cost.** `⌈log₂ K⌉ + 2 ≤ C √(log₂ N)` for `N ≥ 2`, by the bound on `K` from §2.4.

### 2.7 Porting the dual witness for `OR` (Stage 8)

APPROX's chain for `approxDegree_OR_lower_explicit` is seven files, 1,962 lines:
`Univariate/Certificate`, `Univariate/RoundedNodes`, `Univariate/Chebyshev`, `Cube`, `Upper`,
`Bridge` and `Headline`.
- **The univariate certificate.** A divided-difference dual on a rounded-Chebyshev alternation
  set.
- **Symmetrization** (`dualWitness_of_univariate`) turns it into a `DualWitness ORf ε D` on the
  cube, with `D = ⌊(1 − 2ε)/(10(1 − ε)) √m⌋₊`.
- **Weak duality** then rules out approximating polynomials.

The witness is built inside the proof of the headline but not exported. Stage 8 changes that:
1. **Copy the files** to `CommunicationComplexity/ApproxDegree/`, namespace
   `CommunicationComplexity.ApproxDegree`, recording the APPROX commit in each module docstring.
2. **Adapt to the pinned Mathlib.**
   - On 2026-11-08 the chain was compiled against this repository's Mathlib, as one concatenated
     scratch file. It gave 11 errors and 24 warnings.
   - Errors: `MvPolynomial.coeff m p` is now `p.coeff m`; one `Finsupp.prod` rewrite; and an
     ambiguous `C`, from `open MvPolynomial` leaking across files in the concatenation, which
     triggered one timeout.
   - Warnings: deprecated `if_pos`/`if_neg` (now `ite_eq_left`/`ite_eq_right`), one unused
     variable, one unused `simp` argument. `--wfail` makes these fatal, so they get fixed.
   - Replace `import Mathlib` in `Cube.lean` with specific imports. Scope
     `maxHeartbeats 1000000` in `Headline.lean` to the one declaration that needs it.
3. **Export the witness.** Split the headline's proof: `exists_dualWitness_OR` returns the witness
   when `D ≥ 1`. For `D = 0` the witness is `(δ_{1…1} − δ_{0…0}) / 2`, which is orthogonal to
   constants and has correlation `1/2 > ε`. Together they discharge `OrDualWitness`.
4. **Convert to characters.** `chi T` is `evalB` of `∏_{t ∈ T} (1 − 2 X_t)`, of total degree
   `≤ |T|`. So the witness is orthogonal to every `chi T` with `|T| ≤ D`. Orthogonality to the
   constant `1` gives `∑ ψ = 0`, hence `∑ ψ · sgn(OR) = 2 ∑ ψ · ORf > 2ε ∑ |ψ|`.

### 2.8 The pattern-tensor bound (Stage 9)

**Fourier facts.** These are short to prove directly, so no general Fourier library is needed:
- the Walsh expansion `v = Σ_T v̂_T chi T`, with `v̂_T = 2^{−m} Σ_z v(z) chi T z`;
- the bound `|v̂_T| ≤ 2^{−m} Σ |v|`;
- for a uniform `x : E → Bool`, `𝔼ₓ ∏_{e ∈ S} (−1)^{x e}` over a multiset `S` is `1` when every
  entry has even multiplicity, and `0` otherwise.

Let `Q(w) = v(select w)`.

**Proof.**
1. **Cube bound.** `CubeBound` with `i₀ = none` gives
   `|𝔼 1_C Q|^{2^p} ≤ 𝔼_{y⁰,y¹} |𝔼ₓ ∏_ℓ Q(x, y^ℓ)|`, over the corners `ℓ ∈ {0,1}^p`.
2. **Expand in characters.** `𝔼ₓ ∏_ℓ Q` is a sum over tuples `(T_ℓ)` of `∏_ℓ v̂_{T_ℓ}`, times the
   indicator that every table entry `(t, y^ℓ(t))` with `t ∈ T_ℓ` occurs an even number of times.
3. **Degenerate indices.** Index `t` is *nondegenerate* if `y⁰ᵢ(t) ≠ y¹ᵢ(t)` for every `i`. Then
   its `2^p` entries are distinct, and every nonzero term has all `T_ℓ` inside the set `D` of
   degenerate indices. Each `|T_ℓ| > d`, because `v̂_T = 0` for `|T| ≤ d`.
4. **Counting.** So `|𝔼ₓ ∏_ℓ Q| ≤ 2^{−m 2^p} · 2^{|D| 2^p} · [|D| > d]`.
5. **Probability of degeneracy.** Each index is degenerate with probability `≤ p/M`, by a union
   bound, independently of the others. So `Pr[|D| ≥ g] ≤ C(m, g)(p/M)^g`.
6. **Summing.** `Σ_{g > d} C(m, g)(p/M)^g 2^{g 2^p} ≤ Σ_{g > d} (e m p 2^{2^p} / (g M))^g ≤ 2^{−d}`
   when `d M ≥ 2 e p 2^{2^p} m`. This uses `C(m, g) ≤ (e m / g)^g`, from
   `Analysis/FactorialBounds.lean`.
7. **Conclusion.** Hence `|𝔼 1_C Q| ≤ 2^{−m} 2^{−d/2^p}`.

Stage 9 proves `patternTensorBound_of (hC : CubeBound) : PatternTensorBound`.

### 2.9 Disjointness (Stage 10)

1. **Embedding** (the proof of [LS09] Theorem 8.9). With `n = m M^p`, index the columns by
   `(t, s) ∈ Fin m × (Fin p → Fin M)`.
   - Player `none` keeps its table as a row.
   - Player `some i` with pointers `yᵢ` writes the row `zᵢ(t, s) = [sᵢ = yᵢ(t)]`.
   - Then `⋀ᵢ zᵢ (t, s) = [s = y(t)]`, so the rows share an all-ones column exactly when
     `select w` has a `1`. So `patternOR p m M` reduces to the complement of `nofDisj (p + 1) n`,
     after relabeling the players and an equivalence of column types.
   - Padding with zero columns reduces `nofDisj k n'` to `nofDisj k n` for `n' ≤ n`.
2. **The witness.**
   - Take `v = ψ / Σ|ψ|` from `OrDualWitness` at `ε = 2/5`, so `D = ⌊√m / 30⌋₊`.
   - Let `Ψ(w) = v(select w) / (|W| 𝔼|v ∘ select|)`.
   - For each fixed choice of pointers, `select` is uniform on `{0,1}^m`. So
     `Σ |Ψ| = 1`, the correlation of `Ψ` with `sgn patternOR` is `Σ v · sgn OR > 4/5`, and
     `|Σ_C Ψ| ≤ 2^{−D/2^p}`, by `PatternTensorBound` with `d = D`.
3. **Bound.** `NofGeneralizedDiscrepancy` gives `4/5 − 2/3 ≤ 2^c 2^{−D/2^p}`, that is,
   `c ≥ D / 2^p − log₂ (15/2)`.
4. **Parameters.**
   - Take `M = ⌈2 e p 2^{2^p} m / D⌉` and the largest `m` with `m M^p ≤ n`.
   - Then `√m ≥ c₁ n^{1/(k+1)} / (p 2^{2^p})^{(k−1)/(k+1)}`.
   - Since `p 2^p (2^{2^p})^{(k−1)/(k+1)}` is at most a constant times `2^{2^k}`, this gives
     `c ≥ c₀ n^{1/(k+1)} / 2^{2^k} − C₀`.
   - Below `m = 900`, where `D = 0`, the bound is absorbed in `C₀`.

Stage 10 proves `nofDisj_lowerBound_of` from `NofGeneralizedDiscrepancy`, `OrDualWitness` and
`PatternTensorBound`.

## 3. Existing foundations to reuse

- **Two-party problems and protocols.** `Problem`, `Protocol`, `HasProtocol`,
  `HasPublicCoinProtocol`, `errProb`, `wrong`, `distErr`, `FinDist`, `sgn`, and the two-party
  discrepancy argument in `Bounds/Discrepancy.lean`.
- **Combinators.** `Protocol/Compose.lean` (`bind`, `seqAll`, `bobSends`), as models for the NOF
  versions.
- **Trivial protocols.** `hasProtocol_of_card_le` and `hasProtocol_of_embedding`, as the pattern
  for the trivial protocol and for bit encodings.
- **The `k = 2` checks.** `equality_le_detComplexity` (`Examples/Equality.lean`) and
  `innerProduct_publicCoin_lowerBound` (`Examples/InnerProduct.lean`).
- **Covering by translates.** `exists_hitting_tuple` (`Probability/HittingSet.lean`).
- **Binomial estimates.** `Analysis/FactorialBounds.lean` (`log_factorial_ge`).
- **APPROX** (ported in Stage 8): `DualWitness`, `no_approx_of_dualWitness`,
  `dualWitness_of_univariate`, `approxDegree_OR_lower_explicit`, and the `Univariate/`
  certificate.
- **Mathlib.**
  - `corners_theorem_nat`, `cornersTheoremBound`, `IsCornerFree`;
  - `rothNumberNat_spec`, `ThreeAPFree`, `Behrend.roth_lower_bound`;
  - `Finset.expect` (`𝔼`), `Finset.sum_mul_sq_le_sq_mul_sq`, `Finset.prod_univ_sum`;
  - `piFinTwoEquiv`, `Finset.piecewise`, `MvPolynomial`.

## 4. Stages

### Stage 1: plan, definitions and target statements

- **Files:**
  - `NOF/Basic.lean`: the definitions of §1.1, with `run`, `depth` and `nofErrProb`.
  - `ApproxDegree/Basic.lean`: `toReal`, `evalB`, `ORf` and `DualWitness`, from APPROX's
    `Cube.lean`.
  - `NOF/Interfaces.lean`: the problems of §1.2, and the thirteen targets as `Prop`s, each with
    its `*_iff`.
- **Checks** (`CommunicationComplexityChecks/NOFInterfaces.lean`):
  - a one-player protocol computes a constant;
  - `Blind` and `IsCylinder` on small examples, both positive and negative; `∅` and `univ` are
    cylinder intersections;
  - a fair coin is a public-coin protocol of cost `0` and error `1/2`;
  - `gip 2 n` is inner product mod 2 under `toTwoParty`, for every `n`;
  - the 2-bit equality protocol at `k = 3`, for every `n`;
  - `exactN` at `N = 0` and `N = 1`;
  - `select` and `patternOR` at `p = 1, m = 2, M = 2`;
  - the ceiling in `GipUpperBound`;
  - a degree-0 dual witness for `ORf` for every `m ≥ 1` and `ε < 1/2`;
  - the right side of the cube bound for the `2 × 2` Hadamard sign matrix (`k = 2`). It is `1/2`,
    so the statement is not trivially satisfied.
- Add the targets to `.lean-loop/config.toml` and a NOF section to the brief. Add a
  "Number on the forehead" section to `docs/CONVENTIONS.md`.

### Stage 2: model basics

- **Files:** `NOF/Protocol.lean`, `NOF/Cylinder.lean`, `NOF/TwoParty.lean`,
  `NOF/Randomized.lean` and `NOF/Equality.lean`.
- **Content:** everything in §2.1, and `nofDetComplexity`.
- **Discharges:** `NofTwoParty`, `NofPartitionBound`, `NofDiscrepancyMethod`,
  `NofGeneralizedDiscrepancy` and `NofEquality`.
- **Checks:** the bridge on equality, the trivial-protocol bound, a fiber that is a cylinder
  intersection but not a box, and relabeling along `Fin 2 ≃ Option (Fin 1)`.

**As built.** The five files of the plan prove `nofTwoParty`, `nofPartitionBound`,
`nofDiscrepancyMethod`, `nofGeneralizedDiscrepancy` and `nofEquality`; helpers are in
`CommunicationComplexity.NOF.Model`. The public API, in `CommunicationComplexity.NOF`:
`NOF/Protocol.lean` has the `Blind` lemmas (`blind_const`, `Blind.comp`, `Blind.comp₂`,
`blind_apply`, `blind_of_restrict`, `Blind.apply`, `blind_pi`, `Blind.update`); the combinators
`NOFProtocol.map`, `bind` (`depth_bind_le`), `seqAll`, `sendBits i m enc h cont`
(`depth_sendBits_le`: `m + d`), `sendVal` (through `α ↪ (Fin m → Bool)`, `[Nonempty α]`) and
`sendFin` (`Fin K`, `[NeZero K]`, `Nat.clog 2 K` bits); and the general simulation
`NOFProtocol.comap σ F hF` (speaker `i` played by `σ i` on inputs `F x`), of which
coordinatewise reductions and relabelings are instances. `NOFProblem.Reduction P Q` (`map`,
`valid`, `value_eq`; `id`, `comp`, `compl`, `protocol`) gives `HasNOFProtocol.of_reduction` and
`HasNOFPublicCoinProtocol.of_reduction`. Complements: `NOFProblem.compl_domain`, `compl_value`,
`compl_compl` (added here; `NOF/Basic.lean` has none), `hasNOFProtocol_compl_iff`,
`hasNOFPublicCoinProtocol_compl_iff`. Relabeling: `NOFProblem.relabel e P` along `e : ι' ≃ ι`,
on `fun i' => X (e i')` by `Equiv.piCongrLeft`, with `NOFProtocol.relabel`/`unrelabel`,
`hasNOFProtocol_relabel_iff` and `hasNOFPublicCoinProtocol_relabel_iff`. The trivial protocol is
`hasNOFProtocol_of_embedding`/`hasNOFProtocol_of_card_le` (players `j ≠ i`, `|X i| ≤ 2^b`, cost
`b + 1`); `nofDetComplexity` takes `[Nontrivial ι] [∀ i, Finite (X i)]` (`Finite`, as the
two-party `detComplexity`), with `hasNOFProtocol_nofDetComplexity`, `nofDetComplexity_le`,
`hasNOFProtocol_iff_nofDetComplexity_le` and `nofDetComplexity_le_clog_card_add_one`.
`NOF/Cylinder.lean`: `NOFProtocol.transcript`, `run_eq_of_transcript_eq`, the star lemma
`transcript_eq_of_star`, `fiber`, `isCylIntersection_fiber`, `isCylIntersection_univ`, and
`NOFProtocol.exists_cylinder_partition` (at most `2 ^ π.depth` disjoint covering cylinder
intersections with an output for each). **Departure:** the count of nonempty fibers goes through
the leaf transcripts of the tree (`NOFProtocol.leaves`, `card_leaves_le`, `transcript_mem_leaves`)
instead of padding transcripts to `Fin c → Bool`, so prefix-freeness is never needed.
`NOF/TwoParty.lean`: `NOFProtocol.toTwoParty` (an Alice node computes "`f (a, b)` for some `b`",
so no element of an input type is chosen) and `ofTwoParty`, `hasNOFProtocol_iff_hasProtocol`,
`hasNOFPublicCoinProtocol_iff_hasPublicCoinProtocol`. `NOF/Randomized.lean`: `nofWrong_nonneg`,
`nofErrProb_nonneg`, `nofWrong_compl`, `nonneg_of_cylMass_le`, `HasNOFProtocol.hasNOFPublicCoin`,
`HasNOFPublicCoinProtocol.mono`, `nofDistErr`, `HasNOFDistributionalProtocol` (with `mono`), coin
fixing `HasNOFPublicCoinProtocol.hasNOFDistributional`, `abs_sum_mul_sgn_run_le` (summing over
the pieces of the partition), `cylBias_eq_cylMass`, and the distributional form
`HasNOFDistributionalProtocol.one_sub_two_mul_le`; the ordinary method is derived from the
generalized one. `NOF/Equality.lean`: `nofEq_hasNOFProtocol_two`,
`le_of_hasNOFProtocol_nofEq_two`. Checks: `CommunicationComplexityChecks/NOFModel.lean`.

### Stage 3: the cube bound

- **File:** `NOF/CubeBound.lean`, following §2.2.
- **Discharges:** `CubeBound`.
- **Checks:** `|ι| = 1` and `|ι| = 2`. At `|ι| = 2` the cylinder intersections are the
  rectangles, and the bound reads `|𝔼_{x,y} 1_{A×B} M|² ≤ 𝔼_{y,y'} |𝔼ₓ M(x, y) M(x, y')|`.

**As built.** `NOF/CubeBound.lean` proves `cubeBound : CubeBound` with no hypotheses, by §2.2,
with helpers in `CommunicationComplexity.NOF.Cube`: `ind` (`φᵢ`), `mix`, `F`, `R`, the step
factors `stepPhi` and `stepG`, the step `R_sq_le` (`R(T)² ≤ R(T ∪ {j})`), the induction `claim`
and the end `abs_R_erase_le`. One departure: the step never uses `j ≠ i₀`, so `claim` holds for
every `T : Finset ι`, and `i₀` enters only at the end. Cauchy–Schwarz is `(𝔼 f)² ≤ 𝔼 f²`
(`sq_expect_le`, from `Finset.expect_mul_sq_le_sq_mul_sq`) applied once per average, after the
factor in `[0, 1]` is bounded pointwise. The averaging lemmas for reuse in Stage 9 are
`Cube.expect_update` (`𝔼ₓ F x = 𝔼ₓ 𝔼_z F (update x j z)`, through the involution
`(x, z) ↦ (update x j z, x j)`), `expect_apply_eval`, `expect_comp_eval`, the renaming lemma
`expect_expect_rename`, `expect_rotate` and `sq_expect_le`. Checks:
`CommunicationComplexityChecks/NOFCube.lean` (one player; two players, where cylinder
intersections are exactly the rectangles; the Hadamard matrix, `|𝔼 1_C H|² ≤ 1/2`).

### Stage 4: generalized inner product, lower bound

- **File:** `NOF/GIP.lean`, following §2.3.
- **Content:** proves `gip_lowerBound_of`, which takes the two pinned `Prop`s as hypotheses.
- **Checks:** the corner identity at `k = 3, n = 1`, and the comparison with the inner-product
  bound at `k = 2`.

**As built.** `NOF/GIP.lean` proves `gip_lowerBound_of (hD : NofDiscrepancyMethod)
(hC : CubeBound) : GipLowerBound`; the helpers are in `CommunicationComplexity.NOF.GIP`.
`GIP.cornerAvg` computes the right side of the cube bound for `sgn ∘ gip` exactly, as
`(1 − 2^{1−k})^n`, for every player `i₀` (the proof uses `i₀ = 0`).
`GIP.gip_cylDiscBound` is the resulting `CylDiscBound` under the uniform `FinDist`, with
`γ = ((1 − 2^{1−k})^n)^{(2^{k−1})⁻¹}`, and holds for every `k ≥ 1`. Departures from §2.3:
- The corner product factors over the columns through `colCorner`, the product over corners of
  one column. The global sign `(−1)^{2^{k−1}}` is removed by the absolute value, so the parity of
  the number of corners is never used.
- The count of all-ones corners of a column is `Finset.prod_add`. Its parity is decided by a
  case split: some row of `T` with `s i = t i` gives an even factor.
- The logarithmic form is derived from the exponential form, not from `1 − 2ε ≤ 2^c γ`.
  `log 2 ≤ 1` comes from `log x ≤ x − 1`.

Checks (`CommunicationComplexityChecks/NOFGip.lean`): one column's corners at `k = 3` by hand;
the corner average `3/4` at `k = 3, n = 1`; the `k = 2` identity with `(1 − 2ε)² 2^n ≤ 4^c`;
`n = 0` and `k = 1`; non-vacuity (no exact cost-`0` protocol for `gip 2 1`); and satisfiability
(the fair coin, and an exact cost-`0` protocol at `n = 0`, where both forms are equalities).

### Stage 5: colorings without 3-term progressions

- **File:** `Combinatorics/APFreeColoring.lean`, following §2.4.
- **Content:** the coloring and the Behrend corollary. No targets; Stage 7 uses it.

**As built.** `Combinatorics/APFreeColoring.lean` proves `exists_threeAPFree_coloring`
(`K ≤ ((2L − 1)/r(L))(ln L + 1) + 1`) and `exists_threeAPFree_coloring_behrend`
(`K ≤ 2 e^{4√(ln L)}(ln L + 1) + 1`), both for `L ≥ 1`, with helpers in
`CommunicationComplexity.APColoring`. The proof writes `L = n + 1` and uses shifts
`u ∈ Fin (2n + 1)`. The point `z` is covered by `u` when `u + a = z + n` for some `a ∈ A`
(`APColoring.shifts`), so no truncated subtraction enters the definitions. `χ z` is the first
index `j` whose shift `w j` covers `z` (`Fin.find`), and `0` when no selected shift covers `z`.
Points `z ≥ L` may be covered, so their colors are unconstrained; the theorems say nothing about
them. Within `range L`, the class of `j` lies in `{z | ∃ a ∈ A, z + n = w j + a}`, a translate of
`A` stated in `ℕ` (`APColoring.threeAPFree_shift`). `K = ⌈((2n + 1)/|A|)(ln L + 1)⌉₊`; the
theorem states the bound as `… + 1` instead of the ceiling. Checks:
`CommunicationComplexityChecks/APColoring.lean`.

### Stage 6: Grolmusz's protocol

- **File:** `NOF/Grolmusz.lean`, following §2.5.
- **Discharges:** `GipUpperBound`.
- **Checks:** runs at `k = 3, n = 3` on a few inputs, and the cost at `k = 2`.

**As built.** `NOF/Grolmusz.lean` proves `gipUpperBound : GipUpperBound` with the exact pinned
count, through `Grolmusz.protocol m n` for `k = m + 2` players (written `m + 1 + 1`, rows `≥ 1`
indexed by `Fin.succ`), with `depth_protocol_le` (`(m + 1)(numBlocks m n + 1)`) and
`run_protocol`; helpers are in `CommunicationComplexity.NOF.Grolmusz`. Parities are in
`ZMod 2`. Departures from §2.5:
- `Z_β` is never listed in order. `pat r t` is the column with `r l || (t ≤ l)` in row `l.succ`
  (`true` in row `0`), so `S_t = {l ∈ Z | l < t}` is cut by a threshold. Player `i.succ`'s term
  for a column is `chainTerm_eq`: `[c = pat r i] + [c = pat r (i + 1)]`, also for `i ∉ Z`,
  where the two patterns coincide; the chain is then a telescoping sum over all `i`
  (`sum_telescope`).
- The chain identity is proved per column (`sum_chainTerm`) and summed into the per-block
  identity `sum_chainBit` ([LS09] Lemma 9.1, parity case); `chainBit_eq_card` restates a chain
  bit as the parity of a count, and `chainBit_congr` is its blindness.
- Blocks: column `j` is in block `j / (2^{m+1} − 1)` (`block`, `blockCols`), a block has at most
  `2^{m+1} − 1` columns (`card_blockCols_le`), and player `0`'s string is a classical choice
  (`missing`, from `exists_missing`), sent with `sendVal` through `Equiv.curry` and
  `finProdFinEquiv`. The players `1, …, m + 1` speak in `seqAll`. The protocol is
  noncomputable; the chain bits are computable.
Checks (`CommunicationComplexityChecks/NOFGrolmusz.lean`): the cost at `k = 3, n = 3`, at
`k = 2` and at `n = 0`; blocks at `k = 3`; the chain bits of a concrete `3 × 3` block by
`decide`, for two missing strings, and a present string for which the identity fails;
`gipUpperBound` at concrete parameters; and outputs on concrete inputs through `run_protocol`
(the protocol's `run` itself does not evaluate).

### Stage 7: Exact-`N`

- **File:** `NOF/ExactN.lean`, following §2.6.
- **Discharges:** `ExactNLowerBound` (with the explicit threshold as a separate theorem) and
  `ExactNUpperBound`.
- **Checks:** the fooling input is valid for both signs of `d`, and the protocol runs at
  `N = 4`.

**As built.** `NOF/ExactN.lean` proves `not_hasNOFProtocol_exactN` (the explicit threshold
`cornersTheoremBound ((1 / 2 ^ (c + 1)) / 9) ≤ N + 1`), `exactNLowerBound` and
`exactNUpperBound`, by §2.6, with helpers in `CommunicationComplexity.NOF.ExactN`. Lower bound:
`ExactN.triangle`, `oneInput` (`(a, b, N − a − b)`), `foolingInput` (`(x₁, y₁, N − x₂ − y₁)`),
`colorClass π τ` and `isCornerFree_colorClass` (star lemma, either sign of the side). Inputs are
built by `ExactN.inp`, which reduces entries by `Fin.ofNat` but is only used on entries `≤ N`
(`val_inp_zero` etc.). Two small departures: the count is `(N + 1)² ≤ 2 |T|`
(`sq_le_two_mul_card_triangle`: the reflection `(a, b) ↦ (N − a, N − b)` maps the rest of the
square into `T`) instead of `|T| = (N + 1)(N + 2)/2`, and the pigeonhole runs over the leaf
transcripts `π.leaves` (Stage 2's `card_leaves_le`) instead of the partition of
`exists_cylinder_partition`. Upper bound: the numbers `ExactN.num2`, `num0`, `num1` (`s`, `s + d`,
`s + 2d`; `num0_eq`, `num1_eq` in `ℤ`, `num2_add_num1` in `ℕ`), the protocol
`ExactN.protocol N χ` for any coloring `χ : ℕ → Fin K` (`run_protocol_eq`, `depth_protocol_le`,
`hasNOFProtocol_of_coloring`: cost `Nat.clog 2 K + 2`), and `hasNOFProtocol_exactN_behrend`, which
holds for every `N`, including `0` and `1`. The constant is **`C = 35`**
(`ExactN.clog_add_two_le`, `ExactN.hasNOFProtocol_exactN_le`): with `u = √(ln (5N + 1))`,
`K ≤ 5 e^{6u} ≤ e^{6u + 4}`, so `⌈log₂ K⌉ + 2 < (6u + 4)/ln 2 + 3`, and `u ≤ 2 √(log₂ N)`, because
`ln (5N + 1) ≤ ln (8N) ≤ 4 ln N ≤ 4 log₂ N` for `N ≥ 2`. Checks:
`CommunicationComplexityChecks/NOFExactN.lean`.

### Stage 8: the dual witness for `OR`

- **Files:** `ApproxDegree/Certificate.lean`, `RoundedNodes.lean`, `Chebyshev.lean`, `Upper.lean`,
  `Bridge.lean`, `OrWitness.lean` (APPROX's `Headline.lean`, split as in §2.7) and
  `Characters.lean`.
- **Discharges:** `OrDualWitness`.
- **Also proves:** the character form used by Stage 10.
- **Checks:** the witness's correlation at `m = 1`, and `chi` as a polynomial of degree `|T|`.

**As built.** `ApproxDegree/{Certificate,RoundedNodes,Chebyshev,Upper,Bridge}.lean` are APPROX's
files (commit `22c5777`) with the namespace renamed and only mechanical fixes: `p.coeff m`;
`ite_eq_left`/`ite_eq_right` for the deprecated `if_pos`/`if_neg`; one unused `simp` argument
dropped; the unused hypothesis of `tNode_lt` renamed `_hpos`; `Mathlib.Basic.Real.Basic` for the
deprecated `Mathlib.Data.Real.Basic`; and `Mathlib.Algebra.BigOperators.Field` for `sum_div`.
As separate modules, no `Finsupp.prod` rewrite or ambiguous `C` came up.
`ApproxDegree/WeakDuality.lean` is the non-definition part of `Cube.lean` (`Approximates`,
`no_approx_of_dualWitness`).
`ApproxDegree/OrWitness.lean` is `Headline.lean`, split:
- `dualWitness_OR_of_one_le` is the `D ≥ 1` branch, verbatim, returning the witness. It is the
  only declaration under `maxHeartbeats 1000000`, and it needs it.
- `orZeroPsi` and `orZeroDualWitness` give the `D = 0` witness.
- `exists_dualWitness_OR` combines the two cases.
- `approxDegree_OR_lower_explicit` is now derived from the witness by weak duality.

The character form is in `NOF/OrWitness.lean`, not `Characters.lean`:
- `orDualWitness : OrDualWitness`;
- `sum_mul_chi_eq_zero_of_dualWitness` and `sum_mul_sgn_or_of_dualWitness`;
- the helpers `OrWit.chiPoly` (`∏_{t ∈ T} (1 − 2 X_t)`), `OrWit.chi_eq_evalB`,
  `OrWit.totalDegree_chiPoly_le`, `OrWit.sum_psi_eq_zero` and `OrWit.sgn_or_eq`.

Checks: `CommunicationComplexityChecks/ApproxDegreePort.lean`.

### Stage 9: the pattern-tensor bound

- **Files:** `NOF/Walsh.lean` and `NOF/PatternTensor.lean`, following §2.8.
- **Content:** proves `patternTensorBound_of`, which takes `CubeBound` as a hypothesis.
- **Checks:** the Walsh expansion at `m = 2`, the even-multiplicity identity on a small multiset,
  and degeneracy at `p = 1`.

**As built.** `NOF/PatternTensor.lean` proves `patternTensorBound_of (hC : CubeBound) :
PatternTensorBound`, using `CubeBound` only as a hypothesis (it imports `NOF/CubeBound.lean` for
`Cube.expect_comp_eval` and `NOF/GIP.lean` for `GIP.expect_pi_prod`). `NOF/Walsh.lean` (helpers
in `CommunicationComplexity.NOF.Walsh`, no communication notions) has `Walsh.coeff`
(`v̂_T = 2^{−m} ∑_z v(z) chi_T(z)`), `sum_chi_mul_chi`, `expansion`, `abs_coeff_le`,
`coeff_eq_zero`, `sum_powerset_abs_coeff_le`, `sum_powerset_abs_coeff_eq_zero`, the odd-variable
identity `expect_prod_sg_eq_zero` (for a uniform `z : E → Bool` over any finite `E`, a product of
signs in which some entry occurs once averages to `0`; proved by flipping that entry,
`flipAt`), and `abs_expect_prod_le`: if copies `c : ι` of `v` read entries `(t, e c t)` of a
uniform table `z : Fin m → β → Bool` and `c ↦ e c t` is injective off `D`, then
`|𝔼_z ∏_c v(t ↦ z t (e c t))| ≤ (∑_{T ⊆ D} |v̂_T|)^{|ι|}`. Helpers of `PatternTensor.lean` are in
`CommunicationComplexity.NOF.Pattern`: `ptrs`, `degSet`, `corners` (`card_corners`: `2^p`),
`cornerPtrs`, `cornerPtrs_injective`, `abs_expect_corner_le`, `pow_sum_coeff_le`, `splitEquiv`,
`expect_ptrs`, `expect_subset_degSet_le`, `sum_card_gt_le`, `cornerAvg_le`
(`𝔼_{a,b} |𝔼_z ∏_U Q| ≤ 2^{−m 2^p} 2^{−d}`) and `le_rpow_of_pow_le`. Departures from §2.8:
- The even-multiplicity identity is replaced by the odd-variable identity: a term with some
  `T_U ⊄ D` contains a nondegenerate index, whose entry occurs once; the other terms are bounded
  using `|chi| = 1`, so the value `1` of the even case is never needed.
- The bound for fixed pointers is `(∑_{T ⊆ D} |v̂_T|)^{2^p}`, which is `0` for `|D| ≤ d` and at
  most `2^{|D| 2^p} 2^{−m 2^p}` otherwise.
- Degeneracy: `[|D| > d] 2^{|D| 2^p} ≤ ∑_{|S| > d} [S ⊆ D] (2^{2^p})^{|S|}` (the term `S = D`),
  and `Pr_b[S ⊆ D(a, b)] ≤ (p/M)^{|S|}` for each fixed `a` (union bound, then independence of the
  pointer columns of `b`); `Finset.sum_powerset_apply_card` groups the subsets by size.
- `C(m, g) ≤ (e m / g)^g` comes from `Nat.choose_le_pow_div` and `Real.pow_div_factorial_le_exp`,
  not from `Analysis/FactorialBounds.lean`; the tail is `geom_sum_Ico_le_of_lt_one`.
- Edge cases: `m = 0` is proved directly (orthogonality to `chi ∅` forces `v = 0`); for `m ≥ 1`,
  `M = 0` contradicts the parameter condition (this is the only use of `1 ≤ p`). The hypothesis
  `1 ≤ d` is not used.

Checks: `CommunicationComplexityChecks/NOFPattern.lean`.

### Stage 10: disjointness

- **File:** `NOF/Disjointness.lean`, following §2.9.
- **Content:** proves `nofDisj_lowerBound_of`, which takes the three pinned `Prop`s as hypotheses.
- **Checks:** the embedding on one input at `p = 1, m = 2, M = 2`, and padding.

**As built.** `NOF/Disjointness.lean` proves `nofDisj_lowerBound_of (hG :
NofGeneralizedDiscrepancy) (hW : OrDualWitness) (hP : PatternTensorBound) : NofDisjLowerBound`
with `c₀ = 1 / (5 · 10⁶)` and `C₀ = 4`, uniform in `k` and `n`, through
`Disj.nofDisj_lowerBound_explicit` (the bound with these constants); the helpers are in
`CommunicationComplexity.NOF.Disj`. The pattern form is `Disj.patternOR_lowerBound`
(`2/15 ≤ 2^c 2^{−D/2^p}` for `p ≥ 1`, `D = ⌊√m / 30⌋₊ ≥ 1`, `2 e p 2^{2^p} m ≤ D M`,
`ε ≤ 1/3`) and `Disj.patternOR_lowerBound_logb` (`D / 2^p − log₂ (15/2) ≤ c`). Uniformity of
`select` is `Disj.expect_comp_select` (for `M ≥ 1`, which the hypotheses force): resample the
table with `Cube.expect_update`, then `Disj.expect_comp_evalAt` splits each row at its selected
column with `Equiv.piSplitAt`. The witness is `Disj.liftPsi`, `Ψ w = 2^m v(select w) / |W|`; this
is the plan's `v(select w) / (|W| 𝔼|v ∘ select|)`, since `𝔼|v ∘ select| = 2^{−m}` when
`∑ |v| = 1`. The embedding is `Disj.reduction`, a `NOFProblem.Reduction` from `patternOR p m M`
to the complement of `(nofDisj (p + 1) n).relabel (finSuccEquiv p).symm` for `m M^p ≤ n`. Column
`(t, s)` is `Disj.colIdx` (`finProdFinEquiv`, `finFunctionFinEquiv`, then `Fin.castLE`, so the
padding is part of the same reduction rather than a separate one), and the rows `Disj.embedRow`
are `decide (∃ q, colIdx q = j ∧ …)`, so padding entries are `false` without inverting the
column map; `Disj.exists_allOnes_iff` is the all-ones-column property. **Departure (parameters,
step 4):** instead of `M = ⌈2 e p 2^{2^p} m / D⌉` and the largest `m`, with `p = k − 1`,
`A = 2 e p 2^{2^p}` (`Disj.coefA`), `B = 900 · 901^p · A^p` (`Disj.coefB`),
`X = (n / B)^{1/(p+2)}` and `j = ⌊X⌋₊`, the choice is `m = 900 j²` (so `D = j` exactly,
`Disj.floor_sqrt_nine_hundred`) and `M = ⌈900 A j⌉₊`; then `m M^p ≤ B j^{p+2} ≤ n` and
`c ≥ X / 2^p − 4` (`Disj.param_le`). When `j = 0` (in particular `n = 0`, where
`X = 0^{1/(p+2)} = 0`) the bound `X / 2^p − 4` is negative. `Disj.lower_le` uses
`B^{1/(p+2)} ≤ 900 · 901 · A`, `p 2^p 2^{2^p} ≤ 2^{2^k}` (`Disj.mul_two_pow_le`) and
`e < 3` (`Real.exp_one_lt_three`, from `Mathlib.Analysis.Complex.ExponentialBounds`). Checks:
`CommunicationComplexityChecks/NOFDisj.lean` (the embedded rows at `p = 1, m = 2, M = 2`, with a
selected and an unselected `1`, through the relabeling and the complement; padding at `n = 5`;
the degree `1` at `m = 900` and `0` at `m = 899`; the parameters at `k = 2, n = 2 · 10⁷`, where
`j ≥ 1`; `n = 0`; no protocol of cost `8` for `nofDisj 2 (10²⁷)` given the hypotheses; and
satisfiability, with only `PatternTensorBound` left open).

### Stage 11: integration

- **File:** `NOF/Main.lean`.
- **Content:**
  - discharge `GipLowerBound`, `PatternTensorBound` and `NofDisjLowerBound` without hypotheses;
  - `nofTargets`;
  - update the README and `docs/CONVENTIONS.md`, and add "As built" notes to this plan.

**As built.** `NOF/Main.lean` supplies the hypotheses of the three conditional stages:
`gipLowerBound := gip_lowerBound_of nofDiscrepancyMethod cubeBound`,
`patternTensorBound := patternTensorBound_of cubeBound` and
`nofDisjLowerBound := nofDisj_lowerBound_of nofGeneralizedDiscrepancy orDualWitness
patternTensorBound`. `nofTargets` is the conjunction of the thirteen targets, in the order of
`NOF/Interfaces.lean`. Corollaries: `nofDisj_lowerBound_explicit` (the explicit constants
`c₀ = 1/(5 · 10⁶)` and `C₀ = 4`, without hypotheses); `gip_deterministic_lowerBound`
(`n / 4^{k−1} ≤ c`, the error-`0` case); `gip_publicCoin_oneThird`
(`n / 4^{k−1} − log₂ 3 ≤ c`); and `gip_bounds`, Grolmusz's protocol next to the error-`1/3`
bound. Checks: `CommunicationComplexityChecks/NOFMain.lean` (the components of `nofTargets`; no
protocol of cost `1` for `gip 2 8` or of cost `3` for `gip 3 64`; no error-`1/3` protocol of cost
`2` for `gip 2 16`; both GIP bounds at `k = 3, n = 6`; no error-`1/3` protocol of cost `8` for
`nofDisj 2 (10²⁷)`, now without hypotheses; disjointness at `n = 0` and on the trivial protocol;
the pattern-tensor bound at `m = 0`).

## 5. Schedule and parallel tracks

```
Stage 1 ─┬─ Stage 2 (model) ─────────┬─ Stage 6 (Grolmusz) ────────┬─ Stage 11
         ├─ Stage 3 (cube bound) ────┤                             │
         ├─ Stage 4 (GIP, cond.) ────┼─ Stage 9 (pattern, cond.) ──┤
         ├─ Stage 5 (3-AP coloring) ─┼─ Stage 7 (Exact-N) ─────────┤
         └─ Stage 8 (port OR witness)┴─ Stage 10 (DISJ, cond.) ────┘
```

- **Wave 1** runs Stages 2, 3, 4, 5 and 8 in parallel, one worktree each. Stage 4 takes the pinned
  `NofDiscrepancyMethod` and `CubeBound` as hypotheses. Stage 8 depends on nothing.
- **Wave 2** runs Stages 6, 7, 9 and 10.
  - Stages 6 and 7 need Stage 2's combinators; Stage 7 also needs Stage 5.
  - Stage 9 uses `CubeBound`'s API from Stage 3.
  - Stage 10 needs Stage 2's reductions and relabeling, and takes the other pinned `Prop`s as
    hypotheses.
- **Stage 11** follows.
- The shared files are append-only: the umbrella imports, the checks imports, and the
  `.lean-loop` targets and brief.

## 6. Constants

| Quantity | Value |
| --- | --- |
| GIP discrepancy, uniform | `|cylBias|^{2^{k−1}} ≤ (1 − 2^{1−k})^n` |
| GIP, public coins | `(1 − 2ε)^{2^{k−1}} ≤ 2^{c·2^{k−1}} (1 − 2^{1−k})^n`; `c ≥ n / 4^{k−1} + log₂ (1 − 2ε)` |
| GIP, deterministic | `c ≥ n / 4^{k−1}` |
| Grolmusz | `(k − 1)(⌈n / (2^{k−1} − 1)⌉ + 1)`; `n + 1` at `k = 2` |
| equality | `2` bits for `k ≥ 3`; at least `n` for `k = 2` |
| `OR` dual witness | degree `⌊(1 − 2ε)/(10(1 − ε)) √m⌋₊`; at `ε = 2/5`, `⌊√m / 30⌋₊` with correlation `> 4/5` |
| pattern tensors | `|𝔼 1_C Q| ≤ 2^{−m} 2^{−d/2^p}` when `d M ≥ 2 e p 2^{2^p} m` |
| disjointness, pattern form | `c ≥ D / 2^p − log₂ (15/2)` at error `1/3` |
| disjointness | `c ≥ c₀ n^{1/(k+1)} / 2^{2^k} − C₀`, with `c₀ = 1/(5 · 10⁶)` and `C₀ = 4` (as built) |
| Exact-`N`, lower bound | no protocol of cost `c` once `N + 1 ≥ cornersTheoremBound (1 / (9 · 2^{c+1}))` |
| Exact-`N`, upper bound | `⌈log₂ K⌉ + 2` with `K ≤ 2 e^{4√(ln L)} (ln L + 1) + 1`, `L = 5N + 1`; then `35 √(log₂ N)` for `N ≥ 2` (as built) |

## 7. Validation and completion gates

- `lake build --wfail` passes with no warnings.
- Every target uses only `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry`, and no statement relies on `x / 0 = 0` or `logb 2 0`. The cube bound assumes every
  `X i` is nonempty.
- The pinned statements do not change.
- Each stage adds checks in `CommunicationComplexityChecks/NOF*.lean`. They cover `k = 1`,
  `k = 2`, `n = 0` and `N = 0` where they apply, and concrete protocol runs.
- Module boundaries:
  - Core modules never import `NOF`.
  - `NOF` imports the core, `Probability/`, `Combinatorics/`, `ApproxDegree/` and `Examples/`
    (for equality).
  - `ApproxDegree/` and Stage 5's file do not mention communication.
- The ported files keep the axiom profile they had in APPROX and add no `native_decide`.

## 8. Risks

- **Dependent-type plumbing.** Averages over `∀ i, X i`, `Function.update` and
  `Finset.piecewise` will be the main friction.
  - Mitigation: prove the averaging identity `𝔼 x, F x = 𝔼 x, 𝔼 z, F (update x j z)` and the
    product rule for independent coordinates once, in `NOF/CubeBound.lean`, and use only those.
- **The cube-bound induction.** The `mix_T` formulation keeps one ambient type. The step's
  renaming of `(z, z')` as `(a j, b j)` is the delicate part.
  - Mitigation: state it as its own lemma about averages that ignore `a j` and `b j`.
- **Pattern-tensor bookkeeping.** The parity of entry multiplicities across `2^p` corners, and
  the degenerate-index count.
  - Mitigation: phrase the parity fact once, for an arbitrary multiset of entries. Then the
    degeneracy argument reduces to "a nondegenerate index contributes distinct entries".
- **Port drift.** The trial compile shows mechanical breakage only. The risk is a slow proof under
  the newer Mathlib; the one timeout seen came from the concatenation's leaked `open`.
  - Mitigation: port file by file, as separate modules.
- **Blindness obligations in protocol constructions.**
  - Mitigation: a small `Blind` API (constants, composition, functions of the transcript so far,
    `Function.update` at other coordinates).
- **Grolmusz bookkeeping.** Blocks, the order of `Z_β`, and the XOR over blocks.
  - Mitigation: prove the per-block chain identity separately, and prove the global XOR exchange
    as a plain `Finset` parity lemma.
- **Real analysis in the parameter choices.** Disjointness's `m`, `M` and `n^{1/(k+1)}`, and
  Exact-`N`'s Behrend bound in natural logarithms.
  - Mitigation: generous constants, and pinning only `∃ c₀ C₀` and `∃ C`.
- **The corners theorem's coordinates.** It works in `ℕ × ℕ` within `range n`.
  - Mitigation: map `Fin (N + 1)` inputs to `ℕ` once, with `n = N + 1`.

## 9. Out of scope

- the number-in-hand model;
- nondeterministic and simultaneous NOF protocols;
- pointer jumping;
- the norm `µ` and its approximate versions (Theorems 8.3–8.4), beyond the discrepancy forms;
- Ford–Gál Hadamard tensors (Theorem 8.7);
- Beame–Huynh-Ngoc disjointness for more players;
- the separations of [LS09] §8.4.2;
- Grolmusz for general symmetric functions (Theorem 9.4);
- Håstad–Goldmann (Lemma 9.2), which would be a small addition if wanted;
- the rest of APPROX (sharp constants, rounding theory): only the dual witness is ported.
