# Randomized NOF disjointness: formalization plan

Prove Sherstov's lower bound: **every public-coin `k`-party number-on-the-forehead protocol for
disjointness on `n` bits with error `1/3` costs `Ω(√n / (k 2^k))` bits** ([She13] Theorem 1.1, in
the simplified form of [RY15] Theorem 2). The target quantifies its constants:
`c₀ √n / (k 2^k) − C₀ ≤ c` for every `k ≥ 2`, `n` and error `ε ≤ 1/3`. The library's current
randomized bound (`nofDisjLowerBound`, NOF_PLAN.md Stage 10) is
`n^{1/(k+1)} / (5 · 10⁶ · 2^{2^k}) − 4`.
For deterministic protocols the library already has `n / 4^{k+1}` (NOF_DISJ_DET_PLAN.md).

The proof has two parts.
1. **Sherstov's discrepancy bound** ([She13] Corollary 4.19, used by [RY15] as Theorem 6). Draw `m`
   independent blocks from the distribution `γ` of [RY15] Figure 2. Then every cylinder
   intersection has correlation at most `(c k² 4^k / ℓ)^{m/4}` with the parity of the number of
   disjoint blocks. [RY15] cite it without proof; [She13] §4.1–4.3 prove it in about 30 pages, by
   an induction on `k` (Lemma 4.15, with Claim 4.16) whose recurrence is solved by Lemma 4.17.
   This part is about three quarters of the work.
2. **The approximation argument** ([RY15] §2.2–3). Let `f(t)` be the probability that the protocol
   accepts given that `t` of the `m` blocks are disjoint. A zero-cost symmetrization ([RY15]
   Lemma 8) and part 1 show that `f` has tiny correlation with every parity ([RY15] Lemma 9). A new
   basis of polynomials ([RY15] Theorem 3) then gives a polynomial of degree `< c` that is
   `2^{−3c}`-close to `f` on `{0, …, m}`. Since `f` is within `1/3` of the indicator of `m`, such a
   polynomial has degree `Ω(√m)`. [RY15] use Markov's inequality there (Theorem 7); the library's
   dual witness for `OR` (`orDualWitness`) gives the same bound with a worse constant. With
   `ℓ = Θ(k² 4^k)` and `m ≈ n / ℓ`, `c = Ω(√m) = Ω(√n / (k 2^k))`.

Stage A also proves [She12]'s weaker `Ω((n / 4^k)^{1/4})` from tools the library already has (the
block discrepancy bound of NOF_DISJ_DET_PLAN.md and the dual witness for `OR`). It gives an
unconditional randomized improvement early, independent of part 1.

**Status: complete.** Every stage, including Stage A, ends with an **As built** paragraph in §4
naming its files, main declarations and departures. `NOF/DisjRand/Main.lean` (Stage 11) proves the
four targets of `NOF/DisjRand/Interfaces.lean` and the three of
`NOF/DisjRand/PartOneInterfaces.lean` without hypotheses (`disjRandTargets`,
`disjRandPartOneTargets`), using only `propext`, `Classical.choice` and `Quot.sound`.
- **Lower bound** (`nofDisjRandLowerBound`, explicitly `nofDisjRand_lowerBound_explicit`): for
  `k ≥ 2` and `ε ≤ 1/3`, a public-coin protocol of cost `c` for `nofDisj k n` has
  `√n / (2^{77} k 2^k) − 1 ≤ c`.
- **Discrepancy bound** (`gammaXorDiscBound`, explicitly `gammaXorDiscBound_explicit`): Sherstov's
  discrepancy bound holds with `c₀ = 40960001`.
- **Comparison with [LS09]** (`nofDisj_lowerBound_explicit`): the new bound is larger for every
  `k ≥ 2` once `n ≥ 2^{324}`, and for every `n` when `k ≥ 6` (`nofDisj_explicit_lt_rand`,
  `nofDisj_explicit_lt_rand_of_six_le`).
- **Comparison with Stage A's** `(n / 4^k)^{1/4} / 500 − 3`: the new bound is larger once
  `n ≥ 2^{308} k⁴ 4^k` (`nofDisjQuarter_explicit_lt_rand`).

The constants actually proved are in §6. The main departures from the papers:
- the per-block tail bound of Lemmas 4.10–4.11 is false for small `α² m`, so Theorem 4.12 splits
  into cases;
- Corollary 4.19 handles odd `t` by monotonicity in `t`;
- the three steps of Claim 4.16 that the paper leaves implicit are written out;
- [RY15]'s block length is too small (§1.3).

**Sources.**
- [She13] A. Sherstov, *Communication lower bounds using directional derivatives*, STOC 2013;
  J. ACM 61(6), 2014; ECCC TR13-005 (`~/TEX/FAMOUS/papers/dl-she13/she13.pdf`). Uses §2 (the DISJ
  convention, cylinder intersections, Fact 2.1 on the Hellinger distance) and §4.1–4.3 up to
  Corollary 4.19. §3 (directional derivatives), Definition 4.1 and Theorems 4.2 and 4.20 are not
  needed.
- [RY15] A. Rao and A. Yehudayoff, *Simplified lower bounds on the multiparty communication
  complexity of disjointness*, CCC 2015; ECCC TR14-060 rev. 1
  (`~/TEX/FAMOUS/papers/rao-yehudayoff-disj.pdf`). Uses Figure 2 (`γ`), Theorem 6 (statement),
  Lemmas 8–9, Theorem 3 with Lemmas 10–11, and the proof of Theorem 2.
- [She12] A. Sherstov, *The multiparty communication complexity of set disjointness*, STOC 2012:
  only for Stage A (`Ω((n / 4^k)^{1/4})`).
- The library: `NOF/Basic.lean` (`IsCylIntersection`, `cylMass`, `HasNOFPublicCoinProtocol`),
  `NOF/Randomized.lean` (`abs_sum_mul_sgn_run_le`), `NOF/Protocol.lean` (`NOFProtocol.comap`,
  relabeling), `ApproxDegree/` (`DualWitness`, `no_approx_of_dualWitness`, `orDualWitness`), and
  `NOF/DisjDet/` (the block layout and the Cauchy–Schwarz induction as templates).

**Scope.** The randomized bound for disjointness. Quantum protocols, the XOR lemma, direct
product theorems and the nondeterministic and Merlin–Arthur bounds of [She13] are out of scope
(§9).

## 1. Target statements

### 1.1 The distribution `γ` and the block game

- **Columns and histograms.** A `k`-row Boolean matrix with `ℓ` columns is a player-major input
  `x : Fin k → Fin ℓ → Bool`; its column at `u` is `fun p => x p u : Col k`, where
  `Col k := Fin k → Bool`. Its *histogram* counts each column value.
- **`γ`** ([RY15] Figure 2, equal to [She13]'s `π_{k,t}`). Let `ℓ = 2^{k−1} + t (2^k − 1)`. With
  probability `1/2` each, `γ` is a uniformly random arrangement of the column multiset
  `T_k ⊎ H'_{k,t}` or `F_k ⊎ H'_{k,t}`. Here `T_k` is the set of columns `v` with `|v| ≡ k (mod 2)`
  (it contains `1^k`), `F_k` its complement, and `H'_{k,t}` is `t` copies of every column except
  `1^k`. So a sample is non-disjoint (has an all-ones column) exactly in the `T_k` case.
- **The block game.** `m` blocks of `ℓ` columns: inputs `Fin k → Fin m × Fin ℓ → Bool`, with
  `block x i : Fin k → Fin ℓ → Bool`. The weight is `∏ᵢ γ(block x i)`, and the sign is
  `∏ᵢ disjSign (block x i)`, where `disjSign y = 1` if `y` has an all-ones column and `−1`
  otherwise ([She13]'s DISJ, equal to `(−1)^{Disjoint}`).

```lean
namespace CommunicationComplexity.NOF.DisjRand

abbrev Col (k : ℕ) := Fin k → Bool

/-- [RY15]'s block length `ℓ = 2^{k−1} + t (2^k − 1)`. -/
def gammaLen (k t : ℕ) : ℕ := 2 ^ (k - 1) + t * (2 ^ k - 1)

/-- The column histogram of a `k × ℓ` matrix. -/
def hist (x : Fin k → Fin ℓ → Bool) (v : Col k) : ℕ :=
  (univ.filter fun u => (fun p => x p u) = v).card

/-- The histogram of `γ` given `b` (`true`: not disjoint, the class `T_k`). -/
def gammaHist (k t : ℕ) (b : Bool) (v : Col k) : ℕ :=
  (if (decide ((univ.filter (v · = true)).card % 2 = k % 2) = b) then 1 else 0) +
    (if v = fun _ => true then 0 else t)

/-- `γ`: a fair bit `b`, then a uniform arrangement of `gammaHist k t b`. -/
noncomputable def gamma (k t : ℕ) (x : Fin k → Fin (gammaLen k t) → Bool) : ℝ :=
  ∑ b : Bool, if hist x = gammaHist k t b then
    1 / (2 * ((univ.filter fun x' => hist x' = gammaHist k t b).card : ℝ)) else 0

def block (x : Fin k → Fin m × Fin ℓ → Bool) (i : Fin m) : Fin k → Fin ℓ → Bool :=
  fun p u => x p (i, u)

def disjSign (y : Fin k → Fin ℓ → Bool) : ℝ := if ∃ u, ∀ p, y p u = true then 1 else -1
```

(The exact spelling is fixed in Stage 1. The denominators are positive; Stage 1's checks show
`Σ γ = 1` and the balance of `disjSign`.)

### 1.2 The targets

| Target | Statement | Source |
| --- | --- | --- |
| `GammaXorDiscBound` | `∃ c₀ > 0`: for `k ≥ 2`, every `t, m` and every cylinder intersection `C` of the block game, `(Σₓ 1_C(x) ∏ᵢ γ(xᵢ) ∏ᵢ disjSign(xᵢ))⁴ ≤ (c₀ k² 4^k / ℓ)^m` | [She13] Cor 4.19; [RY15] Thm 6 |
| `ParityApprox` | if `f` has small correlation with every parity of `j ≥ d` bits (scaled by `m / J`), then a polynomial of degree `< d` is `δ`-close to `f` on `{0, …, m}` | [RY15] Thm 3 |
| `NofDisjRandLowerBound` | `∃ c₀ > 0, C₀`: for `k ≥ 2` and `ε ≤ 1/3`, a public-coin protocol of cost `c` for `nofDisj k n` has `c₀ √n / (k 2^k) − C₀ ≤ c` | [She13] Thm 1.1; [RY15] Thm 2 |
| `NofDisjQuarterLowerBound` | the same with `c₀ (n / 4^k)^{1/4} − C₀ ≤ c` (Stage A) | [She12] |

```lean
def GammaXorDiscBound : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ k t m : ℕ, 2 ≤ k →
    ∀ C : Set (Fin k → Fin m × Fin (DisjRand.gammaLen k t) → Bool), IsCylIntersection C →
      (∑ x, C.indicator (fun x => (∏ i, DisjRand.gamma k t (DisjRand.block x i)) *
          ∏ i, DisjRand.disjSign (DisjRand.block x i)) x) ^ 4 ≤
        (c₀ * k ^ 2 * 4 ^ k / DisjRand.gammaLen k t) ^ m

/-- The smallest power of two that is at least `j`. -/
def pow2Ceil (j : ℕ) : ℕ := 2 ^ Nat.clog 2 j

/-- `𝔼_{Y ∈ {0,1}^j} f(|Y| m / J) (−1)^{|Y|}` with `J = pow2Ceil j`. -/
noncomputable def parityCorr (m j : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ y : Fin j → Bool, f ((m / pow2Ceil j) * (univ.filter (y · = true)).card) *
    (-1) ^ (univ.filter (y · = true)).card) / 2 ^ j

def ParityApprox : Prop :=
  ∀ (μ d : ℕ) (f : ℕ → ℝ) (δ : ℝ), 0 < d → 0 ≤ δ →
    (∀ j, d ≤ j → j ≤ 2 ^ μ → |DisjRand.parityCorr (2 ^ μ) j f| ≤ δ / 2 ^ (12 * DisjRand.pow2Ceil j)) →
      ∃ g : Polynomial ℝ, g.natDegree < d ∧
        ∀ t : ℕ, t ≤ 2 ^ μ → |g.eval (t : ℝ) - f t| ≤ δ

def NofDisjRandLowerBound : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₀ : ℝ, ∀ (k n : ℕ) (ε : ℝ) (c : ℕ), 2 ≤ k → ε ≤ 1 / 3 →
    HasNOFPublicCoinProtocol (nofDisj k n) ε c → c₀ * Real.sqrt n / (k * 2 ^ k) - C₀ ≤ c

def NofDisjQuarterLowerBound : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₀ : ℝ, ∀ (k n : ℕ) (ε : ℝ) (c : ℕ), 2 ≤ k → ε ≤ 1 / 3 →
    HasNOFPublicCoinProtocol (nofDisj k n) ε c → c₀ * ((n : ℝ) / 4 ^ k) ^ (1 / 4 : ℝ) - C₀ ≤ c
```

Every target gets a `*_iff` restatement by `Iff.rfl`, and `disjRandTargets` collects the four at
the end. Stage 5 adds the pinned interfaces internal to part 1 (§4).

### 1.3 Design decisions

- **Pin the interface between the parts.** `GammaXorDiscBound` is the only fact part 2 needs from
  part 1. Part 2 proves `nofDisjRand_lowerBound_of (h₁ : GammaXorDiscBound) (h₂ : ParityApprox)`
  early. Part 1 is long and carries most of the risk; if it stalls, the library still gains the
  conditional theorem and `ParityApprox`.
- **Fourth powers, no real exponents.** [RY15] Theorem 6 bounds `|E|` by `(·)^{m/4}`; the target
  states `E⁴ ≤ (·)^m`. [RY15] Theorem 3's `2^{−12J}` becomes a division by `2^{12J}`.
- **Integer points.** [RY15] Theorem 3 approximates on the interval `[0, m]`. The argument only
  evaluates at integers, so `ParityApprox` takes `f : ℕ → ℝ` and approximates on `{0, …, m}`. The
  basis polynomials `b_i` are still evaluated at rational points `t I / m` inside the proof.
- **Theorem 7 from the dual witness.** [RY15] Theorem 7 needs Markov's inequality for polynomial
  derivatives. Instead: if `g` has degree `≤ D`, `|g(t)| ≤ ε'` for `t < m` and `|1 − g(m)| ≤ ε'`,
  then `p(x) = 1 − g(m − |x|)` approximates `OR_m` within `ε'`. So `orDualWitness` and
  `no_approx_of_dualWitness` give `D > ⌊(1 − 2ε') / (10 (1 − ε')) √m⌋`. Here `ε' = 1/3 + 2^{−3c}`,
  and the constant drops from `1/√3` to about `1/65`.
- **Column histograms for part 1.** [She13]'s distributions are uniform column permutations of
  fixed column multisets, and its key quantity `Γ` re-permutes every matrix it feeds to the
  cylinder intersection. So `Γ` depends on its inputs only through their column histograms.
  Part 1 defines `μ_{k,m}`, `λ_{k,m}` and `ν^i` as finite distributions over histograms. It applies
  the uniform arrangement only when it evaluates a cylinder intersection. Then [She13]'s
  "by inspection" identities (Propositions 4.3–4.5) become equalities of multisets.
- **Lists of matrices as one matrix.** [She13] feeds a list of matrices of different widths to a
  cylinder intersection. Part 1 encodes a list as one player-major input over a sigma-type column
  index, so the library's `IsCylIntersection` applies unchanged, and widths live in the index type.
- **One simulation lemma.** [She13] Definition 4.13 lists nine operations "derivable with no
  communication" and checks each in Proposition 4.14. Every one of them is *row-local*: for fixed
  internal randomness, row `p` of the output depends only on row `p` of the input. One lemma
  covers them all: precomposing a cylinder intersection with a row-local map gives a cylinder
  intersection (an instance of `NOFProtocol.comap`-style blindness).
- **Finite sums, explicit witnesses, existential targets.** Every expectation is a weighted finite
  sum; there is no measure theory. The proof produces explicit constants (§6), but the targets
  quantify them existentially, as `NofDisjLowerBound` does.
- **[RY15]'s block length is too small.** [RY15] set `ℓ = 2^{64} c₀ k² 4^k`, so that Lemma 9 gives
  `2^{c − 16j}`. Theorem 3 needs `2^{c − 16j} ≤ 2^{−12J − 3c}` for `j ≥ c`, and `J` can be
  `2j − 1`, so this fails. `ℓ ≥ 2^{112} c₀ k² 4^k` gives `2^{c − 28j}`, and
  `28j ≥ 12(2j − 1) + 4c` for `j ≥ c`. Only the constant changes.

## 2. Mathematical route

### 2.1 `γ` and [She13]'s `π_{k,t}`

[She13] §4.3 defines `π_{k,m}` as `[M H'_{k,m}]^↻`, with `M ∈ {T_k, F_k}` uniform and `↻` a
uniform column permutation. With [RY15]'s `t` for [She13]'s `m`, this is `γ`: a uniform bijection
`σ : A(b) ∪ W → [ℓ]` is a uniform arrangement of the column multiset `A(b) ⊎ W`, and `A(b)` is `T_k`
or `F_k`. [She13]'s `n` (the number of instances) is [RY15]'s `m`, and [She13]'s `M` is `ℓ`.
[RY15] Theorem 6 follows from [She13] Corollary 4.19 in three steps:
- a protocol of cost `c` splits into at most `2^c` cylinder intersections; this step is in part 2
  here (`abs_sum_mul_sgn_run_le`), since `GammaXorDiscBound` is stated for cylinder intersections;
- for `t ≥ 1`, `k² 2^k / t ≤ (3/2) k² 4^k / ℓ`;
- for `t = 0` the bound is trivial once `c₀ ≥ 1/8`.

### 2.2 Part 1: [She13] §4.1–4.3

Notation: [She13]'s `m` is `t` above; `m' = ⌈(1 − α) m / 2⌉`.

1. **Distributions** (pp. 33–38).
   - `μ_{k,m}`: `M ∈ {T_k, F_k}` uniform, then `(A, B) = ([M H'_{k,2m}]^↻, [M H_{k,m}]^↻)`.
     The first marginal is `π_{k,2m}`.
   - `λ_{k,m}`: `μ_{k,m}` with the last row duplicated: two conditionally independent completions of
     the top `k − 1` rows. This is the distribution produced by Cauchy–Schwarz over player `k`.
   - `ν^0_{k,m}`, `ν^1_{k,m}`: "no-information" approximations of `λ` (Algorithms 3–4), and their
     components `ν^i_{k,P_1,…,P_8}` (Definition 4.6).
   - Good pairs and `𝒢^i_{k,m,α}`, with the characterization of Proposition 4.7.
   - Propositions 4.3–4.5: algorithmic descriptions (on histograms: per block of top rows `z`, the
     bottom-row pattern counts are independent hypergeometric variables).
2. **Statistics** (pp. 38–44).
   - Lemma 4.8: `H(α_{m,j}, β_m) ≤ 1.5 / √m` for hypergeometric laws. Prove it through the closed
     form of `χ²(α‖β)` (the ratio `α/β` is a cubic), which is a polynomial inequality in `m`.
   - Lemma 4.9: `‖λ_{k,m} − ν^i_{k,m}‖₁ ≤ √(27 · 2^k / m)` (as built; first estimated as
     `5 √(2^k / m)`), through Fact 2.1 (Hellinger tensorizes;
     `‖·‖₁ ≤ 2√2 H`).
   - Lemmas 4.10–4.11: `λ` and `ν` put mass at most `2^{−c α² m + k}` on bad pairs. These need an
     elementary Chernoff bound for binomial sums (`Σ_{i ≤ s} C(n, i) ≤ x^{−s} (1 + x)^n`) and a
     hypergeometric-to-binomial domination. Exponential tails are essential: Chebyshev would
     destroy the recurrence.
   - Theorem 4.12: `λ = λ₁ + λ₂ + λ₃` with `λ₁` a conical combination of good `ν`'s (`‖λ₁‖₁ ≤ 1`),
     `λ₂` small and supported on good pairs, `λ₃` exponentially small.
3. **The quantity `Γ`** (pp. 46–47). `Γ(k, m, d, ℓ_1, …, ℓ_n)` is the largest correlation of a
   cylinder intersection with `∏ DISJ(A_{t,z})`, over `μ_{k,m}` samples `(A_{t,z}, B_{t,z})` indexed
   by `t ≤ n` and `z ∈ Z_t ⊆ {0,1}^d` with `|Z_t| = ℓ_t`. The list fed to the cylinder intersection
   holds the `A_{t,z}`, the concatenations `[B_{t,z} B_{t,z'}]` for hypercube neighbours
   `z, z'`, and the matrices `[B̄_{t,z} B_{t,z'}]` (the first row of `B_{t,z}` complemented), each
   re-permuted. `Γ(k, m, 0, 1, …, 1)` is the left side of Corollary 4.19 at `π_{k,2m}` (4.30).
4. **The induction** (Lemma 4.15 with Claim 4.16, pp. 47–56). For `k ≥ 2`:

   `Γ(k, m, d, ℓ)² ≤ Σ_{i,j} ∏_t C(ℓ_t, i_t) C(ℓ_t − i_t, j_t) p^{i_t} q^{j_t}`
   `· max_{ℓ'} Γ(k − 1, m', d + 1, ℓ')`,

   over `ℓ'_t ≥ 2 max{0, ℓ_t − i_t − (d + 1) j_t}`, with `p = √(2^k/(cm)) + 2^k 2^{−cα²m}` and
   `q = 2^k 2^{−cα²m}`. `Γ(1, ·) = 0` unless every `ℓ_t = 0`.
   - Condition on the top `k − 1` rows, drop player `k`'s factor, and square (Cauchy–Schwarz). The
     samples become `λ_{k,m}`, and the product of two cylinder intersections with rows `k, k + 1`
     fixed is a `(k − 1)`-dimensional one.
   - Decompose each `λ` by Theorem 4.12, with `i = PARITY(z)`, and expand multilinearly over the
     maps `ι_t : Z_t → {1, 2, 3}`.
   - Claim 4.16, the core. Keep the good vertices `Y_t` with no bad neighbour. Split every matrix
     by its last two rows (Step I). Read off the laws of the blocks from the table on p. 54
     (Step II). Show the result is derivable without communication from `μ_{k−1,m'}` samples
     indexed by `Y_t × {0,1} ⊆ {0,1}^{d+1}` (Step III). Hypercube neighbours have opposite parity,
     so neighbouring `ν`'s alternate between `ν^0` and `ν^1`, and the `B` blocks glue correctly.
5. **The recurrence** (Lemma 4.17, pp. 56–57). Any `A ∈ [0, 1]` satisfying that recurrence obeys
   `A(k, d, ℓ) ≤ (Σ_{i ≤ k} p_i + 8 Σ_{i ≤ k} q_i^{1/(d+k−i+1)})^{(Σℓ)/2}`. Pure real inequalities;
   independent of everything else.
6. **Conclusion** (Theorem 4.18, Corollary 4.19, pp. 58–59). `Γ` is non-increasing in `m`. Choose
   `m_k = ⌈2^k m / ∏_{i ≤ k}(1 − (3/4)^i)⌉` and `α_k = (3/4)^k`. Then Lemma 4.17 gives
   `Γ(k, m, d, ℓ) ≤ (C√(k² 2^k/m) + C e^{−m/(C 2^k (d+k))})^{(Σℓ)/2}`, and at `d = 0`,
   Corollary 4.19: `(c k² 2^k / m)^{n/4}`.

Issues in [She13] that the formalization must handle (none affects the theorem): Theorem 4.12
omits a case split when `α² m` is small; Lemma 4.10's intermediate `2^{−Ω(α²m)}` is false for tiny
`α` (the final `+k` saves it); Lemma 4.17's inner claim fails literally at `ℓ = 0`; small `m` is
handled trivially but never stated; (4.16) drops the bars; pp. 33 and 46 disagree on which of
`T_k`, `F_k` is "true"; Claim 4.16's `γ` must also maximize over the choice of good `ν`'s; Step I
needs, but never states, that the bottom-row histograms are deterministic.

### 2.3 Part 2: [RY15] §2.2–3

1. **Symmetry of `γ`.** Given its bit `b`, `γ` is a uniform arrangement of `gammaHist k t b`. So for
   a fixed sample `F` with bit `b` and a uniform permutation `ρ` of `[ℓ]`, `ρ(F)` has law `γ | b`.
2. **Symmetrization** ([RY15] Lemma 8). Let `m` be a power of two, `j ≤ m`, and `J = pow2Ceil j`.
   From `F_1, …, F_j`, public coins add `J − j` samples of `γ | disjoint = 0`, repeat each of the
   `J` samples `m / J` times, permute the `m` positions by a uniform `η`, and re-randomize each by a
   uniform `ρ_i`. The result has the law of `γ^m` conditioned on
   `Σ Disjoint = (m/J) Σ_{i ≤ j} Disjoint(F_i)`. Under `γ^m` the disjointness bits are independent
   and uniform, so conditioned on their sum the bit vector is uniform among vectors with that sum,
   and given the bits the samples are independent `γ | b`. All of this is finite counting. Each
   player's part of the new input depends only on that player's part of the old one, so running a
   protocol on it is a protocol of the same cost on the `j` blocks (`NOFProtocol.comap`).
3. **Correlation with parity** ([RY15] Lemma 9). Let `f(t)` be the acceptance probability given
   `t` disjoint blocks. Then `|parityCorr m j f|⁴ ≤ 2^{4c} (c₀ k² 4^k / ℓ)^j` for `1 ≤ j ≤ m`,
   by 2, `GammaXorDiscBound` on `j` blocks, and the split of each deterministic protocol into at
   most `2^c` cylinder intersections.
4. **Approximation** ([RY15] Theorem 3, Lemmas 10–11). With `I = pow2Ceil i`,
   `b_i(x) = 2^i C(xI/m, i)` (a polynomial of degree `i` in `x`).
   - Lemma 10: `|b_i(x)| ≤ 8^i` on `[0, m]`.
   - Lemma 11: `parityCorr m j b_i` is `0` for `i < j`, `(−1)^i` for `i = j` (so `|·| = 1`;
     [RY15] write `1`), `0` for `j < i ≤ J` (roots at `r m / I`), and at most `8^i` for `i > J`.
   - Write `f = Σ a_i b_i` on `{0, …, m}` (Lagrange interpolation, then the degree-triangular
     basis), let `g = Σ_{i<d} a_i b_i`, and bound the `|a_i|` by a downward induction over
     dyadic blocks.
5. **Degree bound** (replaces [RY15] Theorem 7; §1.3).
6. **Assembly.** Take `t = ⌈2^{112} c₀ k² 4^k / (2^k − 1)⌉`, so `ℓ = Θ(k² 4^k)`, and let `m` be the
   largest power of two with `m ℓ ≤ n`. Embed the block game in `nofDisj k n` with padding columns
   `false`, as in NOF_DISJ_DET_PLAN.md Stage 5. A protocol with error `≤ 1/3` gives `|f(t)| ≤ 1/3`
   for `t < m` and `|1 − f(m)| ≤ 1/3`. Theorem 3 with `d = c` and `δ = 2^{−3c}` gives `g` of degree
   `< c`, and 5 gives `c > √m / 65 − 1`. Since `m ≥ n / (2ℓ)`, this is `Ω(√n / (k 2^k))`. The cases
   `c = 0`, `m < 1` and `c > m` are absorbed into `C₀`.

## 3. Existing foundations to reuse

- `IsCylIntersection`, `cylMass`, `sgn`, `HasNOFPublicCoinProtocol` (`NOF/Basic.lean`); `nofDisj`
  (`NOF/Interfaces.lean`).
- `abs_sum_mul_sgn_run_le`, `NOFProtocol.exists_cylinder_partition` (`NOF/Randomized.lean`,
  `NOF/Cylinder.lean`): a protocol of depth `c` against cylinder-intersection bounds.
- `NOFProtocol.comap` with `run_comap`, `depth_comap` (`NOF/Protocol.lean`): protocols on
  transformed inputs, for the symmetrization.
- `ApproxDegree.DualWitness`, `no_approx_of_dualWitness`, `orDualWitness`, `ORf`, `evalB`
  (`ApproxDegree/`, `NOF/OrWitness.lean`).
- The block layout of `NOF/DisjDet/LowerBound.lean` (`block`, padding, relabeling) and the
  Cauchy–Schwarz induction of `NOF/DisjDet/Discrepancy.lean` (removing one player, pulling a
  cylinder intersection back).
- Mathlib: `Lagrange.interpolate`, `Polynomial`, `descPochhammer`/`Ring.choose`, `Nat.clog`,
  `Finset.sum_mul_sq_le_sq_mul_sq`, `Real.sqrt`, `Real.exp`, `Nat.add_choose_eq` (Vandermonde),
  `Equiv.Perm` and `Fintype.card_perm`.

## 4. Stages

### Stage 1: plan, definitions and target statements

- **Files:** `NOF/DisjRand/Interfaces.lean`: `Col`, `gammaLen`, `hist`, `gammaHist`, `gamma`,
  `block`, `disjSign`, `pow2Ceil`, `parityCorr`, each with an unfolding theorem; the three targets
  with their `*_iff`.
- **Checks** (`CommunicationComplexityChecks/DisjRandInterfaces.lean`):
  - `gammaLen 2 1 = 5`, `gammaLen 3 1 = 11`; `gammaHist` sums to `gammaLen`; `T_k` contains `1^k`;
  - `Σ γ = 1` and `Σ γ · disjSign = 0` at `k = 2`, `t ∈ {0, 1}` (exact counts);
  - `γ` is supported on matrices with an all-ones column exactly when `b = true`;
  - `pow2Ceil` at `1, 2, 3, 4, 5`; `parityCorr` of a constant is `0` for `j ≥ 1`;
  - `ParityApprox` is not vacuous: at `μ = 0` and `d = 1`, the constant polynomial works; the
    hypothesis fails for `f(t) = (−1)^t` at `d = 1` (correlation `1`);
  - `NofDisjRandLowerBound`'s hypotheses are satisfiable (the trivial protocol at error `0`).
- Add the targets to `.lean-loop/config.toml` and a section to the brief.

**As built.** `NOF/DisjRand/Interfaces.lean` defines, in namespace `DisjRand`, `Col`, `gammaLen`,
`hist`, `gammaHist`, `gamma`, `block`, `disjSign`, `pow2Ceil` and `parityCorr`, each with an
unfolding theorem (`*_def`), and states `GammaXorDiscBound`, `ParityApprox`,
`NofDisjRandLowerBound` and `NofDisjQuarterLowerBound` in `CommunicationComplexity.NOF`, each with
its `*_iff`. `gamma` normalizes each class by its own number of arrangements: at `k = 2, t = 1`
the class with an all-ones column has `60` arrangements and the other `30` (`H'_{k,t}` is not
invariant under complementing the first row, so the counts differ). Departure: Stage A's target
`NofDisjQuarterLowerBound` is pinned here, since Stage A runs in wave 1. Checks
(`CommunicationComplexityChecks/DisjRandInterfaces.lean`): the block lengths; `gammaHist` has
`gammaLen k t` columns at `k ∈ {2, 3}`, and contains the all-ones column exactly for `b = true`;
`Σ γ = 1` whenever both classes have an arrangement, with the counts `2, 2` and `60, 30` at
`k = 2` by `decide`; on the class of `b`, `disjSign` is `1` exactly when `b = true`, so
`Σ γ · disjSign = 0`; `pow2Ceil` at small arguments; `parityCorr m 1 f = (f 0 − f m) / 2`; at
`m = 1, d = 1` the hypothesis of `ParityApprox` holds for constants (with the constant polynomial
as `g`) and fails for `(−1)^t` when `δ < 2^{12}`; `GammaXorDiscBound` at `m = 0`; and the trivial
protocol of cost `17` for `nofDisj 2 16` as a public-coin protocol with error `0`.

### Stage 2: [RY15] Theorem 3

- **File:** `NOF/DisjRand/ParityApprox.lean`. Proves `parityApprox : ParityApprox` (§2.3.4).
  Independent of everything else.
- **Content:** the basis `b_i` as real polynomials (degree `i`, leading coefficient nonzero);
  Lemma 10 on `[0, m]`; Lemma 11 (the `i < j` case is "a polynomial of degree `< j` in `|y|` has
  zero correlation with the parity of `j` bits", by finite differences); the expansion of a
  function on `{0, …, m}` in the `b_i`; the dyadic induction (6) and the final estimate.
- **Checks:** `b_i` at small `m`; Lemma 11 at `m = 4`, all `i, j ≤ 4`; Theorem 3 on a concrete `f`
  where `g` can be computed.

**As built.** `NOF/DisjRand/ParityApprox.lean` proves `parityApprox : ParityApprox`; helpers are
in `DisjRand.PA`. `parityCorr_eq_sum` puts `parityCorr` in binomial form; it reads `h` only on
`{0, …, m}` (`parityCorr_congr`), is linear (`parityCorr_sum`), and vanishes on polynomials of
degree `< j` (`parityCorr_eval_eq_zero`, from Mathlib's `fwdDiff_iter_eq_zero_of_degree_lt`). The
basis is `basis m i = C (2^i / (i! q^i)) * ∏_{s<i} (X − C (s q))` with `q = scale m i = m / I`;
`basis_natDegree`, `basis_coeff_ne_zero`, and `basis_eval_mul` (`b_i(q r) = 2^i binom(r, i)`).
Lemma 10 is `abs_basis_eval_le`; Lemma 11 is `corr_basis_of_lt`, `corr_basis_self` (`(−1)^j`),
`corr_basis_of_lt_of_le` and `abs_corr_basis_le`; the expansion is `exists_expansion` (Lagrange
interpolation, then `exists_expansion_poly`); (5) is `abs_coeff_le` and `coeff_bound`; (6) is
`block_bound`; the final estimate is `final_bound`. Departures: Lemma 10 is proved only at the
integers `0, …, m` (all the proof uses), by comparing `|∏_{s<i} (y − s)|` with factorials rather
than by [RY15]'s symmetry argument; the dyadic induction bounds the tails
`Σ_{2^k < i ≤ m} 8^i |a_i| ≤ δ / 8^{4·2^k}` by downward induction on `k` (`tail_bound`), and (6)
and the final estimate follow from it, instead of [RY15]'s induction on `j`; the `8^i` case of
Lemma 11 is stated for every `i ≤ m`. Checks
(`CommunicationComplexityChecks/DisjRandParityApprox.lean`): the values of `b_i` at `m = 4` for
`i, t ≤ 4`, `natDegree b_i = i`, a leading coefficient and `b_i(q r)`; the full table of
`parityCorr 4 j b_i` (`1 ≤ j ≤ 4`, `i ≤ 4`) by direct computation, and the four cases of Lemma 11
at entries of it; Lemma 10 at `m = 8, i = 3`; `parityApprox` for `f t = t` at `m = 4`, `d = 2`,
`δ = 0` (the hypothesis holds and `g` interpolates exactly), the failure of its hypothesis at
`d = 1`, and the case `d > m`.

### Stage 3: symmetrization

- **File:** `NOF/DisjRand/Symmetrize.lean` (§2.3.1–3).
- **Content:** `γ | b` is a uniform arrangement; `ρ(F) ∼ γ | b`; conditioning `γ^m` on the number
  of disjoint blocks; the acceptance function `f` of a public-coin protocol on the block game; the
  public-coin protocol `τ` on `j` blocks, built with `comap`, and Lemma 8 as an identity of finite
  averages; Lemma 9 from `GammaXorDiscBound`.
- **Checks:** `ρ(F) ∼ γ | b` counted at `k = 2`, `t = 1`; the conditioning identity at `m = 2`;
  Lemma 9 at `j = m = 1` against a direct computation.

**As built.** `NOF/DisjRand/Symmetrize.lean` defines `numDisj`, `acceptProb` and `acceptGiven`
(each with `*_def`) and proves `acceptGiven_mem_Icc` and `parityCorr_acceptGiven_pow_four_le`
([RY15] Lemma 9); helpers are in `DisjRand.Sym`. `NOF/DisjRand/SymCount.lean` does the counting:
`card_perm_comp_mul_card` (`#{σ | f ∘ σ = g} · #(class of f) = |α|!` on the class, by
`Equiv.ofFiberEquiv` and cosets of the stabilizer), `sum_colPerm_class` (re-randomizing a block of a
class gives `γ` conditioned on its bit), `nArr_pos` (both classes are nonempty for `k ≥ 1`, through
`sum_gammaHist` and `card_parity_class`), `sum_gamma_isDisj` (the bit is a fair coin) and
`card_boolVec_eq_choose`. In `Symmetrize.lean`: `sum_numDisj_eq`
(`Σ_{numDisj = s} γ^m = C(m, s) / 2^m`), `sum_gamma_mul_dvec`, `sum_scramble_eq` (the law of the
scrambled input is `γ^m | numDisj = s`), `sum_seed_acceptProb` and `sum_seed_acceptProb_lift`
(Lemma 8 as an identity of finite averages over `Seed m ℓ = Perm (Fin m) × (Fin m → Perm (Fin ℓ))`),
`liftProtocol` (`τ` by `comap`, same depth) and `abs_sum_mul_accept_le`. Departures: the `J − j`
extra blocks of Figure 3 are one fixed block of the class `b = true` (each copy is re-randomized,
so the law is unchanged); the repetition pattern is any `φ : Fin m → Option (Fin j)` hitting each
block `m / J` times (`exists_rep`); Lemma 9 is proved without `1 ≤ j`
(`Sym.parityCorr_acceptGiven_pow_four_le_of`), and the pinned statement only wraps it. Checks
(`CommunicationComplexityChecks/DisjRandSymmetrize.lean`): `numDisj` on concrete inputs; the class
counts; re-randomization counted at `k = 2`, `t ∈ {0, 1}` (`1` and `4 = 5!/30` permutations); the
conditioning identity at `k = 2`, `t = 0`, `m ≤ 2` and for `s > m`; `|Seed|`; the trivial protocol
(`acceptGiven = 1`, `parityCorr = 0` for `j ≥ 1`); `hdisc` with `B = 1` for all `k ≥ 1`, so Lemma 9
applies, instantiated at `j = m = 1` (against `parityCorr 1 1 f = (f 0 − f 1)/2`), `j = m = 2` and
`j = 3, m = 4`.

### Stage 4: the lower bound from the two targets

- **File:** `NOF/DisjRand/LowerBound.lean`. Proves
  `nofDisjRand_lowerBound_of (h₁ : GammaXorDiscBound) (h₂ : ParityApprox) : NofDisjRandLowerBound`
  (§2.3.5–6), with the explicit form for a given `c₀`.
- **Content:** the degree bound from `orDualWitness` (the univariate-to-multivariate polynomial
  `1 − g(m − |x|)` and its total degree); the parameter choice; the embedding into `nofDisj k n`;
  `|f(t)| ≤ ε` from the error bound; the constants.
- **Checks:** the degree bound at `m = 4`; the parameters at `k = 2, 3`; `n < 2ℓ` (trivial case).

**As built.** `NOF/DisjRand/LowerBound.lean` proves `nofDisjRand_lowerBound_of`; helpers are in
`DisjRand.LB`. `degree_bound`: `1 - liftPoly m g` (the substitution of `ApproxDegree/Upper.lean`)
has total degree `≤ deg g` (`totalDegree_one_sub_liftPoly_le`) and approximates `ORf`
(`approximates_ORf`), against `orDualWitness`. `lowerBound_explicit`: from `c₀ > 0`, the body of
`GammaXorDiscBound` at `c₀` and `ParityApprox`, `√n / (2^{64} √(c₀ + 1) k 2^k) − 1 ≤ c`.
Parameters: `tParam c₀ k = ⌈2^{112} c₀ k² 4^k / (2^k − 1)⌉`, `le_gammaLen_tParam`,
`gammaLen_tParam_le` (`ℓ ≤ 2^{112} (c₀ + 1) k² 4^k`), `bias_le` (`B ≤ 2^{−112}`),
`pow2Ceil_lt_two_mul`, `corr_target_le`, `exists_blocks` (`m = 2^μ`, `m ℓ ≤ n < 2 m ℓ`). The
embedding: `embedRow`, `embed` (`finProdFinEquiv` onto the first `m ℓ` positions, `false`
padding, same players), `exists_allTrue_embed_iff`, `numDisj_eq_iff`, `value_embed`, and `liftP`
(by `comap`, same coins and depth). Then `one_sub_le_acceptProb`, `acceptProb_le_of_lt`,
`acceptGiven_top`, `acceptGiven_low`, `abs_parityCorr_le` (`|parityCorr m j f| ≤ 2^{c − 28 j}`),
`pow_lt_of_protocol` (`m < 4225 c²`), `scaled_sqrt_le` and `scaled_sqrt_le_one_of_lt` (the case
`n < ℓ`). Departures: `ParityApprox` is applied with `d = c + 1` and `δ = 2^{−3c−3}` (degree
`≤ c`, `ε' = 11/24`), which gives `c > √m / 65` with no `− 1` and no case `c = 0`; the trivial
case is `n < ℓ`; the constants are `c₀' = 1 / (2^{64} √(c₀ + 1))` and `C₀ = 1`. Also (wave-1
audits): `P1.two_hellSq_le_l1` in `Dists.lean`, and the `meetBits` sentence of `QuarterMass.lean`'s
docstring is corrected. Checks (`CommunicationComplexityChecks/DisjRandLowerBound.lean`):
`degree_bound` at `m = 4` (floor `0`) with its hypotheses met by a polynomial of degree `4`, and at
`m = 16900`, `ε = 11/24` (floor `2`); `pow2Ceil j < 2 j` at small `j`, tight up to `1` at
`j = 5, 9`; `t` and `ℓ` exactly at `c₀ = 1`, `k = 2, 3`, against both bounds on `ℓ`;
`exists_blocks` at `n = 100`, `ℓ = 7`; the embedding on two concrete inputs with a padding column
(`decide`); the trivial case at `n = 5`; the trivial protocol against `lowerBound_explicit`;
`nofDisjRand_lowerBound_of h₁ parityApprox`; `two_hellSq_le_l1` at two point masses (equality).

### Stage 5: part 1 foundations and interfaces

- **Files:** `NOF/DisjRand/Hist.lean` (histograms, `T_k`, `F_k`, `H_k`, `H'_k`, the first-row
  complement and (4.6)–(4.10), uniform arrangements, histogram domination `⊑`);
  `NOF/DisjRand/Dists.lean` (finite distributions over histogram tuples, products, Hellinger
  distance and Fact 2.1; `μ_{k,m}`, `λ_{k,m}`, `ν^i_{k,m}`, `ν^i_{k,P}`, good pairs, `𝒢`);
  `NOF/DisjRand/GammaDef.lean` (lists of matrices over a sigma-type column index, `enc`, `Γ`, and
  `γ = π_{k,t}` with (4.30)); `NOF/DisjRand/PartOneInterfaces.lean`.
- **Pinned interfaces** (exact statements fixed in this stage, each with `*_iff`):
  - `LambdaDecomposition`: [She13] Theorem 4.12, with the case split of §2.2;
  - `GammaRecurrence`: [She13] Lemma 4.15 (the inequality of §2.2.4, and the base case `k = 1`);
  - `Claim416`: the statement of Claim 4.16, if it can be stated outside the proof of Lemma 4.15
    (otherwise Stages 9a and 9b run in sequence).
- **Checks:** `Σ μ = 1`, the marginal of `μ_{k,m}` is `π_{k,2m}`, histogram sizes; Proposition 4.7
  on a concrete `P`; `Γ` at `k = 1` (`0` or `1`); (4.30) at `n = 1`.

**As built.** Four files, helpers in `DisjRand.P1`. `NOF/DisjRand/Hist.lean`: histograms
`Col k → ℕ` (`+` is concatenation, `≤` is `⊑`), `tfHist k b` (`T_k`/`F_k`), `hcube`, `hcube'`
(`H_k`, `H'_k`), `bHist`, `bLen`, `gammaHist_eq`, the bar `colBar`/`barH`/`matBar` with (4.6)–(4.10)
(`barH_barH`, `barH_add`, `barH_smul_hcube`, `barH_tfHist`), `hist_concat`, sizes (`size_tfHist`,
`size_gammaHist`, `size_bHist`, …); uniform arrangements `arrSet`, `arrW` (`1/|arrSet|` on the
support, positive count `card_arrSet_pos`), `sum_arrW`, `gamma_eq_arrW`; lists of matrices as one
input `LInp k w = Fin k → (Σ e, Fin (w e)) → Bool` with `entry`, `listArrW` (independent uniform
arrangements per entry), `sum_entry_prod`, `sum_listArrW`; `isCylIntersection_preimage_rowwise`
and `isCylIntersection_one`. `NOF/DisjRand/Dists.lean`: `IsDist`, `l1Norm`, `piDist`; the
Hellinger distance (`bhatt`, `hellSq`) with Fact 2.1 as `l1_sq_le_eight_hellSq`
(`‖μ − ν‖₁² ≤ 8 H²`), `one_sub_hellSq_piDist` and `hellSq_piDist_le`; `mu` on `MuSpace k m` with
`sum_mu` and `sum_mu_fst` (first marginal `γ = π_{k,2m}`, all `k ≥ 1`); `lam` on `LamSpace k m`
(pairs of `(k+1)`-row matrices) as [She13]'s conditional product `μ(view₁) μ(view₂) / muTop`
(guarded `if`); `nu i k m` (Algorithm 3 on histograms: hypergeometric pattern counts `hypW`,
`nuCountA`, `nuCountB`); `nuP i k m P` (Definition 4.6 via `nuHistA`, `nuHistB`, with
`P : Fin 8 → Col (k − 1) → ℕ`), `sum_nuP`; columns of `(k+1)`-row matrices as `(topC, rowA, rowB)`
with `colOf`; `mPrime`, `IsGoodM`, `IsGood`, `InG` (widths of `λ`'s matrices and support on good
pairs) and Proposition 4.7 (`inG_iff`). `NOF/DisjRand/GammaDef.lean`: the entries of `enc`
(`AIdx`, `BIdx`, `EIdx`, `HAdj`, `encWidth`), `encH` (any number of rows), `encHist`, `bitSign`,
`corr`, `gammaZ`, and `DisjRand.Gamma` (`⨆` over `Z` with `|Z t| = ℓ t` of `⨆` over cylinder
intersections of `|corr|`, `0` by an explicit `if` off `ℓ_t ≤ 2^d`); given the bits of the pairs,
`σ · enc` is a list of independent uniform arrangements of histograms fixed by the bits, so `corr`
is [She13]'s correlation (module docstring). Required theorems `Gamma_def`, `Gamma_nonneg`,
`Gamma_le_one`, `Gamma_of_lt`, `Gamma_one_eq_zero`, `abs_sum_le_Gamma` (its `_hk` is unused), plus
`Gamma_zero` (`Γ = 1` on the empty list) and the API `abs_corr_le_Gamma`, `Gamma_le_of`,
`abs_corr_le_gammaZ`, `gammaZ_le_of`, `size_encHist`, `corr_Z0`. `NOF/DisjRand/PartOneInterfaces.lean`:
`GammaRecurrence` (exact statement), `LambdaDecomposition` (conical part as `Σ_j w_j ν^i_{k,P_j}`
over `Fin N` with `Σ w_j ≤ 1`, which is `‖λ^i_1‖₁` by `l1Norm_conical`; same `c` convention as
`GammaRecurrence`) and `Claim416`, generalized to any `χ''` that is a `(k−1)`-dimensional cylinder
intersection for each value of the last two rows (`IsCylSlices`, `glue`) and any factors `λ_a`
with norm bounds `s a`, with `Φ` as `phi` and `⟨Φ, ⊗ λ_a⟩` as `phiInner`; each with `*_iff`. So
Stages 9a and 9b can run in parallel. Departures: the distributions are real functions on matrix
sample spaces built from uniform arrangements of histograms (equivalent, since all are invariant
under column permutations), and `λ_{k,m}` is defined by [She13]'s conditional product, so
Propositions 4.3–4.5 (not stated here) are Stage 7's bridge to Algorithms 1–4; Fact 2.1(ii) is in
squared form and its lower half `2H² ≤ ‖·‖₁` is `two_hellSq_le_l1`. Checks
(`CommunicationComplexityChecks/DisjRandPartOne.lean`): sizes and (4.6)–(4.10) at `k = 2, 3`
(`decide`), `H̄'_2 ≠ H'_2`; `Σ μ = 1` and the marginal of `μ` in general; Proposition 4.7 at
`k = 2, m = 4, α = 1/2` on a concrete `P` (both `i`, free of all-ones columns) and on one that
fails; `Γ(1, ·) = 0`, `Γ = 1` at `ℓ = 0`, `Γ = 0` off the domain, (4.30) at `n = 1`; satisfiable
hypotheses of the three interfaces; `H(μ, μ) = 0`.

### Stage 6: analytic lemmas

- **File:** `NOF/DisjRand/Analytic.lean`, `NOF/DisjRand/Recurrence.lean`. Independent of the
  definitions; can start with Stage 2.
- **Content:** Lemma 4.8 through the closed-form `χ²` (`≤ 9/(2m)`, so `H ≤ 1.5/√m`); the binomial
  tail bound and the hypergeometric-to-binomial domination; Lemma 4.17 for an abstract `A`; the
  real estimates of Theorem 4.18 (`(2eD)^{1/D} ≤ 2e`, `∏ (1 − (3/4)^i) ≥ 1/65`,
  `sup √y e^{−y/(2C)}`).
- **Checks:** the `χ²` formula at `m ≤ 6` by exact arithmetic; the tail bound at small `n`;
  Lemma 4.17 on a hand-made `A`.

**As built.** `NOF/DisjRand/Analytic.lean`: `hypAlpha`, `hypBeta` (with `_def`), `sum_hypAlpha`,
`sum_hypBeta`, `chiSq_hypAlpha_hypBeta_le` (`χ² ≤ 9/(2m)`, `m ≥ 1`, `j ∈ {1, 2}`) and
`hellinger_hypAlpha_hypBeta_le` (`Σ (√α − √β)² ≤ 9/(2m)`, i.e. `H ≤ 1.5/√m`); the `χ²` closed
forms are proved from the ratio `α/β = K · cubic` and the moments `Σ_s C(m,s)² s^e`, `e ≤ 3`
(reflection `s ↦ m − s` and `s C(m,s) = m C(m−1,s−1)`). Tails: `sum_range_choose_le_div_pow`,
`sum_range_choose_le_exp` (Chernoff–Hoeffding, via `Real.cosh_le_exp_half_sq`) and
`sum_choose_mul_choose_le_exp` (Hoeffding's hypergeometric lower tail, by Chvátal's bound applied
to the unmarked count; Hoeffding's lemma for a Bernoulli variable is Mathlib's
`hasSubgaussianMGF_of_mem_Icc` on `bernoulliMeasure`). `NOF/DisjRand/Recurrence.lean`:
`recurrence_bound` ([She13] Lemma 4.17 for an abstract `A ∈ [0, 1]`, recurrence in "every family
`M` of upper bounds" form, ℕ subtraction as the paper's `max{0, ·}`, conclusion the square of
(4.60)), and the estimates `one_div_hundred_le_prod`, `two_exp_mul_rpow_le`,
`sqrt_mul_exp_neg_le`. Helpers in `NOF.DisjRand.An`. Checks:
`CommunicationComplexityChecks/DisjRandAnalytic.lean`. Departures: the product estimate is pinned
as `≥ 1/100` (not `1/65`); the tails are a binomial Chernoff bound and Hoeffding's
hypergeometric tail instead of a hypergeometric-to-binomial domination; Lemma 4.17's inner claim
is proved with constant `4` (via `C(L, j) ≤ C(L, Dj) 2^{Dj}`) instead of the paper's
`2 + (2eD)^{1/D}`, and handles `ℓ = 0` separately; the `χ²` checks are at `m ≤ 3`.

### Stage 7: statistical lemmas

- **File:** `NOF/DisjRand/Statistics.lean`. Proves `lambdaDecomposition : LambdaDecomposition`.
- **Content:** Propositions 4.3–4.5 on histograms; Lemma 4.9 (Hellinger, from Lemma 4.8);
  Lemmas 4.10–4.11 (tails, with the explicit small-`α` case split); Theorem 4.12.
- **Checks:** the algorithm identities at `k = 2, m = 1`; the bad mass at `k = 2`, small `m`.

**As built.** Seven files, helpers in `DisjRand.St`; `lambdaDecomposition : LambdaDecomposition`
(exact pinned statement, in `CommunicationComplexity.NOF`) with `c = 1/1024`, through
`St.lambdaDecomposition_explicit`. `NOF/DisjRand/LamCount.lean`: the multinomial count
`card_arrSet_mul_prod` (`|arrSet w h| · ∏ (h v)! = w!`, from Stage 3's orbit–stabilizer count and
Mathlib's `DomMulAct.stabilizer_card`); columns `col2 z e`, `colOf z e e'` with reindexing of sums
and products; histograms of row selections (`hist_view₁`, `hist_view₂`, `hist_rowsTop`); and
`muTop_eq` (the top `k − 1` rows of `μ_{k,m}` are independent uniform arrangements of `topA`,
`topB` whatever the bit; the fibers of `A ↦ rowsTop A` have equal size, `card_topFiber_eq`).
`LamHist.lean`, `LamLaw.lean` (Proposition 4.4, derived from the conditional-product definition of
`lam`): `lam_eq` (`λ = ¼ Σ_{f,f'} lamA f f' ⊗ lamB f f'`) and `lamA_eq`, `lamB_eq` (given
`f, f'`, a mixture of uniform arrangements of `GA f f' c`, `GB f f' c'` over pattern counts
`c z` = number of `(e_z, e'_z)` columns, i.e. (4.16) with the bars, with independent block laws
`hypBeta (2m−1)`, `hypBeta (m−1)` and the two-point law `qOne` above `1^{k−1}`), from one generic
lemma `L_eq_sum` (hypotheses `BlockData`: multinomial ratios per block, `ratio_eq`); `sum_lam`.
`NuHist.lean`: Proposition 4.5 as `nu_eq_sum_nuP` (`ν^i = Σ_{J,J'} wJ J J' · ν^i_{Pof i k m J J'}`,
`nuCountA_eq_nuHistA`, `nuCountB_eq_nuHistB`, `Pof_allOnes`, `sum_wJ`, sizes `size_nuCountA/B`),
and the pattern-count form `nuA_eq`, `nuB_eq` (laws `hypAlpha M j` with `j = jA, jB ∈ {1, 2}`,
through `sum_reindex` and the fiber sums `fiber_kapA/B`); `sum_nu`. `StatL1.lean`: Lemma 4.9 as
`lemma49` (`Σ |λ − ν^i| ≤ √(27 · 2^k / m)` for `k, m ≥ 2`): the triangle inequality on the common
mixture (`l1_mix_le`), Fact 2.1, `hellSq_prod_le` and `hellSq_piDist_le`, Lemma 4.8 per block
(`hellSq_beta_alpha_le`, `H² ≤ 9/(4M)`) and `hellSq_qOne_le` (`≤ 1/(2m+1)`). `StatTails.lean`:
Lemmas 4.10–4.11 as `lemma410` (mass of `λ` on any finite set of bad pairs) and `lemma411` (the
`wJ`-weight of the `(J, J')` failing `GoodJ`: `2m' ≤ J z ≤ 2m − 1 − 2m'` above `z ≠ 1^{k−1}`,
`m' ≤ J' z ≤ m − 1 − m'`), both `≤ 2^{k+1} e^{−α² m/24}` under `8 ≤ α m`; per block
`≤ 2 e^{−α² m/24}` from Stage 6's `sum_choose_mul_choose_le_exp` on both tails (`block_tail`; the
upper tail by reflection to the unmarked count) and a union bound (`sum_prod_marg`, `sum_marg2`).
`Statistics.lean`: `inG_Pof` (good `(J, J')` give `ν_P ∈ 𝒢`, via `inG_iff`), `exp_tail_le` and the
theorem: if `c α² m ≤ k` then `N = 0`, `λ₂ = 0`, `λ₃ = λ`; otherwise (`α² m > 2048`, so `α m ≥ 8`,
`m ≥ 2`) `λ₁` is indexed by the good `(J, J')` (`Finset.equivFin`), `λ₃ = λ · 1_bad`,
`λ₂ = λ · 1_good − λ₁ = (λ − ν) − λ₃ + ν^bad`. Departures: the multinomial and equal-fiber route
instead of a conditioning lemma; Lemma 4.9 has constant `√27` and only `m ≥ 2` (`m = 1` is in the
trivial branch); Lemmas 4.10–4.11 carry `8 ≤ α m` and the bound `2^{k+1} e^{−α² m/24}` (the
paper's per-block `2^{−Ω(α² m)}` is false for small `α² m`, outline §9 items 4–5), and Lemma 4.11
is stated for the sufficient condition `GoodJ` rather than `ν_P ∉ 𝒢`; Hoeffding's hypergeometric
tail instead of the binomial domination. Checks
(`CommunicationComplexityChecks/DisjRandStatistics.lean`): arrangement counts (`decide`) against
`card_arrSet_mul_prod`; `λ` depends only on the column histograms; Proposition 4.5 at `k = 2`,
`m ∈ {1, 2}`, both `i` (`decide`), in general, and `P_1, P_2, P_4` free of all-ones columns;
`nuCountA = GA (kapA J)` at `k = 2, m = 2`; `Σ λ = Σ ν = 1` (general and `k = 2, m = 1`),
`Σ wJ = 1`; Lemma 4.9 at `m = 2` and at `m = 100` (bound `< 2`); Lemmas 4.10–4.11 at `α = 1/2`,
`m = 16`, with `m' = 4`; Theorem 4.12 at `k = 2, m = 1, α = 1/2` (trivial branch) and `m = 10⁵`
(conical branch), and `exp_tail_le`.

### Stage 8: the simulation layer

- **File:** `NOF/DisjRand/Simulate.lean`.
- **Content:** row-local maps and the single simulation lemma (Proposition 4.14 for all nine
  operations, and concatenation); splitting a uniform arrangement along a fixed partition of
  columns (Step I's tool); the Cauchy–Schwarz step (fixing rows `k, k + 1` in a product of two
  cylinder intersections gives a `(k − 1)`-dimensional one); `Γ` non-increasing in `m`.
- **Checks:** each operation on a concrete list; the splitting lemma at small widths.

**As built.** `NOF/DisjRand/Simulate.lean` and `NOF/DisjRand/GammaMono.lean` (helpers in
`DisjRand.Sim`). In `DisjRand.P1`: `sum_colPerm_eq_sum_arrW` (a uniformly permuted fixed matrix is
the uniform arrangement of its histogram, from Stage 3's `Sym.sum_colPerm`); `sum_arrW_add`
(Claim 4.16 Step I for one matrix); `listPerm` (`σ · x`) with `sum_listPerm_eq_sum_listArrW`;
`abs_sum_indicator_le_of_pushforward` (Proposition 4.14 in one lemma: push-forward under random
row-wise maps); `rowsA`, `rowsB` (`= view₁`, `view₂` by `rfl` on `Fin N`) and
`exists_cylSlices_split` (the Cauchy–Schwarz step: `χ = S ∩ χ'`, and `{X | rowsA X ∈ χ' ∧
rowsB X ∈ χ'}` satisfies `IsCylSlices`); `encMat` (`enc` on pairs of `r`-row matrices; the
`[B_z B_{z'}]` entries are `concat` followed by `Fin.cast (two_mul _)`, the barred ones
`[B̄_z B_{z'}]` with `matBar` on `B_z` only) with `hist_entry_encMat` and `encMat_rowSel`;
`corr_eq_sum_mu`. In `DisjRand`:
`Gamma_antitone` (all `m₁ ≤ m₂`, including `m₁ = 0`). In `Sim`: the row-wise building blocks
`colMap` (select/duplicate/reorder entries and columns), `colMapFill` (append fixed entries),
`appendCols`, `castCols`, `listXor`, `barEntries` (complement row `0` of chosen entries) and
`listConcat`, each with `isCylIntersection_preimage_*`, `isRowwise_*` and entry/histogram lemmas;
`IsRowwise` (closed under composition) with `abs_sum_indicator_le_of_pushforward_rowwise`; the
list-level splitting lemmas `sum_mul_sum_listPerm`, `sum_listArrW_append` (fixed second parts,
pointwise `listArrW_append_eq`) and `sum_listArrW_add` (independent second parts), with widths
related by explicit equalities and `castCols`; `appendRow`, `rowsA_glue`, `rowsB_glue`,
`rowsA_listPerm`, `rowsB_listPerm`, `rowsA_encMat`, `rowsB_encMat` (`r ≥ 2`),
`sum_listPerm_encMat` and `corr_eq_sum_mu_listPerm` ([She13]'s formula for `Γ(k, m, d, Z)` on
p. 47 verbatim, with `σ · encMat`). Monotonicity: `encHist_add` (`m + s` adds the bit-independent
`extH`: `2s • H'_k` on `A` entries, `2s • H_k` on `[B B']` and on `[B̄ B']`), `corrFn`,
`abs_corr_add_le_gammaZ` (via `listArrW_append_eq` and the row-wise push-forward with weights
`1 / ∏_e (w_e)!`) and `gammaZ_antitone`. Departures: Definition 4.13's nine operations are not
stated separately; the module docstring maps each to the building blocks and the push-forward
lemma, and a chain of one-step derivations is handled by composing the maps (`IsRowwise.comp`).
The audit found that Stage 5's `encH` complemented the whole concatenation; both `encH` and
`encMat` now complement only `B_{t,z}`, as in [She13] p. 46 (iii). Checks
(`CommunicationComplexityChecks/DisjRandSimulate.lean`): `sum_colPerm_eq_sum_arrW` and
`sum_arrW_add` at `r = 1`, width `2` (`Σ_σ g = 1` by `decide`, so the uniform expectation is
`1/2`); each building block on concrete one- and two-entry lists and each preimage lemma on a
concrete cylinder intersection; a composite of blocks is row-wise and a row swap is not; the
push-forward lemmas with two maps; `exists_cylSlices_split` at `k = 2` (slices `∅` or everything)
and `k = 1` (slices everything); `rowsA = view₁`, `rowsB = view₂` by `rfl`; `hist_entry_encMat` at
`d = 1`, `Z = {0, 1}`, `k = 2`, `m = 0` against direct counts, and the placement of the bar at
`k = 2`, `m = 1` on samples of positive `μ`-weight (`3` all-ones columns in `[B̄_z B_{z'}]`, versus
`2` if the whole concatenation were complemented); `corr_eq_sum_mu` and
`corr_eq_sum_mu_listPerm` at `k = 2`; `Gamma_antitone` at `m + 1` and `m₁ = 0`, and on the empty
list.

### Stage 9: [She13] Lemma 4.15

- **9a. File:** `NOF/DisjRand/Induction.lean`. The body of Lemma 4.15: conditioning, squaring,
  the decomposition by `LambdaDecomposition`, the multilinear expansion over `ι`, the count
  `C(ℓ_t, i_t) C(ℓ_t − i_t, j_t)`, from `Claim416`.
- **9b. File:** `NOF/DisjRand/Claim416.lean`. Claim 4.16: the good vertices `Y_t`
  (`|Y_t| ≥ ℓ_t − i_t − (d + 1) j_t`), Steps I–III, and the simulation from `μ_{k−1,m'}` samples on
  `Y_t × {0,1}`.
- Together: `gammaRecurrence_of (h : LambdaDecomposition) : GammaRecurrence`.
- **Checks:** the table of Step II on one concrete good pair at `k = 2`; the count of `ι`'s; the
  base case `k = 1`.

**As built (9a).** `NOF/DisjRand/CauchySchwarz.lean` and `NOF/DisjRand/Induction.lean` (helpers
in `DisjRand.Ind`): `gammaRecurrence_of_claim416 : LambdaDecomposition → Claim416 →
GammaRecurrence` through `Ind.gammaRecurrence_explicit` (the body of `LambdaDecomposition` at a
constant `c` gives the recurrence with the same `c`). `CauchySchwarz.lean`:
`P1.corr_sq_le_phiInner` ([She13] (4.32), `k ≥ 2`; `C = S ∩ χ'` by `exists_cylSlices_split`,
witness `χ = {X | rowsA X ∈ χ' ∧ rowsB X ∈ χ'}`), from `Ind.sq_sum_le_fibre` (weighted
Cauchy–Schwarz over the fibres of a map `T`, for `|s| ≤ 1` constant on the fibres, with the pair
kernel `Ind.fibreKer T w = w(x) w(x') / W(T x)`, guarded by `0 < W = Ind.fibreW`),
`Ind.indicator_listPerm_encMat_eq` and `Ind.encMat_row_eq` (`1_S(σ · enc x)` depends only on `σ`
and the tops `Ind.tops`), and `Ind.sum_fibreKer_eq_sum_lam` (pairs with equal tops are `λ`
samples: the bijection `X ↦ (vw₁ ∘ X, vw₂ ∘ X)` with inverse `Ind.mergeP`/`Ind.mergeRows`, and
`Ind.prod_lam_eq_fibreKer` with `Ind.fibreW_tops`, `W(tops x) = ∏_a μ_top(x a)`).
`Induction.lean`: `Ind.phiInner_sum` (multilinearity over `ι : AIdx Z → U`), `Ind.cnt` (the
counts `i_t`, `j_t`), `Ind.card_fin3_filter` (`C(|α|, i) C(|α| − i, j)` maps `α → {0, 1, 2}` with
`i` ones and `j` twos, via pairs of disjoint sets), `Ind.card_iota` (the product over `t`, via
`Equiv.piCurry`), `Ind.sum_iota_eq` (regrouping the `ι` by their counts), `Ind.prod_pick_eq`
(`∏_a (1, p, q)(ι a) = ∏_t p^{i_t} q^{j_t}`); the decomposition of `λ` is chosen once per parity
bit, and `Γ² ≤ RHS` follows from `|corr| ≤ √RHS` (`P1.Gamma_le_of`) and `RHS ≥ 0` (it bounds
`corr(univ)²` for an admissible `Z`, which exists since `ℓ_t ≤ 2^d`). Departures: none in
substance; the conditioning of (4.31) is the abstract fibre lemma with a guarded kernel rather
than conditional expectations, and the sum over pairs `(x, x')` is moved to `λ` samples by an
explicit bijection. Checks (`CommunicationComplexityChecks/DisjRandInduction.lean`): the fibre
lemma on two fibres (both sides computed, and the equality case); `mergeRows` on a concrete
matrix; `C(3, i) C(3 − i, j)` for all `i, j ≤ 3` and the count of the `ι` at `n = 1`,
`|Z_0| = 2` (`decide`); the multilinear identity with `Fin 3` and one or two indices,
`phiInner_sum`, `prod_pick_eq`; `corr_sq_le_phiInner` at `k = 2, 3`;
`gammaRecurrence_explicit` at `c = 1/1024` via `St.lambdaDecomposition_explicit`, with the
`k = 1` end (`Gamma_one_eq_zero`) at `k = 2`; `gammaRecurrence_of_claim416 lambdaDecomposition`.

**As built (9b).** `NOF/DisjRand/Claim416Reduce.lean`, `Claim416Split.lean`,
`Claim416Table.lean` and `Claim416.lean` (helpers in `DisjRand.C416`); `claim416 : Claim416` in
`CommunicationComplexity.NOF`. Reduce: `IsY`, `Yt` (good vertices with no bad neighbour),
`card_sub_le_card_Yt` ((4.37); a vertex has at most `d` neighbours, `card_filter_hAdj_le`),
`parity_ne_of_hAdj`, `Zp` (`Z'_t = {w | tail w ∈ Y_t}`, the new bit is coordinate `0`,
`Fin.cons`), `card_Zp`, `yEquiv : AIdx Z' ≃ Y × Bool`, `prod_sum_bits` (the bits
`(b₁, b₂) = (b'(z, !PARITY z), b'(z, PARITY z))`), `phiInner_expand` and `abs_phiInner_le`
(convexity; choices with a zero coefficient are dropped, so the bound is needed only for
configurations, and [She13]'s `γ` ranges over the `ν`'s). Split: `blk` (block `(ε, ε')`),
`blk_barH` (`k ≥ 2`), `sum_size_blk`, `Layout`, `asm`, `hist_entry_asm`, `stepI`,
`sum_indicator_stepI` and `isCylIntersection_asm` ((4.43)). Table: block descriptions `BD`,
`bdVal`, `descA`, `descB`; the table `blk_nuHistA_Y`, `blk_nuHistB_Y`; the DISJ identity
`disjSign_view₁_of_hist`, `disjSign_view₂_of_hist`; sources `srcH`, `exists_src_one`,
`exists_src_pair`; the configuration histograms `cfgA`, `cfgB`, `cfgH`; and the block lemma
`exists_blockSrc` (every block is one optionally barred entry of `encHist (k − 1) m' Z'` or
nothing, plus a fixed histogram; each subtraction is justified by `inG_iff` or by the goodness of
the fixed pairs at the neighbours of `Y`). Claim416: `cfgFac`, `phiInner_cfg` (the histogram form
over the bits of `Z'`), `simMap0`, `isRowwise_simMap`, `listArrW_src_eq` (the push-forward) and
`abs_phiInner_cfg_le` (the configuration bound `≤ Γ(k − 1, m', d + 1, 2|Y_t|)`). Departures: the
block lemma is proved before Step I and supplies the bit-independent block sizes (outline §9
item 9); [She13]'s list (4.45)–(4.59) becomes a case analysis on block descriptions, one source
entry per block (sources may repeat), and two neighbours in `Y` with `M_{zc} + M̄_{z'c}` use the
barred pair `[z̄'c zc]` with the ends swapped. Checks
(`CommunicationComplexityChecks/DisjRandClaim416.lean`): the table at `k = 2` on Stage 5's `P₀`
for both parities and all bits (`decide`) and one block as numbers; the DISJ identity at `k = 2`;
(4.37) on `{0,1}^2` with one bad vertex (`Y = {11}`, `Z' = {011, 111}`) and `Y = Z' = ∅` when all
vertices are bad; neighbours have opposite parity and adjacency in `Z'` (`decide`); `claim416` at
`k = 2`, `m = 4`, `α = 1/2`, `d = 0` with `ι = 0`, `λ = ν_{2,P₀}`, `s = 1` and `M = 0`
(`Γ(1, ·) = 0`), giving `⟨Φ, λ⟩ ≤ 0` for every admissible `χ''`, e.g. `univ`, and with every
vertex bad.

### Stage 10: [She13] Theorem 4.18 and Corollary 4.19

- **File:** `NOF/DisjRand/Discrepancy.lean`. Proves
  `gammaXorDiscBound_of (h : GammaRecurrence) : GammaXorDiscBound` from Lemma 4.17, the
  monotonicity of Stage 8, (4.30) and §2.1.
- **Checks:** the bound at `n = 1` and small `k`; `t = 0`.

**As built.** `NOF/DisjRand/BlockMono.lean` and `NOF/DisjRand/Discrepancy.lean` (helpers in
`DisjRand.Disc`) prove `gammaXorDiscBound_of (h : GammaRecurrence) : GammaXorDiscBound` through
`Disc.gammaXorDiscBound_explicit`: if `c > 0` satisfies the body of `GammaRecurrence` (written
inline; `Disc.RecBody c` is the same body, `gammaRecurrence_iff_recBody`), the body of
`GammaXorDiscBound` holds with `c₀ = 40000 / c + 1` (`40960001` at `c = 1/1024`). `BlockMono.lean`:
the block game on lists of `n` matrices (`toBlock`, `ofBlock`, `blockEquiv`, `blockFn`,
`sum_block_eq`, `blockFn_eq`); **monotonicity in `t`** `abs_sum_block_succ_le` (every correlation
at `t + 1` is bounded by any bound on those at `t`; via `abs_sum_blockFn_succ_le`: append a fixed
arrangement of `H'_k` to every block and re-permute, `Sim.listArrW_append_eq` and
`Sim.abs_sum_indicator_le_of_pushforward_rowwise`); **block game versus `Γ`**
`abs_sum_le_Gamma_half` (for every `t`, `|E| ≤ Γ(k, ⌊t/2⌋, 0, 1, …, 1)`: `abs_sum_le_Gamma` for
even `t`, plus the monotonicity for odd `t`) and `abs_sum_block_le_one`. `Discrepancy.lean`: the
parameters `prodP` (`P_k`), `alphaK` (`(3/4)^k`), `mK μ k = ⌈2^k μ / P_k⌉₊` (real `μ > 0`), `pK`,
`qK`, with `one_le_mK` (all `k`), `two_pow_mul_le_mK`, `mK_step`
(`m_{k−1} ≤ ⌈(1 − α_k) m_k / 2⌉₊`), `pK_pos`, `qK_pos`; **Theorem 4.18** `gamma_sq_le`
(`recurrence_bound` with `A k d ℓ = Γ(k, m_k, d, ℓ)`; the recurrence from `GammaRecurrence` at
`α = α_k`, `m = m_k` and `Gamma_antitone` on the domain, `Gamma_of_lt` and `M i j ≥ 0` off it);
**the base estimate** `base_le` (`k ≥ 1`, `c μ ≥ 4k²`: base at `d = 0` `≤ 10 k / √(c μ)`, from
`qK_le` (`q_i ≤ 2^{i − cμ}`), `sqrt_part_le`, `le_two_rpow` and `two_rpow_neg_le`
(`2^{−v} ≤ 1/v`)); `gammaLen_le` (`ℓ ≤ 2^k (2⌊t/2⌋ + 2)`). Departures: `μ` is real and chosen as
`⌊t/2⌋ / (100 · 2^k)` (so `m_k ≤ ⌊t/2⌋`), not the largest admissible `μ`; the base estimate uses
only `α_i² m_i ≥ μ` and the regime `c μ ≥ 4k²` (outside it, and for `t ≤ 1`, the target's base
is `≥ 1`); `|E| ≤ 1` comes from `Γ ≤ 1` rather than `Σ ∏ γ = 1`; `gamma_sq_le` needs no
`0 < c`. Checks (`CommunicationComplexityChecks/DisjRandDiscrepancy.lean`): `P_1 = 1/4`,
`P_2 = 7/64`, `m_1 = 8`, `m_2 = 37` at `μ = 1` and the step `8 ≤ 9`, `mK_step` at other `μ`, `k`,
`m_0 ≥ 1`, `p_0, q_0 > 0`; `le_two_rpow`, `two_rpow_neg_le`, the base estimate at `k = 2`,
`c = 1`, `μ = 16` (`≤ 5`) and at `k = 1`; Theorem 4.18 at one block and at the empty list; the
monotonicity in `t` from `t = 0` to `1` and from `2` to `3`; the block game versus `Γ` at `t = 0`
and the odd `t = 3`; Corollary 4.19 at one block for `k = 2, 3`, `t = 0` and odd `t`, the trivial
base at `t = 0`, a base `< 1` at `k = 2`, `t = 10^{10}`, `c = 1/1024` (not vacuous), `m = 0`; and
`nofDisjRand_lowerBound_of (gammaXorDiscBound_of h) parityApprox : NofDisjRandLowerBound` for
`h : GammaRecurrence`.

### Stage 11: integration

- **File:** `NOF/DisjRand/Main.lean`: `gammaXorDiscBound`, `nofDisjRandLowerBound` without
  hypotheses, `disjRandTargets` (with Stage A's `nofDisjQuarterLowerBound`), and a comparison
  with `nofDisjLowerBound`: the new bound is larger for every `k ≥ 2` once `n` exceeds an
  explicit threshold.
- Update the README, `docs/CONVENTIONS.md` and this plan.

**As built.** `NOF/DisjRand/Main.lean` collects the results without hypotheses:
- **Part one.** `gammaRecurrence : GammaRecurrence` is
  `gammaRecurrence_of_claim416 lambdaDecomposition claim416`, and
  `gammaXorDiscBound : GammaXorDiscBound` is `gammaXorDiscBound_of gammaRecurrence`.
  `gammaXorDiscBound_explicit` is the body of `GammaXorDiscBound` with `c₀ = 40960001`: the
  explicit forms `St.lambdaDecomposition_explicit` (`c = 1/1024`), `Ind.gammaRecurrence_explicit`
  and `Disc.gammaXorDiscBound_explicit` (`c₀ = 40000 / c + 1`), chained.
- **The lower bound.** `nofDisjRand_lowerBound_explicit` gives `√n / (2^{77} k 2^k) − 1 ≤ c`. It
  applies `LB.lowerBound_explicit` at `c₀ = 40960001`, whose coefficient
  `1 / (2^{64} √40960002)` is rounded down via `√40960002 ≤ 2^{13}`. Then
  `nofDisjRandLowerBound : NofDisjRandLowerBound` holds with `c₀ = 2^{−77}`, `C₀ = 1`.
- **The targets.** `disjRandTargets` collects the four targets of `Interfaces.lean`;
  `disjRandPartOneTargets` collects the three of `PartOneInterfaces.lean`.
- **The comparisons**, of the right-hand sides of the explicit bounds:
  - `nofDisj_explicit_lt_rand` (`k ≥ 2`, `n ≥ 2^{324}`): use `n^{1/(k+1)} ≤ n^{1/3}`,
    `√n = n^{1/3} n^{1/6}` with `n^{1/6} ≥ 2^{54}`, and `2^{23} k 2^k ≤ 5 · 10⁶ · 2^{2^k}`;
  - `nofDisj_explicit_lt_rand_of_six_le` (`k ≥ 6`, every `n`): `2^{77} k 2^k ≤ 5 · 10⁶ · 2^{2^k}`;
  - `nofDisjQuarter_explicit_lt_rand` (`n ≥ 2^{308} k⁴ 4^k`): with `Y = (n / 4^k)^{1/4}`,
    `√n = 2^k Y²` and `Y ≥ 2^{77} k`.

Departure: the plan asked for one comparison, with `nofDisjLowerBound`; Stage 11 adds the
comparison with Stage A and the threshold-free one for `k ≥ 6`. Neither threshold is optimized. At
`k = 2` the [LS09] coefficient is `2^{77} / 10⁷ ≈ 2^{53.7}` times the new one, so there the two
right-hand sides cross near `n = 2^{322}`, and a threshold of that order is needed.

Checks (`CommunicationComplexityChecks/DisjRandMain.lean`):
- both conditional routes;
- the explicit discrepancy base `< 1` at `k = 2`, `t = 10^{10}`, with one block, and the bound `1`
  at `m = 0`;
- no protocol of cost `1000` for `nofDisj 2 (2^{180})` (the bound is `1023`);
- the trivial protocol for `nofDisj 2 16` satisfies the explicit bound and the target;
- a protocol satisfies all three explicit bounds, and the comparisons apply at `k = 6`, `n = 0`;
- the thresholds are not vacuous: at `k = 2`, `n = 2^{240}` the [LS09] right-hand side is the
  larger one, and at `k = 2`, `n = 16 · 2000⁴` Stage A's is;
- the targets unpack.
README and `docs/CONVENTIONS.md` (new section "Randomized NOF disjointness") are updated, and §6
lists the constants as built (Stage 7 audit, MINOR F1).

### Stage A: [She12]'s `Ω((n / 4^k)^{1/4})`

- **File:** `NOF/DisjRand/Quarter.lean`. Proves
  `nofDisjQuarterLowerBound : NofDisjQuarterLowerBound`, an unconditional randomized bound from
  tools the library already has: the block discrepancy bound `disjBlockDiscBound`
  (NOF_DISJ_DET_PLAN.md), a dual witness for `AND_m` (from `orDualWitness` by negating inputs), and
  `nofGeneralizedDiscrepancy`. With `Ψ = 2^m ψ(Disjoint bits) ∏ᵢ µ(blockᵢ)`,
  `|cylMass Ψ C| ≤ Σ_{s > d} C(m, s) ε^s` with `ε = (2^{k−1} − 1)/√ℓ`, since `ψ` has no Fourier
  weight at degree `≤ d` and the blocks outside a set `S` can be fixed. Take `ε ≈ d / (2em)`, i.e.
  `ℓ = Θ(4^k m)`, so `m ≈ (n / 4^k)^{1/2}` and `c = Ω(√m)`. About 1,000 lines; it runs in parallel
  with wave 1 and gives a randomized bound that already beats `nofDisjLowerBound` for every `k ≥ 3`
  once `n` is large, independent of part 1's risk.

**As built.** `NOF/DisjRand/QuarterMass.lean` and `NOF/DisjRand/Quarter.lean` (helpers in
`DisjRand.Quarter`) prove `nofDisjQuarterLowerBound : NofDisjQuarterLowerBound` without hypotheses,
from `disjBlockDiscBound`, `orDualWitness` and `nofGeneralizedDiscrepancy`, with `c₀ = 1/500` and
`C₀ = 3` (`Quarter.lowerBound_explicit`: `(n / 4^k)^{1/4} / 500 − 3 ≤ c`). Intermediate results:
`two_pow_mul_card_meetBits_eq` and `two_pow_mul_sum_meetBits` (the block bits are uniform on
`validSet`); `subBlock_bound` (for every `T ⊆ I`, in the squared form of `DisjBlockDiscBound`: the
classes of the restriction off the blocks of `T` are `validSet` of the blocks of `T` with a new
default, `filter_resetOn_eq`, and the class bounds are summed through square roots) and
`abs_sum_blockSign_le` (blocks of size `L²`); `chi_meetBits`; the mass bound
`two_pow_mul_abs_sum_le` (`2^m |Σ_V 1_C ψ(bits)| ≤ |V| Σ_{|T| > D} ε^{|T|}`, by
`Walsh.expansion`); the tail `sum_tail_le`; the witness `quarterWitness` with
`abs_cylMass_quarterWitness_le`; the parameters `blockCount j = 900 j²` (degree `D = j` at
error `2/5`), `blockSide p j = 7200 · 2^p · j` and `tail_param`; and `le_add_two`
(`60⁶ 4^p j⁴ ≤ n` gives `j ≤ c + 2`). Departures: the bits are the *meeting* bits
(`meetBits`, `true` when a block is not disjoint), so the answer on `V` is `¬ OR(bits)` and the
`OR` witness is used without substituting `z ↦ ¬z` (with `Ψ = −2^m ψ(bits) / |V|`); the error of
the dual witness is `2/5` (as in `NOF/Disjointness.lean`) rather than `5/12`; the block length is
a perfect square `L²`, so `ε = (2^p − 1) / L` needs no square root; and the tail
`Σ_{|T| > D} ε^{|T|}` is bounded by `4^{−D} (1 + 4ε)^m ≤ 4^{−D} e^{4εm} ≤ 2^{−D}` for `8εm ≤ D`
instead of `C(m, s) ≤ (e m / s)^s`. Checks (`CommunicationComplexityChecks/DisjRandQuarter.lean`):
the sub-block bound at `T = ∅` and `T = univ` (where it is `disjBlockDiscBound`); half of the `8`
valid configurations of a block with `p = 1`, `ℓ = 2` are disjoint, and each bit vector is taken
once by the `4` valid inputs of two singleton blocks (`decide`); the tail at `D ≥ m`; the
parameters at `k = 2, 3`; cost `≥ 1` at `k = 2` for `n = 60⁶ · 4 · 3⁴` (`le_add_two`) and for
`n = 16 · 2000⁴` (`lowerBound_explicit`); the explicit bound is negative at `n = 0`; and the trivial
protocol satisfies the hypotheses of the target.

## 5. Schedule and parallel tracks

Dependencies:
- Stages 2, 3, 5, 6 and A need only Stage 1.
- Stage 4 needs Stage 3. Stages 7 and 8 need Stage 5; Stage 7 also needs Stage 6 (Lemma 4.8 and
  the tails).
- Stage 9 needs Stages 7 (through the pinned `LambdaDecomposition` only) and 8. Stage 10 needs
  Stage 6 (Lemma 4.17) and Stage 8 (monotonicity), and the pinned `GammaRecurrence`.
- Stage 11 needs everything.

- **Wave 1:** Stages 2, 3, 5, 6 and A, one worktree each.
- **Wave 2:** Stages 4, 7 and 8.
- **Wave 3:** Stages 9a, 9b (in parallel if `Claim416` is pinned in Stage 5) and 10.
- **Stage 11** follows.
- Shared files are append-only: the umbrella imports, the checks imports, and the `.lean-loop`
  targets and brief.

## 6. Constants

The values proved (Stage 11 chains them), with the plan's first estimates where they differ.

| Quantity | As built | First estimate |
| --- | --- | --- |
| Hellinger, Lemma 4.8 | `Σ (√α − √β)² ≤ 9 / (2m)`, i.e. `H(α_{m,j}, β_m) ≤ 1.5 / √m` (true supremum `0.75 / √m`) | same |
| Lemma 4.9 | `‖λ − ν^i‖₁ ≤ √(27 · 2^k / m)` for `m ≥ 2` | `5 √(2^k / m)` |
| tails, Lemmas 4.10–4.11 | `2^{k+1} e^{−α² m / 24}` when `8 ≤ α m` | `2^{−c α² m + k}`, `c ≈ 0.05–0.1` |
| Theorem 4.12 | `c = 1/1024` | `c ≈ 0.04` |
| Lemma 4.17 | `8` (inner claim with `4`) | `8` |
| Corollary 4.19, `GammaXorDiscBound` | `c₀ = 40000 / c + 1 = 40960001` | `c₀ ≈ 3 · 10²` to `10⁶` |
| block length | `ℓ = 2^{k−1} + t (2^k − 1)` with `t = ⌈2^{112} c₀ k² 4^k / (2^k − 1)⌉` | same |
| degree bound | `deg g > √m / 65` at `ε' = 11/24` | `√m / 65 − 1` |
| lower bound | `c ≥ √n / (2^{77} k 2^k) − 1` (`c₀' = 1 / (2^{64} √(c₀ + 1)) ≥ 2^{−77}`, `C₀ = 1`) | `c₀'` about `2^{−67}` |
| Stage A | `c ≥ (n / 4^k)^{1/4} / 500 − 3` | — |
| comparisons | above [LS09] for `k ≥ 2`, `n ≥ 2^{324}` and for `k ≥ 6`, all `n`; above Stage A for `n ≥ 2^{308} k⁴ 4^k` | — |

## 7. Validation and completion gates

- `lake build --wfail` passes with no warnings.
- Every target uses only `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry`, no `native_decide`. No proof relies on `x / 0 = 0`, `√` of a negative number,
  `Real.log 0` or natural-subtraction underflow. Every division in a distribution is by a count
  proved positive.
- The pinned statements, and those of NOF_PLAN.md and NOF_DISJ_DET_PLAN.md, do not change.
- Each stage adds checks in `CommunicationComplexityChecks/DisjRand*.lean`, covering `k = 2`,
  `t = 0`, `m = 1`, `j = m`, `d > m` and the small-parameter case splits listed in §2.2.

## 8. Risks

- **Claim 4.16** (the highest risk and about half of part 1). [She13]'s "derivable with no
  communication" bookkeeping must become an explicit row-local map with a proof that it pushes
  the law of the encoded `μ_{k−1,m'}` samples to the law of the split list, jointly with the DISJ
  product, while `k`, `m`, `d` and the index sets all change.
  - Mitigation: histograms (§1.3), the single simulation lemma and the splitting lemma (Stage 8),
    and lists over sigma-type indices. Check the table of Step II on concrete instances first.
- **Dependent shapes.** The shape of `enc` depends on `(k, m, d, Z_t)`, and the induction maps
  `Z_t ↦ Y_t × {0,1}`.
  - Mitigation: define `Γ` as a maximum over a finite set of cylinder intersections (or as the least
    bound `B` with `∀ C, |…| ≤ B`), so Lemma 4.17 can take actual values.
- **Explicit tail bounds** with the case splits [She13] omits.
  - Mitigation: isolated in Stage 6, checked numerically before formalizing.
- **The Hellinger step.** If Lemma 4.9's tensorization blocks progress, total-variation
  subadditivity works but weakens Corollary 4.19 to `(c 4^k / m)^{n/4}` and the final bound to
  `Ω(√n / 2^{1.5k})`; that would be a change of target and needs approval.
- **Size.** About 9,000–15,000 lines: part 1 6,000–12,000 (Stage 9 alone 3,000–6,000), part 2
  2,500–3,500. That is three to four times NOF_DISJ_DET_PLAN.md.

## 9. Out of scope

- The quantum bound, the XOR lemma, the direct product theorem and the nondeterministic and
  Merlin–Arthur bounds of [She13] §5–6, and [She13] §3 (directional derivatives) and Theorem 4.20
  (repeated discrepancy).
- Grolmusz's `O(log² n + k² n / 2^k)` protocol for disjointness.
- Optimizing constants, in particular [RY15] Theorem 7's `1/√3` (it needs Markov's inequality).
