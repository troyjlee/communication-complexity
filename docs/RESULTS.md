# Results

The library's results with their Lean names, in the order they were built. The
[README](../README.md) summarizes them. Each plan in [`plans/`](plans/) states its targets with
their constants, names its sources, and records where the formalization departs from them. Paper
references to Zhang are to [ECCC TR26-269](https://eccc.weizmann.ac.il/report/2026/269/).
Milestones 0–7 are those of the first plan,
[`COMMUNICATION_COMPLEXITY_PLAN.md`](plans/COMMUNICATION_COMPLEXITY_PLAN.md).

- **Milestone 0** (audit and specification) is done. The conventions are fixed, and the target
  statements are stated in `CommunicationComplexity/GraphConnectivity/Interfaces.lean`: the
  lower and upper bounds of Theorem 4.1 for the permutation problem `BConn n`, and Lemma 4.6.
- **Milestone 1** (rectangle foundation) covers problems and local reductions, monochromatic
  rectangles and covers, and certificate systems. The following are proved:
  - certificates are equivalent to covers, so `N_b = ⌈log₂ C_b⌉`;
  - complement duality;
  - the counting and fooling-set bounds;
  - deterministic public-output protocol trees, whose transcripts are rectangles, so `N_b ≤ D`;
  - for equality on `m` bits, `N₁ = m` and `C₁ = 2^m`, `N₀ ≤ ⌈log₂ 2m⌉`, and
    `m ≤ D ≤ m + 1`.
- **Risk prototypes** (plan §7) cover two pieces of the later proof:
  - the matching-uniqueness lemma behind the reconstruction step of Lemma 4.6, in an abstract
    integer-rank form and a full-cycle form that handles the wraparound at the witness;
  - a self-written finite Shannon entropy in bits: uniform entropy, the support bound,
    invariance under injective maps, conditional entropy, the chain rule, and the fiber bound
    `H(X | F(X)) ≤ E log₂ |fiber|`.

- **Milestone 3** (permutation application) proves the following:
  - full cycles: inverse and relabeling invariance, no fixed points, and the rotation,
    exclusivity and totality of cyclic order;
  - there are `(n − 1)!` full cycles, so `BConn n` has `T_n = n!(n − 1)!` accepting inputs;
  - deleting a vertex from a full cycle leaves a full cycle;
  - Lemma 4.4 (shrinking a 1-rectangle), with `b(u) ≠ v`;
  - three-cycle surgery;
  - Lemma 4.5 (collision multiplicity `≤ |𝒲| + 1`);
  - the boundary case of one vertex per side.

- **Milestone 4** (entropy and colouring) proves the following:
  - the remaining entropy facts: Gibbs' inequality, concavity, subadditivity for pairs and
    finite tuples, conditioning reduces entropy, and uniform-distribution facts;
  - hitting tuples, by a counting union bound;
  - the dyadic colouring of potential edges;
  - reconstruction of each cycle from its colours;
  - **Lemma 4.6**, proved as `lemma46 : Lemma46` with `K = 4`.

- **Milestone 5** (main lower bound) proves Lemma 4.3 (the rectangle recurrence), solves the
  recurrence, establishes the factorial and counting bounds, and proves **Theorem 4.1's lower
  bound** for the permutation problem. This is `bconn_lowerBound : BConnLowerBound`, with
  `c = 1/5`, together with `bconn_certComplexity_ge` (the bound on the minimal certificate
  length) and `bconn_certComplexity_isBigO`, which says `n log₂ n = O(N₁(BConn n))`.

- **Milestone 6** (graph interpretation and upper bounds) proves:
  - **Theorem 4.1** for `BConn`, as `theorem41`, `bconn_upperBound` and
    `bconn_certComplexity_isTheta` (`n log₂ n =Θ N₁(BConn n)`);
  - the matching-union graph is connected iff `b⁻¹a` is a full cycle;
  - the port-gadget reduction to ordinary connectivity with disjoint edge ownership, and
    padding;
  - **Theorem 1.1**: the nondeterministic communication complexity of `N`-vertex graph
    connectivity is `Θ(N log N)` (`conn_lowerBound`, `conn_upperBound` (a deterministic
    protocol), and `conn_certComplexity_isTheta`).

- **Explicit constants.** The lower bounds also have forms with no hidden constants.
  - `bconn_lowerBound_explicit`: for every `n ≥ 1`,
    `(2/5) n log₂ n − 2n/ln 2 − log₂ n − (16/5) n E(n) ≤ k`, with `E(n) = 1 + log₂ log₂ (n+2)`.
    `conn_lowerBound_explicit` is the same at `n = ⌊N/4⌋`.
  - `bconn_lowerBound_threshold`: `(1/5) n log₂ n ≤ k` for `n ≥ 2^160`.
  - `conn_lowerBound_threshold`: `(1/80) N log₂ N ≤ k` for `N ≥ 2^162`.
  - Numerically (not formalized), the explicit inequality is negative for every `n ≤ 2^63`, and
    `c = 1/5` first holds near `n = 2^146`. The paper's `O(log log n)` term, which becomes
    `4 E(n)` here, is dominated by the `(2/5) n log₂ n` margin only for astronomically large `n`.

- **Milestone 2** (broader models) adds:
  - **operational nondeterministic protocols**, which charge guessed and communicated bits. They
    match certificates up to `+2`, and the lower bounds hold there too
    (`conn_nondet_lowerBound_threshold`);
  - receiver-output and one-way protocols, with the one-way upper bounds for `BConn` and
    connectivity;
  - public-coin, private-coin, one-sided and distributional randomized models, with the
    simulations and coin fixing (the easy direction of Yao's principle);
  - monotonicity, reduction, swap and complement laws for every new model;
  - **randomized equality**: cost `t + 1`, one-sided error `≤ (1/2)^t`.

- **Milestone 7** (the textbook library) adds:
  - sequential composition and i.i.d. seeds;
  - **amplification**: one-sided (`ε ↦ ε^k`) and majority (`ε ↦ 2ε(4ε(1-ε))^t`);
  - the **log-rank bound** over any field;
  - the **discrepancy bound**, with Lindsey's lemma for inner product (`(1-2ε)² 2^m ≤ 4^c`);
  - **Yao's minimax principle** for finite inputs, via Hahn–Banach;
  - **Newman's theorem**, giving private-coin equality in `O(log m)` bits;
  - the **Aho–Ullman–Yannakakis** bound `D ≤ (N₀+1)(N₁+2)` for total problems.

- **Disjointness** (deterministic):
  - `disjointness_detComplexity`: `D(DISJ_n) = n + 1` for `n ≥ 1`, with subsets of `Fin n` and
    value `true` meaning disjoint;
  - `N₁(DISJ_n) = n`, `C₁(DISJ_n) = 2^n` and `N₀(DISJ_n) = ⌈log₂ n⌉`;
  - the lower bound comes from a fooling-set bound on protocol leaves
    (`IsFoolingSet.card_add_one_le_two_pow`): a `b`-fooling set `S` and one input of value `!b`
    force `|S| + 1 ≤ 2^c`. The same bound gives `D(EQ_m) = m + 1` for `m ≥ 1`.

- **Corruption and randomized Disjointness** ([plan](plans/CORRUPTION_DISJOINTNESS_PLAN.md)):
  - finite event probabilities (`FinDist.eventMass`) and the **corruption bound**
    `ν(f = b) - ε - ε/δ ≤ 2^c · M` for distributional, public-coin and private-coin protocols
    (`HasPublicCoinProtocol.corruption_le`), with the finite-maximum form `maxAlmostMonoMass`;
  - **Razborov's rectangle lemma** `μ₁(R) ≥ μ₀(R)/18 - 2^(-κk)` on `Fin (4k-1)`
    (`Disjointness.razborov`), from exact sampling identities over random partitions and an
    entropy estimate for dense families of `k`-sets;
  - the corruption witness for Disjointness (`Disjointness.corruptionBound_hardDist`);
  - **`disjointness_publicCoin_linear`**: there are `a > 0` and `n₀` with `a·n ≤ c` for every
    public-coin protocol of cost `c` and error `1/3` for `DISJ_n`, `n ≥ n₀`; the same for private
    coins, and `n + 1` bits suffice.

- **Lovett's square-root-rank bound** ([plan](plans/LOVETT_RANK_PLAN.md)):
  - **`exists_hasProtocol_sqrt_rank`**: one constant `C` (explicitly `2881`) such that every
    `f : Fin m → Fin n → Bool` has a deterministic protocol of depth at most
    `C √(r + 1) log₂ (r + 2)`, where `r` is the real rank of the `±1` sign matrix of `f`;
    corollaries without shifts for `r ≥ 2`, for `detComplexity`, for arbitrary finite types and
    for the `0/1` rank;
  - its ingredients, each proved for all finite types: the elementary amplification (3) with
    the sharp exponent (`SqrtRank.amplificationBound`), the rank–discrepancy bound `1/(8√r)` via a
    weighted factorization and the Gaussian sign identity (`SqrtRank.rankDiscrepancyBound`),
    Lovett's `1/8` cleanup, the slab-rank inequality and distinct-row compression
    (`Bounds/LowRankCleanup.lean`), and a rank-sensitive Nisan–Wigderson protocol with
    binary-search exits (`SqrtRank.nisanWigdersonBound`).

- **The Song–Zhang cube-root rank bound** ([plan](plans/CUBE_ROOT_RANK_PLAN.md)), proved:
  **`CubeRootRank.mainBound`** (Theorem 3.1) and **`CubeRootRank.preparedRectBound`** (Lemma 3.13
  in the prepared form). The parts: the first milestone (rectangles ⇒ protocols), analytic milestone 1 (the
  preparation lemma, assembled as `exists_isRegularMarginal`, with Part (d) in a test-matrix
  form), analytic milestone 2 (singular coordinates, the mixed identity and the anchor lemma
  `exists_goodAnchors`), analytic milestone 3 (one observation for all binary linear tests and
  `recursivePrediction`), analytic milestone 4 (the Gram expansion), analytic milestone 5
  (`interp_anchor_bounds`, `scaleProj_overlap_ge`, and the potential `transportPot` with its
  bounds), analytic milestone 6 (Lemma 3.11, `exists_transport_rectangle`, assembled from the
  one-step decrease `transportPot_step`, the truncation and update count, and the terminal
  rectangle `exists_terminal_rectangle`), the second early prototype (the finite Gaussian Gram
  representation), and analytic milestone 7 (the assembly of Lemma 3.13, last entry below):
  - **`CubeRootRank.mainBound`**, unconditional, proves the target `CubeRootRank.MainBound`: one
    constant `C` with `D(f) ≤ C r^{1/3} (ln 2r)^7` and a monochromatic rectangle of mass
    `≥ exp(-C r^{1/3} (ln 2r)^7)` under every product distribution, where `r ≥ 1` is the real
    rank of the `0/1` matrix;
  - **`CubeRootRank.mainBound_of_weightedRectBound`**, `mainBound_of_preparedRectBound`: the
    target follows from the rectangle lemma for large rank bounds (`WeightedRectBound`), or from
    its form for full-support marginals and distinct rows and columns (`PreparedRectBound`).
  - **`CubeRootRank.gramExpansion`** (the paper's "Expansion by number of branchings", proved
    unconditionally): for `P, k ≥ 1` and positive semidefinite `N 0, …, N l` with
    `N i ≤ P · N 0` and
    `N (i+1) ≤ N 0 + k (N i)^{∘2} + k² (N i)^{∘3}`, and `8^h ≥ P^{2l+1}`,
    `N l ≤ exp_ent(2 · 64 k (2h + 1) · N 0)` with the entrywise product and exponential.
  - **Changing the support in the preparation lemma** (`Bounds/CubeRootRank/SupportChange.lean`,
    unconditional). For a finite family of integer vectors, coordinates in a basis of its
    integer span exist (`exists_latticeCoords`), and for a subfamily the two coordinate systems
    differ by an integer matrix `T` with independent columns
    (`LatticeCoords.exists_transition`). For a nonempty family a determinant-maximizing second
    moment `A` of the coordinate vectors exists (`exists_isDetMax`), is positive definite (in the
    coordinates of the span), and satisfies `v_i^T A⁻¹ v_i ≤ d`
    (`IsDetMax.dotProduct_inv_mulVec_le`). With `Φ(A) = log det(d A) + 6 d ℓ`, a family of
    dimension `d` and a nonempty subfamily of dimension `w` satisfy (the term `w log(d / w)` is
    zero at `w = 0`)
    `Φ(A) - Φ(A') ≥ 6 (d - w) ℓ + w log(d / w) - log(det(T^T A⁻¹ T) det A')`
    (`phi_sub_phi_ge`, `LatticeCoords.phi_sub_phi_ge`), from
    `det(T^T A⁻¹ T) d^{d-w} det A ≥ 1` (`one_le_det_compress_mul`). The paper writes the last
    determinant as the product `det₊(C)` of the positive eigenvalues of a `d × d` matrix; that
    identification is not formalized (the bounds `0 ≤ Φ ≤ 8 d ℓ` are proved in
    `PotentialBounds.lean`, below).
  - **The variational core of the preparation lemma on a fixed support**
    (`Bounds/CubeRootRank/MarginalVariation.lean`, unconditional). For a finite nonempty index
    set, weights `π_i > 0`,
    vectors `z_i`, `V, ε > 0`, the objective `KL(λ ‖ π) + (1/V) log det(I + ε⁻¹ E_λ[z z^T])` has
    a minimizer over the probability laws (`exists_isObjMin`). A minimizer has full support
    (`IsObjMin.pos`), satisfies the first variation `log(λ_i/π_i) + l_i/V = KL(λ ‖ π) + E_λ[l]/V`
    with `l_i = z_i^T (B + εI)⁻¹ z_i` (`IsObjMin.log_div_add_lev_eq`), hence
    `log(λ_i/π_i) ≤ KL(λ ‖ π) + d/V` (`IsObjMin.log_div_le`), and the tangent-deficit inequality
    `tr[M⁻¹(M_ρ - M)] - log det M_ρ + log det M ≤ V · KL(ρ ‖ λ)` for every law `ρ`, `M = B + εI`
    (`IsObjMin.trace_sub_log_det_le`). The second variation
    (`Bounds/CubeRootRank/SecondVariation.lean`): for every `f` with `E_λ[f] = 0` and
    `H = ∑ λ_i f_i z_i z_i^T`, `tr[M⁻¹ H M⁻¹ H] ≤ V E_λ[f²]`
    (`IsObjMin.trace_inv_mul_moment_sq_le`); the left-hand side is the paper's
    `‖M^{-1/2} E_λ[f z z^T] M^{-1/2}‖_HS²`. Parts (c) and (d) **assuming the spectral floor**
    `B ⪰ εI` as a hypothesis (`Bounds/CubeRootRank/VarianceBound.lean`), for evaluation vectors
    `e(i) = F^T z_i` with `F^T B F = I`: `Var_λ(e^T A e) ≤ 4V tr(A²)` for symmetric `A`
    (`IsObjMin.variance_le`), and `tr[Π (E_ρ[e e^T] - 2I)] ≤ 10 V · KL(ρ ‖ λ)` for every law `ρ`
    and every `0 ≤ Π ≤ I` (`IsObjMin.trace_mul_sub_two_le`; the paper's left-hand side
    `tr[(E_ρ[e e^*] - 2I)₊]` is the case of the positive spectral projection, an
    identification that is not formalized). **The comparison step of the spectral floor**
    (`Bounds/CubeRootRank/SpectralFloor.lean`, matrices and finite laws only): for `N ≥ 1000`,
    dimension `d ≤ N + 1`, `ε = N^{-100}`, `η = N^{-16}`, `s = N^{-2}`, `ℓ = log(2N + 2)`,
    `0 < V ≤ N`, `KL(λ ‖ π) ≤ N²` and vectors with `‖z_i‖² ≤ d`, if `B = E_λ[z z^T]` has an
    eigenvalue below `η` then conditioning `λ` on
    `E' = {i : ‖P z_i‖² ≤ s}` strictly decreases `KL(· ‖ π) + (V_E(·) + 2Φ(E)) / V`
    (`floor_step_lt`; `corrected_potential_drop_le` gives the drop `-h log(N)/2` of
    `V_E + 2Φ`). The coordinates of `E'` and the two values of `Φ` enter as hypotheses: an
    injective `R` with `z_i = R z'_i` on `E'`, a law `τ` on `E'` with `E_τ[z' z'^T] = I`, and
    `Φ - Φ' ≥ 6 l ℓ + w log(d/w) - log det(R^T R)`. **The minimization over supports and the
    spectral floor** (`Bounds/CubeRootRank/SupportMin.lean`). For a finite nonempty family of
    integer vectors `u_i` (the index set is the support of a prior with all `π_i > 0`) every
    nonempty subset `E` has a frame (`exists_supportFrame`): lattice coordinates, a
    determinant-maximizing moment `A_E`, and `S` with `S A_E S^T = I`; `z_i = S v_i` on `E`,
    `Φ(E) = log det(d A_E) + 6 d ℓ`, and `‖z_i‖² ≤ d`
    (`SupportFrame.vec_dotProduct_vec_le`). For every choice of frames and `V, ε > 0` a pair
    `(E, λ)` minimizing `KL(λ ‖ π) + (V_E(λ) + 2Φ(E)) / V` over nonempty subsets and laws
    vanishing outside them exists (`exists_isSupportMin`); `λ` restricted to `E` minimizes the
    fixed-support objective (`IsSupportMin.isObjMin`, for `π_i > 0`, `V, ε > 0`) and is positive on `E`
    (`IsSupportMin.pos`). With `N ≥ 1000`, at most `N + 1` coordinates, `ε = N^{-100}`,
    `ℓ = log(2N + 2)`, `0 < V ≤ N`, `∑ π_i ≤ 1`, **and the hypothesis `KL(λ ‖ π) ≤ N²`**:
    `E_λ[z z^T] ⪰ N^{-16} I` (`IsSupportMin.posSemidef_moment_sub`), and Parts (c) and (d)
    hold for the minimizing pair without a floor hypothesis (`IsSupportMin.variance_le`,
    `IsSupportMin.trace_mul_sub_two_le`). **The bounds on the potential and Part (a)**
    (`Bounds/CubeRootRank/PotentialBounds.lean`): `6 d ℓ ≤ Φ(E)` for every frame
    (`SupportFrame.six_mul_le_pot`), and for sign vectors (`|u_i a| ≤ 1`) in at most `N + 1`
    coordinates with `ℓ = log(2N + 2)`, `Φ(E) ≤ 8 d ℓ` (`SupportFrame.pot_le`; the proof uses
    the integer Gram matrix of the lattice basis in place of the paper's Hadamard bound). For
    a minimizing pair, sign vectors, `N ≥ 1`, `ε = N^{-100}`, `V > 0` and a prior with
    `π_i > 0`, `∑ π_i = 1`: `KL(λ ‖ π) ≤ 117 (N + 1) log(2N + 2) / V`
    (`IsSupportMin.klSum_le`) and `log(λ_i / π_i) ≤ 118 (N + 1) log(2N + 2) / V` on `E`
    (`IsSupportMin.log_div_le`); this is the paper's `O(k log 2n)` with `k = n / V`. For
    `N ≥ 1000` and `1 ≤ V ≤ N` this gives `KL(λ ‖ π) ≤ N²`, so the floor
    `E_λ[z z^T] ⪰ N^{-16} I` holds with no hypothesis on `KL`
    (`IsSupportMin.posSemidef_moment_sub_of_sign`). The paper's `V = n^{2/3} / 10^4` is at
    least one only for `n ≥ 10^6`. **Evaluation vectors**
    (`Bounds/CubeRootRank/Evaluation.lean`): for a real `m × k` matrix `C`,
    `spanEval u C i = C^T u_i` is a `k`-tuple of real combinations of the coordinate functions
    `i ↦ u_i(a)`; for a frame of `E` it equals `G^T z_i` on `E` with `G = F.evalMat C`
    (`SupportFrame.evalMat_transpose_mulVec_vec`). For a minimizing pair, sign vectors in at
    most `N + 1` coordinates, `N ≥ 1000`, `ε = N^{-100}`, `ℓ = log(2N + 2)`, `1 ≤ V ≤ N`, a
    prior with `π_i > 0`, `∑ π_i = 1`, and evaluation vectors with `E_λ[e e^T] = I`:
    `‖e(i)‖² ≤ N^{20}` on `E` (Part (b), `IsSupportMin.spanEval_dotProduct_le`),
    `Var_λ(e^T A e) ≤ 4 V tr(A²)` for symmetric `A` (Part (c),
    `IsSupportMin.spanEval_variance_le`), and `tr[Π (E_ρ[e e^T] - 2I)] ≤ 10 V · KL(ρ ‖ λ)` for
    laws `ρ` on `E` and `0 ≤ Π ≤ I` (Part (d), `IsSupportMin.spanEval_trace_mul_sub_two_le`).
    **The preparation lemma, assembled** (`Bounds/CubeRootRank/RegularMarginal.lean`,
    unconditional): **`CubeRootRank.exists_isRegularMarginal`**. For finite `X`, `Y`, a sign
    matrix `S : X → Y → ℤ` (`|S x y| ≤ 1`) whose real matrix has rank at most `N + 1`,
    `N ≥ 1000`, a probability law `π` on `X` (zero weights allowed) and `1 ≤ V ≤ N`, there is
    a law `λ` on `X` vanishing where `π` vanishes with `IsRegularMarginal S π V N λ`:
    `KL(λ ‖ π) ≤ 117 (N + 1) log(2N + 2) / V` and
    `log(λ_x / π_x) ≤ 118 (N + 1) log(2N + 2) / V` where `λ_x > 0` (Part (a)); and for every
    `k` and real `Y × k` matrix `C`, with `e(x) = C^T S_x` (combinations of the functions
    `x ↦ S(x, y)` for all `y`) and `E_λ[e e^T] = I`: `‖e(x)‖² ≤ N^{20}` where `λ_x > 0` (Part
    (b)), `Var_λ(e^T A e) ≤ 4 V tr(A²)` for symmetric `A` (Part (c)), and
    `tr[Π (E_ρ[e e^T] - 2I)] ≤ 10 V · KL(ρ ‖ λ)` for laws `ρ` vanishing where `λ` vanishes and
    `0 ≤ Π ≤ I` (Part (d)). The coordinates are `d ≤ N + 1` columns of which every column is a
    real combination (`exists_spanning_columns`). The other margin is the statement for the
    transposed matrix. Differences from the paper: `N ≥ 1000` for "`n` sufficiently large";
    `V` is any real in `[1, N]` in place of `n / (10^4 n^{1/3})` (which lies in this range
    for `n ≥ 10^6`); explicit constants `117`, `118`, `10`; Part (d) with a test matrix in
    place of the positive part `tr[(E_ρ[e e^*] - 2I)₊]` (the case of the positive spectral
    projection, not formalized). Uniqueness of `A_E` and independence of `Φ(E)` from the
    lattice basis are not formalized and not needed. The assembly (`preparedRectBound`) uses
    Parts (a), (b) and (c).
  - **Singular coordinates, the mixed identity and the anchor lemma**
    (`Bounds/CubeRootRank/SingularCoordinates.lean`, `SingularExistence.lean`, `SingularRank.lean`,
    `NuclearNorm.lean`, `TraceSeparation.lean`,
    `AnchorFamily.lean`, `AnchorEstimate.lean`; the paper's Definition "Singular coordinates and
    coefficient lists" and Lemmas "The mixed identity" and "Simultaneous tensor estimates for row
    or column differences"). `SingularCoords S μ ν r` is the data of a weighted singular
    expansion of a sign matrix: positive `σ_k`, vectors `u_x, v_y ∈ ℝ^r` with
    `S(x, y) = u_x^T Σ v_y` and `E_μ[u u^T] = E_ν[v v^T] = I` for positive probability laws
    `μ`, `ν`; `tr Σ² = 1` and `‖Σ u_x‖ = ‖Σ v_y‖ = 1` are derived, the `u_x` are evaluation
    vectors `spanEval` of `S` (`SingularCoords.u_eq_spanEval`), and such coordinates exist for
    every sign matrix and positive laws, with `r ≤ |Y|` (**`exists_singularCoords`**). The number
    of coordinates is the real rank: `rank S ≤ r` (`SingularCoords.rank_le`) and `r ≤ rank S`
    (`SingularCoords.le_rank`), so `r = rank S` (**`SingularCoords.eq_rank`**), and coordinates
    with exactly `rank S` coordinates exist (**`exists_singularCoords_rank`**). For coefficients `c` at an
    anchor `x`, `coefVec`, `coefMat`, `coefRows` are the paper's `B_{xi}`, `A_{xi}`, `B_x`.
    **`SingularCoords.mixed_identity`**:
    `P_{ij} + S(x, y) L_{ij} + 2 Q_{ij} = 2 v_y^T A_{xi} Σ^{-1} C_{yj} + 2 u_x^T D_{yj} Σ^{-1} B_{xi}`
    for all lists. **`CubeRootRank.exists_goodAnchors`**: if `V ≥ 1` and
    `Var_μ(u^T F u), Var_ν(v^T F v) ≤ V tr(F²)` for all symmetric `F`, there is a positive
    semidefinite `Q` of trace one and, on the rows or on the columns, a set of anchors of mass at
    least `3/4` at each of which, for every finite list of coefficients,
    `‖B_x‖_*² ≤ 10^5 (V tr Y_x + tr[Σ^{-1} Y_x] + r ∑_i tr[A_{xi} Σ^{-1} Q Σ^{-1} A_{xi}])`
    (`GoodAnchor`), where `Y_x = B_x^T B_x` and `‖·‖_*` is the nuclear norm (`nuclearNorm`, the
    sum of the square roots of the eigenvalues of `B^T B`). Tools proved on the way:
    `exists_polar` (the polar factor `R` with `B^T R = (B^T B)^{1/2}`), and the minimax step
    `exists_mem_quadForm_le` (for `c > 0`, a nonempty convex set of symmetric matrices that
    contains, for every trace-one positive semidefinite `Q`, some `K` with `tr[Q K] < c`,
    contains some `K` with `K ⪯ (c - δ) I` for some `δ > 0`). Differences from the paper: the singular coordinates are a structure, built
    from the eigendecomposition of `G^T G`, and their number is shown to be `rank S` afterwards
    (`SingularCoords.eq_rank`); the compactness and
    closest-pair argument is replaced by the Hahn–Banach theorem; `v v^T` is centered at `I`
    rather than at its mean under the mixture, and Cauchy–Schwarz is used without square roots,
    so the constants inside the proof differ (the constant `10^5` of the statement is the
    paper's). If `r ≤ 10^5 V` every anchor satisfies the inequality (`goodAnchor_of_le`). The
    assembly derives the variance hypotheses from Part (c) of `exists_isRegularMarginal`
    (`exists_preparedCoords`, with `4V`).
  - **The finite Gaussian Gram representation** (`Bounds/CubeRootRank/GaussianGram.lean`,
    unconditional). The Gram matrix of `g_a(z, w) = exp(-a ‖z - w‖²)` on finitely many distinct
    points is positive definite for `a > 0` (`gaussGram_posDef`); the features are the columns of
    its square root, and the finite interpolation maps are the matrices `interp a z S i`. These are
    the paper's maps `J_{i,a}` up to a linear isometry of `ℝ^X` into the paper's Hilbert space (next
    entry).
    Finite forms of the lemma "Comparison of two interpolation maps": the interpolation equation
    (`gaussFeat_mul_interp`), the norm bounds (`sq_le_interp`, `interp_le_of_affine`), the
    factorization `g_c(z_i, z_x) J_{i,a} = A_i V_x J_{x,b}` for `a > b > 0`, `c = ab/(a-b)`, with
    isometries `V_x` and co-isometries `A_i` (`interp_factor`), and
    `J_{i,a}^* J_{i,a} ≤ J_{i,b}^* J_{i,b}` (`interp_gram_antitone`). Also the degree-two test
    vector (`vecMulVec_le_gaussGram_quadratic`) and the truncation tail
    (`gaussGram_tail_diag_le`, `trace_compress_weighted_le`, `sum_sq_sqrt_weighted_le`) of the lemma "Simultaneous
    conditional-variance bounds". Used by the comparison of anchors and the prediction lemmas
    below.
  - **The interpolation maps in the paper's Hilbert space** (`Bounds/CubeRootRank/GaussianFock.lean`,
    unconditional; the paper's Definition "Gaussian interpolation maps" and Parts (a), (b), (d) of
    the lemma "Comparison of two interpolation maps"). `Fock ι` is the Hilbert direct sum of the
    tensor powers `(ℝ^ι)^{⊗l}` (`lp` of `EuclideanSpace ℝ (Fin l → ι)`), and `IsGaussFeat a ξ`
    says that `ξ(z) = e^{-a‖z‖²} ⊕_l (2a)^{l/2} z^{⊗l} / √(l!)`. For `a > 0` such a map exists
    (**`exists_isGaussFeat`**) and `⟨ξ(z), ξ(w)⟩ = exp(-a ‖z - w‖²)` (**`IsGaussFeat.inner_eq`**).
    `featSpan ξ` is the closed span `H_a`, and `IsMinNormInterp a ξ z S i J` says that each
    `J v` is the minimum-norm solution in `H_a` of `⟨ξ(z_h), J v⟩ = g_a(z_h, z_i) s_h^T v`. For
    `a > 0` and distinct points: `featMap a ξ z`, `c ↦ ∑_k ((gaussFeat a z)⁻¹ c)_k ξ(z_k)`,
    preserves inner products (**`inner_featMap`**) and sends column `h` of `gaussFeat a z` to
    `ξ(z_h)` (`featMap_col`); `interpH = featMap ∘ interp` is the minimum-norm interpolant
    (**`isMinNormInterp_interpH`**), and every map with that property is `interpH`
    (**`IsMinNormInterp.eq_interpH`**), so `J_{i,a}` is well defined and linear (Part (a));
    and `⟨J_{i,a} v, J_{i,a} w⟩ = (interp a z S i v) · (interp a z S i w)`
    (**`IsMinNormInterp.inner_eq`**, `inner_interpH`). Parts (b) and (d) in the paper's form follow:
    `interpH_anchor_bounds` and `norm_sq_interpH_antitone` (`‖J_{i,a} v‖² ≤ ‖J_{i,b} v‖²` for
    `a > b > 0`). Part (c) is proved only in the finite realization (`interp_factor`), which is
    what the Lean proofs of Part (d) and of the comparison of anchors use.
  - **Comparison of anchors** (`Bounds/CubeRootRank/Interpolation.lean`, `ProjectionOverlap.lean`,
    `OverlapScale.lean`; the paper's Definition "Gaussian interpolation maps" and Lemmas
    "Comparison of two interpolation maps" and "A scale with overlapping row projections").
    For a scale `a > 0`, distinct rows `h ↦ s_h` (the matrix `S` injective) and the points
    `z_h = W s_h / 2` with `W` symmetric and invertible, **`interp_anchor_bounds`** gives `(s_i^* v)² ≤ ‖J_{i,a} v‖² ≤ (s_i^* v)² + 2 ‖W⁻¹ v‖² / a`;
    with `GaussianGram.lean` this completes parts (a)–(d) of the comparison lemma in the finite
    Gram realization. `trace_transpose_mul_mul_sq_le` is the nuclear-norm product inequality in
    dual form (`A : m × k`, `B : k × n`, `U : m × n` with `U U^T ⪯ I`:
    `tr(U^T A B)² ≤ ‖A‖_HS² ‖B‖_HS²`); `trace_sub_mul_sub_le_trace_signMat_mul` is the trace
    pairing `tr((X - Y)²) ≤ tr(sign(X - Y)(X² - Y²))` for positive semidefinite `X`, `Y`;
    **`overlap_ge_of_factor`** is the overlap estimate from a block factorization;
    **`levelProj_overlap_ge`** is the estimate for the right singular projections of `J_{i,a} U`
    and `J_{i,b} U` at thresholds `λ`, `λ/8`, for distinct points, `0 < b < a`, nonnegative
    weights and `λ > 0`, under two hypotheses: the expected rank at `(b, λ/8)` is at most twice
    that at `(a, λ)`, and the tail estimate (the paper's (25), with constant `6`). With
    `L = ⌈log₂(4d)⌉`, `a_j = t(2 - j/L)`, `λ_j = 8^{-j}/(16d)`, `r_j = ∑_i μ_i tr P_{ij}`:
    **`scaleProj_overlap_ge`** shows that for distinct points `z`, `t > 0` and a probability law
    `μ` with `r_0 > 1/2`, every `j ≤ L` maximizing `2^{-j} r_j` satisfies `j < L` and `∑_{i,x} π_{ix} tr(P_{ij} P_{x,j+1}) ≥ r_j / 5`, where `π_{ix} = ((K^{1/2})_{ix})²`,
    `K_{ix} = √(μ_i μ_x) g_c(z_i, z_x)`, `c = a_j a_{j+1}/(a_j - a_{j+1})`, and both marginals of
    `π` are `μ` (`sum_coupling_right`, `sum_coupling_left`); **`exists_scale_overlap`** bundles
    this with the existence of a maximizer; `inv_scaleLam_le` is `λ_L⁻¹ ≤ 2^{13} d^4` for `d ≥ 1`.
    Differences from the paper: stated for arbitrary distinct points `z`, any `S`, any `U` (the
    paper's `D^{-1/2}`, `D ⪰ I`) and `t > 0`; the paper's hypothesis `μ{P_{i0} ≠ 0} > 1/2`
    enters through its consequence `r_0 > 1/2` (`half_lt_scaleRank_zero`); the nuclear norm
    appears only in dual form; spectral projections are taken with `cfc`. The potential and its
    bounds are the next entry.
  - **The transport potential** (`Bounds/CubeRootRank/TransportPotential.lean`,
    `TransportStep.lean`; the potential of the paper's lemma "A scale with overlapping row
    projections" and the first estimate of the proof of the lemma "From local predictions to a
    rectangle"). `transportPot μ t z S U = ∑_{j ≤ L} 2^{-j} ∑_i μ_i log det(1 + λ_j^{-2}
    B_{ij}^T B_{ij})` with `B_{ij} = J_{i,a_j} U`; among factors with `d` columns it depends on
    `U` only through `U U^T` (`transportPot_congr`), so it is `F(μ, D)` for any square
    `U U^T = D⁻¹` (the number of columns fixes `L`, `a_j`, `λ_j`).
    **`log_two_mul_le_transportPot`**: `(log 2) 2^{-j} r_j ≤ F` for every `j ≤ L` and `μ ≥ 0`.
    **`transportPot_le`**: for distinct points, `t > 0`, a probability law, `1 ≤ d ≤ n + 1` and
    the operator bound `(J_{i,t} U)^T (J_{i,t} U) ⪯ 4`, every `R ≥ max_l 2^{-l} r_l` gives
    `F ≤ 320 log²(2n) R + 1` (`transportPot_le_scale` keeps the scales). The operator bound is
    derived from the paper's hypotheses (`z_h = W s_h/2`, `W ⪰ 1`, distinct `‖s_h‖ ≤ 1`,
    `D ⪰ 1`, `a ≥ 1`) in `pot_levelGram_anchor_le_four`, and **`transportPot_anchor_bounds`**
    states both bounds under them. **`transportPot_step`**: for positive definite `D`,
    `U U^T = D⁻¹`, `t > 0`, a probability law with `r_0 > 1/2` and a maximizing `j`, with
    `π = coupling μ c z` (`c = a_j a_{j+1}/(a_j - a_{j+1})`), `μ'_x = π_{·x}/μ_x` and any
    `U'_x U'_x^T = (D + λ_L^{-2} J_{x,t}^T J_{x,t})⁻¹`: `j < L`, each `μ'_x` is a probability
    law, and `∑_{μ_x > 0} μ_x F(μ'_x, U'_x) ≤ F(μ, U) - 2^{-j} r_j / 20`
    (`exists_transportPot_step` adds the maximizer, `exists_transportStep_factor` the factors
    `U'_x`). The matrix core is `pot_log_det_drop`: `log det(1 + λ^{-2} B Y⁻¹ B^T) ≤
    log det(1 + λ^{-2} B B^T) - tr(Q P)/4` for a projection `Q`, `Y ⪰ 1 + Q` and the spectral
    projection `P` of `B^T B` at `λ²`. Differences from the paper: any square factor `U` of `D⁻¹`;
    `R` is any upper bound on the `2^{-l} r_l`; explicit constant `320`; the operator bound
    is derived with `‖s_h‖ ≤ 1` in place of `= 1`; the step needs only `D ≻ 0`; the expectation
    over anchors is a sum over `μ_x > 0`. `scaleRank` is computed from the given factor `U`;
    its invariance under `U ↦ U O` is not proved.
  - **One observation for all binary linear tests** (`Bounds/CubeRootRank/Prediction.lean`,
    `PredictionInformation.lean`; the paper's lemma "Simultaneous conditional-variance bounds").
    For nonnegative weights `μ` on a finite set, points `w_y` and a scale `L > 0`,
    `obsCoupling μ w L x y = ((K^{1/2})_{xy})²` with
    `K_{xy} = √(μ_x μ_y) exp(-‖w_x - w_y‖² / (2L))` has both marginals equal to `μ`
    (**`sum_obsCoupling`**, **`sum_obsCoupling_left`**). For the same weights and points this
    unbinned coupling is the coupling `coupling μ c w` of the comparison of anchors at
    `c = 1/(2L)` (`obsCoupling_eq_coupling`); the two lemmas use it at different scales (here
    `L ≥ 1` for Part (a), there `c = a_j a_{j+1}/(a_j - a_{j+1})`).
    `binCoupling bin μ w L` gives the joint weights of `Y` and the observation `(B, Z_B)` for a
    partition into bins; their total mass is `∑_y μ_y`, so they form a joint probability law,
    and the expectations below are expectations, when `μ` is a probability law (`IsLaw μ`). Part (b), **`condVar_binCoupling_le`**: for vectors `g_j` with
    `⟨g_j, w_y⟩ ∈ {0, 1}`, scalars `c_j` and any `m`,
    `E[Var(⟨∑ c_j g_j, w_Y⟩ ∣ B, Z_B)] ≤ 4 L² E[‖X(w_Y - m, ·, ·)‖_HS²]` with
    `X = ∑ c_j g_j^{⊗3}`, for every `L > 0`, every finite partition and repeated points. Part
    (a), **`mutualInfo_dyadic_le`**: for `r ≥ 2`, a probability law on at most `2^r` points in
    dimension at most `r + 1` with `‖w_y‖ ≤ r^{10}` and `L ≥ 1`, the dyadic observation
    satisfies `I(Y; B, Z_B) ≤ 28 (1 + E‖w‖² / L) log²(2r)` (nats; on the joint law of two random
    variables `mutualInfo` is `ln 2` times the library's `FinDist.mutualInfo`, by
    `mutualInfo_law_eq` in the next entry). The chain rule for the
    bins is **`mutualInfo_binCoupling`** (a Shannon identity when `μ` is a probability law).
    Differences from the paper: the constant `28` is explicit; the information bound splits the
    defining sum over an exceptional set instead of using data processing and a general chain
    rule; weights may vanish; the bin alphabet is `Fin (20r + 1)`; the paper's isometry argument
    is replaced by `exists_mulVec_eq_of_vecMulVec_le_sq`.
  - **Relative entropy and information** (`Bounds/CubeRootRank/InformationIdentities.lean`,
    unconditional; Parts (b)–(d) of the paper's Lemma "Relative entropy and information"), for
    nonnegative weights and in nats. **`klSum_prod_chain`**, the chain rule: if
    `supp ρ ⊆ supp π`, then
    `KL(ρ_XY ‖ π_XY) = KL(ρ_X ‖ π_X) + ∑_x ρ_X(x) KL(ρ_{Y|x} ‖ π_{Y|x})`.
    **`klSum_prod_eq`**: if `supp p_Y ⊆ supp α` and `supp p_Z ⊆ supp β`, then
    `KL(p_YZ ‖ α ⊗ β) = I(Y; Z) + KL(p_Y ‖ α) + KL(p_Z ‖ β)`. **`mutualInfo_eq_entropy_sub`**:
    `I(Y; Z) = H(Y) − H(Y | Z)` with `H(Y) = −∑ p_Y log p_Y` and
    `H(Y | Z) = −∑ p(y, z) log(p(y, z) / p_Z(z))`. **`mutualInfo_law_eq`**: for random variables
    `A`, `B` on a finite probability space, `mutualInfo` of their joint law is `log 2` times
    `FinDist.mutualInfo μ A B` (bits), which connects the cube-root files with the library's
    information theory. Part (a)'s nonnegativity is `Terminal.klSum_nonneg`, for laws with
    `supp ρ ⊆ supp π` (otherwise the paper's divergence is `+∞`, while `klSum` is a real number
    that can be negative), Part (e) is
    `mutualInfo_fiberCompose` (next entry), and Part (f) is proved for `B = g(Y)`, the case the
    paper uses (`mutualInfo_signObs_le`). Data processing (the rest of Part (a)) and Part (f) for
    a general two-valued `B` are not formalized; the Lean proofs do not use them.
  - **Recursive prediction at one anchor** (`Bounds/CubeRootRank/ObservationCompose.lean`,
    `RecursivePrediction.lean`; the paper's lemma of that name). `fiberCompose`, `refineObs`
    and `recObs` compose the observation with dyadic bins on the fibers of the previous
    observations. **`mutualInfo_fiberCompose`** is the chain rule
    `I(Y; Z, U) = I(Y; Z) + ∑_z Pr[Z = z] I(Y; U ∣ Z = z)` (an identity for nonnegative
    weights, a Shannon identity for total mass one), `condVar_fiberCompose_le` says that
    refinement does not increase the averaged conditional variance, and
    **`condVar_recObs_le`** is the iteration. Let `μ` be nonnegative weights, `E[f] = ∑_y μ_y f(y)`,
    `L > 0`, points `w_i(y)` and binary tests `g_{ij}` with `⟨g_{ij}, w_i(y)⟩ ∈ {0, 1}` for every
    `i`, `j`, `y`, and `E_0, κ, δ ≥ 0`. If `E[⟨u, w_0⟩²] ≤ E_0 ‖u‖²` for all `u`, and for every
    step `i` and direction `h` one choice of coefficients `c` satisfies both
    `‖X_c‖_HS² ≤ κ ‖h‖²` (`X_c = ∑_j c_j g_{ij}^{⊗3}`) and
    `E[(⟨h, w_{i+1}⟩ - ⟨∑_j c_j g_{ij}, w_i⟩)²] ≤ δ ‖h‖²`, then
    `E[Var(⟨u, w_n⟩ ∣ Z_n)] ≤ (q^n E_0 + 2δ ∑_{i<n} q^i) ‖u‖²` for all `u`, with `q = 8 L² κ`.
    **`IsAnchorRec k ρ W σ a F`** is the recursion for the matrices `F_i`
    (`F_0 = W²`, `z^T F_{i+1} z = ‖W z‖² + min_c {k c^T N_i^{∘2} c + k² c^T N_i^{∘3} c +
    ρ ‖Σ⁻¹(z - ∑_t c_t a_t)‖²}`, `N_i = (a_t^T F_i a_{t'})`, minimum attained);
    **`exists_isAnchorRec`** (least squares as an orthogonal projection) gives existence for
    `k, ρ ≥ 0`, symmetric `W` and a positive diagonal `σ`, and `IsAnchorRec.unique` uniqueness; under the same
    hypotheses `0 ⪯ F_i ⪯ F_{i+1}` (`IsAnchorRec.nonneg_and_le`, `IsAnchorRec.mono`), and if
    moreover `W ⪰ I` then `F_i ⪰ I` (`IsAnchorRec.one_le`; with `W = 0` the recursion has
    `F_0 = 0`).
    **`recursivePrediction`**: with `k = 10^4 r^{1/3}`, `D = 10^8 r / k`, `L = D / k`,
    `ρ = r^{10}`, for `r ≥ 2`, a probability law on at most `2^r` points, `d ≤ r + 1`,
    `E[v v^T] = I`, `‖v_y‖ ≤ r^{10}`, `⟨s_t, v_y⟩ = ±1`, `W ⪰ I`, `0 < σ ≤ 1`, one anchor `t₀`
    used both in the recursion (the hypothesis `IsAnchorRec k ρ W σ (anchorVec s t₀) F`, where
    `anchorVec s t₀ t = (s_{t₀} - s_t)/2`) and in the predicted vectors
    (`S_y = ⟨s_{t₀}, v_y⟩`), roots `R_i^T R_i = F_i`, `w_i = S (R_i⁻¹)^T v` and `tr F_1⁻¹ ≤ D`,
    the observation `Z` after
    `⌈log r⌉` steps has `I(Y; Z) ≤ 112 k log³(2r)` and `E[Var(⟨u, w_{j*}⟩ ∣ Z)] ≤ 4 r^{-10} ‖u‖²`
    for all `u`, `j* = 1 + ⌈log r⌉`; `recursivePrediction_sqrt` is the same with
    `R_i = F_i^{1/2}`. The contraction factor `8 (L/k)² = 8 · 10^{-8}` is `cube_params`.
    Differences from the paper: explicit constants (`r ≥ 2`, `112`); `F_i` characterized by a
    predicate; tensor norms written through Gram matrices; arbitrary roots of `F_i`; the
    covariance bound as a quadratic form. The diagonal `Σ` is positive, as in the paper:
    `exists_isAnchorRec` assumes `0 < σ` (its one-step lemma `exists_anchorStep` needs only
    `σ_α ≠ 0`), and the residual cost is `‖Σ⁻¹(z - M_1)‖²` (`residCost_eq_of_pos`). In the application the hypothesis `tr F_1⁻¹ ≤ D` is proved by
    `anchorRec_trace_le` (the assembly, last entry below). The checks include an `r = 8` instance with every hypothesis proved
    in which the constant observation fails Part (b).
  - **Truncation, choice of the next anchor and the number of updates**
    (`Bounds/CubeRootRank/TransportTruncation.lean`, `TransportIteration.lean`; the middle of the
    proof of the lemma "From local predictions to a rectangle"). For a row law `μ`, a matrix `S`
    whose rows and columns have squared norms `μ` (`π_ix = S_ix²`; in the paper `S = K^{1/2}`,
    `π = coupling μ c z`), an orthogonal projection `E` and a threshold `T > 0`, the deleted
    pairs (`π_ix > 4 μ_i E_xx`), the anchors above the threshold (`E_xx > T μ_x`) and the
    anchors losing more than half their mass remove mass at most `4‖S(I−E)‖_HS²`, `tr E / T` and
    `2δ` (`truncExcMass_le`, `sum_trunc_threshold_le`, `sum_trunc_lossy_le`,
    `sum_sub_truncMass_le`). **`exists_anchor_bounded_ratio`**: for an affine potential
    `ν ↦ ∑_i ν_i φ x i` per anchor with `|φ| ≤ M`, current potential `F₀ ≤ M`, `R > 0`,
    `∑_{i,x} π_ix φ x i ≤ F₀ − R/20` and `80 M (12 ε + tr E / T) ≤ R` (`‖S(I−E)‖_HS² ≤ ε`),
    some anchor with `μ_x > 0` has a conditional law `ν` of the remaining pairs with
    `ν ≤ 8 T μ` and potential at most `F₀ − R/40`. **`exists_anchor_bounded_ratio_paper`** takes
    the Gaussian kernel, `s = ⌈100(1 + cC² + log n)⌉`, `N = (d+1)^s`, `T = N n^{40}`,
    `‖z_i‖ ≤ C/2`, `0 ≤ c ≤ 4tL` (the paper's `c`, `transport_coupling_scale_le`), `t ≥ 1`,
    `d ≤ n+1`, under `80M(12n^{-90} + n^{-40}) ≤ R`, and gives ratio `≤ 8Nn^{40}` with
    `log(8Nn^{40}) ≤ 4800(1+C²) t log²(2n)` (`trunc_log_ratio_le`).
    **`transport_iterations_le`**: if `R_k > 1/2`, `(log 2)R_k ≤ F_k ≤ ΛR_k + 1` and
    `F_{k+1} ≤ F_k − R_k/40` while running, `F_0 ≤ B` and `log 2 ≤ 2B`, then the number of
    updates is at most `1 + 40(Λ+2) log(2B/log 2)` (`O(log³(2n))` for `Λ = O(log²)`,
    `B = O(n log²)`). **`exists_transport_stop`**, **`exists_transport_stop_logRatio`**: for an
    abstract state space with a step relation, the run itself is exported (a sequence from `s₀`
    of running states joined by legal updates, stopped at index `m`), `m` is at most this bound,
    and, for a per-update ratio `ρ ≥ 0`, the final law is at most `ρ^m` times the initial one;
    for `ρ ≥ 1` (`exists_transport_stop_logRatio`) every row set `A` with positive final
    mass has `−log μ₀(A) ≤ (1 + 40(Λ+2) log(2B/log 2)) log ρ − log μ_final(A)`. Differences
    from the paper: the potential enters abstractly (affine in the row law, per-row bound `M`),
    and its bounds and `R > 1/2` while running are hypotheses; explicit constants (`4800`,
    contraction `1 − 1/(40(Λ+2))`); `N = (d+1)^s` in place of `(d+1)^{s+1}`.
  - **The terminal rectangle** (`Bounds/CubeRootRank/JointObservation.lean`,
    `PosteriorSelection.lean`, `TerminalRectangle.lean`; the end of the proof of the lemma "From
    local predictions to a rectangle"). **`mutualInfo_jointObs_le`**: observations taken
    conditionally independent given a positive law `μ_Y` (`jointObs`) satisfy
    `I(Y; Z) ≤ ∑_k I(Y; Z_k)`, and the joint observation refines each one
    (`condVar_jointObs_le`). With `C_* = posteriorCov` (`E[Cov(v_Y ∣ Z)]`),
    **`trace_termD_mul_posteriorCov_jointObs_le`** gives `tr[(I + c ∑ J_k^T J_k) C_*] ≤ d + 1`
    when `E[v v^T] = I`, `c ≥ 0` and `c ∑ tr[J_k C_k J_k^T] ≤ 1`. **`exists_posterior_good`**
    picks one posterior `ρ` with `KL(ρ ‖ μ_Y) ≤ 4 I + 1` and averaged sign error at most `4B`.
    **`exists_rect_of_termSignErr_le`** takes at most `d` basis rows and gives `A × Y'`
    monochromatic with `ρ(Y') ≥ 3/4`. **`exists_terminal_rectangle`** (and
    `exists_terminal_rectangle_of_scaleProj`, with the interpolation maps and
    `G ⊆ {P_{i0} = 0}`): if `2^30 m d^9 ≤ n^10`, `I(Y; Z_{x_j}) ≤ b`,
    `tr[J_{x_j} C_{x_j} J_{x_j}^T] ≤ 16 d n^{-10}` and `U^T (I + λ_L^{-2} ∑_j J^T J) U = I`, then
    every `G` with `‖U^T s_i‖ ≤ 1/(16d)` contains `A` with `μ_X(A) ≥ (7/16) μ_X(G)`, and there is
    a column set `Y'` with `S` constant on `A × Y'` and `-log μ_Y(Y') ≤ (16/3)(m b + 1)`
    (`‖U^T s_i‖` is the paper's `‖U s_i‖` for its symmetric `U = D^{-1/2}`).
    Differences from the paper: "n sufficiently large" is the explicit `2^30 m d^9 ≤ n^10`; the
    hypotheses are needed only at the selected anchors; `μ_X(G) ≥ 1/2` is not assumed; `U` is
    any matrix with `U^T D U = I`; `μ_Y` is positive everywhere; explicit constants.
  - **From local predictions to a rectangle, assembled** (`Bounds/CubeRootRank/TransportRectangle.lean`;
    the paper's Lemma 3.11 as one statement). **`exists_transport_rectangle`**: for `n ≥ 2`,
    `d = |ι| ≤ n + 1`, distinct rows with `‖s_i‖ ≤ 1`, `W ⪰ I`, `‖W s_i / 2‖ ≤ C/2`, `t ≥ 1`, a
    positive law `μ_Y`, `S_iy = s_i^T v_y = ±1`, `E[v v^T] = I`, for every row `x` an observation
    with `I(Y; Z_x) ≤ b` and `tr[J_{x,t} C_x J_{x,t}^T] ≤ 16 d n^{-10}`, and the size condition
    `2^30 (105000 log³(2n)) d^9 ≤ n^10`: every probability law `μ_X` on the rows admits a
    rectangle `A × Y'` on which `S` is constant, with `μ_X(A) μ_Y(Y') > 0` and
    `-log(μ_X(A) μ_Y(Y')) ≤ 504000000 (1 + C²) t log⁵(2n) + 560000 b log³(2n) + 8`. The size
    condition holds for every `n ≥ 2^130` and `d ≤ n + 1` (`transport_size_of_le`), so
    **`exists_transport_rectangle_of_le`** states the lemma under `n ≥ 2^130` alone. The proof runs
    the paper's iteration on concrete states (row law, list of anchors, square `U` with
    `U U^T = D⁻¹`), from `μ_X` and `D = I` until `G = {i : P_{i0} = 0}` has mass at least `1/2`
    (**`exists_transport_terminal_state`**): at most `105000 log³(2n)` updates
    (`transport_count_le`), each (**`exists_transport_update`**) with likelihood ratio at most
    `exp(4800 (1 + C²) t log²(2n))` and decrease `R/40` of `transportPot`
    (`R = transportRad = max_j 2^{-j} r_j`); it then applies `exists_terminal_rectangle_of_scaleProj`
    to the same anchors and the final `U`, and transfers the row mass back to `μ_X`
    (`transport_original_mass`). Glue: `transport_factor_iff` (`U U^T = D⁻¹ ↔ U^T D U = I` for
    positive definite `D`), `abs_transportRowPot_le` (each row contributes at most
    `320 log²(2n) d + 1`), `transport_running_bounds`, `transport_deletion_budget`. Differences
    from the paper: explicit constants; "n sufficiently large" is `n ≥ 2` plus the size
    condition; `‖s_i‖ ≤ 1` and `t ≥ 1` (the paper: unit rows, `t ∈ [1, n]`), and
    `C ≤ C_0 log^{K_0}(2n)` is not needed; `d ≥ 1` and `b ≥ 0` are derived; the Hilbert–Schmidt
    bound in squared trace form; `U` any square factor of `D⁻¹`; the per-update ratio bounded by
    `exp(4800 (1 + C²) t log²(2n))` in place of `8 N n^{40}`. The hypotheses on the observations
    are supplied in the assembly (last entry below). The checks prove every hypothesis of an
    instance (`n = 1024`, `d = 1`, one row, perfect observations; the rectangle is nonempty).
  - **Lemma 3.13 and the main theorem, assembled** (`Bounds/CubeRootRank/AnchorTrace.lean`,
    `SignRefinement.lean`, `AnchorInterpolation.lean`, `AnchorSelection.lean`,
    `PreparedCoordinates.lean`, `ProductRectangle.lean`; the proof of the paper's lemma "A
    monochromatic rectangle under a product law" and of Theorem 3.1; analytic milestone 7).
    **`anchorRec_trace_le`** ((48)–(54)): at an anchor `x₀` satisfying inequality (7)
    (`GoodAnchor σ w V Q x₀`, `V ≥ 0`, `Q ⪰ 0`), with `σ > 0`, `∑ σ² = 1`, `W` symmetric,
    `W² = I + Σ⁻¹QΣ⁻¹ + Σ⁻²/r`, `k > 0`, `ρ ≥ 1` and `F` the recursion `IsAnchorRec k ρ W σ a F`
    for `a_t = (s_{x₀} - s_t)/2`, `s_t = Σ w_t`:
    `tr F_1⁻¹ ≤ 2·10^5 (4V + 2√r + 2 + r/k) + 2`; with `V = 4n/k`, `r ≤ n + 1` and
    `n ≥ 2^130` this is at most `D_0 = 10^8 n/k` (`cube_trace_param_le`). `GoodAnchor.comp`
    restricts (7) to a subfamily of rows. **`signObs`** ((55)) refines an observation by the sign
    `⟨s₀, v_Y⟩ = ±1`: for nonnegative weights of total mass one it costs at most `log 2` nats
    (`mutualInfo_signObs_le`), its averaged posterior covariance `C` satisfies `C s₀ = 0`
    (`posteriorCov_signObs_mulVec`), and if every linear test of `⟨s_{t₀}, v⟩ (R⁻¹)^T v` has
    averaged posterior variance at most `ε‖u‖²` (`R` invertible) then `C ⪯ ε R^T R`
    (`dotProduct_posteriorCov_signObs_le`); these are the two parts of (55). **`trace_interp_le`**
    (the interpolation estimate the paper derives from (55)): for `n ≥ 2`,
    `d = |ι| ≤ n + 1`, distinct rows, `W ⪰ I` with `∑_α (z_α/σ_α)² ≤ d ‖Wz‖²`, the recursion
    with `k = 10^4 n^{1/3}`, `ρ = n^{10}`, and `C ⪰ 0` with `C s_{x₀} = 0` and `C ⪯ ε F_l`
    (`l = ⌈log n⌉ + 1`, `cubeDepth`): `tr[J_{x₀,t} C J_{x₀,t}^T] ≤ 4εd` at the common scale
    `t = 64k(2h+1)`, `h = ⌈(2l+1) log(n^{12}) / log 8⌉` (`cubeScale`, `cubeBranch`), through
    the Gram expansion with `P = n^{12}`. For `σ > 0` (assumed by every theorem about it) and
    `Q ⪰ 0`, `anchorW σ Q = (I + Σ⁻¹QΣ⁻¹ + Σ⁻²/r)^{1/2}` is symmetric with `W ⪰ I` and
    `Σ⁻² ⪯ rW²`. For singular coordinates (`σ` their singular values, `μ` their row law,
    `s_x = Σ u_x`) and `Q ⪰ 0` of trace one, the rows with `‖W s_x‖² > 17` have `μ`-mass at
    most `1/8` (`sum_filter_anchorW_le`; Markov's inequality, `E_μ ‖W s_x‖² = 3`).
    **`exists_preparedCoords`**: for a `±1` matrix of real rank at
    most `n + 1` and regular marginal laws of `S` and `S^T` (same `V`, `n`), the restriction to
    their positive supports has singular coordinates with `r ≤ n + 1` coordinates
    (`SingularCoords.le_rank`: `r` is at most the rank), the variance hypotheses of
    `exists_goodAnchors` with `4V`, and squared norms at most `n^{20}`. A Boolean matrix of real
    rank `r` with distinct rows (columns) has at most `2^r` of them (`card_le_two_pow_rank`,
    `card_le_two_pow_rank_swap`). **`exists_rect_of_rowAnchors`**: for `n ≥ 2^130`, at most
    `2^n` columns, singular coordinates with `r ≤ n + 1`, `‖v_y‖ ≤ n^{10}`, `Q ⪰ 0` of trace
    one and good anchors (with `V = 4n/k`) of row mass at least `3/4`, some rectangle on which
    `S` is constant has positive mass and
    `-log(μ(A) ν(B)) ≤ 504000000 · 18 · t log⁵(2n) + 560000 (112 k log³(2n) + log 2) log³(2n)
    + 8 + log 2` with `t = cubeScale n`. **`preparedRectBound`** proves `PreparedRectBound` with
    `C = 10^18` and `n₀ = 2^130`: both marginals are regularized with `V = n/k`, the anchor lemma
    chooses the margin (the column case is the row case for `S^T`, `SingularCoords.swap`), and
    the rectangle is moved back to the original law by the log-likelihood bound of Part (a)
    (`sum_le_exp_mul_sum`); the total is at most `10^18 n^{1/3} log⁷(2n)` (`cube_final_le`).
    **`mainBound`** = `mainBound_of_preparedRectBound preparedRectBound`. Differences from the
    paper: explicit constants and the threshold `n ≥ 2^130` for "n sufficiently large"; the
    rows kept are one representative of each class of equal sign rows among the good anchors
    with `‖W s_x‖² ≤ 17` (the paper identifies the classes), with the row law conditioned on
    them and pushed to the classes (`classLaw`); `t = cubeScale n ≤ 5000 k log²(2n)`
    (`cubeScale_le`) in place of `O(k log²(2n))`; the bound `Σ⁻¹ ⪯ √d W` is used only through
    `Σ⁻² ⪯ d W²`; the covariance after the sign is revealed is bounded as a quadratic form,
    `C ⪯ 4 n^{-10} F_l`, not through `F_l^{-1/2}`. The checks
    (`CommunicationComplexityChecks/CubeRootRankMain.lean`) restate the headline statements and
    apply the main theorem at `0/1` rank one.

- **Luo's subpolynomial log-rank bound** ([plan](plans/SUBPOLY_RANK_PLAN.md);
  [reader](../papers/Luo26/README.md)), proved, about 44,000 lines in `Bounds/SubpolyRank/` and
  `Analysis/Brouwer/`. The target statements, and the readings chosen where the paper is
  ambiguous, are in `Bounds/SubpolyRank/Interfaces.lean`.
  - **`SubpolyRank.mainBound`** (Theorem 1.1), unconditional, proves the target
    `SubpolyRank.MainBound`: one absolute constant `C > 0` such that every total `f` whose sign
    matrix has real rank `r` has `D(f) ≤ H_C(r) = exp(C √(ℓ(r) ℓ(ℓ(r))))`, with
    `ℓ(x) = max(1, ln x)` (the paper takes every logarithm to be at least one), and, under every
    product distribution, a monochromatic rectangle of mass at least `exp(−H_C(r))`.
  - **`SubpolyRank.mainBound_boolMatrix`**: the same for the real rank of the `0/1` matrix, with
    the constant doubled. **`SubpolyRank.detComplexity_le_mul_rpow`**: `D(f) ≤ δ r^ε` for every
    `ε, δ > 0` once `r` is large, i.e. the cost is `o(r^ε)`. **`SubpolyRank.subRate_le_rpow`**
    (`H_C(r) = r^{o(1)}`) and **`SubpolyRank.subRate_le_rate`** (`H_C(r)` is eventually below
    the Song–Zhang rate `r^{1/3} log⁷(2r)`).
  - **`SubpolyRank.mainBound_of_local_common`**: Theorem 1.1 from Lemma 2.1 and Proposition 2.2:
    averaging Proposition 2.2 over the row law gives the hypothesis of Lemma 2.1, bounded ranks
    use the cube-root formalization's rectangle, and the library's Nisan–Wigderson theorem
    (`SqrtRank.nisanWigdersonBound`) turns rectangles into a protocol, in place of the paper's
    citation of Lovett's Theorem 1.4.
  - **`SubpolyRank.localInterpBound`** (Lemma 2.1, §6): given common row points
    `p_i ∈ ℝ^{n₀}` of norm at most two and a common scale `a ≥ 1`, if every pair `(x, y)` of a
    set of product mass at least `c > 0` has a fit (2.1) of norm at most `M`, there is a
    monochromatic rectangle of cost `O((1 + a)ℓ⁴ + (1 + M²)ℓ³ + ℓ log(1/c))`, with
    `ℓ = log₂(16 + r² + n₀)`.
  - **`SubpolyRank.commonRowRepr`** (Proposition 2.2, §4): for every column law, common row
    points of norm at most two and parameters with `a, M, ln n₀, ln(1/c) ≤ k^C`, such that every
    row has a set of columns of mass at least `c` carrying fits of norm at most `M`. The proof
    builds the construction of §4, with the fixed point of §4.4 and the limit `ρ ↓ 0`.
  - **`SubpolyRank.hasExpFit_iff_feature`**: both results state fits in Gram form; for `a > 0`
    and `M ≥ 0` these are exactly the paper's fits `⟨w, q_a(p_i − p_x)⟩ = c_i`, `‖w‖ ≤ M`, with
    the paper's feature map `q_a` (`expFeature`, `inner_expFeature`).
  - **`SubpolyRank.Heat.heatEstimate`** (Proposition 3.1, §3) and **`SubpolyRank.twoSamples`**
    (Lemma 4.1, §5).
  - **`Brouwer.exists_fixedPoint_closedBall`** and
    **`Brouwer.exists_fixedPoint_closedBall_of_normedSpace`**: Brouwer's fixed-point theorem for
    closed balls of finite-dimensional real inner product and normed spaces, proved analytically
    (Mathlib has none). The construction of §4.4 uses the normed-space form, on a product space
    (`Construct/Append/Fixed.lean`); `SubpolyRank.brouwerBall` is the pinned Euclidean form.
  - Not formalized: Corollary 1.2 (Fourier sparsity and parity decision trees), which needs
    Hatami–Hosseini–Lovett's Theorem I.2, and Proposition 7.1 (an example showing the dimension
    condition of Lemma 4.1 is necessary up to a constant).

- **Randomized connectivity** ([plan](plans/RANDOMIZED_CONNECTIVITY_PLAN.md)), the paper's Section 5:
  - **`bconnRandomizedLowerBound`** (Theorem 5.1): there are `a > 0` and `n₀` such that every
    public-coin protocol for `BConn n`, `n ≥ n₀`, with error `ε ∈ (0, 1/3)` costs at least
    `a · n · log₂ min(1/ε, n)`. That is, `R_ε(bConn_N) = Ω(N log min(1/ε, N))`, and `ε` may
    depend on `n`.
  - **`connRandomizedLowerBound`** (Theorem 1.2): the same bound for `N`-vertex connectivity.
  - Private-coin forms. With the zero-error upper bound, the public-coin complexity at error
    `1/N` is `Θ(N log N)` (`conn_publicCoin_lowerBound_inv`, `conn_publicCoin_upperBound`).
  - The ingredients, each proved:
    - equation (5) (`shrinkFiberBound`);
    - Lemma 4.6 for arbitrary distributions (`lemma46Weighted`);
    - Lemma 5.3 (`lemma53`, `K = 7`);
    - Lemma 5.2 (`lemma52`), for every product distribution;
    - the corruption witness under the uniform distribution (`corruptionBound_bconn`);
    - an explicit small-error bound (`bconn_smallError_explicit`).
  - The final step uses the corruption bound in place of the paper's mutual-information
    argument.

- **Information complexity** ([plan](plans/INFORMATION_COMPLEXITY_PLAN.md)):
  - **`disjInformationLowerBound`** (Bar-Yossef, Jayram, Kumar and Sivakumar): every public-coin
    protocol for `DISJ_n` with error `ε ≤ 1/2` costs at least `n (1 − 2ε)² / 16`, which is
    `n/144` at `ε = 1/3`, for every `n`. The same holds for private coins. This proof is
    independent of the corruption proof above and has an explicit constant.
  - **`disj_infoCost_ge`**: the information cost behind it. Under the hard distribution, the
    transcript reveals `I((X, Y); T | D) ≥ n (1 − 2ε)² / 16` bits about the inputs.
  - **`indexOneWayLowerBound`** (Kremer, Nisan and Ron): every one-way public-coin protocol for
    INDEX with error `ε ∈ [0, 1/2]` costs at least `n (1 − h(ε))`. Two-way, `⌈log₂ n⌉ + 1` bits
    suffice, so the gap is exponential (`index_separation`; at `ε = 1/3` the one-way cost is at
    least `n/15`).
  - The ingredients, each proved:
    - mutual information and conditional mutual information, with the chain rule,
      superadditivity over independent coordinates, and binary Fano
      (`Probability/MutualInformation.lean`);
    - Hellinger and total-variation distance, cut-and-paste, `I ≥ h²/2` for a uniform bit,
      KL divergence and Pinsker's inequality (`Probability/Divergence.lean`);
    - transcripts as random variables: their laws factor into a part for each player
      (`transcriptRectangle`), and information is at most communication
      (`infoLeCommunication`);
    - the single-coordinate AND estimate `(1 − 2ε)² / 16` (`andInfoBound`).

- **Bounded-round lower bounds** ([plan](plans/BOUNDED_ROUNDS_PLAN.md)), the paper's Sections 6–7. In the
  paper's round model (Alice speaks first, and the receiver of the last round outputs):
  - **`ipPcLowerBound`** (Theorem 7.1, Theorem 1.4): for every error `ε < 1/2`, `r`-round
    public-coin protocols for `IP∘PC_{n,r}` cost at least `(1 − 2ε)/32 · n log₂ n` for
    `1 ≤ r ≤ (log₂ n)/28` and `n ≥ n₀(ε)`. The weaker bound of Section 7.1,
    `n log₂ n / (4r)`, is `ipPcWeakLowerBound`.
  - **`connRoundLowerBound`** (Theorem 6.1, Theorem 1.3) and `bconnRoundLowerBound`: `r`-round
    protocols for connectivity of `N`-vertex graphs cost `Ω(N/r · log N)` for `r = O(log N)`. With
    the one-round protocol of cost `N ⌈log₂ N⌉`, the one-round complexity is `Θ(N log N)`
    (`conn_oneRound_tight`).
  - **Theorem 6.2**: the same bound for deciding whether a graph is bipartite, cycle-free,
    Eulerian or Hamiltonian (`bipartiteRoundLowerBound`, `acyclicRoundLowerBound`,
    `eulerianRoundLowerBound`, `hamiltonianRoundLowerBound`), for every large `N`, odd or even.
  - **`streamingConnLowerBound`** (Corollary 6.3): `p`-pass streaming algorithms for connectivity
    need `Ω(N/p² · log N)` bits of memory.
  - `roundsTargets` collects all eleven targets of `Rounds/Interfaces.lean` (eight target
    definitions, with `GraphPropRoundLowerBound` at four properties), without hypotheses. Their
    hypotheses are satisfiable: every problem on finite input sets has a protocol with exactly `r`
    rounds for each `r ≥ 1` (`hasRoundProtocol_of_fintype`, `ipPC_hasRoundProtocol`).
  - The ingredients, each proved:
    - Claim 7.4 and Lemma 7.3 (`cycleMomentBound`, `collisionGainBound`), through
      `∑_σ q^{cyc σ} = q (q + 1) ⋯ (q + n − 1)` and the power-mean inequality;
    - round transcripts, rectangle histories and the rule that refining by one party leaves the
      other party's laws unchanged (`Rounds/History.lean`, `Rounds/IpPcWeakEvents.lean`);
    - Lemmas 7.5–7.7 for any round history, and the virtual messages of Section 7.2 with
      Equation (15) and Lemma 7.9 (`Rounds/IpPcFullHist.lean`, `Rounds/IpPcFull.lean`);
    - the reduction from `IP∘PC` to connectivity in permutation form (layered full cycles),
      padding, and the graphs of Section 6.2 (`Rounds/Reduction.lean`,
      `Rounds/GraphProperties.lean`).
  - Constant error needs no amplification: the event `∑ D₁ > T` uses `T ∝ 1/(1/2 − ε)`.
    Lemma 7.9.1 uses the entropy chain rule over all inputs given all messages in place of the
    paper's Fact A.3.

- **Greater-than** ([plan](plans/GREATER_THAN_PLAN.md)): Alice and Bob hold `n`-bit numbers `x` and
  `y` and decide whether `x > y`. This is the textbook exponential gap between deterministic and
  randomized communication.
  - **Deterministic and nondeterministic** (`gtDetComplexity`, `gtCoverNumber`,
    `gtCertComplexity`): `D(GT_n) = n + 1` for `n ≥ 1`; `C₀ = 2^n` and `C₁ = 2^n − 1`, so
    `N₀ = n`, and `N₁ = n` for `n ≥ 2`.
  - **Public coins, upper bound** (`gt_hasPublicCoin_explicit`): error `2^{−k}` at cost
    `72 ⌈log₂ (n + 1)⌉ + 96k + 145`, by noisy binary search for the longest common prefix with
    one-sided hashed prefix tests and backtracking (Feige, Raghavan, Peleg and Upfal). The tail
    bound `E[2^{#bad}] ≤ (1 + p)^T` holds for any process driven by independent seeds
    (`Probability/BadSteps.lean`).
  - **Public coins, lower bound** (`gtPublicCoinLowerBound`): error `ε ≤ 1/2` and cost `c` force
    `(1 − 2ε)² n ≤ 4^{c+1}`, through discrepancy at most `2/√n` under the distribution that puts
    the first differing bit at a uniformly random depth (`gt_discBound`). For `n > 0` and
    `ε < 1/2` this is `c ≥ (log₂ n)/2 + log₂ (1 − 2ε) − 1` (`gt_publicCoin_lowerBound_log`).
  - **`Θ(log n)`** (`gt_publicCoin_theta`): at error `1/3`, every public-coin protocol costs at
    least `(log₂ n)/2 − 1 − log₂ 3`, and one costs at most `72 log₂ n + 409`.
  - **Private coins** (`gt_hasPrivateCoin_explicit`): error `1/3` at cost
    `73 ⌈log₂ (n + 1)⌉ + 347`, by Newman's theorem; the lower bound holds for private coins too
    (`gt_privateCoin_lowerBound`).
  - **`gt_separation`**: `D(GT_n) = n + 1` against `O(log n)`, with the private-coin cost below
    `n + 1` once `n ≥ 2048`.
  - `gtTargets` collects the six targets of `GreaterThan/Interfaces.lean`, without hypotheses.

- **Deterministic communication vs. partition number** ([plan](plans/PARTITION_PLAN.md)): Theorems 1
  and 2 of Göös, Pitassi and Watson. `χ_b(F)` is the least number of rectangles partitioning
  `F⁻¹(b)`, and `χ = χ₀ + χ₁`. Yao's bound `χ_b ≤ 2^D` gives `log₂ χ ≤ D + 1` for every `F`;
  the theorems show that `D` can be much larger. Decision trees, unambiguous certificates and
  partition numbers are defined in `Query/` and `Rectangle/Partition.lean`.
  - **Theorem 1** (`gpwTheorem1`): for every `K` some total `F` has `K ≤ log₂ χ(F)` and
    `(1/20000) (log₂ χ(F))^{3/2} ≤ D(F) (log₂ log₂ χ(F))²`, i.e. `D(F) ≥ Ω̃(log^{1.5} χ(F))`. So
    `log χ` does not determine `D` up to constant factors (Kushilevitz–Nisan, Open Problem 2.10).
    `F` lifts `AND_k ∘ pointer_k`, `k = 2^j`, encoded in bits (`andPointerLift_explicit`).
  - **Theorem 2** (`gpwTheorem2`): for every `K` some total `F` has `K ≤ log₂ χ₁(F)` and
    `(1/200000) (log₂ χ₁(F))² ≤ D(F) (log₂ log₂ χ₁(F))³`, i.e. `D(F) ≥ Ω̃(log² χ₁(F))`. `F` lifts
    the pointer function `pointer_k`, `k = 2^j`, encoded in bits (`pointerLift_explicit`).
  - **The families, explicitly**: `F₂` (Theorem 2) and `F₁` (Theorem 1) have
    `s_k = ⌈log₂ (2k² + 2)⌉` bits per symbol, `N = k² s_k` (resp. `k³ s_k`) variables and the
    index gadget on `m = N^20` values. For `k ≥ 2`:
    `D(F₂) ≥ (1/2) k² log₂ N` and `20 log₂ N ≤ log₂ χ₁(F₂) ≤ 22 s_k (2k − 1) log₂ N`;
    `D(F₁) ≥ (1/2) k³ log₂ N` and `20 log₂ N ≤ log₂ χ(F₁) ≤ 1 + 66 k² s_k log₂ N`.
  - **Theorem 3** (`simulationTheorem`, Raz–McKenzie): for `N ≥ 5` variables and every `f`,
    `(1/2) P^dt(f) log₂ N ≤ D(f ∘ g^N) ≤ P^dt(f) (⌈log₂ N^20⌉ + 1)` for the index gadget on
    `m = N^20` values. The lower bound turns a protocol into a decision tree (Algorithm 1 as an
    existence proof), through the Thickness Lemma (`thicknessLemma`) and the Projection Lemma
    (`projectionLemma`, `N₀ = 5`, sampling with replacement).
  - **Query separations** (`pointerBounds`, `andPointerBounds`): the pointer function on `k × k`
    matrices has `P^dt = k²` and `UP^dt ≤ 2k − 1`; `AND_q ∘ pointer_k` has `P^dt = q k²`,
    `UP^dt ≤ q (2k − 1)` and `coUP^dt ≤ (q − 1)(2k − 1) + k²`. Encoding in bits does not lower
    `P^dt` and multiplies `UP^dt` by at most the bits per symbol.
  - **Lifting**: `χ_b(f ∘ g^N) ≤ (2Nm + 1)^w` for an unambiguous `b`-family of width `w`, and
    `χ_b(f ∘ g^N) ≥ m` for nonconstant `f`.
  - `partitionTargets` collects the seven targets of `Partition/Interfaces.lean`, without
    hypotheses.

- **Total functions: AM, SBP and QMA** ([AM](plans/AM_TOTAL_PLAN.md),
  [SBP query](plans/SBP_QUERY_PLAN.md), [SBP communication](plans/SBP_COMMUNICATION_PLAN.md),
  [weight encoding](plans/SBP_WEIGHT_PLAN.md), [QMA](plans/SBP_QMA_PLAN.md)). Functions take two
  `N`-bit strings, and `B = ⌈log₂ N⌉`.
  - **AM versus MA**: `ArthurMerlin.exists_inAM_not_inMA`, one family in AM and outside MA.
    `ArthurMerlin.total_separation`: for `N ≥ 2^1524`, AM certificates of `3B` bits with perfect
    completeness and soundness error `1/4`, and every MA protocol of error `1/3` with `a` proof
    bits and `c` bits of communication has `N < (256(a + c + 2))^36`;
    `ArthurMerlin.total_product_bound`: `N < 2^228 (13(a + 1)(c + 1))^18`.
    `ArthurMerlin.total_separation_verifier` and `ArthurMerlin.inAM_iff_verifier` restate AM with
    interactive verifiers.
  - **SBP query complexity**: `SBP.not_closed_under_intersection`.
    `SBP.Counting.total_separation`: for `N ≥ 224 · 8^11`, four queries at threshold at least
    `1/(2N)`, and depth `c` for the AND of two copies only if `N < (64c)^11`.
    `SBP.Weight.query_bounds`: for `N ≥ 2^256`, six queries, and `N < (2^20 c)^2 B^3`.
  - **SBP communication**: `SBP.communication_not_closed_under_intersection` and
    `SBP.exists_inSBP_not_inMA`. `SBP.communication_separation`: for `N ≥ 2^465`, SBP cost `6B`,
    cost `k` on two copies only if `N < (64k)^55`, and MA only if `N < (4736(a + 1)(c + 1))^55`.
  - **SBP versus QMA**: `QMA.exists_inSBP_not_inQMA`. `QMA.weight_communication_bounds`: for
    `N ≥ 2^256`, SBP cost `26B` and `N < (2^35(a + c + 1))^4 B^2` for every QMA verifier with `a`
    proof qubits and `c` qubits of communication. `QMA.communication_bounds`: for `N ≥ 2^800`,
    SBP cost `18B` and `N B^10 < (2^28(a + c + 1))^22`. The lower bounds hold for an expanded
    verifier model that contains every fixed-schedule protocol (`QMA.Run.protocol`,
    `QMA.Run.protocol_flip`).
- **Number on the forehead** ([plan](plans/NOF_PLAN.md)): `k` players, where player `i` sees every
  input except its own `x_i`, and writes on a shared blackboard (`NOF/`, after Lee and
  Shraibman, Chapters 8–9).
  - **The model**: deterministic and public-coin protocols, cylinder intersections, and the
    partition bound (`nofPartitionBound`); with two players it is the two-party model
    (`nofTwoParty`); the discrepancy method and its generalized (dual) form
    (`nofDiscrepancyMethod`, `nofGeneralizedDiscrepancy`).
  - **The cube bound** (`cubeBound`, Babai–Nisan–Szegedy in Chattopadhyay's form): the
    `2^{k−1}`-th power of a cylinder intersection's correlation is at most a cube average.
  - **Generalized inner product**, for `k ≥ 2` players: every public-coin protocol with error
    `ε < 1/2` costs at least `n / 4^{k−1} + log₂ (1 − 2ε)` (`gipLowerBound`,
    Babai–Nisan–Szegedy), and Grolmusz's protocol costs `(k − 1)(⌈n / (2^{k−1} − 1)⌉ + 1)`
    (`gipUpperBound`); side by side in `gip_bounds`.
  - **Disjointness** (`nofDisjLowerBound`, Lee–Shraibman and Chattopadhyay–Ada): at error `1/3`,
    `c ≥ n^{1/(k+1)} / (5 · 10⁶ · 2^{2^k}) − 4` for every `k ≥ 2` and `n`
    (`nofDisj_lowerBound_explicit`), through pattern tensors (`patternTensorBound`) and the dual
    witness for `OR` (`orDualWitness`, ported from the approximate-degree library `ApproxDegOr`).
  - **Deterministic disjointness** ([plan](plans/NOF_DISJ_DET_PLAN.md), Rao–Yehudayoff after
    Sherstov): for `k ≥ 2` players, every deterministic protocol costs at least `n / 4^{k+1}`
    (`nofDisjDetLowerBound`), and at least `⌊n / (16 (2^{k−1} − 1)²)⌋ + 1` when `n ≥ 1`
    (`nofDisjDet_lowerBound_explicit`). The proof is Sherstov's block discrepancy bound
    (`disjBlockDiscBound`, by induction on the number of players, with the per-block estimate
    `blockPairEstimate`) and generalized discrepancy. The bound is linear in `n`, and for
    deterministic protocols it exceeds the randomized bound above (`nofDisj_explicit_lt_det`).
    `disjDetTargets` collects the three targets of `NOF/DisjDet/Interfaces.lean`.
  - **Randomized disjointness** ([plan](plans/NOF_DISJ_RAND_PLAN.md), Sherstov in Rao–Yehudayoff's
    form): for `k ≥ 2` players and error `ε ≤ 1/3`, every public-coin protocol costs
    `Ω(√n / (k 2^k))` (`nofDisjRandLowerBound`); explicitly, `c ≥ √n / (2^{77} k 2^k) − 1`
    (`nofDisjRand_lowerBound_explicit`). The proof has two parts.
    - Sherstov's discrepancy bound for `m` blocks drawn from Rao–Yehudayoff's distribution `γ`:
      `(correlation)⁴ ≤ (c₀ k² 4^k / ℓ)^m` with `c₀ = 40960001` (`gammaXorDiscBound`,
      `gammaXorDiscBound_explicit`). It comes from Sherstov's induction on the number of players:
      the decomposition of `λ` (`lambdaDecomposition`, Theorem 4.12, constant `1/1024`),
      Claim 4.16 (`claim416`), the recurrence for `Γ` (`gammaRecurrence`, Lemma 4.15) and its
      solution (Lemma 4.17, Theorem 4.18).
    - Rao–Yehudayoff's approximation argument: a symmetrization, a polynomial approximation from
      small correlations with parities (`parityApprox`), and the dual witness for `OR`.

    Also [She12]'s earlier `c ≥ (n / 4^k)^{1/4} / 500 − 3` (`nofDisjQuarterLowerBound`). The new
    bound exceeds the Lee–Shraibman bound above for every `k ≥ 2` once `n ≥ 2^{324}`, and for
    every `n` when `k ≥ 6` (`nofDisj_explicit_lt_rand`, `nofDisj_explicit_lt_rand_of_six_le`); it
    exceeds [She12]'s once `n ≥ 2^{308} k⁴ 4^k` (`nofDisjQuarter_explicit_lt_rand`).
    `disjRandTargets` and `disjRandPartOneTargets` collect the targets of
    `NOF/DisjRand/Interfaces.lean` and `NOF/DisjRand/PartOneInterfaces.lean`.
  - **Exact-`N`** (Chandra–Furst–Lipton): three players decide whether their numbers in
    `{0, …, N}` sum to `N`. No protocol of cost `c` works once `N` passes the corners-theorem
    threshold (`exactNLowerBound`), and `35 √(log₂ N)` bits suffice for `N ≥ 2` through
    Behrend's construction (`exactNUpperBound`).
  - **Equality**: `2` bits for `k ≥ 3` players, and at least `n` for two (`nofEquality`).
  - `nofTargets` collects the thirteen targets of `NOF/Interfaces.lean`, without hypotheses.

**Still open:** planarity in Theorem 6.2 (Mathlib has no planar graphs).
