import CommunicationComplexity.Rounds.IpPcWeak
import CommunicationComplexity.Probability.FiberEntropy

/-!
# Virtual messages and the full history (Section 7.2; Stage 4 of `BOUNDED_ROUNDS_PLAN.md`)

The first half of the proof of Theorem 7.1 in Section 7.2 of `docs/nondeterministic.pdf`:
virtual messages, the refined history, Lemma 7.8, Equation (15) and Lemma 7.9.1. The second half
(the thresholds, Lemmas 7.9.2 and 7.9.3, the chaining and the constants) is in
`Rounds/IpPcFull.lean`.

Throughout, `π` is a deterministic protocol for `IP∘PC_{n,r}`, the inputs are uniform on
`IpPcΩ n r`, `U_0 = (X, Y)` and `U_i = (A_i, B_i)` (`ipPcPi i`).

## Virtual messages and the full history

* `vmsgs π i`: the list `M̂_1, …, M̂_i` of virtual messages, by recursion on `i`. The virtual
  message of round `i` is `vmsg π i = ⌊−log₂ q⌋₊`, where `q = vmsgProb π i` is the conditional
  probability of the actual value of `(A_i, B_i)` given `vmsgBase π i`: the revealed
  `U_0, …, U_{i−2}`, the messages `M_{≤ i}` of the first `i` rounds and `M̂_{≤ i−1}`. This is the
  paper's `M̂_i = ⌊−log Pr(A_i, B_i | γ_{i−1}, m_i)⌋`, where `Γ_{i−1}` contains `M̂_{≤ i−1}`.
  Always `q ≥ 1/|Ω| > 0` (`inv_card_le_vmsgProb`, `vmsgProb_pos`), so no logarithm of `0` occurs.
* `ipPcFullHist π i = (ipPcHist π i, vmsgs π i)`: the paper's `(Γ_{i−1}, M'_i)`, with the
  combined message `M'_i = (M_i, M̂_i)`.
* `isRoundHistory_ipPcFullHist`: it is a round history. On the fibers of the previous
  conditioning, `M̂_i` is a function of `U_i` (`vmsg_eq_of_eq`), which belongs to the sender of
  round `i`; so `M̂_i` is a message of the sender, as the paper observes ("the owner of
  `(A_i, B_i)` can actually compute `M̂_i` based only on its own input and the partial
  transcript").
* `ipPcFullHist_eq_of_le`: earlier full histories are determined by later ones.

## Lemma 7.8

`vmsg_le_vmsgBound`: `M̂_i ≤ N = ⌊log₂ |Ω|⌋₊`, since `q ≥ 1/|Ω|`. With `|Ω| = 4^n (n!)^{2r}`
(`card_ipPcΩ`), `vmsgBound_le` gives `N ≤ 2n + 2rn log₂ n`, so `log₂(M̂_i + 1) = O(log n)` for
`r ≤ n`.

## Equation (15)

`infoLoss π i ω = log₂((n!)²) − H(Q)` for the law `Q = permLaw (ipPcFullHist π) i ω` of
`(A_i, B_i)` given `(Γ_{i−1}, M'_i)`: the paper's `D₁(A_i, B_i | γ_{i−1}, m'_i)`. Given `M̂_i`,
the law of `(A_i, B_i)` is the law given `(Γ_{i−1}, M_i)` restricted to one scale
`{⌊−log₂ q⌋₊ = M̂_i}` and renormalized, so its positive probabilities are within a factor `2` of
each other (`permLaw_ipPcFullHist_factor_two`). Hence `permLaw_ipPcFullHist_le`:
`(n!)² Q(p) ≤ 2^{D₁ + 1}`, i.e. `D∞ ≤ D₁ + 1`.

## Lemma 7.9.1

`expect_sum_infoLoss_le`: `E ∑_{i=1}^{r} D₁(A_i, B_i | Γ_{i−1}, M'_i) ≤ c + r log₂(N + 1)` for a
protocol of depth at most `c`. With `G = (M_{≤ r}, M̂_{≤ r})` (`ipPcMsgs`) and
`X = (U_0, …, U_r)` (`ipPcInputs`, injective on `Ω`):

* `E D₁(U_i | Γ_{i−1}, M'_i) = log₂((n!)²) − H(U_i | Γ_{i−1}, M'_i)`
  (`sum_entropy_condAt_eq_condEntropy`);
* `H(U_i | Γ_{i−1}, M'_i) ≥ H(U_i | U_{<i}, G)`, since `(U_{<i}, G)` determines
  `(Γ_{i−1}, M'_i)`;
* `∑_{i=0}^{r} H(U_i | U_{<i}, G) = H(X | G) = log₂|Ω| − H(G)` (chain rule over coordinates);
* `H(U_0 | G) ≤ log₂(4^n)` and `log₂ |Ω| = log₂(4^n) + r log₂((n!)²)`;
* so the expected sum is at most `H(G) ≤ log₂ |range G| ≤ c + r log₂(N + 1)`
  (`card_image_ipPcMsgs_le`).

## Departures from the paper

* **Lemma 7.9.1 by the entropy chain rule.** The paper writes the expected sum as
  `∑ I(A_i, B_i; Γ_{i−1}, M'_i)` and bounds it by
  `I(X, Y, A_{≤ r}, B_{≤ r}; M'_{≤ r}) ≤ H(M'_{≤ r})`, using the chain rule of mutual
  information, the independence of the `U_i` and Fact A.3. The route here bounds the same
  quantity through the chain rule for `H(X | G)`: since each `U_i` is uniform,
  `log₂((n!)²) − H(U_i | ·)` is the paper's `I(U_i; ·)`, and conditioning on the more
  informative `(U_{<i}, G)` plays the role of Fact A.3. Only the injectivity of `X` is needed,
  not the independence of the `U_i`.
* **Lemma 7.8** is proved with the cruder bound `q ≥ 1/|Ω|` in place of the paper's
  `q ≥ (n!)^{−2r}`; both give `log₂(M̂_i + 1) = O(log n)`.
* The virtual message is the natural floor `⌊−log₂ q⌋₊` of a positive probability `q ≤ 1`, so it
  is a natural number, as in the paper.
* Conditional entropies are taken given `fiberSet` of a history (the fiber as a finset), since
  transcripts take values in an infinite type; this is the same conditioning.
-/

namespace CommunicationComplexity.Rounds

open FinDist Finset Equiv

variable {n r : ℕ}

/-- Finsets of outcomes have decidable equality, so that fibers can be conditioned on
(`fiberSet`). Instance search does not find this instance unaided. -/
instance instDecidableEqFinsetIpPcΩ : DecidableEq (Finset (IpPcΩ n r)) :=
  Finset.decidableEq

/-- The type of the full history `(Γ_{i−1}, M'_i)` of Section 7.2: the revealed inputs, the
round prefix, and the list of virtual messages. -/
abbrev IpPcFullType (n r : ℕ) : Type :=
  ((Fin (r + 1) → Option (IpPcUType n)) × List Bool) × List ℕ

/-! ### Virtual messages -/

/-- **The virtual messages** `M̂_1, …, M̂_i` (Section 7.2), as a list of length `i`. The virtual
message of round `i + 1` is `⌊−log₂ q⌋₊`, where `q` is the conditional probability of the actual
value of `(A_{i+1}, B_{i+1})` given the revealed `U_0, …, U_{i−1}`, the messages of the first
`i + 1` rounds, and the earlier virtual messages (`vmsgs_succ`, `vmsg`). It is only defined for
the analysis and is not communicated. -/
noncomputable def vmsgs (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) :
    ℕ → IpPcΩ n r → List ℕ
  | 0 => fun _ => []
  | i + 1 => fun ω => vmsgs π i ω ++
      [⌊-Real.logb 2 (((condAt (fun ω' => (ipPcHist π (i + 1) ω', vmsgs π i ω')) ω).law
        (ipPcPi (i + 1))).prob (ipPcPi (i + 1) ω))⌋₊]

/-- **The conditioning of the virtual message `M̂_i`**: `(Γ_{i−1}, M_i)` with `Γ_{i−1}`
containing the earlier virtual messages, i.e. the revealed `U_0, …, U_{i−2}`, the messages of the
first `i` rounds, and `M̂_1, …, M̂_{i−1}`. -/
noncomputable def vmsgBase (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ)
    (ω : IpPcΩ n r) : IpPcFullType n r :=
  (ipPcHist π i ω, vmsgs π (i - 1) ω)

/-- The paper's `Pr(A_i, B_i | γ_{i−1}, m_i)` at the outcome `ω`: the conditional probability of
the actual value of `(A_i, B_i)` given `vmsgBase π i`. -/
noncomputable def vmsgProb (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ)
    (ω : IpPcΩ n r) : ℝ :=
  ((condAt (vmsgBase π i) ω).law (ipPcPi i)).prob (ipPcPi i ω)

/-- **The virtual message of round `i`** (Section 7.2):
`M̂_i = ⌊−log₂ Pr(A_i, B_i | γ_{i−1}, m_i)⌋₊`. -/
noncomputable def vmsg (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ)
    (ω : IpPcΩ n r) : ℕ :=
  ⌊-Real.logb 2 (vmsgProb π i ω)⌋₊

theorem vmsg_eq (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ) (ω : IpPcΩ n r) :
    vmsg π i ω = ⌊-Real.logb 2 (((condAt (vmsgBase π i) ω).law (ipPcPi i)).prob
      (ipPcPi i ω))⌋₊ :=
  rfl

@[simp] theorem vmsgs_zero (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (ω : IpPcΩ n r) :
    vmsgs π 0 ω = [] :=
  rfl

theorem vmsgs_succ (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ) (ω : IpPcΩ n r) :
    vmsgs π (i + 1) ω = vmsgs π i ω ++ [vmsg π (i + 1) ω] :=
  rfl

theorem length_vmsgs (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ)
    (ω : IpPcΩ n r) : (vmsgs π i ω).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [vmsgs_succ, List.length_append, ih, List.length_singleton]

/-- Earlier virtual messages are a prefix of later ones. -/
theorem vmsgs_eq_take (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) {j i : ℕ} (hji : j ≤ i)
    (ω : IpPcΩ n r) : vmsgs π j ω = (vmsgs π i ω).take j := by
  induction i, hji using Nat.le_induction with
  | base => rw [List.take_of_length_le (le_of_eq (length_vmsgs π j ω))]
  | succ k hjk ih =>
    rw [vmsgs_succ, List.take_append_of_le_length (by rw [length_vmsgs]; exact hjk), ih]

/-- **`q ≥ 1/|Ω|`**: the fiber of `vmsgBase π i` through `ω` has at most `|Ω|` points, and `ω`
is one of those with the actual value of `(A_i, B_i)`. -/
theorem inv_card_le_vmsgProb (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ)
    (ω : IpPcΩ n r) : ((Fintype.card (IpPcΩ n r) : ℝ))⁻¹ ≤ vmsgProb π i ω := by
  rw [vmsgProb, law_condAt_prob_eq_card]
  have hA : (1 : ℝ) ≤ (univ.filter fun ω' =>
      vmsgBase π i ω' = vmsgBase π i ω ∧ ipPcPi i ω' = ipPcPi i ω).card := by
    exact_mod_cast Finset.card_pos.2 ⟨ω, by simp⟩
  have hB0 : (0 : ℝ) < (univ.filter fun ω' => vmsgBase π i ω' = vmsgBase π i ω).card := by
    exact_mod_cast Finset.card_pos.2 ⟨ω, by simp⟩
  have hB : ((univ.filter fun ω' => vmsgBase π i ω' = vmsgBase π i ω).card : ℝ) ≤
      Fintype.card (IpPcΩ n r) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  calc ((Fintype.card (IpPcΩ n r) : ℝ))⁻¹
      ≤ ((univ.filter fun ω' => vmsgBase π i ω' = vmsgBase π i ω).card : ℝ)⁻¹ :=
        inv_anti₀ hB0 hB
    _ = 1 / ((univ.filter fun ω' => vmsgBase π i ω' = vmsgBase π i ω).card : ℝ) := by
        rw [one_div]
    _ ≤ _ := div_le_div_of_nonneg_right hA hB0.le

/-- The probability defining a virtual message is positive. -/
theorem vmsgProb_pos (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ)
    (ω : IpPcΩ n r) : 0 < vmsgProb π i ω :=
  lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast Fintype.card_pos)) (inv_card_le_vmsgProb π i ω)

/-- On the fibers of `vmsgBase π i`, the virtual message `M̂_i` is a function of `U_i`. -/
theorem vmsg_eq_of_eq (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) {i : ℕ}
    {ω ω' : IpPcΩ n r} (hB : vmsgBase π i ω = vmsgBase π i ω')
    (hU : ipPcPi i ω = ipPcPi i ω') : vmsg π i ω = vmsg π i ω' := by
  rw [vmsg_eq, vmsg_eq, condAt_congr hB, hU]

/-! ### Lemma 7.8 -/

/-- **The bound `N` of Lemma 7.8**: `⌊log₂ |Ω|⌋₊`. Every virtual message is at most `N`
(`vmsg_le_vmsgBound`). -/
noncomputable def vmsgBound (n r : ℕ) : ℕ :=
  ⌊Real.logb 2 (Fintype.card (IpPcΩ n r))⌋₊

/-- **Lemma 7.8** (`log(M̂_i + 1) = O(log n)`), in the form `M̂_i ≤ ⌊log₂ |Ω|⌋₊`: every possible
value of `(A_i, B_i)` has conditional probability at least `1/|Ω|` (`inv_card_le_vmsgProb`). The
paper's bound `(n!)^{−2r}` is sharper; both give `log₂(M̂_i + 1) = O(log n)` for `r ≤ n`
(`vmsgBound_le`). -/
theorem vmsg_le_vmsgBound (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ)
    (ω : IpPcΩ n r) : vmsg π i ω ≤ vmsgBound n r := by
  apply Nat.floor_le_floor
  have hq := vmsgProb_pos π i ω
  have hN : (0 : ℝ) < Fintype.card (IpPcΩ n r) := by exact_mod_cast Fintype.card_pos
  rw [← Real.logb_inv]
  exact Real.logb_le_logb_of_le one_lt_two (inv_pos.2 hq)
    ((inv_le_comm₀ hq hN).2 (inv_card_le_vmsgProb π i ω))

theorem le_vmsgBound_of_mem_vmsgs (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) {i : ℕ}
    {ω : IpPcΩ n r} {k : ℕ} (hk : k ∈ vmsgs π i ω) : k ≤ vmsgBound n r := by
  induction i with
  | zero => simp at hk
  | succ i ih =>
    rw [vmsgs_succ, List.mem_append, List.mem_singleton] at hk
    rcases hk with hk | rfl
    · exact ih hk
    · exact vmsg_le_vmsgBound π _ ω

/-- `|Ω| = 4^n (n!)^{2r}`: Alice holds `⌈r/2⌉` pairs of permutations, and Bob holds `X`, `Y` and
`⌊r/2⌋` pairs. -/
theorem card_ipPcΩ (n r : ℕ) : Fintype.card (IpPcΩ n r) = 4 ^ n * (n.factorial ^ 2) ^ r := by
  have key : (r + 1) / 2 + r / 2 = r := by omega
  simp only [IpPcΩ, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_bool,
    Fintype.card_fin]
  calc (n.factorial * n.factorial) ^ ((r + 1) / 2) *
        (2 ^ n * (2 ^ n * (n.factorial * n.factorial) ^ (r / 2)))
      = 4 ^ n * (n.factorial * n.factorial) ^ ((r + 1) / 2 + r / 2) := by
        have h4 : (4 : ℕ) ^ n = 2 ^ n * 2 ^ n := by
          rw [← mul_pow]
          norm_num
        rw [pow_add, h4]
        ring
    _ = 4 ^ n * (n.factorial ^ 2) ^ r := by
        rw [key, sq]

/-- `log₂ |Ω| = 2n + r log₂((n!)²)`. -/
theorem logb_card_ipPcΩ (n r : ℕ) :
    Real.logb 2 (Fintype.card (IpPcΩ n r)) = 2 * n + r * Real.logb 2 ((n.factorial : ℝ) ^ 2) := by
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [card_ipPcΩ]
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, h4]
  ring

/-- **Lemma 7.8, quantitatively**: `N ≤ 2n + 2rn log₂ n`, from `n! ≤ n^n`. -/
theorem vmsgBound_le {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (vmsgBound n r : ℝ) ≤ 2 * n + 2 * r * n * Real.logb 2 n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : (1 : ℝ) ≤ Fintype.card (IpPcΩ n r) := by exact_mod_cast Fintype.card_pos
  have hfact : Real.logb 2 ((n.factorial : ℝ) ^ 2) ≤ 2 * n * Real.logb 2 n := by
    rw [Real.logb_pow]
    have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have h2 : Real.logb 2 (n.factorial : ℝ) ≤ Real.logb 2 ((n : ℝ) ^ n) :=
      Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast Nat.factorial_pos n) h1
    rw [Real.logb_pow] at h2
    push_cast
    nlinarith
  calc (vmsgBound n r : ℝ) ≤ Real.logb 2 (Fintype.card (IpPcΩ n r)) :=
        Nat.floor_le (Real.logb_nonneg one_lt_two hcard)
    _ = 2 * n + r * Real.logb 2 ((n.factorial : ℝ) ^ 2) := logb_card_ipPcΩ n r
    _ ≤ 2 * n + r * (2 * n * Real.logb 2 n) := by gcongr
    _ = 2 * n + 2 * r * n * Real.logb 2 n := by ring

/-! ### The full history -/

/-- **The full history `(Γ_{i−1}, M'_i)` of Section 7.2**: the revealed `U_0, …, U_{i−2}`, the
messages of the first `i` rounds, and the virtual messages `M̂_1, …, M̂_i`. -/
noncomputable def ipPcFullHist (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ)
    (ω : IpPcΩ n r) : IpPcFullType n r :=
  (ipPcHist π i ω, vmsgs π i ω)

theorem ipPcFullHist_eq (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ)
    (ω : IpPcΩ n r) : ipPcFullHist π i ω = (ipPcHist π i ω, vmsgs π i ω) :=
  rfl

/-- For `i ≥ 1`, two outcomes have the same `(Γ_{i−1}, M'_i)` iff they have the same
`(Γ_{i−1}, M_i)` (with `M̂_{≤ i−1}`) and the same virtual message `M̂_i`. -/
theorem ipPcFullHist_eq_iff (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) {i : ℕ}
    (hi : 1 ≤ i) {ω ω' : IpPcΩ n r} :
    ipPcFullHist π i ω = ipPcFullHist π i ω' ↔
      vmsgBase π i ω = vmsgBase π i ω' ∧ vmsg π i ω = vmsg π i ω' := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [ipPcFullHist, vmsgBase, vmsgs_succ, Nat.add_sub_cancel, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := List.append_inj' h2 rfl
    exact ⟨⟨h1, h3⟩, List.singleton_inj.1 h4⟩
  · rintro ⟨⟨h1, h3⟩, h4⟩
    exact ⟨h1, by rw [h3, h4]⟩

theorem ipPcRevealed_eq_of_le {j i : ℕ} (hji : j ≤ i) {ω ω' : IpPcΩ n r}
    (h : ipPcRevealed i ω = ipPcRevealed i ω') : ipPcRevealed j ω = ipPcRevealed j ω' := by
  funext l
  simp only [ipPcRevealed]
  by_cases hl : l.val + 2 ≤ j
  · rw [ite_eq_left hl, ite_eq_left hl,
      ipPcU_eq_of_ipPcRevealed_eq h (by omega) (by have := l.isLt; omega)]
  · rw [ite_eq_right hl, ite_eq_right hl]

theorem ipPcHist_eq_of_le (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) {j i : ℕ}
    (hji : j ≤ i) {ω ω' : IpPcΩ n r} (h : ipPcHist π i ω = ipPcHist π i ω') :
    ipPcHist π j ω = ipPcHist π j ω' := by
  simp only [ipPcHist, Prod.mk.injEq] at h ⊢
  exact ⟨ipPcRevealed_eq_of_le hji h.1, π.roundPrefix_eq_of_le hji h.2⟩

/-- **Earlier full histories are determined by later ones** (`Γ_{j−1}, M'_j` is a function of
`Γ_{i−1}, M'_i` for `j ≤ i`). -/
theorem ipPcFullHist_eq_of_le (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) {j i : ℕ}
    (hji : j ≤ i) {ω ω' : IpPcΩ n r} (h : ipPcFullHist π i ω = ipPcFullHist π i ω') :
    ipPcFullHist π j ω = ipPcFullHist π j ω' := by
  simp only [ipPcFullHist, Prod.mk.injEq] at h ⊢
  exact ⟨ipPcHist_eq_of_le π hji h.1, by
    rw [vmsgs_eq_take π hji, vmsgs_eq_take π hji ω', h.2]⟩

/-- `H_r` contains the whole transcript. -/
theorem refines_ipPcFullHist_roundPrefix (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool)
    (i : ℕ) : Refines (ipPcFullHist π i) fun ω => π.roundPrefix i ω.1 ω.2 :=
  fun _ _ h => refines_ipPcHist_roundPrefix π i _ _ (congrArg Prod.fst h)

/-- **The full histories form a round history** (Section 7.2: "`M̂_i` can be treated just like
the actual message `M_i` in the analysis, and in particular preserves the rectangle property").
`(Γ_{i−1}, M'_i)` determines `(Γ_{i−2}, W_{i−2}, Z_{i−2}, M'_{i−1})` and refines it by `U_{i−2}`,
the round-`i` messages and `M̂_i`, all of which belong to the sender of round `i`: on the fibers
of the previous conditioning, `M̂_i` is a function of `U_i` (`vmsg_eq_of_eq`). -/
theorem isRoundHistory_ipPcFullHist (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) :
    IsRoundHistory (ipPcFullHist π) := by
  intro i hi hir
  have hH := isRoundHistory_ipPcHist π i hi hir
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hH ⊢
  have hcoarse : ∀ ω ω', histGamma (ipPcFullHist π) k ω = histGamma (ipPcFullHist π) k ω' →
      histGamma (ipPcHist π) k ω = histGamma (ipPcHist π) k ω' ∧ vmsgs π k ω = vmsgs π k ω' := by
    intro ω ω' h
    cases k with
    | zero => exact ⟨rfl, rfl⟩
    | succ m =>
      simp only [histGamma_succ, ipPcFullHist, Option.some.injEq, Prod.mk.injEq] at h ⊢
      exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
  refine ⟨fun ω ω' h => ?_, fun ω ω' hs h => ?_⟩
  · have h1 : ipPcHist π (k + 1) ω = ipPcHist π (k + 1) ω' := congrArg Prod.fst h
    have h2 := hH.1 ω ω' h1
    cases k with
    | zero => rfl
    | succ m =>
      simp only [histGamma_succ, Option.some.injEq, Prod.mk.injEq] at h2 ⊢
      exact ⟨ipPcFullHist_eq_of_le π (Nat.le_succ _) h, h2.2⟩
  · obtain ⟨hG, hv⟩ := hcoarse ω ω' h
    have h1 := hH.2 ω ω' hs hG
    rw [ipPcFullHist_eq_iff π (by omega)]
    have hB : vmsgBase π (k + 1) ω = vmsgBase π (k + 1) ω' := by
      simp only [vmsgBase, Nat.add_sub_cancel, h1, hv]
    exact ⟨hB, vmsg_eq_of_eq π hB (ipPcPi_eq_of_sameSide hs)⟩

/-! ### Equation (15) -/

/-- **The Shannon entropy loss `D₁(A_i, B_i | γ_{i−1}, m'_i)`** (Section 7.2):
`log₂((n!)²) − H(Q)` for the law `Q` of `(A_i, B_i)` given `(Γ_{i−1}, M'_i)` at `ω`. -/
noncomputable def infoLoss (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ)
    (ω : IpPcΩ n r) : ℝ :=
  Real.logb 2 ((n.factorial : ℝ) ^ 2) - (permLaw (ipPcFullHist π) i ω).entropy

theorem infoLoss_eq (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ)
    (ω : IpPcΩ n r) : infoLoss π i ω =
      Real.logb 2 ((n.factorial : ℝ) ^ 2) - (permLaw (ipPcFullHist π) i ω).entropy :=
  rfl

/-- `D₁ ≥ 0`: a law on the `(n!)²` pairs of permutations has entropy at most `log₂((n!)²)`. -/
theorem infoLoss_nonneg (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ)
    (ω : IpPcΩ n r) : 0 ≤ infoLoss π i ω := by
  have h := (permLaw (ipPcFullHist π) i ω).entropy_le_logb_card (s := univ)
    fun _ _ => mem_univ _
  rw [card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] at h
  rw [infoLoss, sq]
  push_cast at h
  linarith

/-- `D₁(A_i, B_i | γ_{i−1}, m'_i)` depends only on `(γ_{i−1}, m'_i)`. -/
theorem infoLoss_congr (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) {i : ℕ}
    {ω ω' : IpPcΩ n r} (h : ipPcFullHist π i ω = ipPcFullHist π i ω') :
    infoLoss π i ω = infoLoss π i ω' := by
  rw [infoLoss, infoLoss, permLaw_congr h]

/-- **All probabilities on one scale are within a factor `2`** (Section 7.2: "revealing `M̂_i`
partitions `supp(A_i, B_i | γ_{i−1}, m_i)` into different scales, and all probabilities within the
same scale differ by at most a factor of 2"). Given `(Γ_{i−1}, M'_i)`, the law of `(A_i, B_i)` is
the law given `(Γ_{i−1}, M_i)` restricted to the scale `{⌊−log₂ q⌋₊ = M̂_i}` and renormalized
(`law_condAt_levelSet_prob`). -/
theorem permLaw_ipPcFullHist_factor_two (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool)
    {i : ℕ} (hi : 1 ≤ i) (ω₀ : IpPcΩ n r) (u p : Perm (Fin n) × Perm (Fin n))
    (hu : 0 < (permLaw (ipPcFullHist π) i ω₀).prob u) :
    (permLaw (ipPcFullHist π) i ω₀).prob p ≤ 2 * (permLaw (ipPcFullHist π) i ω₀).prob u := by
  set Q'' := (condAt (vmsgBase π i) ω₀).law (ipPcPi i) with hQ''
  refine prob_le_two_mul_of_levelSet (vmsgBase π i) (ipPcFullHist π i) (ipPcPi i)
    (fun v => ⌊-Real.logb 2 (Q''.prob v)⌋₊) ω₀ (fun ω => ?_) (fun u' p' hg hu' hp' => ?_) u p hu
  · rw [ipPcFullHist_eq_iff π hi]
    constructor
    · rintro ⟨hB, hv⟩
      rw [vmsg_eq, vmsg_eq, condAt_congr hB] at hv
      exact ⟨hB, hv⟩
    · rintro ⟨hB, hv⟩
      refine ⟨hB, ?_⟩
      rw [vmsg_eq, vmsg_eq, condAt_congr hB]
      exact hv
  · exact le_two_mul_of_floor_neg_logb_eq hp' (Q''.prob_le_one p') hu' hg.symm

/-- **Equation (15)**: `D∞(A_i, B_i | γ_{i−1}, m'_i) ≤ D₁(A_i, B_i | γ_{i−1}, m'_i) + 1`, i.e.
`(n!)² · Pr(A_i, B_i = p | γ_{i−1}, m'_i) ≤ 2^{D₁ + 1}` for every pair `p`. From the factor `2`
(`permLaw_ipPcFullHist_factor_two`) and `prob_le_two_rpow_one_sub_entropy`. -/
theorem permLaw_ipPcFullHist_le (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) {i : ℕ}
    (hi : 1 ≤ i) (ω₀ : IpPcΩ n r) (p : Perm (Fin n) × Perm (Fin n)) :
    (n.factorial : ℝ) ^ 2 * (permLaw (ipPcFullHist π) i ω₀).prob p ≤
      (2 : ℝ) ^ (infoLoss π i ω₀ + 1) := by
  have h := prob_le_two_rpow_one_sub_entropy _ (permLaw_ipPcFullHist_factor_two π hi ω₀) p
  have hF : (0 : ℝ) < (n.factorial : ℝ) ^ 2 := by positivity
  calc (n.factorial : ℝ) ^ 2 * (permLaw (ipPcFullHist π) i ω₀).prob p
      ≤ (n.factorial : ℝ) ^ 2 * (2 : ℝ) ^ (1 - (permLaw (ipPcFullHist π) i ω₀).entropy) :=
        mul_le_mul_of_nonneg_left h hF.le
    _ = (2 : ℝ) ^ Real.logb 2 ((n.factorial : ℝ) ^ 2) *
          (2 : ℝ) ^ (1 - (permLaw (ipPcFullHist π) i ω₀).entropy) := by
        rw [Real.rpow_logb two_pos (by norm_num) hF]
    _ = (2 : ℝ) ^ (infoLoss π i ω₀ + 1) := by
        rw [← Real.rpow_add two_pos, infoLoss]
        congr 1
        ring

/-! ### Lemma 7.9.1 -/

/-- **All inputs** `(U_0, …, U_r)` as one random variable. -/
def ipPcInputs (ω : IpPcΩ n r) : Fin (r + 1) → IpPcUType n :=
  fun j => ipPcU ω.1 ω.2 j

/-- The inputs `U_0, …, U_r` determine the outcome: `U_0 = (X, Y)`, Alice's entry `m` is
`U_{2m+1}` and Bob's entry `m` is `U_{2m+2}`. -/
theorem ipPcInputs_injective :
    Function.Injective (ipPcInputs : IpPcΩ n r → Fin (r + 1) → IpPcUType n) := by
  rintro ⟨α, x, y, βp⟩ ⟨α', x', y', βp'⟩ h
  have hU : ∀ j : ℕ, j ≤ r → ipPcU α (x, y, βp) j = ipPcU α' (x', y', βp') j :=
    fun j hj => congrFun h ⟨j, by omega⟩
  have h0 := hU 0 (Nat.zero_le _)
  simp only [ipPcU, Sum.inl.injEq, Prod.mk.injEq] at h0
  obtain ⟨rfl, rfl⟩ := h0
  have hα : α = α' := funext fun m => by
    have hm := m.isLt
    have h1 := hU (2 * m.val + 1) (by omega)
    simp only [ipPcU, Sum.inr.injEq] at h1
    rw [ipPcPerms_of_odd _ _ (by omega) (by omega) (by omega),
      ipPcPerms_of_odd _ _ (by omega) (by omega) (by omega)] at h1
    convert h1 using 2 <;> exact Fin.ext (by show m.val = (2 * m.val + 1 - 1) / 2; omega)
  have hβ : βp = βp' := funext fun m => by
    have hm := m.isLt
    have h1 := hU (2 * m.val + 1 + 1) (by omega)
    simp only [ipPcU, Sum.inr.injEq] at h1
    rw [ipPcPerms_of_even _ _ (by omega) (by omega) (by omega),
      ipPcPerms_of_even _ _ (by omega) (by omega) (by omega)] at h1
    convert h1 using 2 <;> exact Fin.ext (by show m.val = (2 * m.val + 1 + 1 - 1) / 2; omega)
  rw [hα, hβ]

/-- **All messages**, real and virtual: `(M_{≤ r}, M̂_{≤ r})`. -/
noncomputable def ipPcMsgs (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool)
    (ω : IpPcΩ n r) : List Bool × List ℕ :=
  (π.roundPrefix r ω.1 ω.2, vmsgs π r ω)

/-- The lists of virtual messages take at most `(N + 1)^r` values: they have length `r` and
entries at most `N` (Lemma 7.8). -/
theorem card_image_vmsgs_le (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) :
    (univ.image (vmsgs π r)).card ≤ (vmsgBound n r + 1) ^ r := by
  have h := Finset.card_le_card_of_injOn (s := univ.image (vmsgs π r))
    (t := Fintype.piFinset fun _ : Fin r => Finset.range (vmsgBound n r + 1))
    (fun l j => l.getD j 0) ?_ ?_
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
      Fintype.card_fin] at h
    exact h
  · intro l hl
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hl)
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    have hj : j.val < (vmsgs π r ω).length := by rw [length_vmsgs]; exact j.isLt
    show (vmsgs π r ω).getD j 0 ∈ Finset.range (vmsgBound n r + 1)
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hget : (vmsgs π r ω).getD j 0 = (vmsgs π r ω)[j.val] := by simp [hj]
    rw [hget]
    exact le_vmsgBound_of_mem_vmsgs π (List.getElem_mem hj)
  · intro l hl l' hl' h
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hl)
    obtain ⟨ω', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hl')
    refine List.ext_getElem (by rw [length_vmsgs, length_vmsgs]) fun j h1 h2 => ?_
    have hj : j < r := by rwa [length_vmsgs] at h1
    have h3 := congrFun h ⟨j, hj⟩
    simp only at h3
    have e1 : (vmsgs π r ω).getD j 0 = (vmsgs π r ω)[j] := by simp [h1]
    have e2 : (vmsgs π r ω').getD j 0 = (vmsgs π r ω')[j] := by simp [h2]
    rw [e1, e2] at h3
    exact h3

/-- **All messages take at most `2^c (N + 1)^r` values** for a protocol of depth at most `c`. -/
theorem card_image_ipPcMsgs_le (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) {c : ℕ}
    (hc : π.depth ≤ c) : (univ.image (ipPcMsgs π)).card ≤ 2 ^ c * (vmsgBound n r + 1) ^ r :=
  calc (univ.image (ipPcMsgs π)).card
      ≤ ((univ.image fun ω : IpPcΩ n r => π.roundPrefix r ω.1 ω.2) ×ˢ
          univ.image (vmsgs π r)).card :=
        Finset.card_le_card fun x hx => by
          obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 hx
          exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ (mem_univ ω),
            Finset.mem_image_of_mem _ (mem_univ ω)⟩
    _ = (univ.image fun ω : IpPcΩ n r => π.roundPrefix r ω.1 ω.2).card *
          (univ.image (vmsgs π r)).card := Finset.card_product _ _
    _ ≤ 2 ^ c * (vmsgBound n r + 1) ^ r :=
        Nat.mul_le_mul (π.card_range_roundPrefix_le hc r) (card_image_vmsgs_le π)

/-- **`H(M_{≤ r}, M̂_{≤ r}) ≤ c + r log₂(N + 1)`** (Section 7.2, proof of Lemma 7.9.1:
`H₁(M_{≤ r}) + H₁(M̂_{≤ r}) ≤ L + O(r log n)`), with the messages replaced by their fiber. -/
theorem entropy_fiberSet_ipPcMsgs_le (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) {c : ℕ}
    (hc : π.depth ≤ c) :
    ((unif (IpPcΩ n r)).law (fiberSet (ipPcMsgs π))).entropy ≤
      c + r * Real.logb 2 ((vmsgBound n r : ℝ) + 1) := by
  have h1 := ((unif (IpPcΩ n r)).law (fiberSet (ipPcMsgs π))).entropy_le_logb_card
    (s := univ.image (fiberSet (ipPcMsgs π)))
    fun y hy => mem_image_of_law_prob_ne_zero _ _ hy
  have h2 : (univ.image (fiberSet (ipPcMsgs π))).card ≤ 2 ^ c * (vmsgBound n r + 1) ^ r :=
    calc (univ.image (fiberSet (ipPcMsgs π))).card
        = ((univ.image (ipPcMsgs π)).image fun y =>
            univ.filter fun ω' => ipPcMsgs π ω' = y).card := by
          rw [Finset.image_image]
          rfl
      _ ≤ (univ.image (ipPcMsgs π)).card := Finset.card_image_le
      _ ≤ _ := card_image_ipPcMsgs_le π hc
  have hpos : (0 : ℝ) < (univ.image (fiberSet (ipPcMsgs π))).card := by
    exact_mod_cast Finset.card_pos.2 (Finset.image_nonempty.2 univ_nonempty)
  calc ((unif (IpPcΩ n r)).law (fiberSet (ipPcMsgs π))).entropy
      ≤ Real.logb 2 (univ.image (fiberSet (ipPcMsgs π))).card := h1
    _ ≤ Real.logb 2 ((2 ^ c * (vmsgBound n r + 1) ^ r : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le one_lt_two hpos (by exact_mod_cast h2)
    _ = c + r * Real.logb 2 ((vmsgBound n r : ℝ) + 1) := by
        push_cast
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
          Real.logb_self_eq_one one_lt_two, mul_one]

/-- A sum over `1 ≤ i ≤ r` as a sum over `Fin r`. -/
theorem sum_Icc_one_eq_sum_fin (f : ℕ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.Icc 1 r, f i = ∑ i : Fin r, f (i.val + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Fin.sum_univ_castSucc]
    simp

-- The conditioning variables `(U_{<i}, fiberSet G)` have large types, beyond the default size of
-- instance search for their decidable equality.
set_option synthInstance.maxSize 256 in
/-- **Lemma 7.9.1, in expectation** (Section 7.2:
`E ∑_{i ∈ [r]} D₁(A_i, B_i | γ_{i−1}, m'_i) ≤ L + O(r log n)`). For a deterministic protocol of
depth at most `c`, the expected total Shannon entropy loss is at most `c + r log₂(N + 1)`, with
`N = ⌊log₂ |Ω|⌋₊` the bound of Lemma 7.8. The proof uses the chain rule for `H(X | G)`, where
`X = (U_0, …, U_r)` and `G` are all real and virtual messages; see the module docstring. -/
theorem expect_sum_infoLoss_le (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) {c : ℕ}
    (hc : π.depth ≤ c) :
    ∑ ω, (unif (IpPcΩ n r)).prob ω * ∑ i ∈ Finset.Icc 1 r, infoLoss π i ω ≤
      c + r * Real.logb 2 ((vmsgBound n r : ℝ) + 1) := by
  set X : IpPcΩ n r → Fin (r + 1) → IpPcUType n := ipPcInputs with hX
  set G' := fiberSet (ipPcMsgs π) with hG'
  set A : ℝ := Real.logb 2 ((n.factorial : ℝ) ^ 2) with hA
  set t : Fin (r + 1) → ℝ := fun i => condEntropy (unif (IpPcΩ n r)) (fun ω => X ω i)
    (fun ω => ((fun j : {j : Fin (r + 1) // j.val < i.val} => X ω j.1), G' ω)) with ht
  -- the chain rule over coordinates
  have hchain : condEntropy (unif (IpPcΩ n r)) X G' = t 0 + ∑ i : Fin r, t i.succ := by
    rw [← Fin.sum_univ_succ]
    exact condEntropy_pi_eq_sum _ X G'
  -- `H(X | G) = log₂ |Ω| − H(G)`
  have hXG : condEntropy (unif (IpPcΩ n r)) X G' =
      Real.logb 2 (Fintype.card (IpPcΩ n r)) - ((unif (IpPcΩ n r)).law G').entropy := by
    rw [condEntropy_eq_sub, entropy_law_unif_of_injective]
    intro ω ω' h
    exact ipPcInputs_injective (congrArg Prod.fst h)
  -- `H(U_0 | G) ≤ log₂(4^n)`
  have ht0 : t 0 ≤ 2 * n := by
    have h := condEntropy_le_logb_card (unif (IpPcΩ n r)) (fun ω => X ω 0)
      (fun ω => ((fun j : {j : Fin (r + 1) // j.val < (0 : Fin (r + 1)).val} => X ω j.1), G' ω))
      (univ.map ⟨Sum.inl, Sum.inl_injective⟩)
      fun ω _ => Finset.mem_map_of_mem _ (mem_univ (ω.2.1, ω.2.2.1))
    rw [Finset.card_map, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at h
    refine h.trans_eq ?_
    push_cast
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    ring
  -- `H(U_i | Γ_{i−1}, M'_i) ≥ H(U_i | U_{<i}, G)`
  have htsucc : ∀ i : Fin r, t i.succ ≤ condEntropy (unif (IpPcΩ n r)) (ipPcPi (i.val + 1))
      (fiberSet (ipPcFullHist π (i.val + 1))) := by
    intro i
    have hir : i.val + 1 ≤ r := i.isLt
    have e : t i.succ = condEntropy (unif (IpPcΩ n r)) (ipPcPi (i.val + 1))
        (fun ω => ((fun j : {j : Fin (r + 1) // j.val < i.succ.val} => X ω j.1), G' ω)) :=
      condEntropy_eq_of_comp_left _ _ Sum.inr (Sum.elim (fun _ => (1, 1)) id)
        (fun _ => rfl) (fun _ => rfl)
    rw [e]
    refine condEntropy_le_of_refines _ _ fun ω ω' h => ?_
    rw [fiberSet_eq_iff]
    simp only [Prod.mk.injEq] at h
    obtain ⟨hXe, hGe⟩ := h
    rw [hG', fiberSet_eq_iff] at hGe
    simp only [ipPcMsgs, Prod.mk.injEq] at hGe
    simp only [ipPcFullHist, ipPcHist, Prod.mk.injEq]
    refine ⟨⟨?_, π.roundPrefix_eq_of_le hir hGe.1⟩, by
      rw [vmsgs_eq_take π hir, vmsgs_eq_take π hir ω', hGe.2]⟩
    funext l
    simp only [ipPcRevealed]
    by_cases hl : l.val + 2 ≤ i.val + 1
    · rw [ite_eq_left hl, ite_eq_left hl]
      exact congrArg some (congrFun hXe ⟨l, show l.val < i.val + 1 by omega⟩)
    · rw [ite_eq_right hl, ite_eq_right hl]
  -- the expected entropy loss of round `i`
  have hterm : ∀ i, ∑ ω, (unif (IpPcΩ n r)).prob ω * infoLoss π i ω =
      A - condEntropy (unif (IpPcΩ n r)) (ipPcPi i) (fiberSet (ipPcFullHist π i)) := by
    intro i
    rw [← sum_entropy_condAt_eq_condEntropy]
    simp only [infoLoss, permLaw, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, (unif (IpPcΩ n r)).sum_eq_one, one_mul]
  have hcard := logb_card_ipPcΩ n r
  have hG := entropy_fiberSet_ipPcMsgs_le π hc
  calc ∑ ω, (unif (IpPcΩ n r)).prob ω * ∑ i ∈ Finset.Icc 1 r, infoLoss π i ω
      = ∑ i ∈ Finset.Icc 1 r, ∑ ω, (unif (IpPcΩ n r)).prob ω * infoLoss π i ω := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ i ∈ Finset.Icc 1 r,
          (A - condEntropy (unif (IpPcΩ n r)) (ipPcPi i) (fiberSet (ipPcFullHist π i))) :=
        Finset.sum_congr rfl fun i _ => hterm i
    _ = ∑ i : Fin r, (A - condEntropy (unif (IpPcΩ n r)) (ipPcPi (i.val + 1))
          (fiberSet (ipPcFullHist π (i.val + 1)))) :=
        sum_Icc_one_eq_sum_fin (fun i => A - condEntropy (unif (IpPcΩ n r)) (ipPcPi i)
          (fiberSet (ipPcFullHist π i))) r
    _ ≤ ∑ i : Fin r, (A - t i.succ) :=
        Finset.sum_le_sum fun i _ => by linarith [htsucc i]
    _ = r * A - ∑ i : Fin r, t i.succ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((unif (IpPcΩ n r)).law G').entropy := by linarith
    _ ≤ c + r * Real.logb 2 ((vmsgBound n r : ℝ) + 1) := hG

end CommunicationComplexity.Rounds
