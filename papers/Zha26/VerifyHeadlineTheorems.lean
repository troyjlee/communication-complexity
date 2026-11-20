import CommunicationComplexity.GraphConnectivity.RandomizedMain
import CommunicationComplexity.Rounds.Main

/-! # Zhang, graph connectivity: checking the headline theorem statements

Each `check_…` theorem below restates, word for word, a statement shown in `README.md` in this
folder: a headline theorem of [Zha26] (Z. Zhang, *Settling Nondeterministic Communication
Complexity of Graph Connectivity*, ECCC TR26-269) or a companion statement. Each is proved by
citing the library, so if this file compiles, the library proves exactly these statements. The
theorems whose statement is a named `Prop` are also restated with that `Prop` unfolded
(`…_unfolded`), which checks the displayed bodies of those definitions. The section "The displayed
definitions" restates the body of every other displayed definition, proved by `rfl`, and the
types of the fields and constructors of the displayed structures and inductive types.

After every theorem, `#guard_msgs` and `#print axioms` require that the proof depends on
nothing beyond Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`: no
`sorryAx` (an unfinished proof) and no axiom of the project.

The last sections prove the small facts that `README.md` relies on, and check its example.

Run from the root of the repository, after building the imports (see `README.md`):

    lake env lean papers/Zha26/VerifyHeadlineTheorems.lean
-/

set_option autoImplicit false

namespace Zha26HeadlineVerification

open CommunicationComplexity CommunicationComplexity.GraphConnectivity

/-! ## Theorem 1.1: nondeterministic complexity -/

section Theorem11

open Equiv Real Filter SimpleGraph

theorem check_conn_certComplexity_isTheta :
    (fun N : ℕ => (N : ℝ) * logb 2 N) =Θ[atTop]
      fun N => (certComplexity (Conn (Fin N)) true : ℝ) :=
  CommunicationComplexity.GraphConnectivity.conn_certComplexity_isTheta

/-- info: 'Zha26HeadlineVerification.check_conn_certComplexity_isTheta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_conn_certComplexity_isTheta

theorem check_conn_lowerBound_threshold {N : ℕ} (hN : 2 ^ 162 ≤ N) {k : ℕ}
    (hk : HasCertificates (Conn (Fin N)) true k) : 1 / 80 * N * logb 2 N ≤ k :=
  CommunicationComplexity.GraphConnectivity.conn_lowerBound_threshold hN hk

/-- info: 'Zha26HeadlineVerification.check_conn_lowerBound_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_conn_lowerBound_threshold

theorem check_conn_upperBound : ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ k : ℕ,
    (k : ℝ) ≤ C * N * logb 2 N ∧ HasProtocol (Conn (Fin N)) k :=
  CommunicationComplexity.GraphConnectivity.conn_upperBound

/-- info: 'Zha26HeadlineVerification.check_conn_upperBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_conn_upperBound

theorem check_conn_hasProtocol (N : ℕ) : HasProtocol (Conn (Fin N)) (N * Nat.clog 2 N + 1) :=
  CommunicationComplexity.GraphConnectivity.conn_hasProtocol N

/-- info: 'Zha26HeadlineVerification.check_conn_hasProtocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_conn_hasProtocol

/-- `conn_lowerBound_threshold` with every cast written out: all arithmetic in the bound is in
`ℝ`, so `1 / 80` is the real number `1/80`, not natural-number division. -/
theorem conn_lowerBound_threshold_casts {N : ℕ} (hN : 2 ^ 162 ≤ N) {k : ℕ}
    (hk : HasCertificates (Conn (Fin N)) true k) :
    (1 / 80 : ℝ) * (N : ℝ) * Real.logb 2 (N : ℝ) ≤ (k : ℝ) :=
  CommunicationComplexity.GraphConnectivity.conn_lowerBound_threshold hN hk

/-- info: 'Zha26HeadlineVerification.conn_lowerBound_threshold_casts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms conn_lowerBound_threshold_casts

theorem check_theorem41 : Theorem41 :=
  CommunicationComplexity.GraphConnectivity.theorem41

/-- info: 'Zha26HeadlineVerification.check_theorem41' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_theorem41

/-- Theorem 4.1 with `Theorem41`, `BConnLowerBound` and `BConnUpperBound` unfolded, exactly as
displayed. -/
theorem theorem41_unfolded :
    (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℕ,
      HasCertificates (BConn n) true k → c * n * Real.logb 2 n ≤ k) ∧
    (∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ k : ℕ,
      (k : ℝ) ≤ C * n * Real.logb 2 n ∧ HasCertificates (BConn n) true k) :=
  CommunicationComplexity.GraphConnectivity.theorem41

/-- info: 'Zha26HeadlineVerification.theorem41_unfolded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms theorem41_unfolded

end Theorem11

section Operational

open Equiv Real

theorem check_conn_nondet_lowerBound_threshold {N : ℕ} (hN : 2 ^ 162 ≤ N) {c : ℕ}
    (h : HasNondetProtocol (Conn (Fin N)) true c) : 1 / 80 * N * logb 2 N ≤ c :=
  CommunicationComplexity.GraphConnectivity.conn_nondet_lowerBound_threshold hN h

/-- info: 'Zha26HeadlineVerification.check_conn_nondet_lowerBound_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_conn_nondet_lowerBound_threshold

end Operational

/-! ## Certificates and rectangle covers -/

section Covers

variable {X Y : Type*} [Finite X] [Finite Y]

theorem check_certComplexity_eq_clog_coverNumber (P : Problem X Y) (b : Bool) :
    certComplexity P b = Nat.clog 2 (coverNumber P b) :=
  CommunicationComplexity.certComplexity_eq_clog_coverNumber P b

/-- info: 'Zha26HeadlineVerification.check_certComplexity_eq_clog_coverNumber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_certComplexity_eq_clog_coverNumber

end Covers

/-! ## Theorem 1.2: randomized complexity with error `ε` -/

section Theorem12

open Equiv Real

theorem check_connRandomizedLowerBound : ConnRandomizedLowerBound :=
  CommunicationComplexity.GraphConnectivity.connRandomizedLowerBound

/-- info: 'Zha26HeadlineVerification.check_connRandomizedLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_connRandomizedLowerBound

/-- Theorem 1.2 with `ConnRandomizedLowerBound` unfolded, exactly as displayed. -/
theorem connRandomizedLowerBound_unfolded :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c : ℕ,
      HasPublicCoinProtocol (Conn (Fin N)) ε c → a * N * Real.logb 2 (min ε⁻¹ N) ≤ c :=
  CommunicationComplexity.GraphConnectivity.connRandomizedLowerBound

/-- info: 'Zha26HeadlineVerification.connRandomizedLowerBound_unfolded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms connRandomizedLowerBound_unfolded

theorem check_conn_privateCoin_lowerBound :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c : ℕ,
      HasPrivateCoinProtocol (Conn (Fin N)) ε c → a * N * Real.logb 2 (min ε⁻¹ N) ≤ c :=
  CommunicationComplexity.GraphConnectivity.conn_privateCoin_lowerBound

/-- info: 'Zha26HeadlineVerification.check_conn_privateCoin_lowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_conn_privateCoin_lowerBound

theorem check_bconnRandomizedLowerBound : BConnRandomizedLowerBound :=
  CommunicationComplexity.GraphConnectivity.bconnRandomizedLowerBound

/-- info: 'Zha26HeadlineVerification.check_bconnRandomizedLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_bconnRandomizedLowerBound

/-- Theorem 5.1 with `BConnRandomizedLowerBound` unfolded, exactly as displayed. -/
theorem bconnRandomizedLowerBound_unfolded :
    ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c : ℕ,
      HasPublicCoinProtocol (BConn n) ε c → a * n * Real.logb 2 (min ε⁻¹ n) ≤ c :=
  CommunicationComplexity.GraphConnectivity.bconnRandomizedLowerBound

/-- info: 'Zha26HeadlineVerification.bconnRandomizedLowerBound_unfolded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bconnRandomizedLowerBound_unfolded

/-- The bipartite bound implies the general one (port gadget and padding, in the library). -/
theorem bconn_randomized_implies_conn : BConnRandomizedLowerBound → ConnRandomizedLowerBound :=
  CommunicationComplexity.GraphConnectivity.connRandomizedLowerBound_of

/-- info: 'Zha26HeadlineVerification.bconn_randomized_implies_conn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bconn_randomized_implies_conn

end Theorem12

/-! ## Theorems 1.3 and 1.4: bounded rounds -/

section Rounds

open Equiv CommunicationComplexity.Rounds

theorem check_connRoundLowerBound : ConnRoundLowerBound :=
  CommunicationComplexity.Rounds.connRoundLowerBound

/-- info: 'Zha26HeadlineVerification.check_connRoundLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_connRoundLowerBound

/-- Theorem 1.3 with `ConnRoundLowerBound` unfolded, exactly as displayed. -/
theorem connRoundLowerBound_unfolded :
    ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ b * Real.logb 2 N → ∀ c : ℕ, HasRoundPublicCoinProtocol (Conn (Fin N)) r ε c →
        a * N * Real.logb 2 N / r ≤ c :=
  CommunicationComplexity.Rounds.connRoundLowerBound

/-- info: 'Zha26HeadlineVerification.connRoundLowerBound_unfolded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms connRoundLowerBound_unfolded

theorem check_conn_oneRound_tight :
    ∀ ε : ℝ, ε < 1 / 2 → ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (∀ c : ℕ, HasRoundPublicCoinProtocol (Conn (Fin N)) 1 ε c → a * N * Real.logb 2 N ≤ c) ∧
        HasRoundProtocol (Conn (Fin N)) 1 (N * Nat.clog 2 N) :=
  CommunicationComplexity.Rounds.conn_oneRound_tight

/-- info: 'Zha26HeadlineVerification.check_conn_oneRound_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_conn_oneRound_tight

theorem check_ipPcLowerBound : IpPcLowerBound :=
  CommunicationComplexity.Rounds.ipPcLowerBound

/-- info: 'Zha26HeadlineVerification.check_ipPcLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_ipPcLowerBound

/-- Theorem 1.4 with `IpPcLowerBound` unfolded, exactly as displayed. -/
theorem ipPcLowerBound_unfolded :
    ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ b * Real.logb 2 n → ∀ c : ℕ, HasRoundPublicCoinProtocol (ipPC n r) r ε c →
        a * n * Real.logb 2 n ≤ c :=
  CommunicationComplexity.Rounds.ipPcLowerBound

/-- info: 'Zha26HeadlineVerification.ipPcLowerBound_unfolded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ipPcLowerBound_unfolded

theorem check_bconnRoundLowerBound : BConnRoundLowerBound :=
  CommunicationComplexity.Rounds.bconnRoundLowerBound

/-- info: 'Zha26HeadlineVerification.check_bconnRoundLowerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_bconnRoundLowerBound

/-- Theorem 6.1 with `BConnRoundLowerBound` unfolded, exactly as displayed. -/
theorem bconnRoundLowerBound_unfolded :
    ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ b * Real.logb 2 n → ∀ c : ℕ, HasRoundPublicCoinProtocol (BConn n) r ε c →
        a * n * Real.logb 2 n / r ≤ c :=
  CommunicationComplexity.Rounds.bconnRoundLowerBound

/-- info: 'Zha26HeadlineVerification.bconnRoundLowerBound_unfolded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bconnRoundLowerBound_unfolded

/-- The bipartite bound implies the general one (port gadget and padding, in the library). -/
theorem bconn_round_implies_conn : BConnRoundLowerBound → ConnRoundLowerBound :=
  CommunicationComplexity.Rounds.connRoundLowerBound_of

/-- info: 'Zha26HeadlineVerification.bconn_round_implies_conn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bconn_round_implies_conn

end Rounds

/-! ## Small facts used in the reader

These short proofs back remarks in `README.md`. (`conn_lowerBound_threshold_casts` and the
`bconn_…_implies_conn` facts are in the sections above.)

* `conn_domain_iff`, `conn_value_iff`: the promise of `Conn` says that the two edge sets are
  disjoint, and its value is `true` exactly when `G ⊔ H` is connected.
* `bconn_cert_of_conn`: certificates for connectivity give certificates for `bConn`, so the
  bipartite lower bound of Theorem 4.1 is the stronger one.
* `conn_publicCoin_exists`, `conn_roundPublicCoin_exists`, `ipPC_roundPublicCoin_exists`: the
  hypotheses of Theorems 1.2–1.4 can be met. For every size, every number of rounds `r ≥ 1` and
  every error `ε ≥ 0` there is a protocol of the required kind, so the bounds are not vacuous.
* `conn_randomized_receiverOutput`: Theorem 1.2 for protocols in which only the receiver of the
  last message outputs (the paper's convention), with one extra bit.
* `connRound_littleO_form`, `bconnRound_littleO_form`, `ipPc_littleO_form`: Theorems 1.3, 6.1
  and 1.4 imply the paper's forms with `r = o(log N)`.
* `error_nonneg_of_hasRoundPublicCoinProtocol`: an error bound `ε < 0` cannot be met.
* `protocols_finite`, `lprotocols_finite`: for finite input types there are finitely many
  protocol trees of each depth, so finite seed spaces lose nothing.
* `permAct_apply_self`, `permAct_mul`, `chainPerm_two`: the conventions for permutations acting
  on bit vectors in `IP∘PC`.
-/

section SmallFacts

open Equiv Real Filter CommunicationComplexity.Rounds

/-- The promise of `Conn`: the edge sets of Alice's and Bob's graphs are disjoint. -/
theorem conn_domain_iff {N : ℕ} (G H : SimpleGraph (Fin N)) :
    (G, H) ∈ (Conn (Fin N)).domain ↔ Disjoint G.edgeSet H.edgeSet :=
  SimpleGraph.disjoint_edgeSet.symm

/-- info: 'Zha26HeadlineVerification.conn_domain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms conn_domain_iff

/-- The value of `Conn`: `true` exactly when `G ⊔ H` is connected. -/
theorem conn_value_iff {N : ℕ} (G H : SimpleGraph (Fin N)) :
    (Conn (Fin N)).value G H = true ↔ (G ⊔ H).Connected :=
  conn_value_eq_true_iff G H

/-- info: 'Zha26HeadlineVerification.conn_value_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms conn_value_iff

/-- Certificates for connectivity on `N ≥ 4` vertices give certificates of the same length for
`BConn ⌊N/4⌋`, so the lower bound of Theorem 4.1 for `bConn` transfers to connectivity. -/
theorem bconn_cert_of_conn {N k : ℕ} (hN : 4 ≤ N) (hk : HasCertificates (Conn (Fin N)) true k) :
    HasCertificates (BConn (N / 4)) true k :=
  hasCertificates_bconn_of_conn hN hk

/-- info: 'Zha26HeadlineVerification.bconn_cert_of_conn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bconn_cert_of_conn

/-- The hypothesis of Theorem 1.2 can be met: for every `N` and every error `ε ≥ 0`,
connectivity on `N` vertices has a public-coin protocol of cost `N ⌈log₂ N⌉ + 1`. -/
theorem conn_publicCoin_exists (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    HasPublicCoinProtocol (Conn (Fin N)) ε (N * Nat.clog 2 N + 1) :=
  (conn_hasProtocol N).hasPublicCoin hε

/-- info: 'Zha26HeadlineVerification.conn_publicCoin_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms conn_publicCoin_exists

/-- The hypothesis of Theorem 1.3 can be met: for every `N`, every `r ≥ 1` and every error
`ε ≥ 0`, connectivity on `N` vertices has an `r`-round public-coin protocol. -/
theorem conn_roundPublicCoin_exists (N r : ℕ) (hr : 1 ≤ r) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ c : ℕ, HasRoundPublicCoinProtocol (Conn (Fin N)) r ε c := by
  obtain ⟨m, μ, P, hP, herr⟩ :=
    (hasRoundProtocol_of_fintype (Conn (Fin N)) hr).hasRoundPublicCoinProtocol
  exact ⟨_, m, μ, P, hP, fun x y hv => (herr x y hv).trans hε⟩

/-- info: 'Zha26HeadlineVerification.conn_roundPublicCoin_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms conn_roundPublicCoin_exists

/-- The hypothesis of Theorem 1.4 can be met: for every `n`, every `r ≥ 1` and every error
`ε ≥ 0`, `IP∘PC_{n,r}` has an `r`-round public-coin protocol. -/
theorem ipPC_roundPublicCoin_exists (n r : ℕ) (hr : 1 ≤ r) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ c : ℕ, HasRoundPublicCoinProtocol (ipPC n r) r ε c := by
  obtain ⟨m, μ, P, hP, herr⟩ := (ipPC_hasRoundProtocol n r hr).hasRoundPublicCoinProtocol
  exact ⟨_, m, μ, P, hP, fun x y hv => (herr x y hv).trans hε⟩

/-- info: 'Zha26HeadlineVerification.ipPC_roundPublicCoin_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ipPC_roundPublicCoin_exists

/-- **Theorem 1.2 for receiver output.** In the paper's convention only the receiver of the last
message outputs. A public-coin protocol of that kind (`LProtocol` leaves) with cost `c` and error
`ε` becomes a public-output protocol of cost `c + 1` (the receiver announces the answer), so
Theorem 1.2 bounds `c + 1`. -/
theorem conn_randomized_receiverOutput :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∀ c m : ℕ,
      ∀ (μ : FinDist (Fin m))
        (P : Fin m → LProtocol (SimpleGraph (Fin N)) (SimpleGraph (Fin N)) Bool),
        (∀ s, μ.prob s ≠ 0 → (P s).depth ≤ c) →
        (∀ G H, (G, H) ∈ (Conn (Fin N)).domain → oneWayErrProb (Conn (Fin N)) μ P G H ≤ ε) →
          a * N * Real.logb 2 (min ε⁻¹ N) ≤ c + 1 := by
  obtain ⟨a, ha, N₀, h⟩ := connRandomizedLowerBound
  refine ⟨a, ha, N₀, fun N hN ε hε0 hε1 c m μ P hdepth herr => ?_⟩
  have hPC : HasPublicCoinProtocol (Conn (Fin N)) ε (c + 1) := by
    refine ⟨m, μ, fun s => (P s).publish, fun s hs => ?_, fun G H hv => ?_⟩
    · exact (LProtocol.depth_publish _).trans (Nat.add_le_add_right (hdepth s hs) 1)
    · have he : errProb (Conn (Fin N)) μ (fun s => (P s).publish) G H =
          oneWayErrProb (Conn (Fin N)) μ P G H := by
        simp only [errProb, oneWayErrProb, LProtocol.run_publish]
      rw [he]
      exact herr G H hv
  have hb := h N hN ε hε0 hε1 (c + 1) hPC
  push_cast at hb
  exact hb

/-- info: 'Zha26HeadlineVerification.conn_randomized_receiverOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms conn_randomized_receiverOutput

/-- **Theorem 1.3 in the paper's form.** For a fixed error `ε < 1/2` and a number of rounds
`r(N) ≥ 1` with `r(N) = o(log N)`, every `r(N)`-round public-coin protocol for connectivity on
`N` vertices costs at least `a N log₂ N / r(N)`, for all large `N`. -/
theorem connRound_littleO_form (ε : ℝ) (hε : ε < 1 / 2) (r : ℕ → ℕ) (hr1 : ∀ N, 1 ≤ r N)
    (hr : (fun N => (r N : ℝ)) =o[atTop] fun N => Real.logb 2 N) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ N in atTop, ∀ c : ℕ,
      HasRoundPublicCoinProtocol (Conn (Fin N)) (r N) ε c → a * N * Real.logb 2 N / r N ≤ c := by
  obtain ⟨a, b, ha, hb, N₀, h⟩ := connRoundLowerBound ε hε
  refine ⟨a, ha, ?_⟩
  filter_upwards [hr.def hb, eventually_ge_atTop (max N₀ 1)] with N hN hN0
  intro c hc
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN0
  have hlog : 0 ≤ Real.logb 2 N := Real.logb_nonneg one_lt_two hN1
  have hrN : (r N : ℝ) ≤ b * Real.logb 2 N := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hlog] using hN
  exact h N (le_of_max_le_left hN0) (r N) (hr1 N) hrN c hc

/-- info: 'Zha26HeadlineVerification.connRound_littleO_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms connRound_littleO_form

/-- **Theorem 6.1 in the paper's form**, for `bConn_N` with `N = 2n`: for a fixed error `ε < 1/2`
and `r(n) ≥ 1` with `r(n) = o(log n)`, every `r(n)`-round public-coin protocol for `BConn n`
costs at least `a n log₂ n / r(n)`, for all large `n`. -/
theorem bconnRound_littleO_form (ε : ℝ) (hε : ε < 1 / 2) (r : ℕ → ℕ) (hr1 : ∀ n, 1 ≤ r n)
    (hr : (fun n => (r n : ℝ)) =o[atTop] fun n => Real.logb 2 n) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ c : ℕ,
      HasRoundPublicCoinProtocol (BConn n) (r n) ε c → a * n * Real.logb 2 n / r n ≤ c := by
  obtain ⟨a, b, ha, hb, n₀, h⟩ := bconnRoundLowerBound ε hε
  refine ⟨a, ha, ?_⟩
  filter_upwards [hr.def hb, eventually_ge_atTop (max n₀ 1)] with n hn hn0
  intro c hc
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn0
  have hlog : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two hn1
  have hrn : (r n : ℝ) ≤ b * Real.logb 2 n := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hlog] using hn
  exact h n (le_of_max_le_left hn0) (r n) (hr1 n) hrn c hc

/-- info: 'Zha26HeadlineVerification.bconnRound_littleO_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bconnRound_littleO_form

/-- A negative error bound cannot be met: error probabilities are nonnegative, so on a problem
with at least one valid input, an `r`-round public-coin protocol with error at most `ε` forces
`0 ≤ ε`. So in Theorems 1.3 and 1.4 only `0 ≤ ε < 1/2` carries content. -/
theorem error_nonneg_of_hasRoundPublicCoinProtocol {X Y : Type*} {P : Problem X Y} {r : ℕ}
    {ε : ℝ} {c : ℕ} (x : X) (y : Y) (hxy : (x, y) ∈ P.domain)
    (h : HasRoundPublicCoinProtocol P r ε c) : 0 ≤ ε := by
  obtain ⟨m, μ, P', -, herr⟩ := h
  refine le_trans ?_ (herr x y hxy)
  exact Finset.sum_nonneg fun s _ => mul_nonneg (μ.nonneg s) (wrong_nonneg _ _ _ _)

/-- info: 'Zha26HeadlineVerification.error_nonneg_of_hasRoundPublicCoinProtocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms error_nonneg_of_hasRoundPublicCoinProtocol

/-- **Theorem 1.4 in the paper's form (Theorem 7.1).** For a fixed error `ε < 1/2` and a number
of rounds `r(n) ≥ 1` with `r(n) = o(log n)`, every `r(n)`-round public-coin protocol for
`IP∘PC_{n,r(n)}` costs at least `a n log₂ n`, for all large `n`. -/
theorem ipPc_littleO_form (ε : ℝ) (hε : ε < 1 / 2) (r : ℕ → ℕ) (hr1 : ∀ n, 1 ≤ r n)
    (hr : (fun n => (r n : ℝ)) =o[atTop] fun n => Real.logb 2 n) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ c : ℕ,
      HasRoundPublicCoinProtocol (ipPC n (r n)) (r n) ε c → a * n * Real.logb 2 n ≤ c := by
  obtain ⟨a, b, ha, hb, n₀, h⟩ := ipPcLowerBound ε hε
  refine ⟨a, ha, ?_⟩
  filter_upwards [hr.def hb, eventually_ge_atTop (max n₀ 1)] with n hn hn0
  intro c hc
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn0
  have hlog : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two hn1
  have hrn : (r n : ℝ) ≤ b * Real.logb 2 n := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hlog] using hn
  exact h n (le_of_max_le_left hn0) (r n) (hr1 n) hrn c hc

/-- info: 'Zha26HeadlineVerification.ipPc_littleO_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ipPc_littleO_form

/-- `permAct σ` moves the bit in position `i` to position `σ i`, as the permutation matrix of
`σ` does. -/
theorem permAct_apply_self {n : ℕ} (σ : Perm (Fin n)) (w : Fin n → Bool) (i : Fin n) :
    permAct σ w (σ i) = w i := by
  simp [permAct]

/-- info: 'Zha26HeadlineVerification.permAct_apply_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms permAct_apply_self

/-- Acting by a product acts by the right factor first, as matrices do. -/
theorem permAct_mul {n : ℕ} (σ τ : Perm (Fin n)) (w : Fin n → Bool) :
    permAct (σ * τ) w = permAct σ (permAct τ w) := by
  funext j
  simp [permAct]

/-- info: 'Zha26HeadlineVerification.permAct_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms permAct_mul

/-- With two layers, `chainPerm f = f 1 * f 0`: the first layer acts first. -/
theorem chainPerm_two {n : ℕ} (f : Fin 2 → Perm (Fin n)) : chainPerm f = f 1 * f 0 := by
  simp [chainPerm, List.ofFn_succ]

/-- info: 'Zha26HeadlineVerification.chainPerm_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms chainPerm_two

/-- **Finitely many protocols of each depth.** For finite input types there are only finitely
many public-output protocol trees of depth at most `c`. So any distribution over such trees is a
distribution on a finite set, which a finite seed space `Fin m` can list. -/
theorem protocols_finite (X Y : Type*) [Finite X] [Finite Y] (c : ℕ) :
    {p : Protocol X Y Bool | p.depth ≤ c}.Finite := by
  induction c with
  | zero =>
    refine (Set.finite_range fun b : Bool => (Protocol.output b : Protocol X Y Bool)).subset ?_
    intro p hp
    cases p with
    | output o => exact ⟨o, rfl⟩
    | alice f next => simp [Protocol.depth] at hp
    | bob g next => simp [Protocol.depth] at hp
  | succ c ih =>
    have := ih.to_subtype
    let S := {p : Protocol X Y Bool | p.depth ≤ c}
    refine ((Set.finite_range fun b : Bool => (Protocol.output b : Protocol X Y Bool)).union
      ((Set.finite_range fun q : (X → Bool) × S × S =>
          (Protocol.alice q.1 fun β => if β then q.2.2.1 else q.2.1.1 : Protocol X Y Bool)).union
        (Set.finite_range fun q : (Y → Bool) × S × S =>
          (Protocol.bob q.1 fun β => if β then q.2.2.1 else q.2.1.1 : Protocol X Y Bool)))).subset ?_
    intro p hp
    have hp' : p.depth ≤ c + 1 := hp
    cases p with
    | output o => exact Or.inl ⟨o, rfl⟩
    | alice f next =>
      simp only [Protocol.depth] at hp'
      refine Or.inr (Or.inl ⟨⟨f, ⟨next false, by show _ ≤ c; omega⟩,
        ⟨next true, by show _ ≤ c; omega⟩⟩, ?_⟩)
      simp only
      congr 1
      funext β
      cases β <;> rfl
    | bob g next =>
      simp only [Protocol.depth] at hp'
      refine Or.inr (Or.inr ⟨⟨g, ⟨next false, by show _ ≤ c; omega⟩,
        ⟨next true, by show _ ≤ c; omega⟩⟩, ?_⟩)
      simp only
      congr 1
      funext β
      cases β <;> rfl

/-- info: 'Zha26HeadlineVerification.protocols_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms protocols_finite

/-- The same for protocols with local outputs, as used in the round model. -/
theorem lprotocols_finite (X Y : Type*) [Finite X] [Finite Y] (c : ℕ) :
    {p : LProtocol X Y Bool | p.depth ≤ c}.Finite := by
  have hleaf : (Set.range (fun f : X → Bool => (LProtocol.outA f : LProtocol X Y Bool)) ∪
      Set.range (fun g : Y → Bool => (LProtocol.outB g : LProtocol X Y Bool))).Finite :=
    (Set.finite_range _).union (Set.finite_range _)
  induction c with
  | zero =>
    refine hleaf.subset ?_
    intro p hp
    cases p with
    | outA f => exact Or.inl ⟨f, rfl⟩
    | outB g => exact Or.inr ⟨g, rfl⟩
    | alice f next => simp [LProtocol.depth] at hp
    | bob g next => simp [LProtocol.depth] at hp
  | succ c ih =>
    have := ih.to_subtype
    let S := {p : LProtocol X Y Bool | p.depth ≤ c}
    refine (hleaf.union
      ((Set.finite_range fun q : (X → Bool) × S × S =>
          (LProtocol.alice q.1 fun β => if β then q.2.2.1 else q.2.1.1 : LProtocol X Y Bool)).union
        (Set.finite_range fun q : (Y → Bool) × S × S =>
          (LProtocol.bob q.1 fun β => if β then q.2.2.1 else q.2.1.1 :
            LProtocol X Y Bool)))).subset ?_
    intro p hp
    have hp' : p.depth ≤ c + 1 := hp
    cases p with
    | outA f => exact Or.inl (Or.inl ⟨f, rfl⟩)
    | outB g => exact Or.inl (Or.inr ⟨g, rfl⟩)
    | alice f next =>
      simp only [LProtocol.depth] at hp'
      refine Or.inr (Or.inl ⟨⟨f, ⟨next false, by show _ ≤ c; omega⟩,
        ⟨next true, by show _ ≤ c; omega⟩⟩, ?_⟩)
      simp only
      congr 1
      funext β
      cases β <;> rfl
    | bob g next =>
      simp only [LProtocol.depth] at hp'
      refine Or.inr (Or.inr ⟨⟨g, ⟨next false, by show _ ≤ c; omega⟩,
        ⟨next true, by show _ ≤ c; omega⟩⟩, ?_⟩)
      simp only
      congr 1
      funext β
      cases β <;> rfl

/-- info: 'Zha26HeadlineVerification.lprotocols_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lprotocols_finite

end SmallFacts

/-! ## The appendix: the minima are well defined -/

section Appendix

variable {X Y : Type*}

theorem check_exists_hasCertificates [Finite X] [Finite Y] (P : Problem X Y) (b : Bool) :
    ∃ c, HasCertificates P b c :=
  CommunicationComplexity.exists_hasCertificates P b

/-- info: 'Zha26HeadlineVerification.check_exists_hasCertificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_exists_hasCertificates

theorem check_exists_hasCover [Finite X] [Finite Y] (P : Problem X Y) (b : Bool) :
    ∃ k, HasCover P b k :=
  CommunicationComplexity.exists_hasCover P b

/-- info: 'Zha26HeadlineVerification.check_exists_hasCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_exists_hasCover

end Appendix

/-! ## The displayed definitions

Each `example` below restates the body of a definition shown in `README.md`, copied from the
display, and is proved by `rfl` or `Iff.rfl`. It compiles only if the library's definition is the
one the page shows. Definitions by pattern matching are checked one equation at a time. For the
displayed structures and inductive types, the examples check the type of every field and
constructor. (The named `Prop`s of the headline theorems are checked by the `…_unfolded`
theorems above.) -/

section Definitions

open Equiv CommunicationComplexity.Rounds

variable {X Y O : Type*}

-- `Problem`, `Problem.total`, `Conn`, `BConn`, `IsFullCycle`
example (P : Problem X Y) : Set (X × Y) := P.domain
example (P : Problem X Y) : X → Y → Bool := P.value
example (d : Set (X × Y)) (v : X → Y → Bool) : Problem X Y := ⟨d, v⟩
example (f : X → Y → Bool) : Problem.total f = { domain := Set.univ, value := f } := rfl
open Classical in
example (V : Type*) : Conn V =
    { domain := {p | Disjoint p.1 p.2}, value := fun G H => decide (G ⊔ H).Connected } := rfl
example (n : ℕ) : BConn n = Problem.total fun a b => decide (IsFullCycle (b⁻¹ * a)) := rfl
example {α : Type*} (σ : Perm α) : IsFullCycle σ ↔ σ.IsCycleOn Set.univ := Iff.rfl

-- certificates and covers
example (P : Problem X Y) (b : Bool) (c : ℕ) (S : CertificateSystem P b c) :
    X → (Fin c → Bool) → Prop := S.checkA
example (P : Problem X Y) (b : Bool) (c : ℕ) (S : CertificateSystem P b c) :
    Y → (Fin c → Bool) → Prop := S.checkB
example (P : Problem X Y) (b : Bool) (c : ℕ) (S : CertificateSystem P b c) :
    ∀ x y, (x, y) ∈ P.domain → (P.value x y = b ↔ ∃ w, S.checkA x w ∧ S.checkB y w) :=
  S.correct
example (P : Problem X Y) (b : Bool) (c : ℕ) (cA : X → (Fin c → Bool) → Prop)
    (cB : Y → (Fin c → Bool) → Prop)
    (h : ∀ x y, (x, y) ∈ P.domain → (P.value x y = b ↔ ∃ w, cA x w ∧ cB y w)) :
    CertificateSystem P b c := ⟨cA, cB, h⟩
example (P : Problem X Y) (b : Bool) (c : ℕ) :
    HasCertificates P b c = Nonempty (CertificateSystem P b c) := rfl
open Classical in
example [Finite X] [Finite Y] (P : Problem X Y) (b : Bool) :
    certComplexity P b = Nat.find (exists_hasCertificates P b) := rfl
example (P : Problem X Y) (b : Bool) (A : Set X) (B : Set Y) :
    IsMonoRect P b A B ↔ ∀ x ∈ A, ∀ y ∈ B, (x, y) ∈ P.domain → P.value x y = b := Iff.rfl
example (P : Problem X Y) (b : Bool) {ι : Type*} (R : ι → Set X × Set Y) :
    IsCover P b R ↔ (∀ i, IsMonoRect P b (R i).1 (R i).2) ∧
      ∀ x y, (x, y) ∈ P.domain → P.value x y = b → ∃ i, x ∈ (R i).1 ∧ y ∈ (R i).2 :=
  ⟨fun h => ⟨h.mono, h.covers⟩, fun h => ⟨h.1, h.2⟩⟩
example (P : Problem X Y) (b : Bool) (k : ℕ) :
    HasCover P b k ↔ ∃ R : Fin k → Set X × Set Y, IsCover P b R := Iff.rfl
open Classical in
example [Finite X] [Finite Y] (P : Problem X Y) (b : Bool) :
    coverNumber P b = Nat.find (exists_hasCover P b) := rfl

-- deterministic protocols
example (o : O) : Protocol X Y O := .output o
example (f : X → Bool) (next : Bool → Protocol X Y O) : Protocol X Y O := .alice f next
example (g : Y → Bool) (next : Bool → Protocol X Y O) : Protocol X Y O := .bob g next
example (o : O) (x : X) (y : Y) : (Protocol.output o : Protocol X Y O).run x y = o := rfl
example (f : X → Bool) (next : Bool → Protocol X Y O) (x : X) (y : Y) :
    (Protocol.alice f next).run x y = (next (f x)).run x y := rfl
example (g : Y → Bool) (next : Bool → Protocol X Y O) (x : X) (y : Y) :
    (Protocol.bob g next).run x y = (next (g y)).run x y := rfl
example (o : O) : (Protocol.output o : Protocol X Y O).depth = 0 := rfl
example (f : X → Bool) (next : Bool → Protocol X Y O) :
    (Protocol.alice f next).depth = max (next false).depth (next true).depth + 1 := rfl
example (g : Y → Bool) (next : Bool → Protocol X Y O) :
    (Protocol.bob g next).depth = max (next false).depth (next true).depth + 1 := rfl
example (p : Protocol X Y Bool) (P : Problem X Y) :
    p.Solves P ↔ ∀ x y, (x, y) ∈ P.domain → p.run x y = P.value x y := Iff.rfl
example (P : Problem X Y) (c : ℕ) :
    HasProtocol P c ↔ ∃ p : Protocol X Y Bool, p.depth ≤ c ∧ p.Solves P := Iff.rfl

-- nondeterministic protocols
example {m d : ℕ} (p : NondetProtocol X Y m d) : (Fin m → Bool) → Protocol X Y Bool := p.proto
example {m d : ℕ} (p : NondetProtocol X Y m d) : ∀ g, (p.proto g).depth ≤ d := p.depth_le
example {m d : ℕ} (pr : (Fin m → Bool) → Protocol X Y Bool) (h : ∀ g, (pr g).depth ≤ d) :
    NondetProtocol X Y m d := ⟨pr, h⟩
example {m d : ℕ} (p : NondetProtocol X Y m d) (x : X) (y : Y) :
    p.Accepts x y ↔ ∃ g, (p.proto g).run x y = true := Iff.rfl
example (P : Problem X Y) (b : Bool) (c : ℕ) :
    HasNondetProtocol P b c ↔ ∃ m d, m + d ≤ c ∧ ∃ p : NondetProtocol X Y m d,
      ∀ x y, (x, y) ∈ P.domain → (P.value x y = b ↔ p.Accepts x y) := Iff.rfl

-- randomness
example {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) : Ω → ℝ := μ.prob
example {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) : ∀ ω, 0 ≤ μ.prob ω := μ.nonneg
example {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) : ∑ ω, μ.prob ω = 1 := μ.sum_eq_one
example {Ω : Type*} [Fintype Ω] (q : Ω → ℝ) (h0 : ∀ ω, 0 ≤ q ω) (h1 : ∑ ω, q ω = 1) :
    FinDist Ω := ⟨q, h0, h1⟩
example (P : Problem X Y) (o : Bool) (x : X) (y : Y) :
    wrong P o x y = if o = P.value x y then 0 else 1 := rfl
example (P : Problem X Y) {n : ℕ} (μ : FinDist (Fin n)) (p : Fin n → Protocol X Y Bool)
    (x : X) (y : Y) : errProb P μ p x y = ∑ r, μ.prob r * wrong P ((p r).run x y) x y := rfl
example (P : Problem X Y) (ε : ℝ) (c : ℕ) :
    HasPublicCoinProtocol P ε c ↔ ∃ (n : ℕ) (μ : FinDist (Fin n)) (p : Fin n → Protocol X Y Bool),
      (∀ r, μ.prob r ≠ 0 → (p r).depth ≤ c) ∧ ∀ x y, (x, y) ∈ P.domain → errProb P μ p x y ≤ ε :=
  Iff.rfl
example (P : Problem X Y) {nA nB : ℕ} (μA : FinDist (Fin nA)) (μB : FinDist (Fin nB))
    (p : Protocol (X × Fin nA) (Y × Fin nB) Bool) (x : X) (y : Y) :
    privErrProb P μA μB p x y =
      ∑ ra, ∑ rb, μA.prob ra * μB.prob rb * wrong P (p.run (x, ra) (y, rb)) x y := rfl
example (P : Problem X Y) (ε : ℝ) (c : ℕ) :
    HasPrivateCoinProtocol P ε c ↔ ∃ (nA nB : ℕ) (μA : FinDist (Fin nA)) (μB : FinDist (Fin nB))
      (p : Protocol (X × Fin nA) (Y × Fin nB) Bool),
      p.depth ≤ c ∧ ∀ x y, (x, y) ∈ P.domain → privErrProb P μA μB p x y ≤ ε := Iff.rfl

-- protocols with local outputs, and rounds
example (f : X → O) : LProtocol X Y O := .outA f
example (g : Y → O) : LProtocol X Y O := .outB g
example (f : X → Bool) (next : Bool → LProtocol X Y O) : LProtocol X Y O := .alice f next
example (g : Y → Bool) (next : Bool → LProtocol X Y O) : LProtocol X Y O := .bob g next
example (f : X → O) (x : X) (y : Y) : (LProtocol.outA f : LProtocol X Y O).run x y = f x := rfl
example (g : Y → O) (x : X) (y : Y) : (LProtocol.outB g : LProtocol X Y O).run x y = g y := rfl
example (f : X → Bool) (next : Bool → LProtocol X Y O) (x : X) (y : Y) :
    (LProtocol.alice f next).run x y = (next (f x)).run x y := rfl
example (g : Y → Bool) (next : Bool → LProtocol X Y O) (x : X) (y : Y) :
    (LProtocol.bob g next).run x y = (next (g y)).run x y := rfl
example (f : X → O) : (LProtocol.outA f : LProtocol X Y O).depth = 0 := rfl
example (g : Y → O) : (LProtocol.outB g : LProtocol X Y O).depth = 0 := rfl
example (f : X → Bool) (next : Bool → LProtocol X Y O) :
    (LProtocol.alice f next).depth = max (next false).depth (next true).depth + 1 := rfl
example (g : Y → Bool) (next : Bool → LProtocol X Y O) :
    (LProtocol.bob g next).depth = max (next false).depth (next true).depth + 1 := rfl
example (s : Bool) (k : ℕ) (f : X → O) : (LProtocol.outA f : LProtocol X Y O).WithinRounds s k ↔ True := by
  cases s <;> exact Iff.rfl
example (s : Bool) (k : ℕ) (g : Y → O) : (LProtocol.outB g : LProtocol X Y O).WithinRounds s k ↔ True := by
  cases s <;> exact Iff.rfl
example (k : ℕ) (f : X → Bool) (next : Bool → LProtocol X Y O) :
    (LProtocol.alice f next).WithinRounds false k ↔ 1 ≤ k ∧ ∀ β, (next β).WithinRounds false k :=
  Iff.rfl
example (k : ℕ) (f : X → Bool) (next : Bool → LProtocol X Y O) :
    (LProtocol.alice f next).WithinRounds true k ↔
      2 ≤ k ∧ ∀ β, (next β).WithinRounds false (k - 1) := Iff.rfl
example (k : ℕ) (g : Y → Bool) (next : Bool → LProtocol X Y O) :
    (LProtocol.bob g next).WithinRounds true k ↔ 1 ≤ k ∧ ∀ β, (next β).WithinRounds true k :=
  Iff.rfl
example (k : ℕ) (g : Y → Bool) (next : Bool → LProtocol X Y O) :
    (LProtocol.bob g next).WithinRounds false k ↔
      2 ≤ k ∧ ∀ β, (next β).WithinRounds true (k - 1) := Iff.rfl
example (b : Bool) (f : X → O) : (LProtocol.outA f : LProtocol X Y O).OutputBy b ↔ b = false :=
  Iff.rfl
example (b : Bool) (g : Y → O) : (LProtocol.outB g : LProtocol X Y O).OutputBy b ↔ b = true :=
  Iff.rfl
example (b : Bool) (f : X → Bool) (next : Bool → LProtocol X Y O) :
    (LProtocol.alice f next).OutputBy b ↔ ∀ β, (next β).OutputBy b := Iff.rfl
example (b : Bool) (g : Y → Bool) (next : Bool → LProtocol X Y O) :
    (LProtocol.bob g next).OutputBy b ↔ ∀ β, (next β).OutputBy b := Iff.rfl
example (r : ℕ) (p : LProtocol X Y O) :
    p.IsRoundProtocol r ↔ p.WithinRounds false r ∧ p.OutputBy (decide (r % 2 = 1)) := Iff.rfl
example (P : Problem X Y) {m : ℕ} (μ : FinDist (Fin m)) (p : Fin m → LProtocol X Y Bool)
    (x : X) (y : Y) : oneWayErrProb P μ p x y = ∑ r, μ.prob r * wrong P ((p r).run x y) x y :=
  rfl
example (P : Problem X Y) (r : ℕ) (ε : ℝ) (c : ℕ) :
    HasRoundPublicCoinProtocol P r ε c ↔
      ∃ (m : ℕ) (μ : FinDist (Fin m)) (p : Fin m → LProtocol X Y Bool),
        (∀ s, μ.prob s ≠ 0 → (p s).depth ≤ c ∧ (p s).IsRoundProtocol r) ∧
          ∀ x y, (x, y) ∈ P.domain → oneWayErrProb P μ p x y ≤ ε := Iff.rfl
example (P : Problem X Y) (r c : ℕ) :
    HasRoundProtocol P r c ↔ ∃ p : LProtocol X Y Bool, p.depth ≤ c ∧ p.IsRoundProtocol r ∧
      ∀ x y, (x, y) ∈ P.domain → p.run x y = P.value x y := Iff.rfl

-- `IP∘PC`
example (n r : ℕ) : IpPcAlice n r = (Fin ((r + 1) / 2) → Perm (Fin n) × Perm (Fin n)) := rfl
example (n r : ℕ) : IpPcBob n r =
    ((Fin n → Bool) × (Fin n → Bool) × (Fin (r / 2) → Perm (Fin n) × Perm (Fin n))) := rfl
example {n r : ℕ} (α : IpPcAlice n r) (β : IpPcBob n r) (i : Fin r) :
    ipPcPair α β i =
      if h : i.val % 2 = 0 then α ⟨i.val / 2, by have := i.isLt; omega⟩
      else β.2.2 ⟨i.val / 2, by have := i.isLt; omega⟩ := rfl
example {n r : ℕ} (f : Fin r → Perm (Fin n)) : chainPerm f = (List.ofFn f).reverse.prod := rfl
example {n : ℕ} (σ : Perm (Fin n)) (w : Fin n → Bool) : permAct σ w = fun j => w (σ⁻¹ j) := rfl
example {m : ℕ} (x : Fin m → Bool) (j : Fin m) (c : Bool) :
    Examples.dotTerm x j c = if (x j && c) = true then 1 else 0 := rfl
example {m : ℕ} (x r : Fin m → Bool) : Examples.dot x r = ∑ j, Examples.dotTerm x j (r j) := rfl
example (n r : ℕ) : ipPC n r = Problem.total fun α β =>
    decide (Examples.dot (permAct (chainPerm fun i => (ipPcPair α β i).1) β.1)
      (permAct (chainPerm fun i => (ipPcPair α β i).2) β.2.1) = 1) := rfl

end Definitions

/-! ## The example of the reading guide

A protocol in which Alice sends her bit, Bob sends his, and Alice outputs their AND. It is a
two-round protocol in the paper's model, it is not a one-round protocol, it sends two bits, and it
computes `x && y`. -/

section Example

example : LProtocol Bool Bool Bool :=
  .alice id fun a => .bob id fun b => .outA fun _ => a && b

theorem example_isRoundProtocol_two :
    (.alice id fun a => .bob id fun b => .outA fun _ => a && b :
      LProtocol Bool Bool Bool).IsRoundProtocol 2 := by
  simp [LProtocol.IsRoundProtocol, LProtocol.WithinRounds, LProtocol.OutputBy]

/-- info: 'Zha26HeadlineVerification.example_isRoundProtocol_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms example_isRoundProtocol_two

theorem example_not_isRoundProtocol_one :
    ¬ (.alice id fun a => .bob id fun b => .outA fun _ => a && b :
      LProtocol Bool Bool Bool).IsRoundProtocol 1 := by
  simp [LProtocol.IsRoundProtocol, LProtocol.WithinRounds, LProtocol.OutputBy]

/-- info: 'Zha26HeadlineVerification.example_not_isRoundProtocol_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms example_not_isRoundProtocol_one

theorem example_depth_run :
    (.alice id fun a => .bob id fun b => .outA fun _ => a && b :
      LProtocol Bool Bool Bool).depth = 2 ∧
    ∀ x y : Bool, (.alice id fun a => .bob id fun b => .outA fun _ => a && b :
      LProtocol Bool Bool Bool).run x y = (x && y) := by
  refine ⟨rfl, fun x y => rfl⟩

/-- info: 'Zha26HeadlineVerification.example_depth_run' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms example_depth_run

end Example

end Zha26HeadlineVerification
