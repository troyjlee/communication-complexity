import CommunicationComplexity

/-!
# Sanity checks for the unconditional bounded-round theorems

These examples test `Rounds/Main.lean`:

* the final theorems have the pinned target types, and can be instantiated at a concrete error,
  e.g. Theorem 6.1 and Corollary 6.3 at `ε = 1/3` and Theorem 6.2 at `ε = 49/100`;
* the upper-bound protocols are round protocols in the paper's convention: the one-round protocol
  for connectivity has Bob output, and gives a public-coin protocol with error `0`; a concrete
  instance on `4` vertices costs `8` bits;
* the hypotheses of every `IP∘PC` target are satisfiable for every `n` and every `r ≥ 1`, with
  exactly the `r` rounds the targets ask for; a protocol in which only Bob speaks is a two-round
  protocol, while Alice's one-round protocol is not (for even `r` Alice must output); and the
  protocol for connectivity meets the hypothesis of `ConnRoundLowerBound` at `r = 1`;
* the lower and upper bounds of `conn_oneRound_tight` are consistent: at `N = 2^k` the constant
  `a` cannot exceed `N ⌈log₂ N⌉ / (N log₂ N) = 1`.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.Rounds CommunicationComplexity.GraphConnectivity

/-! ### The targets at concrete errors -/

example : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ r : ℕ, 1 ≤ r →
    (r : ℝ) ≤ b * Real.logb 2 N → ∀ c : ℕ,
      HasRoundPublicCoinProtocol (Conn (Fin N)) r (1 / 3) c → a * N * Real.logb 2 N / r ≤ c :=
  connRoundLowerBound (1 / 3) (by norm_num)

example : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : ℕ, 1 ≤ p →
    (p : ℝ) ≤ b * Real.logb 2 N → ∀ S : ℕ, HasConnStreamAlg N p (1 / 3) S →
      a * N * Real.logb 2 N / p ^ 2 ≤ S :=
  streamingConnLowerBound (1 / 3) (by norm_num)

/-- Error close to `1/2` is allowed (constant error without amplification). -/
example : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ r : ℕ, 1 ≤ r →
    (r : ℝ) ≤ b * Real.logb 2 N → ∀ c : ℕ,
      HasRoundPublicCoinProtocol (GraphProp (Fin N) fun G => G.IsHamiltonian) r (49 / 100) c →
        a * N * Real.logb 2 N / r ≤ c :=
  hamiltonianRoundLowerBound (49 / 100) (by norm_num)

/-- `roundsTargets` has eleven conjuncts: `IpPcLowerBound` is the fourth and
`StreamingConnLowerBound` the eleventh. -/
example : IpPcLowerBound ∧ StreamingConnLowerBound :=
  ⟨roundsTargets.2.2.2.1, roundsTargets.2.2.2.2.2.2.2.2.2.2⟩

/-! ### Upper bounds in the round model -/

/-- The one-round protocol for connectivity is a public-coin protocol with error `0`. -/
example (N : ℕ) : HasRoundPublicCoinProtocol (Conn (Fin N)) 1 0 (N * Nat.clog 2 N) :=
  (conn_hasRoundProtocol_one N).hasRoundPublicCoinProtocol

/-- On `4` vertices it costs `4 · ⌈log₂ 4⌉ = 8` bits. -/
example : HasRoundProtocol (Conn (Fin 4)) 1 8 := by
  have h : 4 * Nat.clog 2 4 = 8 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, Nat.clog_pow 2 2 Nat.one_lt_two]
    rfl
  simpa [h] using conn_hasRoundProtocol_one 4

/-- The hypothesis of `ConnRoundLowerBound` is met at `r = 1` for every error `ε ≥ 0`. -/
example (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    HasRoundPublicCoinProtocol (Conn (Fin N)) 1 ε (N * Nat.clog 2 N) := by
  obtain ⟨m, μ, π, hπ, herr⟩ := (conn_hasRoundProtocol_one N).hasRoundPublicCoinProtocol
  exact ⟨m, μ, π, hπ, fun x y hv => (herr x y hv).trans hε⟩

/-- The hypotheses of the `IP∘PC` targets (`IpPcLowerBound`, `IpPcWeakLowerBound`) are
satisfiable for every `n`, every `r ≥ 1` and every error `ε ≥ 0`, with exactly `r` rounds. -/
example (n r : ℕ) (hr : 1 ≤ r) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ c, HasRoundPublicCoinProtocol (ipPC n r) r ε c := by
  obtain ⟨m, μ, π, hπ, herr⟩ := (ipPC_hasRoundProtocol n r hr).hasRoundPublicCoinProtocol
  exact ⟨_, m, μ, π, hπ, fun x y hv => (herr x y hv).trans hε⟩

/-- In particular at `r = 2`, where Alice outputs. -/
example (n : ℕ) : ∃ c, HasRoundPublicCoinProtocol (ipPC n 2) 2 0 c :=
  ⟨_, (ipPC_hasRoundProtocol n 2 (by norm_num)).hasRoundPublicCoinProtocol⟩

/-- A protocol in which only Bob speaks has Alice, the receiver of round 2, output: it is a
two-round protocol (round 1 is empty). -/
example {X Y : Type*} (g : Y → Bool) :
    (LProtocol.bob g fun b => .outA fun _ : X => b : LProtocol X Y Bool).IsRoundProtocol 2 :=
  LProtocol.IsOneWayFromBob.isRoundProtocol_two fun _ => trivial

/-- Parity matters: Alice's one-round protocol is not a two-round protocol, since Bob outputs.
So the one-round protocol `ipPC_hasRoundProtocol_one` does not by itself meet the hypotheses of
the targets for even `r`. -/
example {X Y : Type*} (f : X → Bool) :
    ¬ (LProtocol.alice f fun b => .outB fun _ : Y => b : LProtocol X Y Bool).IsRoundProtocol 2 := by
  rintro ⟨-, h⟩
  exact Bool.false_ne_true (h true)

/-- A one-round protocol is an `r`-round protocol for every odd `r`. -/
example {X Y : Type*} (f : X → Bool) {r : ℕ} (hr : r % 2 = 1) :
    (LProtocol.alice f fun b => .outB fun _ : Y => b : LProtocol X Y Bool).IsRoundProtocol r :=
  LProtocol.IsRoundProtocol.mono (LProtocol.IsOneWay.isRoundProtocol_one fun _ => trivial)
    (by omega) (by omega)

/-- A one-round protocol has Bob, the receiver of round 1, output. -/
example {X Y : Type*} (f : X → Bool) :
    (LProtocol.alice f fun b => .outB fun _ : Y => b : LProtocol X Y Bool).IsRoundProtocol 1 :=
  LProtocol.IsOneWay.isRoundProtocol_one fun _ => trivial

/-! ### Consistency of the one-round bounds -/

/-- At `N = 2^k` with `k ≥ 1`, the constant `a` of `conn_oneRound_tight` satisfies
`a N log₂ N ≤ N ⌈log₂ N⌉ = N k`, i.e. `a ≤ 1`: the lower bound does not contradict the upper
bound. -/
example {a : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ c : ℕ, HasRoundPublicCoinProtocol (Conn (Fin (2 ^ k))) 1 (1 / 3) c →
      a * ((2 ^ k : ℕ) : ℝ) * Real.logb 2 ((2 ^ k : ℕ) : ℝ) ≤ c) : a ≤ 1 := by
  have hup : HasRoundPublicCoinProtocol (Conn (Fin (2 ^ k))) 1 (1 / 3)
      (2 ^ k * Nat.clog 2 (2 ^ k)) := by
    obtain ⟨m, μ, π, hπ, herr⟩ := (conn_hasRoundProtocol_one (2 ^ k)).hasRoundPublicCoinProtocol
    exact ⟨m, μ, π, hπ, fun x y hv => (herr x y hv).trans (by norm_num)⟩
  have h1 := h _ hup
  rw [Nat.clog_pow 2 k Nat.one_lt_two] at h1
  have hlog : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = k := by
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  rw [hlog] at h1
  push_cast at h1
  have hpos : (0 : ℝ) < 2 ^ k * k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    positivity
  nlinarith

end CommunicationComplexityChecks
