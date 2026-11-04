import CommunicationComplexity.GraphConnectivity.Connectivity
import CommunicationComplexity.Nondeterministic.Operational
import CommunicationComplexity.Protocol.Output

/-!
# The lower bounds in the operational model, and one-way upper bounds

Plan §1 asks for the main lower bound in the operational nondeterministic model as well, where
guessed and communicated bits are both charged. It follows from the certificate form because
`hasCertificates_of_hasNondetProtocol` loses nothing.

* `bconn_nondet_lowerBound_threshold`: for `n ≥ 2^160`, every nondeterministic protocol
  certifying `BConn n` has total cost `≥ (1/5) n log₂ n`.
* `conn_nondet_lowerBound_threshold`: for `N ≥ 2^162`, every nondeterministic protocol
  certifying connectivity on `N` vertices has total cost `≥ (1/80) N log₂ N`.
* `conn_nondet_lowerBound`: the same with explicit-quantifier witnesses.

The matching upper bounds hold even for one-way protocols, where only Alice speaks and Bob
outputs:

* `bconn_hasOneWayProtocol`: cost `⌈log₂ n!⌉`, with Alice sending her permutation;
* `conn_hasOneWayProtocol`: cost `N ⌈log₂ N⌉`, with Alice sending her component labels.
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv Real

/-- **Operational lower bound for `BConn`.** -/
theorem bconn_nondet_lowerBound_threshold {n : ℕ} (hn : 2 ^ 160 ≤ n) {c : ℕ}
    (h : HasNondetProtocol (BConn n) true c) : 1 / 5 * n * logb 2 n ≤ c :=
  bconn_lowerBound_threshold hn (hasCertificates_of_hasNondetProtocol h)

/-- **Operational lower bound for connectivity.** For `N ≥ 2^162`, every nondeterministic
protocol accepting exactly the connected inputs has total cost, guessed plus communicated bits,
at least `(1/80) N log₂ N`. -/
theorem conn_nondet_lowerBound_threshold {N : ℕ} (hN : 2 ^ 162 ≤ N) {c : ℕ}
    (h : HasNondetProtocol (Conn (Fin N)) true c) : 1 / 80 * N * logb 2 N ≤ c :=
  conn_lowerBound_threshold hN (hasCertificates_of_hasNondetProtocol h)

theorem conn_nondet_lowerBound : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ c : ℕ,
    HasNondetProtocol (Conn (Fin N)) true c → c₀ * N * logb 2 N ≤ c :=
  ⟨1 / 80, by norm_num, 2 ^ 162, fun _ hN _ h => conn_nondet_lowerBound_threshold hN h⟩

/-- Alice sends her permutation, so `BConn n` has a one-way protocol of cost `⌈log₂ n!⌉`. -/
theorem bconn_hasOneWayProtocol (n : ℕ) : HasOneWayProtocol (BConn n) (Nat.clog 2 n.factorial) :=
  hasOneWayProtocol_of_card_le _ (by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.le_pow_clog Nat.one_lt_two _)

/-- Alice sends her component labels, so connectivity on `N` vertices has a one-way protocol of
cost `N ⌈log₂ N⌉`. -/
theorem conn_hasOneWayProtocol (N : ℕ) :
    HasOneWayProtocol (Conn (Fin N)) (N * Nat.clog 2 N) := by
  classical
  have hcard : Fintype.card (Fin N → Fin N) ≤ Fintype.card (Fin (N * Nat.clog 2 N) → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    calc N ^ N ≤ (2 ^ Nat.clog 2 N) ^ N :=
          Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two N) N
      _ = 2 ^ (N * Nat.clog 2 N) := by rw [← pow_mul, mul_comm]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine hasOneWayProtocol_of_factor _ (fun G => componentLabel G) e fun G G' H hφ _ _ => ?_
  have hφ' : componentLabel G = componentLabel G' := hφ
  have hreach : ∀ u v, G.Reachable u v ↔ G'.Reachable u v := fun u v => by
    rw [← componentLabel_eq_iff, ← componentLabel_eq_iff, hφ']
  rw [conn_value_eq_iff]
  exact ⟨connected_sup_congr fun u v => (hreach u v).1,
    connected_sup_congr fun u v => (hreach u v).2⟩

end CommunicationComplexity.GraphConnectivity
