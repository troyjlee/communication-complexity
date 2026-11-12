import CommunicationComplexity

/-!
# Sanity checks for the unconditional deterministic disjointness bound

These examples test Stage 6 of `NOF_DISJ_DET_PLAN.md` (`NOF/DisjDet/Main.lean`), where every
statement is proved without hypotheses:

* **no cheap protocols**: `nofDisj 2 32` has no deterministic protocol of cost `2`
  (`⌊32 / 16⌋ + 1 = 3`), `nofDisj 3 288` none of cost `2` (`ℓ = 144`), and `nofDisj 2 15`
  (`n < ℓ`) none of cost `0`;
* **linear growth**: at `k = 2` and `n = 10⁴⁰` the explicit form gives `c ≥ 10⁴⁰ / 16 + 1`, and the
  target form `c ≥ 10⁴⁰ / 64`;
* **satisfiable hypotheses**: the trivial protocol of cost `33` for `nofDisj 2 32` exists, and the
  bound `3 ≤ 33` is consistent with it;
* **the comparison**: for a deterministic protocol for `nofDisj k n` with `k ≥ 2`, both the
  randomized bound `nofDisj_lowerBound_explicit` (at error `0`) and `nofDisjDetLowerBound` apply,
  and `nofDisj_explicit_lt_det` puts the first strictly below the second;
* **the targets**: `disjDetTargets` unpacks to the three proved targets.
-/

namespace CommunicationComplexityChecks.DisjDetMain

open CommunicationComplexity CommunicationComplexity.NOF

/-- Two players, `n = 32`: the block length is `16`, so a protocol costs at least `3`. -/
example : ¬ HasNOFProtocol (nofDisj 2 32) 2 := fun h => by
  have := nofDisjDet_lowerBound_explicit (by norm_num) (by norm_num) h
  norm_num at this

/-- Three players, `n = 288`: the block length is `16 · 3² = 144`, so a protocol costs at least
`3`. -/
example : ¬ HasNOFProtocol (nofDisj 3 288) 2 := fun h => by
  have := nofDisjDet_lowerBound_explicit (by norm_num) (by norm_num) h
  norm_num at this

/-- Fewer columns than one block (`n = 15 < 16`): still no protocol of cost `0`. -/
example : ¬ HasNOFProtocol (nofDisj 2 15) 0 := fun h => by
  have := nofDisjDet_lowerBound_explicit (by norm_num) (by norm_num) h
  norm_num at this

/-- Linear growth: at `k = 2` and `n = 10⁴⁰`, the explicit form gives `10⁴⁰ / 16 + 1 ≤ c`. -/
example {c : ℕ} (h : HasNOFProtocol (nofDisj 2 (10 ^ 40)) c) : 10 ^ 40 / 16 + 1 ≤ c := by
  have := nofDisjDet_lowerBound_explicit (by norm_num) (by norm_num) h
  norm_num at this ⊢
  exact this

/-- The target form at `k = 2` and `n = 10⁴⁰`: `10⁴⁰ / 64 ≤ c`. -/
example {c : ℕ} (h : HasNOFProtocol (nofDisj 2 (10 ^ 40)) c) :
    ((10 ^ 40 : ℕ) : ℝ) / 4 ^ (2 + 1) ≤ c :=
  nofDisjDetLowerBound 2 (10 ^ 40) c le_rfl h

/-- The hypotheses are satisfiable: the trivial protocol of cost `n + 1 = 33` solves
`nofDisj 2 32`, consistent with the bound `3 ≤ 33`. -/
example : HasNOFProtocol (nofDisj 2 32) (32 + 1) ∧ 32 / (16 * (2 ^ (2 - 1) - 1) ^ 2) + 1 ≤ 32 + 1 :=
  ⟨hasNOFProtocol_of_card_le (nofDisj 2 32) (i := 0) (j := 1) (by decide)
    (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]), by norm_num⟩

/-- **The comparison.** A deterministic protocol for `nofDisj k n` with `k ≥ 2` satisfies both the
randomized bound (as a public-coin protocol with error `0`) and the deterministic one, and the
randomized bound's right-hand side is strictly smaller. -/
example {k n c : ℕ} (hk : 2 ≤ k) (h : HasNOFProtocol (nofDisj k n) c) :
    1 / (5 * 10 ^ 6) * (n : ℝ) ^ (1 / ((k : ℝ) + 1)) / 2 ^ 2 ^ k - 4 ≤ c ∧
      (n : ℝ) / 4 ^ (k + 1) ≤ c ∧
      1 / (5 * 10 ^ 6) * (n : ℝ) ^ (1 / ((k : ℝ) + 1)) / 2 ^ 2 ^ k - 4 <
        (n : ℝ) / 4 ^ (k + 1) :=
  ⟨nofDisj_lowerBound_explicit hk (by norm_num) (h.hasNOFPublicCoin le_rfl),
    nofDisjDetLowerBound k n c hk h, nofDisj_explicit_lt_det k n⟩

/-- The three targets of `NOF/DisjDet/Interfaces.lean`, unpacked. -/
example : DisjBlockDiscBound ∧ BlockPairEstimate ∧ NofDisjDetLowerBound :=
  ⟨disjDetTargets.1, disjDetTargets.2.1, disjDetTargets.2.2⟩

end CommunicationComplexityChecks.DisjDetMain
