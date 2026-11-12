import CommunicationComplexity.NOF.DisjDet.BlockPair
import CommunicationComplexity.NOF.DisjDet.Discrepancy
import CommunicationComplexity.NOF.DisjDet.LowerBound

/-!
# Deterministic NOF disjointness: the unconditional theorems

Stage 6 of `NOF_DISJ_DET_PLAN.md`. This file discharges the conditional steps of Stages 4 and 5
and collects the three targets of `NOF/DisjDet/Interfaces.lean`:

* `blockPairEstimate` (`NOF/DisjDet/BlockPair.lean`, Stage 3) is the per-block estimate
  ([RY15] (10)–(13));
* `disjBlockDiscBound_of` (`NOF/DisjDet/Discrepancy.lean`, Stage 4) derives the block
  discrepancy bound from it, by induction on the number of players ([She12] Theorem 4.2,
  [RY15] Appendix B);
* `nofDisjDet_lowerBound_of` and `nofDisjDet_lowerBound_explicit_of`
  (`NOF/DisjDet/LowerBound.lean`, Stage 5) derive the lower bound from the discrepancy bound
  ([RY15] Theorem 1).

## Main results

* `disjBlockDiscBound : DisjBlockDiscBound`: for pairwise disjoint blocks and every cylinder
  intersection `C`, `|Σ_{x ∈ V} 1_C(x) σ(x)| ≤ |V| ∏ᵢ (2^p − 1) / √|Bᵢ|`, in squared form.
* `nofDisjDetLowerBound : NofDisjDetLowerBound`: **deterministic disjointness is hard**. For
  `k ≥ 2` players, a deterministic protocol for `nofDisj k n` costs at least `n / 4^{k+1}`.
* `nofDisjDet_lowerBound_explicit`: for `k ≥ 2` and `n ≥ 1`, the cost is at least
  `⌊n / (16 (2^{k−1} − 1)²)⌋ + 1`.
* `disjDetTargets`: the three targets of `NOF/DisjDet/Interfaces.lean`, without hypotheses.
* `nofDisj_explicit_lt_det`: the right-hand side of the randomized bound
  `nofDisj_lowerBound_explicit` (`NOF/Main.lean`), `n^{1/(k+1)} / (5 · 10⁶ · 2^{2^k}) − 4`, is
  strictly below `n / 4^{k+1}` for every `k` and `n`. So for deterministic protocols the new
  bound is the stronger one; it is linear in `n`, which Grolmusz's protocol shows is optimal
  up to the factor depending on `k`.

No statement here assumes a target: every theorem is proved from the library alone.
-/

namespace CommunicationComplexity.NOF

/-! ### The targets -/

/-- **The block discrepancy bound** ([She12] Theorem 4.2; [RY15] Appendix B, inequality (7)),
the target statement of `NOF/DisjDet/Interfaces.lean`: for pairwise disjoint blocks `Bᵢ`, a
default `y` and a cylinder intersection `C` of the game with `p` constrained players and one
free player,
`(Σ_{x ∈ V} 1_C(x) σ(x))² ∏ᵢ |Bᵢ| ≤ |V|² (2^p − 1)^{2|I|}`, where `V = validSet B y` and
`σ = blockSign B`. -/
theorem disjBlockDiscBound : DisjBlockDiscBound :=
  disjBlockDiscBound_of blockPairEstimate

/-- **Deterministic disjointness is hard** ([RY15] Theorem 1), the target statement of
`NOF/DisjDet/Interfaces.lean`: for `k ≥ 2` players, a deterministic protocol of cost `c` for
`nofDisj k n` has `n / 4^{k+1} ≤ c`. -/
theorem nofDisjDetLowerBound : NofDisjDetLowerBound :=
  nofDisjDet_lowerBound_of disjBlockDiscBound

/-- **Deterministic disjointness, explicit form**: for `k ≥ 2` players and `n ≥ 1`, a
deterministic protocol of cost `c` for `nofDisj k n` has `⌊n / ℓ⌋ + 1 ≤ c`, where
`ℓ = 16 (2^{k−1} − 1)²` is the block length. (At `n = 0` disjointness is constant, so the
hypothesis `n ≥ 1` is needed.) -/
theorem nofDisjDet_lowerBound_explicit {k n c : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hc : HasNOFProtocol (nofDisj k n) c) : n / (16 * (2 ^ (k - 1) - 1) ^ 2) + 1 ≤ c :=
  nofDisjDet_lowerBound_explicit_of disjBlockDiscBound hk hn hc

/-- Every target of `NOF/DisjDet/Interfaces.lean`, without hypotheses. -/
theorem disjDetTargets : DisjBlockDiscBound ∧ BlockPairEstimate ∧ NofDisjDetLowerBound :=
  ⟨disjBlockDiscBound, blockPairEstimate, nofDisjDetLowerBound⟩

/-! ### Comparison with the randomized bound -/

/-- `4^{k+1} ≤ 5 · 10⁶ · 2^{2^k}`, from `2k + 2 ≤ 2^k + 22` and `2^22 ≤ 5 · 10⁶`. -/
private theorem four_pow_succ_le (k : ℕ) : 4 ^ (k + 1) ≤ 5 * 10 ^ 6 * 2 ^ 2 ^ k := by
  have h1 : 2 * k + 2 ≤ 2 ^ k + 22 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have := Nat.one_le_two_pow (n := k)
      rw [pow_succ]
      omega
  calc 4 ^ (k + 1) = 2 ^ (2 * k + 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        ring_nf
    _ ≤ 2 ^ (2 ^ k + 22) := Nat.pow_le_pow_right (by norm_num) h1
    _ = 2 ^ 22 * 2 ^ 2 ^ k := by rw [pow_add, mul_comm]
    _ ≤ 5 * 10 ^ 6 * 2 ^ 2 ^ k := Nat.mul_le_mul_right _ (by norm_num)

/-- **The deterministic bound beats the randomized one.** The right-hand side of the randomized
disjointness bound `nofDisj_lowerBound_explicit`, `n^{1/(k+1)} / (5 · 10⁶ · 2^{2^k}) − 4`, is
strictly below the right-hand side `n / 4^{k+1}` of `nofDisjDetLowerBound`, for every `k` and
`n`. Both bounds apply to a deterministic protocol for `nofDisj k n` with `k ≥ 2` (a
deterministic protocol is a public-coin protocol with error `0`), and the new one is the
stronger. Even without the `− 4`, the leading term is at most `n / 4^{k+1}`: `n^{1/(k+1)} ≤ n`
and `4^{k+1} ≤ 5 · 10⁶ · 2^{2^k}`. -/
theorem nofDisj_explicit_lt_det (k n : ℕ) :
    1 / (5 * 10 ^ 6) * (n : ℝ) ^ (1 / ((k : ℝ) + 1)) / 2 ^ 2 ^ k - 4 <
      (n : ℝ) / 4 ^ (k + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hpow : (n : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, Real.zero_rpow (one_div_pos.mpr hk1).ne']
    · calc (n : ℝ) ^ (1 / ((k : ℝ) + 1)) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
              ((div_le_one hk1).mpr (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
        _ = n := Real.rpow_one _
  have h4 : (4 : ℝ) ^ (k + 1) ≤ 5 * 10 ^ 6 * 2 ^ 2 ^ k := by
    exact_mod_cast four_pow_succ_le k
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h4pos : (0 : ℝ) < 4 ^ (k + 1) := by positivity
  have hlead : 1 / (5 * 10 ^ 6) * (n : ℝ) ^ (1 / ((k : ℝ) + 1)) / 2 ^ 2 ^ k ≤
      (n : ℝ) / 4 ^ (k + 1) := by
    rw [div_le_div_iff₀ (by positivity) h4pos]
    calc 1 / (5 * 10 ^ 6) * (n : ℝ) ^ (1 / ((k : ℝ) + 1)) * (4 : ℝ) ^ (k + 1)
        ≤ 1 / (5 * 10 ^ 6) * (n : ℝ) * (5 * 10 ^ 6 * (2 : ℝ) ^ 2 ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) h4 h4pos.le
            (by positivity)
      _ = (n : ℝ) * 2 ^ 2 ^ k := by ring
  linarith

end CommunicationComplexity.NOF
