import CommunicationComplexity

/-!
# Sanity checks for Theorem 7.1 (Section 7.2)

These examples test `Probability/FiberEntropy.lean`, `Rounds/IpPcFullHist.lean` and
`Rounds/IpPcFull.lean`:

* the explicit constants: for `ε = 1/4` (`δ = 1/4`), `n₀ = 1166401`; for `n = 2^56` and `r = 2`
  (allowed by `r ≤ (log₂ n)/28`), every `c < a n log₂ n` with `a = δ/16` gives a threshold
  `T = 2(c + r log₂(N + 1) + 1)/δ` satisfying the hypothesis `(T + r + 6rn)/log₂ n ≤ n/2` of
  `ipPc_correct_prob_le_full`;
* the base cases: `vmsgs π 0 = []`, the full history of round `1`, `Φ_0 = 0` and `Φ_1`,
  Lemmas 7.9.2 and 7.9.3 at `r = 1` (where `E_0 = ∅`), and the chained bound for a 1-round
  protocol with `n = 2^20` and `T = 1`, which shows that the hypothesis on `T` is satisfiable;
* Equation (15) and the factor-`2` lemma are not vacuous: the law of `(A_i, B_i)` given the full
  history gives positive probability to the actual value (so the factor-`2` hypothesis is met),
  `prob_le_two_rpow_one_sub_entropy` bounds the uniform law on four points by `1/2`, and the
  factor-`2` hypothesis fails for the law `(1/4, 3/4)` on `Bool`;
* the full histories form a round history, for every protocol.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.Rounds CommunicationComplexity.FinDist

theorem logb_two_cast_two_pow (k : ℕ) : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = k := by
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-! ### Constants -/

/-- For `ε = 1/4`, i.e. `δ = 1/4`: `n₀ = max 2 (⌈72900/δ²⌉₊ + 1) = 1166401`. -/
example : max 2 (⌈(72900 : ℝ) / (1 / 4) ^ 2⌉₊ + 1) = 1166401 := by
  rw [show (72900 : ℝ) / (1 / 4) ^ 2 = ((1166400 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  rfl

/-- With `b = 1/28`, `r = 2` is allowed once `log₂ n ≥ 56`, and `n = 2^56 ≥ n₀` for
`δ = 1/4`. -/
example : ((2 : ℕ) : ℝ) ≤ 1 / 28 * Real.logb 2 ((2 ^ 56 : ℕ) : ℝ) ∧
    (72900 : ℝ) / (1 / 4) ^ 2 < ((2 ^ 56 : ℕ) : ℝ) := by
  rw [logb_two_cast_two_pow]
  constructor <;> norm_num

/-- **The constants work on a concrete instance**: for `n = 2^56`, `r = 2` and `δ = 1/4`, every
cost `c < a n log₂ n` with `a = δ/16` gives a threshold `T = 2(c + r log₂(N + 1) + 1)/δ` with
`(T + r + 6rn)/log₂ n ≤ n/2`, the hypothesis of `ipPc_correct_prob_le_full`. -/
example (c : ℕ)
    (hc : (c : ℝ) < 1 / 4 / 16 * ((2 ^ 56 : ℕ) : ℝ) * Real.logb 2 ((2 ^ 56 : ℕ) : ℝ)) :
    (2 * ((c : ℝ) + (2 : ℕ) * Real.logb 2 ((vmsgBound (2 ^ 56) 2 : ℝ) + 1) + 1) / (1 / 4) +
        (2 : ℕ) + 6 * (2 : ℕ) * ((2 ^ 56 : ℕ) : ℝ)) / Real.logb 2 ((2 ^ 56 : ℕ) : ℝ) ≤
      ((2 ^ 56 : ℕ) : ℝ) / 2 :=
  full_threshold_le_half (by norm_num) (by norm_num) (by push_cast; norm_num)
    (by rw [logb_two_cast_two_pow]; norm_num) hc.le
    (logb_vmsgBound_le (by norm_num) (by rw [logb_two_cast_two_pow]; norm_num))

/-- Lemma 7.8 on a concrete instance: `log₂(N + 1) ≤ 4 log₂ n = 224` for `n = 2^56`, `r = 2`. -/
example : Real.logb 2 ((vmsgBound (2 ^ 56) 2 : ℝ) + 1) ≤ 224 := by
  have h := logb_vmsgBound_le (n := 2 ^ 56) (r := 2) (by norm_num)
    (by rw [logb_two_cast_two_pow]; norm_num)
  rw [logb_two_cast_two_pow] at h
  calc Real.logb 2 ((vmsgBound (2 ^ 56) 2 : ℝ) + 1) ≤ 4 * ((56 : ℕ) : ℝ) := h
    _ = 224 := by norm_num

/-! ### Base cases -/

/-- No virtual message before round `1`. -/
example {n r : ℕ} (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (ω : IpPcΩ n r) :
    vmsgs π 0 ω = [] :=
  vmsgs_zero π ω

/-- The full history of round `1` is `(M_1, M̂_1)`: nothing is revealed (`Γ_0 = ∅`). -/
example {n r : ℕ} (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (ω : IpPcΩ n r) :
    ipPcFullHist π 1 ω = ((fun _ => none, π.roundPrefix 1 ω.1 ω.2), [vmsg π 1 ω]) :=
  rfl

/-- `M̂_1` is computed from the law of `(A_1, B_1)` given `M_1` alone. -/
example {n r : ℕ} (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (ω : IpPcΩ n r) :
    vmsgBase π 1 ω = (ipPcHist π 1 ω, []) :=
  rfl

/-- `Φ_0 = 0` and `Φ_1 = (D₁(A_1, B_1 | m'_1) + 1 + 6n)/log₂ n`. -/
example {n r : ℕ} (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (ω : IpPcΩ n r) :
    fullThreshold π 0 ω = 0 ∧
      fullThreshold π 1 ω = (infoLoss π 1 ω + 1 + 6 * n) / Real.logb 2 n := by
  refine ⟨fullThreshold_zero π ω, ?_⟩
  have h := fullThreshold_step π (le_refl 1) ω
  rw [Nat.sub_self, fullThreshold_zero, zero_add] at h
  exact h.symm

/-- `E_0` never happens. -/
example {n r : ℕ} (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (ω : IpPcΩ n r) :
    ¬CollisionGrowth (ipPcFullHist π) (fullThreshold π) 0 ω :=
  not_collisionGrowth_full_zero π ω

/-- Lemma 7.9.2 at `i = 1`. -/
example (π : LProtocol (IpPcAlice 4 3) (IpPcBob 4 3) Bool) :
    (unif (IpPcΩ 4 3)).eventMass
        ({ω | CollisionGrowth (ipPcFullHist π) (fullThreshold π) 1 ω} ∩
          {ω | ¬CollisionGrowth (ipPcFullHist π) (fullThreshold π) (1 - 1) ω}) ≤
      (2 : ℝ) ^ (-((4 : ℕ) : ℝ) / Real.logb 2 (4 : ℕ)) * (unif (IpPcΩ 4 3)).eventMass
        {ω | ¬CollisionGrowth (ipPcFullHist π) (fullThreshold π) (1 - 1) ω} :=
  prob_collisionGrowth_full_le π (by norm_num) le_rfl (by norm_num)

/-- No communication; Bob outputs `false`. -/
def silentBFull (n r : ℕ) : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool :=
  .outB fun _ => false

theorem silentBFull_isRoundProtocol (n : ℕ) : (silentBFull n 1).IsRoundProtocol 1 :=
  ⟨trivial, rfl⟩

/-- **Lemma 7.9.3 at `r = 1` applies on every history**, since `E_0 = ∅`. -/
example {n : ℕ} (hn : 2 ≤ n) (π : LProtocol (IpPcAlice n 1) (IpPcBob n 1) Bool)
    (hπ : π.IsRoundProtocol 1) (ω₀ : IpPcΩ n 1) :
    (condAt (ipPcFullHist π 1) ω₀).eventMass {ω | π.run ω.1 ω.2 = (ipPC n 1).value ω.1 ω.2} ≤
      1 / 2 + (2 : ℝ) ^ ((-(n : ℝ) + fullThreshold π 1 ω₀) / 2) / 2 :=
  final_advantage_full_le π hπ hn le_rfl ω₀ (not_collisionGrowth_full_zero π ω₀)

/-- **The hypothesis on `T` is satisfiable**: the chained bound applies to a 1-round protocol
of depth `0` for `n = 2^20` and `T = 1`, since `(1 + 1 + 6 · 2^20)/20 ≤ 2^19`. -/
example :
    (unif (IpPcΩ (2 ^ 20) 1)).eventMass
        {ω | (silentBFull (2 ^ 20) 1).run ω.1 ω.2 = (ipPC (2 ^ 20) 1).value ω.1 ω.2} ≤
      1 / 2 + (2 : ℝ) ^ (-((2 ^ 20 : ℕ) : ℝ) / 4) / 2 +
        (((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) * Real.logb 2 ((vmsgBound (2 ^ 20) 1 : ℝ) + 1)) / 1 +
        (((1 : ℕ) : ℝ) - 1) * (2 : ℝ) ^ (-((2 ^ 20 : ℕ) : ℝ) / Real.logb 2 ((2 ^ 20 : ℕ) : ℝ)) :=
  ipPc_correct_prob_le_full (silentBFull _ 1) (silentBFull_isRoundProtocol _) (Nat.zero_le _)
    (by norm_num) le_rfl one_pos (by rw [logb_two_cast_two_pow]; norm_num)

/-- The full histories form a round history, for every protocol. -/
example {n r : ℕ} (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) :
    IsRoundHistory (ipPcFullHist π) :=
  isRoundHistory_ipPcFullHist π

/-! ### Equation (15) and the factor `2` -/

/-- The law of `(A_i, B_i)` given the full history gives positive probability to the actual
value, so the hypothesis `0 < Q u` of the factor-`2` lemma is met. -/
theorem permLaw_ipPcFullHist_pos {n r : ℕ} (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool)
    (i : ℕ) (ω₀ : IpPcΩ n r) : 0 < (permLaw (ipPcFullHist π) i ω₀).prob (ipPcPi i ω₀) := by
  refine lt_of_lt_of_le ?_ (prob_le_law_prob_self _ (ipPcPi i) ω₀)
  rw [condAt, cond_prob_of_mem _ _ (show ω₀ ∈ {ω' | ipPcFullHist π i ω' = ipPcFullHist π i ω₀}
    from rfl)]
  exact div_pos (by rw [unif_prob]; exact inv_pos.2 (by exact_mod_cast Fintype.card_pos))
    (unif_eventMass_fiber_pos _ ω₀)

/-- Equation (15) and the factor `2` on the actual law, at the actual value. -/
example {n r : ℕ} (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (ω₀ : IpPcΩ n r)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    (permLaw (ipPcFullHist π) 1 ω₀).prob p ≤
        2 * (permLaw (ipPcFullHist π) 1 ω₀).prob (ipPcPi 1 ω₀) ∧
      (n.factorial : ℝ) ^ 2 * (permLaw (ipPcFullHist π) 1 ω₀).prob p ≤
        (2 : ℝ) ^ (infoLoss π 1 ω₀ + 1) :=
  ⟨permLaw_ipPcFullHist_factor_two π le_rfl ω₀ _ p (permLaw_ipPcFullHist_pos π 1 ω₀),
    permLaw_ipPcFullHist_le π le_rfl ω₀ p⟩

/-- **The entropy bound is not vacuous**: for the uniform law on the four points of
`Bool × Bool`, all probabilities are equal (factor `1 ≤ 2`), `H = 2`, and
`prob_le_two_rpow_one_sub_entropy` gives the nontrivial bound `1/2`. -/
example (p : Bool × Bool) : (uniform (Finset.univ : Finset (Bool × Bool))
    Finset.univ_nonempty).prob p ≤ 1 / 2 := by
  have h := prob_le_two_rpow_one_sub_entropy (uniform (Finset.univ : Finset (Bool × Bool))
    Finset.univ_nonempty) (fun u p _ => by simp [uniform_prob]) p
  rw [entropy_uniform, Finset.card_univ] at h
  have h4 : Real.logb 2 (Fintype.card (Bool × Bool) : ℝ) = 2 := by
    rw [Fintype.card_prod, Fintype.card_bool]
    push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [h4] at h
  norm_num at h
  exact h

/-- The law `(1/4, 3/4)` on `Bool`. -/
noncomputable def quarterLaw : FinDist Bool where
  prob b := if b then 3 / 4 else 1 / 4
  nonneg b := by split_ifs <;> norm_num
  sum_eq_one := by norm_num [Fintype.sum_bool]

/-- **The factor-`2` hypothesis is a real restriction**: it fails for `(1/4, 3/4)`. Without the
virtual message, the law of `(A_i, B_i)` may spread over several scales. -/
example : ¬∀ u p, 0 < quarterLaw.prob u → quarterLaw.prob p ≤ 2 * quarterLaw.prob u := by
  intro h
  have := h false true (by norm_num [quarterLaw])
  norm_num [quarterLaw] at this

/-- Two probabilities on the same scale are within a factor `2`: `⌊−log₂(1/2)⌋₊ = ⌊−log₂(1/3)⌋₊
= 1`, and `1/2 ≤ 2 · 1/3`. -/
example : (1 / 2 : ℝ) ≤ 2 * (1 / 3) := by
  have hfloor : ∀ x : ℝ, 1 / 4 < x → x ≤ 1 / 2 → ⌊-Real.logb 2 x⌋₊ = 1 := by
    intro x h1 h2
    have hx : 0 < x := by linarith
    rw [Nat.floor_eq_iff (by
      have := Real.logb_nonpos one_lt_two hx.le (by linarith)
      linarith)]
    have e2 : Real.logb 2 (1 / 2) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    have e4 : Real.logb 2 (1 / 4) = -2 := by
      rw [one_div, Real.logb_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      norm_num
    have a := Real.logb_le_logb_of_le one_lt_two hx h2
    have b := Real.logb_lt_logb one_lt_two (by norm_num) h1
    push_cast
    constructor <;> linarith
  exact le_two_mul_of_floor_neg_logb_eq (by norm_num) (by norm_num) (by norm_num)
    ((hfloor _ (by norm_num) le_rfl).trans (hfloor _ (by norm_num) (by norm_num)).symm)

end CommunicationComplexityChecks
