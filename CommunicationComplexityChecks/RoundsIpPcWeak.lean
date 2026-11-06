import CommunicationComplexity

/-!
# Sanity checks for the weak lower bound of Section 7.1

These examples test `Probability/FiberConditioning.lean`, `Rounds/IpPcWeakEvents.lean` and
`Rounds/IpPcWeak.lean`:

* the explicit constants: for `n = 2^32`, `r = 2` and `c = 2^20` the hypothesis `Φ_r ≤ n/2` of
  `ipPc_correct_prob_le_weak` holds; for `n = 2^56` the constraint `r ≤ (log₂ n)/28` of the
  main theorem allows `r = 2`, and then every `c ≤ n log₂ n / (4r)` has `Φ_r ≤ n/2`;
* the hypotheses of each target are satisfiable: protocols without communication are 1-round
  (Bob outputs) and 2-round (Alice outputs) protocols of depth `0`, and histories outside
  `E_{r−1} ∪ E'_r` exist, so Lemma 7.7 is not vacuous;
* the base cases: `E_0` never happens (`i = 1`), `H_1` reveals no input, and every target at
  `r = 1`;
* the threshold step `Φ_i = Φ_{i−1} + (c + 7n)/log₂ n`, and `condAt` on a toy space.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.Rounds CommunicationComplexity.FinDist

theorem logb_two_natCast_two_pow (k : ℕ) : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = k := by
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-! ### Constants -/

/-- `Φ_2 ≤ n/2` for `n = 2^32` and `c = 2^20`: `2 (2^20 + 7 · 2^32)/32 ≤ 2^31`. -/
example : weakThreshold (2 ^ 32) (2 ^ 20) 2 ≤ ((2 ^ 32 : ℕ) : ℝ) / 2 := by
  rw [weakThreshold, logb_two_natCast_two_pow]
  norm_num

/-- With `b = 1/28`, `r = 2` is allowed once `log₂ n ≥ 56`. -/
example : ((2 : ℕ) : ℝ) ≤ 1 / 28 * Real.logb 2 ((2 ^ 56 : ℕ) : ℝ) := by
  rw [logb_two_natCast_two_pow]
  norm_num

/-- For `n = 2^56` and `r = 2`, every cost below the bound `a n log₂ n / r` with `a = 1/4` keeps
`Φ_r ≤ n/2`, which is the hypothesis of `ipPc_correct_prob_le_weak`. -/
example (c : ℕ)
    (hc : (c : ℝ) ≤ 1 / 4 * ((2 ^ 56 : ℕ) : ℝ) * Real.logb 2 ((2 ^ 56 : ℕ) : ℝ) / (2 : ℕ)) :
    weakThreshold (2 ^ 56) c 2 ≤ ((2 ^ 56 : ℕ) : ℝ) / 2 :=
  weakThreshold_le_half (by norm_num) (by norm_num) hc
    (by rw [logb_two_natCast_two_pow]; norm_num)

/-- The threshold grows by `(c + n + 6n)/log₂ n` per round, and `Φ_0 = 0`. -/
example (n c : ℕ) :
    weakThreshold n c 2 = weakThreshold n c 1 + ((c : ℝ) + n + 6 * n) / Real.logb 2 n ∧
      weakThreshold n c 0 = 0 :=
  ⟨by simpa [add_comm] using (weakThreshold_step n c (i := 2) (by norm_num)).symm,
    weakThreshold_zero n c⟩

/-! ### Protocols satisfying the hypotheses -/

/-- No communication; Bob outputs `false`. -/
def silentB (n r : ℕ) : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool :=
  .outB fun _ => false

/-- No communication; Alice outputs `false`. -/
def silentA (n r : ℕ) : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool :=
  .outA fun _ => false

theorem silentB_isRoundProtocol (n : ℕ) : (silentB n 1).IsRoundProtocol 1 :=
  ⟨trivial, rfl⟩

theorem silentA_isRoundProtocol (n : ℕ) : (silentA n 2).IsRoundProtocol 2 :=
  ⟨trivial, rfl⟩

example (n r : ℕ) : (silentB n r).depth = 0 ∧ (silentA n r).depth = 0 :=
  ⟨rfl, rfl⟩

/-- Lemma 7.5 applies to the silent protocol (`c = 0`, `r = i = 1`). -/
example (n : ℕ) :
    (unif (IpPcΩ n 1)).eventMass
        {ω | MinEntropyLoss (ipPcHist (silentB n 1)) (fun _ => ((0 : ℕ) : ℝ) + n) 1 ω} ≤
      ((2 : ℝ) ^ n)⁻¹ :=
  prob_minEntropyLoss_le (silentB n 1) le_rfl le_rfl le_rfl

/-- Lemma 7.6 at `i = 1`, where `E_0 = ∅` and `(W_0, Z_0) = (X, Y)`. -/
example (π : LProtocol (IpPcAlice 4 3) (IpPcBob 4 3) Bool) (c : ℕ) :
    (unif (IpPcΩ 4 3)).eventMass
        ({ω | CollisionGrowth (ipPcHist π) (fun j _ => weakThreshold 4 c j) 1 ω} ∩
          {ω | ¬CollisionGrowth (ipPcHist π) (fun j _ => weakThreshold 4 c j) (1 - 1) ω} ∩
          {ω | ¬MinEntropyLoss (ipPcHist π) (fun _ => (c : ℝ) + 4) 1 ω}) ≤
      (2 : ℝ) ^ (-((4 : ℕ) : ℝ) / Real.logb 2 (4 : ℕ)) :=
  prob_collisionGrowth_le π c (by norm_num) le_rfl (by norm_num)

/-- **`E_0` never happens**: without conditioning, `(X, Y)` is uniform, so
`4^n ∑ P(u)² = 1`. -/
example {n r : ℕ} (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (c : ℕ) (ω : IpPcΩ n r) :
    collisionAt (ipPcHist π) 0 ω = 1 ∧
      ¬CollisionGrowth (ipPcHist π) (fun j _ => weakThreshold n c j) 0 ω :=
  ⟨collisionAt_zero _ ω, not_collisionGrowth_zero π c ω⟩

/-- `H_1 = (Γ_0, M_1)` reveals no input (`Γ_0 = ∅`, footnote 18). -/
example {n r : ℕ} (ω : IpPcΩ n r) : ipPcRevealed 1 ω = fun _ => none :=
  funext fun j => by simp [ipPcRevealed]

/-- The conditioning of `E_1` is `(M_1, X, Y)`. -/
example {n r : ℕ} (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (ω : IpPcΩ n r) :
    histGamma (ipPcHist π) 1 ω = some (ipPcHist π 1 ω, (ω.2.1, ω.2.2.1)) :=
  rfl

/-- **Lemma 7.7 is not vacuous**: for `r = 1` and every protocol of depth `≤ c`, some history
lies outside `E_0 ∪ E'_1`, since `Pr(E'_1) ≤ 2^{−n} < 1`. -/
theorem exists_good_history {n : ℕ} (hn : 1 ≤ n)
    (π : LProtocol (IpPcAlice n 1) (IpPcBob n 1) Bool) {c : ℕ} (hc : π.depth ≤ c) :
    ∃ ω₀, ¬CollisionGrowth (ipPcHist π) (fun j _ => weakThreshold n c j) (1 - 1) ω₀ ∧
      ¬MinEntropyLoss (ipPcHist π) (fun _ => (c : ℝ) + n) 1 ω₀ := by
  by_contra h
  push Not at h
  have hall : {ω | MinEntropyLoss (ipPcHist π) (fun _ => (c : ℝ) + n) 1 ω} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact h ω (not_collisionGrowth_zero π c ω)
  have h1 := prob_minEntropyLoss_le π hc le_rfl le_rfl
  rw [hall, eventMass_univ] at h1
  have h2 : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
  have h3 : ((2 : ℝ) ^ n)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos h2
  linarith

/-- Lemma 7.7 at `r = 1` on such a history. -/
example {n : ℕ} (hn : 2 ≤ n) (π : LProtocol (IpPcAlice n 1) (IpPcBob n 1) Bool)
    (hπ : π.IsRoundProtocol 1) {c : ℕ} (hc : π.depth ≤ c) :
    ∃ ω₀, (condAt (ipPcHist π 1) ω₀).eventMass
        {ω | π.run ω.1 ω.2 = (ipPC n 1).value ω.1 ω.2} ≤
      1 / 2 + (2 : ℝ) ^ ((-(n : ℝ) + weakThreshold n c 1) / 2) / 2 := by
  obtain ⟨ω₀, h1, h2⟩ := exists_good_history (by omega) π hc
  exact ⟨ω₀, final_advantage_le π hπ c hn le_rfl ω₀ h1 h2⟩

/-- The chained bound applies to a 2-round protocol for `n = 2^32` and `c = 2^20`. -/
example :
    (unif (IpPcΩ (2 ^ 32) 2)).eventMass
        {ω | (silentA (2 ^ 32) 2).run ω.1 ω.2 = (ipPC (2 ^ 32) 2).value ω.1 ω.2} ≤
      1 / 2 + (2 : ℝ) ^ (-((2 ^ 32 : ℕ) : ℝ) / 4) +
        ((2 : ℕ) : ℝ) * (((2 : ℝ) ^ (2 ^ 32))⁻¹ +
          (2 : ℝ) ^ (-((2 ^ 32 : ℕ) : ℝ) / Real.logb 2 ((2 ^ 32 : ℕ) : ℝ))) :=
  ipPc_correct_prob_le_weak (silentA _ 2) (silentA_isRoundProtocol _) (c := 2 ^ 20)
    (Nat.zero_le _) (by norm_num) (by norm_num)
    (by rw [weakThreshold, logb_two_natCast_two_pow]; norm_num)

/-- The histories of Section 7.1 form a round history, for every protocol. -/
example {n r : ℕ} (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) :
    IsRoundHistory (ipPcHist π) :=
  isRoundHistory_ipPcHist π

/-! ### Conditioning on a toy space -/

/-- On `Bool × Bool`, conditioned on the fiber of the first coordinate, the second coordinate
is uniform. -/
example (a s b : Bool) :
    ((condAt (fun ω : Bool × Bool => ω.1) (a, s)).law fun ω => ω.2).prob b = 1 / 2 := by
  rw [law_condAt_prob_eq_card]
  have h1 : (Finset.univ.filter fun ω' : Bool × Bool => ω'.1 = (a, s).1 ∧ ω'.2 = b).card = 1 := by
    cases a <;> cases b <;> cases s <;> decide
  have h2 : (Finset.univ.filter fun ω' : Bool × Bool => ω'.1 = (a, s).1).card = 2 := by
    cases a <;> cases s <;> decide
  rw [h1, h2]
  norm_num

end CommunicationComplexityChecks
