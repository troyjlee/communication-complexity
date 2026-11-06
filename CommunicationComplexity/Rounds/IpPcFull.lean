import CommunicationComplexity.Rounds.IpPcFullHist

/-!
# Theorem 7.1: the full lower bound for `IP∘PC` (Section 7.2; Stage 4 of `BOUNDED_ROUNDS_PLAN.md`)

`ipPcLowerBound : IpPcLowerBound`: every `r`-round public-coin protocol for `IP∘PC_{n,r}` with
error `ε < 1/2` costs at least `a · n log₂ n`, with `a = (1 − 2ε)/32`, for `n ≥ n₀(ε)` and
`1 ≤ r ≤ (log₂ n)/28`. Paper references are to `docs/nondeterministic.pdf`. The virtual messages,
the full history `(Γ_{i−1}, M'_i)` (`ipPcFullHist`), Equation (15) and Lemma 7.9.1 are in
`Rounds/IpPcFullHist.lean`; the one-round lemmas are Stage 3's, for any round history
(`Rounds/IpPcWeakEvents.lean`).

## The events

* `fullThreshold π i = Φ_i = ∑_{j ≤ i} (D₁(A_j, B_j | γ_{j−1}, m'_j) + 1 + 6n)/log₂ n`, a function
  of the history `(Γ_{i−1}, M'_i)` (`fullThreshold_congr`); `Φ_0 = 0`.
* `E_i = CollisionGrowth (ipPcFullHist π) (fullThreshold π) i`: the collision of `(W_i, Z_i)` given
  `(Γ_{i−1}, W_{i−1}, Z_{i−1}, M'_i)` exceeds `2^{Φ_i}`. `E_0` never happens.
* `E' = InfoLossLarge π T`: `∑_{i ∈ [r]} D₁(A_i, B_i | γ_{i−1}, m'_i) > T`. The events `E'_i` of
  Section 7.1 are no longer used: by Equation (15) the min-entropy loss is at most `D₁ + 1`
  (`not_minEntropyLoss_full`).

## The lemmas

* `prob_infoLossLarge_le` (Lemma 7.9.1): `Pr(E') ≤ (c + r log₂(N + 1))/T`, by Markov's inequality
  from `expect_sum_infoLoss_le`.
* `prob_collisionGrowth_full_le` (Lemma 7.9.2): `Pr(E_i ∧ ¬E_{i−1}) ≤ 2^{−n/log₂ n} Pr(¬E_{i−1})`.
* `final_advantage_full_le` (Lemma 7.9.3 on each history outside `E_{r−1}`) and
  `prob_correct_inter_good_full_le` (averaged over `¬E_{r−1} ∧ ¬E'`).
* `ipPc_correct_prob_le_full`: the chained bound
  `Pr[correct] ≤ 1/2 + 2^{−n/4}/2 + (c + r log₂(N + 1))/T + (r − 1) 2^{−n/log₂ n}` when
  `(T + r + 6rn)/log₂ n ≤ n/2`.
* `logb_vmsgBound_le`, `full_threshold_le_half` and `ipPcLowerBound`, with `a = (1 − 2ε)/32`,
  `b = 1/28` and `n₀ = max 2 (⌈72900/(1/2 − ε)²⌉₊ + 1)`.

## Departures from the paper

* **Constant error without amplification** (plan §2 item 6). The paper proves the theorem for
  `ε ≤ 1/3`, with `E' = {∑ D₁ > 20L}` and `Pr(E') ≤ 1/10`. Here `ε < 1/2` is arbitrary: with
  `δ = 1/2 − ε`, the threshold is `T = 2(c + r log₂(N + 1) + 1)/δ`, so `Pr(E') < δ/2`, and
  `Φ_r ≤ (T + r + 6rn)/log₂ n ≤ n/2` once `c < (δ/16) n log₂ n`.
* **Lemma 7.9.1 by the chain rule for `H(U_0, …, U_r | M_{≤ r}, M̂_{≤ r})`** in place of the chain
  rule of mutual information with Fact A.3 and the independence of the `U_i`; the two bound the
  same quantity (see `Rounds/IpPcFullHist.lean`).
* **`K = 6`**, from Stage 2b's `collision_step` and `bias_final`, and the `+1` of Equation (15) is
  kept explicitly in each increment of `Φ_i` (the paper absorbs it into `Kn`).
* **Lemma 7.8** is used in the form `M̂_i ≤ ⌊log₂ |Ω|⌋₊` (every value has probability at least
  `1/|Ω|`), which gives `log₂(M̂_i + 1) ≤ 4 log₂ n` for `r ≤ (log₂ n)/28`.
* Lemma 7.9.2's `Pr(E_i | ¬E_{i−1}) ≤ 2^{−n/log n}` is stated multiplied out, as in Stage 3, and
  Lemma 7.9.3 on each history `(γ_{r−1}, m'_r)` outside `E_{r−1}`.
-/

namespace CommunicationComplexity.Rounds

open FinDist Finset Equiv

variable {n r : ℕ}

/-! ### The thresholds -/

/-- **The thresholds of Section 7.2**: `Φ_i = ∑_{j ∈ [i]} (D₁(A_j, B_j | γ_{j−1}, m'_j) + 1 + 6n)
/ log₂ n`, a function of the history `(Γ_{i−1}, M'_i)` (`fullThreshold_congr`). Each round adds
`(d + 6n)/log₂ n` with `d = D₁ + 1`, the min-entropy bound of Equation (15) (`collision_step`,
`K₁ = 6`). `Φ_0 = 0`. -/
noncomputable def fullThreshold (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ)
    (ω : IpPcΩ n r) : ℝ :=
  ∑ j ∈ Finset.Icc 1 i, (infoLoss π j ω + 1 + 6 * n) / Real.logb 2 n

theorem fullThreshold_eq (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ)
    (ω : IpPcΩ n r) :
    fullThreshold π i ω = ∑ j ∈ Finset.Icc 1 i, (infoLoss π j ω + 1 + 6 * n) / Real.logb 2 n :=
  rfl

@[simp] theorem fullThreshold_zero (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool)
    (ω : IpPcΩ n r) : fullThreshold π 0 ω = 0 := by
  simp [fullThreshold]

/-- `Φ_i = Φ_{i−1} + (D₁(A_i, B_i | γ_{i−1}, m'_i) + 1 + 6n)/log₂ n`. -/
theorem fullThreshold_step (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) {i : ℕ}
    (hi : 1 ≤ i) (ω : IpPcΩ n r) :
    fullThreshold π (i - 1) ω + (infoLoss π i ω + 1 + 6 * n) / Real.logb 2 n =
      fullThreshold π i ω := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel, fullThreshold, fullThreshold, Finset.sum_Icc_succ_top (by omega)]

/-- `Φ_i = (∑_{j ∈ [i]} D₁(A_j, B_j | γ_{j−1}, m'_j) + i + 6in)/log₂ n`. -/
theorem fullThreshold_eq_sum (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (i : ℕ)
    (ω : IpPcΩ n r) : fullThreshold π i ω =
      (∑ j ∈ Finset.Icc 1 i, infoLoss π j ω + i + 6 * i * n) / Real.logb 2 n := by
  rw [fullThreshold, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    nsmul_eq_mul]
  ring

/-- `Φ_j` for `j ≤ i` is a function of `(Γ_{i−1}, M'_i)`. -/
theorem fullThreshold_congr (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) {i : ℕ}
    {ω ω' : IpPcΩ n r} (h : ipPcFullHist π i ω = ipPcFullHist π i ω') {j : ℕ} (hj : j ≤ i) :
    fullThreshold π j ω = fullThreshold π j ω' := by
  rw [fullThreshold, fullThreshold]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [infoLoss_congr π (ipPcFullHist_eq_of_le π ((Finset.mem_Icc.1 hk).2.trans hj) h)]

/-- **`E_0` never happens** (`Φ_0 = 0`). -/
theorem not_collisionGrowth_full_zero (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool)
    (ω : IpPcΩ n r) : ¬CollisionGrowth (ipPcFullHist π) (fullThreshold π) 0 ω := by
  simp [CollisionGrowth, collisionAt_zero]

/-- **The events `E'_i` of Section 7.1 are empty in Section 7.2** for the bound `d = D₁ + 1`: by
Equation (15), `D∞(A_i, B_i | γ_{i−1}, m'_i) ≤ D₁(A_i, B_i | γ_{i−1}, m'_i) + 1`. -/
theorem not_minEntropyLoss_full (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) {i : ℕ}
    (hi : 1 ≤ i) (ω : IpPcΩ n r) :
    ¬MinEntropyLoss (ipPcFullHist π) (fun ω => infoLoss π i ω + 1) i ω := by
  simp only [MinEntropyLoss, not_exists, not_lt]
  exact permLaw_ipPcFullHist_le π hi ω

/-! ### Lemmas 7.9.1, 7.9.2 and 7.9.3 -/

/-- **The event `E'` of Section 7.2**, with threshold `T`: the total Shannon entropy loss
`∑_{i ∈ [r]} D₁(A_i, B_i | γ_{i−1}, m'_i)` exceeds `T`. The paper takes `T = 20L`. -/
def InfoLossLarge (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (T : ℝ)
    (ω : IpPcΩ n r) : Prop :=
  T < ∑ i ∈ Finset.Icc 1 r, infoLoss π i ω

theorem infoLossLarge_iff (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (T : ℝ)
    (ω : IpPcΩ n r) : InfoLossLarge π T ω ↔ T < ∑ i ∈ Finset.Icc 1 r, infoLoss π i ω :=
  Iff.rfl

/-- **Lemma 7.9.1** (`Pr(E') ≤ 1/10` for `T = 20L`): for a deterministic protocol of depth at
most `c` and `T > 0`, `Pr(∑_{i ∈ [r]} D₁ > T) ≤ (c + r log₂(N + 1))/T`, by Markov's inequality
and `expect_sum_infoLoss_le`. -/
theorem prob_infoLossLarge_le (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) {c : ℕ}
    (hc : π.depth ≤ c) {T : ℝ} (hT : 0 < T) :
    (unif (IpPcΩ n r)).eventMass {ω | InfoLossLarge π T ω} ≤
      ((c : ℝ) + r * Real.logb 2 ((vmsgBound n r : ℝ) + 1)) / T :=
  (eventMass_lt_le_div _ _ (fun ω => Finset.sum_nonneg fun i _ => infoLoss_nonneg π i ω)
    hT).trans (div_le_div_of_nonneg_right (expect_sum_infoLoss_le π hc) hT.le)

/-- **Lemma 7.9.2** (`Pr(E_i | ¬E_{i−1}) ≤ 2^{−n/log n}`, multiplied out): for `1 ≤ i ≤ r`,
`Pr(E_i ∧ ¬E_{i−1}) ≤ 2^{−n/log₂ n} · Pr(¬E_{i−1})`, where `E_i` is
`D₂(W_i, Z_i | γ_{i−1}, w_{i−1}, z_{i−1}, m'_i) > Φ_i`. This is Lemma 7.6 for the round history
`ipPcFullHist π` (`IsRoundHistory.prob_collisionGrowth_le_mul`) with the min-entropy bound
`d = D₁ + 1`, whose event `E'_i` is empty by Equation (15). -/
theorem prob_collisionGrowth_full_le (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool)
    (hn : 2 ≤ n) {i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r) :
    (unif (IpPcΩ n r)).eventMass
        ({ω | CollisionGrowth (ipPcFullHist π) (fullThreshold π) i ω} ∩
          {ω | ¬CollisionGrowth (ipPcFullHist π) (fullThreshold π) (i - 1) ω}) ≤
      (2 : ℝ) ^ (-(n : ℝ) / Real.logb 2 n) * (unif (IpPcΩ n r)).eventMass
        {ω | ¬CollisionGrowth (ipPcFullHist π) (fullThreshold π) (i - 1) ω} := by
  have h := (isRoundHistory_ipPcFullHist π).prob_collisionGrowth_le_mul hn hi hir
    (Φ := fullThreshold π) (d := fun ω => infoLoss π i ω + 1)
    (fun ω ω' h => ⟨fullThreshold_congr π h le_rfl, fullThreshold_congr π h (Nat.sub_le i 1),
      by rw [infoLoss_congr π h]⟩)
    (fun ω => (fullThreshold_step π hi ω).le)
  have hset : {ω | ¬MinEntropyLoss (ipPcFullHist π) (fun ω => infoLoss π i ω + 1) i ω} =
      Set.univ :=
    Set.eq_univ_of_forall fun ω => not_minEntropyLoss_full π hi ω
  rwa [hset, Set.inter_univ] at h

/-- Lemma 7.9.2 in the form used by the chaining: `Pr(E_i ∧ ¬E_{i−1}) ≤ 2^{−n/log₂ n}`. -/
theorem prob_collisionGrowth_inter_full_le (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool)
    (hn : 2 ≤ n) {i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r) :
    (unif (IpPcΩ n r)).eventMass
        ({ω | CollisionGrowth (ipPcFullHist π) (fullThreshold π) i ω} ∩
          {ω | ¬CollisionGrowth (ipPcFullHist π) (fullThreshold π) (i - 1) ω}) ≤
      (2 : ℝ) ^ (-(n : ℝ) / Real.logb 2 n) :=
  (prob_collisionGrowth_full_le π hn hi hir).trans
    (mul_le_of_le_one_right (by positivity) (eventMass_le_one _ _))

/-- **Lemma 7.9.3 on one history** (`Pr(O = ⟨W_r, Z_r⟩ | ¬E_{r−1}, ¬E') ≤ 1/2 + 2^{−Ω(n)}`): for
every value `(γ_{r−1}, m'_r)` of the full history `H_r` outside `E_{r−1}`, the protocol is correct
with conditional probability at most `1/2 + 2^{(−n + Φ_r)/2}/2`. This is Lemma 7.7 for the round
history `ipPcFullHist π` (`IsRoundHistory.condAt_correct_le`) with `φ = Φ_{r−1}` and the
min-entropy bound `D₁ + 1` of Equation (15). Outside `E'`, `Φ_r ≤ n/2`
(`fullThreshold_le_of_not_infoLossLarge`), so the bound is `1/2 + 2^{−n/4}/2`. -/
theorem final_advantage_full_le (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool)
    (hπ : π.IsRoundProtocol r) (hn : 2 ≤ n) (hr : 1 ≤ r) (ω₀ : IpPcΩ n r)
    (h1 : ¬CollisionGrowth (ipPcFullHist π) (fullThreshold π) (r - 1) ω₀) :
    (condAt (ipPcFullHist π r) ω₀).eventMass {ω | π.run ω.1 ω.2 = (ipPC n r).value ω.1 ω.2} ≤
      1 / 2 + (2 : ℝ) ^ ((-(n : ℝ) + fullThreshold π r ω₀) / 2) / 2 := by
  simp only [CollisionGrowth, not_lt] at h1
  refine ((isRoundHistory_ipPcFullHist π).condAt_correct_le hn hr hπ
    (refines_ipPcFullHist_roundPrefix π r) ω₀ h1 (permLaw_ipPcFullHist_le π hr ω₀)).trans ?_
  have hL : 0 < Real.logb 2 n := by linarith [one_le_logb_two hn]
  have hexp : (-(n : ℝ) + fullThreshold π (r - 1) ω₀ +
      (infoLoss π r ω₀ + 1 + 2 * n) / Real.logb 2 n) / 2 ≤
        (-(n : ℝ) + fullThreshold π r ω₀) / 2 := by
    rw [← fullThreshold_step π hr ω₀]
    have : (infoLoss π r ω₀ + 1 + 2 * n) / Real.logb 2 n ≤
        (infoLoss π r ω₀ + 1 + 6 * n) / Real.logb 2 n :=
      div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hL.le
    linarith
  have := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
  linarith

/-- Outside `E'`, `Φ_r ≤ (T + r + 6rn)/log₂ n`. -/
theorem fullThreshold_le_of_not_infoLossLarge (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool)
    (hn : 2 ≤ n) {T : ℝ} (hTΦ : (T + r + 6 * r * n) / Real.logb 2 n ≤ n / 2) {ω : IpPcΩ n r}
    (h : ¬InfoLossLarge π T ω) : fullThreshold π r ω ≤ n / 2 := by
  have hL : 0 < Real.logb 2 n := by linarith [one_le_logb_two hn]
  rw [fullThreshold_eq_sum]
  refine le_trans (div_le_div_of_nonneg_right ?_ hL.le) hTΦ
  simp only [InfoLossLarge, not_lt] at h
  linarith

/-- `¬E_{r−1} ∧ ¬E'` is a union of fibers of the full history `H_r`. -/
theorem good_full_of_eq (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool) (T : ℝ) (hr : 1 ≤ r)
    {ω ω' : IpPcΩ n r} (h : ipPcFullHist π r ω = ipPcFullHist π r ω')
    (hω : ω ∈ {ω | CollisionGrowth (ipPcFullHist π) (fullThreshold π) (r - 1) ω}ᶜ ∩
      {ω | InfoLossLarge π T ω}ᶜ) :
    ω' ∈ {ω | CollisionGrowth (ipPcFullHist π) (fullThreshold π) (r - 1) ω}ᶜ ∩
      {ω | InfoLossLarge π T ω}ᶜ := by
  obtain ⟨h1, h2⟩ := hω
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, CollisionGrowth] at h1 ⊢
    rwa [← collisionAt_congr ((isRoundHistory_ipPcFullHist π).refines hr le_rfl ω ω' h),
      ← fullThreshold_congr π h (Nat.sub_le r 1)]
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, InfoLossLarge] at h2 ⊢
    rwa [← Finset.sum_congr rfl fun i hi =>
      infoLoss_congr π (ipPcFullHist_eq_of_le π (Finset.mem_Icc.1 hi).2 h)]

/-- **Lemma 7.9.3, averaged** (the paper's statement, multiplied out): if
`(T + r + 6rn)/log₂ n ≤ n/2`, then
`Pr(O = ⟨W_r, Z_r⟩ ∧ ¬E_{r−1} ∧ ¬E') ≤ (1/2 + 2^{−n/4}/2) · Pr(¬E_{r−1} ∧ ¬E')`. -/
theorem prob_correct_inter_good_full_le (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool)
    (hπ : π.IsRoundProtocol r) (hn : 2 ≤ n) (hr : 1 ≤ r) {T : ℝ}
    (hTΦ : (T + r + 6 * r * n) / Real.logb 2 n ≤ n / 2) :
    (unif (IpPcΩ n r)).eventMass ({ω | π.run ω.1 ω.2 = (ipPC n r).value ω.1 ω.2} ∩
        ({ω | CollisionGrowth (ipPcFullHist π) (fullThreshold π) (r - 1) ω}ᶜ ∩
          {ω | InfoLossLarge π T ω}ᶜ)) ≤
      (1 / 2 + (2 : ℝ) ^ (-(n : ℝ) / 4) / 2) * (unif (IpPcΩ n r)).eventMass
        ({ω | CollisionGrowth (ipPcFullHist π) (fullThreshold π) (r - 1) ω}ᶜ ∩
          {ω | InfoLossLarge π T ω}ᶜ) := by
  refine eventMass_inter_le_mul_of_condAt (ipPcFullHist π r)
    (fun _ _ h hω => good_full_of_eq π T hr h hω) fun ω₀ hω₀ => ?_
  refine (final_advantage_full_le π hπ hn hr ω₀ hω₀.1).trans ?_
  have hΦ := fullThreshold_le_of_not_infoLossLarge π hn hTΦ hω₀.2
  have hexp : (-(n : ℝ) + fullThreshold π r ω₀) / 2 ≤ -(n : ℝ) / 4 := by linarith
  have := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
  linarith

/-! ### The chained bound -/

/-- **The success probability of Section 7.2** (proof of Theorem 7.1). A deterministic `r`-round
protocol for `IP∘PC_{n,r}` of depth at most `c` is correct on a uniformly random input with
probability at most
`1/2 + 2^{−n/4}/2 + (c + r log₂(N + 1))/T + (r − 1) 2^{−n/log₂ n}`, for any `T > 0` with
`(T + r + 6rn)/log₂ n ≤ n/2`: `Pr[correct] ≤ Pr(correct ∧ ¬E_{r−1} ∧ ¬E') + Pr(E') + Pr(E_{r−1})`,
with Lemmas 7.9.1–7.9.3 and `Pr(E_{r−1}) ≤ (r − 1) 2^{−n/log₂ n}` by chaining from `E_0 = ∅`. -/
theorem ipPc_correct_prob_le_full (π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool)
    (hπ : π.IsRoundProtocol r) {c : ℕ} (hc : π.depth ≤ c) (hn : 2 ≤ n) (hr : 1 ≤ r) {T : ℝ}
    (hT : 0 < T) (hTΦ : (T + r + 6 * r * n) / Real.logb 2 n ≤ n / 2) :
    (unif (IpPcΩ n r)).eventMass {ω | π.run ω.1 ω.2 = (ipPC n r).value ω.1 ω.2} ≤
      1 / 2 + (2 : ℝ) ^ (-(n : ℝ) / 4) / 2 +
        ((c : ℝ) + r * Real.logb 2 ((vmsgBound n r : ℝ) + 1)) / T +
        (r - 1) * (2 : ℝ) ^ (-(n : ℝ) / Real.logb 2 n) := by
  set μ := unif (IpPcΩ n r)
  set E : ℕ → Set (IpPcΩ n r) :=
    fun i => {ω | CollisionGrowth (ipPcFullHist π) (fullThreshold π) i ω} with hE
  set E' := {ω | InfoLossLarge π T ω} with hE'
  set C := {ω : IpPcΩ n r | π.run ω.1 ω.2 = (ipPC n r).value ω.1 ω.2} with hC
  set β : ℝ := (2 : ℝ) ^ (-(n : ℝ) / Real.logb 2 n) with hβ
  have hCG : μ.eventMass (C ∩ ((E (r - 1))ᶜ ∩ E'ᶜ)) ≤ 1 / 2 + (2 : ℝ) ^ (-(n : ℝ) / 4) / 2 := by
    refine eventMass_inter_le_of_condAt (ipPcFullHist π r) (by positivity)
      (fun _ _ h hω => good_full_of_eq π T hr h hω) fun ω₀ hω₀ => ?_
    refine (final_advantage_full_le π hπ hn hr ω₀ hω₀.1).trans ?_
    have hΦ := fullThreshold_le_of_not_infoLossLarge π hn hTΦ hω₀.2
    have hexp : (-(n : ℝ) + fullThreshold π r ω₀) / 2 ≤ -(n : ℝ) / 4 := by linarith
    have := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    linarith
  have hEr : μ.eventMass (E (r - 1)) ≤ ((r : ℝ) - 1) * β := by
    have h0 : μ.eventMass (E 0) = 0 := by
      have : E 0 = ∅ := Set.eq_empty_of_forall_notMem fun ω => not_collisionGrowth_full_zero π ω
      rw [this, eventMass_empty]
    have hch := eventMass_le_of_chain μ E (fun _ => ∅) h0 (r - 1) fun i hi hir => by
      rw [Set.compl_empty, Set.inter_univ]
      exact prob_collisionGrowth_inter_full_le π hn hi (by omega)
    simp only [eventMass_empty, Finset.sum_const_zero, zero_add] at hch
    have hr' : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
    rwa [hr'] at hch
  have hE'le := prob_infoLossLarge_le π hc hT
  have hsub : C ⊆ (C ∩ ((E (r - 1))ᶜ ∩ E'ᶜ)) ∪ E (r - 1) ∪ E' := by
    intro ω hω
    by_cases h1 : ω ∈ E (r - 1)
    · exact Or.inl (Or.inr h1)
    by_cases h2 : ω ∈ E'
    · exact Or.inr h2
    exact Or.inl (Or.inl ⟨hω, h1, h2⟩)
  have hmono := μ.eventMass_mono hsub
  have hu1 := μ.eventMass_union_le ((C ∩ ((E (r - 1))ᶜ ∩ E'ᶜ)) ∪ E (r - 1)) E'
  have hu2 := μ.eventMass_union_le (C ∩ ((E (r - 1))ᶜ ∩ E'ᶜ)) (E (r - 1))
  linarith

/-! ### Constants and Theorem 7.1 -/

/-- **Lemma 7.8, as used**: for `n ≥ 2` and `r ≤ (log₂ n)/28`, `log₂(N + 1) ≤ 4 log₂ n`. From
`N ≤ 2n + 2rn log₂ n ≤ 2n + n²` (using `(log₂ n)² ≤ 9n`), so `N + 1 ≤ 3n²`. -/
theorem logb_vmsgBound_le {n r : ℕ} (hn : 2 ≤ n) (hrL : (r : ℝ) ≤ 1 / 28 * Real.logb 2 n) :
    Real.logb 2 ((vmsgBound n r : ℝ) + 1) ≤ 4 * Real.logb 2 n := by
  set L := Real.logb 2 n with hLdef
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL1 : 1 ≤ L := one_le_logb_two hn
  have hLsq : L ^ 2 ≤ 9 * n := by
    have h3 := logb_two_le_three_mul_sqrt hn0
    have hs := Real.sq_sqrt hn0.le
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hN := vmsgBound_le (by omega : 1 ≤ n) r
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hrL2 : (r : ℝ) * L ≤ L ^ 2 / 28 := by nlinarith
  have h1 : 2 * (r : ℝ) * n * L ≤ n ^ 2 := by
    have := mul_le_mul_of_nonneg_left hrL2 (by positivity : (0 : ℝ) ≤ 2 * n)
    nlinarith
  have hV : (vmsgBound n r : ℝ) + 1 ≤ 3 * (n : ℝ) ^ 2 := by nlinarith
  have hV0 : (0 : ℝ) < (vmsgBound n r : ℝ) + 1 := by positivity
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  have h3 : Real.logb 2 3 ≤ Real.logb 2 4 :=
    Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
  calc Real.logb 2 ((vmsgBound n r : ℝ) + 1) ≤ Real.logb 2 (3 * (n : ℝ) ^ 2) :=
        Real.logb_le_logb_of_le one_lt_two hV0 hV
    _ = Real.logb 2 3 + 2 * L := by
        rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
        push_cast
        ring
    _ ≤ 4 * L := by linarith

/-- **The thresholds stay below `n/2`** (Section 7.2, proof of Lemma 7.9.3:
`Φ_r ≤ (20L + Krn)/log n ≤ n/10`). Let `δ > 0`, `n > 72900/δ²`, `r ≤ (log₂ n)/28`,
`c ≤ (δ/16) n log₂ n` and `v ≤ 4 log₂ n`. Then for `T = 2(c + rv + 1)/δ`,
`(T + r + 6rn)/log₂ n ≤ n/2`: the terms are at most `n/8`, `n/315`, `n/135`, `n/56` and
`3n/14` times `log₂ n`, using `√n > 270/δ` and `log₂ n ≤ 3√n`. -/
theorem full_threshold_le_half {δ : ℝ} (hδ : 0 < δ) {n r c : ℕ} (hn : 2 ≤ n)
    (hn₀ : 72900 / δ ^ 2 < n) (hrL : (r : ℝ) ≤ 1 / 28 * Real.logb 2 n)
    (hc : (c : ℝ) ≤ δ / 16 * n * Real.logb 2 n) {v : ℝ} (hv : v ≤ 4 * Real.logb 2 n) :
    (2 * ((c : ℝ) + r * v + 1) / δ + r + 6 * r * n) / Real.logb 2 n ≤ n / 2 := by
  set L := Real.logb 2 n with hLdef
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL1 : 1 ≤ L := one_le_logb_two hn
  have hL0 : 0 < L := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set s := Real.sqrt n with hsdef
  have hs2 : s ^ 2 = n := Real.sq_sqrt hn0.le
  have hs0 : 0 < s := Real.sqrt_pos.2 hn0
  have hLs : L ≤ 3 * s := logb_two_le_three_mul_sqrt hn0
  have hs1 : 1 ≤ s := by nlinarith
  have hsn : s ≤ n := by nlinarith
  have hδs : 270 < δ * s := by
    have h1 : 72900 < δ ^ 2 * n := by rwa [div_lt_iff₀ (by positivity), mul_comm] at hn₀
    have h2 : (270 : ℝ) ^ 2 < (δ * s) ^ 2 := by rw [mul_pow, hs2]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
  set w := 1 / δ with hwdef
  have hw0 : 0 < w := by positivity
  have hδw : δ * w = 1 := by rw [hwdef]; field_simp
  have hws : 270 * w < s := by
    have : 270 * w * δ < s * δ := by
      calc 270 * w * δ = 270 * (δ * w) := by ring
        _ = 270 := by rw [hδw, mul_one]
        _ < δ * s := hδs
        _ = s * δ := by ring
    exact lt_of_mul_lt_mul_right this hδ.le
  have hLw : L * w ≤ n / 90 := by
    have h1 : L * w ≤ 3 * s * w := mul_le_mul_of_nonneg_right hLs hw0.le
    have h2 := mul_lt_mul_of_pos_left hws hs0
    nlinarith
  have hT : 2 * ((c : ℝ) + r * v + 1) / δ = 2 * c * w + 2 * (r * v) * w + 2 * w := by
    rw [hwdef]
    ring
  have hcw : 2 * (c : ℝ) * w ≤ n * L / 8 := by
    have h := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 * w)
    calc 2 * (c : ℝ) * w = 2 * w * c := by ring
      _ ≤ 2 * w * (δ / 16 * n * L) := h
      _ = (δ * w) * (n * L / 8) := by ring
      _ = n * L / 8 := by rw [hδw, one_mul]
  have hrvw : 2 * (r * v) * w ≤ n * L / 315 := by
    have h1 : (r : ℝ) * v ≤ r * (4 * L) := mul_le_mul_of_nonneg_left hv hr0
    have h2 : (r : ℝ) * L ≤ L / 28 * L := mul_le_mul_of_nonneg_right (by linarith) hL0.le
    calc 2 * (r * v) * w ≤ 2 * (r * (4 * L)) * w := by gcongr
      _ = 8 * w * (r * L) := by ring
      _ ≤ 8 * w * (L / 28 * L) := by gcongr
      _ = 2 / 7 * L * (L * w) := by ring
      _ ≤ 2 / 7 * L * (n / 90) := by gcongr
      _ = n * L / 315 := by ring
  have h2w : 2 * w ≤ n * L / 135 := by
    have h1 : 2 * (n : ℝ) / 270 ≤ n * L / 135 := by nlinarith
    linarith
  have hr1 : (r : ℝ) ≤ n * L / 56 := by
    have : L / 28 ≤ n * L / 56 := by nlinarith
    linarith
  have hr6 : 6 * (r : ℝ) * n ≤ 3 * n * L / 14 := by
    have := mul_le_mul_of_nonneg_right hrL hn0.le
    linarith
  have hnL : 0 ≤ (n : ℝ) * L := by positivity
  rw [div_le_iff₀ hL0, hT]
  linarith

/-- **Theorem 7.1** (Theorem 1.4; `IpPcLowerBound`), with the explicit constants
`a = (1 − 2ε)/32 = δ/16` and `b = 1/28` for every `ε < 1/2`, where `δ = 1/2 − ε`, and
`n₀ = max 2 (⌈72900/δ²⌉₊ + 1)`. Coin fixing gives a deterministic protocol with error at most `ε`
on uniform inputs, hence success probability at least `1 − ε = 1/2 + δ`. If `c < a n log₂ n` and
`r ≤ (log₂ n)/28`, take `T = 2(c + r log₂(N + 1) + 1)/δ`: then `Pr(E') < δ/2`
(`prob_infoLossLarge_le`), `Φ_r ≤ n/2` outside `E'` (`full_threshold_le_half`), and the remaining
terms of `ipPc_correct_prob_le_full` are below `δ/2` (`weak_tail_lt`), so the success probability
is below `1/2 + δ`, a contradiction. -/
theorem ipPcLowerBound : IpPcLowerBound := by
  intro ε hε
  set δ : ℝ := 1 / 2 - ε with hδdef
  have hδ : 0 < δ := by linarith
  refine ⟨δ / 16, 1 / 28, by positivity, by norm_num, max 2 (⌈72900 / δ ^ 2⌉₊ + 1), ?_⟩
  intro n hn r hr hrL c hP
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn₀ : 72900 / δ ^ 2 < n := by
    have h1 := Nat.le_ceil (72900 / δ ^ 2)
    have h2 : ((⌈72900 / δ ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast le_trans (le_max_right _ _) hn
    push_cast at h2
    linarith
  obtain ⟨π, hdepth, hround, herr⟩ :=
    hP.exists_det_avgErr_le (unif (IpPcΩ n r)) fun _ _ => Set.mem_univ _
  have hsplit : (unif (IpPcΩ n r)).eventMass {ω | π.run ω.1 ω.2 = (ipPC n r).value ω.1 ω.2} +
      ∑ p, (unif (IpPcΩ n r)).prob p * wrong (ipPC n r) (π.run p.1 p.2) p.1 p.2 = 1 := by
    classical
    rw [eventMass_eq_sum_ite, ← Finset.sum_add_distrib, ← (unif (IpPcΩ n r)).sum_eq_one]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : π.run p.1 p.2 = (ipPC n r).value p.1 p.2
    · simp [h, wrong]
    · simp [h, wrong]
  by_contra hlt
  push Not at hlt
  set v := Real.logb 2 ((vmsgBound n r : ℝ) + 1) with hvdef
  have hv : v ≤ 4 * Real.logb 2 n := logb_vmsgBound_le hn2 hrL
  have hv0 : 0 ≤ v :=
    Real.logb_nonneg one_lt_two (by linarith [(Nat.cast_nonneg (vmsgBound n r) : (0 : ℝ) ≤ _)])
  set T := 2 * ((c : ℝ) + r * v + 1) / δ with hTdef
  have hT : 0 < T := by positivity
  have hTΦ := full_threshold_le_half hδ hn2 hn₀ hrL hlt.le hv
  have hup := ipPc_correct_prob_le_full π hround hdepth hn2 hr hT hTΦ
  have htail := weak_tail_lt (half_pos hδ) hn2
    (by rw [show (18225 : ℝ) / (δ / 2) ^ 2 = 72900 / δ ^ 2 by field_simp; ring]; exact hn₀)
    hr hrL
  have hTval : δ / 2 * T = (c : ℝ) + r * v + 1 := by
    rw [hTdef]
    field_simp
  have hmarkov : ((c : ℝ) + r * v) / T < δ / 2 := by
    rw [div_lt_iff₀ hT]
    linarith
  have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / 4) := by positivity
  have hb : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / Real.logb 2 n) := by positivity
  have hra : (0 : ℝ) ≤ r * ((2 : ℝ) ^ n)⁻¹ := by positivity
  linarith

end CommunicationComplexity.Rounds
