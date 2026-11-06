import CommunicationComplexity

/-!
# Sanity checks for the unconditional information-theoretic bounds

These examples test `Information/Main.lean`:

* all five targets hold without hypotheses;
* the information proof gives the form of `disjointness_publicCoin_linear` (and its private-coin
  form) with the explicit constant `a = 1/144` and threshold `n₀ = 0`;
* the hypotheses are satisfiable: the deterministic protocol of cost `n + 1` is a public-coin and
  a private-coin protocol for Disjointness, so the bounds are not vacuous, and they are
  consistent with it;
* the information-cost sandwich `n (1 − 2ε)² / 16 ≤ I ≤ c` applies to every public-coin protocol
  for bit-vector Disjointness, and with error `0` it gives `n / 16 ≤ c`;
* the INDEX separation: at `n = 1024`, two-way `11` bits suffice and one-way needs more than
  `68`; the one-way protocol of cost `n` satisfies the hypothesis.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity

/-! ### The targets -/

example : TranscriptRectangle ∧ InfoLeCommunication ∧ AndInfoBound ∧ IndexOneWayLowerBound ∧
    DisjInformationLowerBound :=
  informationTargets

/-! ### Disjointness: the linear bound with an explicit constant -/

/-- The statement of `disjointness_publicCoin_linear`, with `a = 1/144` and `n₀ = 0`. -/
example : ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ c : ℕ,
    HasPublicCoinProtocol (Examples.disjointness n) (1 / 3) c → a * (n : ℝ) ≤ (c : ℝ) :=
  ⟨1 / 144, by norm_num, 0, fun n _ c h => by
    have := disjInformation_oneThird h
    linarith⟩

/-- The statement of `disjointness_privateCoin_linear`, with `a = 1/144` and `n₀ = 0`. -/
example : ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ c : ℕ,
    HasPrivateCoinProtocol (Examples.disjointness n) (1 / 3) c → a * (n : ℝ) ≤ (c : ℝ) :=
  ⟨1 / 144, by norm_num, 0, fun n _ c h => by
    have := disjInformation_privateCoin_oneThird h
    linarith⟩

/-! ### The hypotheses are satisfiable -/

/-- The public-coin protocol of cost `n + 1` (`disjointness_publicCoin_upper`) satisfies the
hypothesis of `disjInformation_oneThird`. -/
example (n : ℕ) : (n : ℝ) / 144 ≤ n + 1 := by
  have := disjInformation_oneThird (Examples.disjointness_publicCoin_upper n)
  push_cast at this
  exact this

/-- The deterministic protocol is a private-coin protocol with error `0`, so the hypothesis of
`disjInformation_privateCoin` is satisfiable; the bound reads `n / 16 ≤ n + 1`. -/
example (n : ℕ) : (n : ℝ) * (1 - 2 * 0) ^ 2 / 16 ≤ (n + 1 : ℕ) := by
  have h : HasPrivateCoinProtocol (Examples.disjointness n) 0 (n + 1) :=
    ((hasProtocol_detComplexity _).mono (Examples.disjointness_detComplexity_le n)).hasPrivateCoin
      le_rfl
  exact disjInformation_privateCoin (by norm_num) h

/-! ### The information-cost sandwich -/

/-- Every public-coin protocol for bit-vector Disjointness satisfies the hypotheses of
`disj_infoCost_between`. Chaining its two halves gives the bit-vector lower bound. -/
example {n c : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 2) (h : HasPublicCoinProtocol (disjBits n) ε c) :
    (n : ℝ) * (1 - 2 * ε) ^ 2 / 16 ≤ c := by
  obtain ⟨m, μ, π, hdepth, herr⟩ := h
  obtain ⟨hlo, hhi⟩ :=
    disj_infoCost_between hε μ π hdepth fun x y => herr x y (Set.mem_univ _)
  exact hlo.trans hhi

/-- The sandwich applies to the protocol of cost `n + 1`. -/
example (n : ℕ) : HasPublicCoinProtocol (disjBits n) (1 / 3) (n + 1) :=
  disjBits_hasPublicCoinProtocol_of (Examples.disjointness_publicCoin_upper n)

/-- With error `0` the information cost is at least `n / 16`. -/
example {n m c : ℕ} (μ : FinDist (Fin m))
    (π : Fin m → Protocol (Fin n → Bool) (Fin n → Bool) Bool)
    (hdepth : ∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c)
    (herr : ∀ x y, errProb (disjBits n) μ π x y ≤ 0) :
    (n : ℝ) / 16 ≤
      FinDist.condMutualInfo (μ.prod (hardDistInfo n)) (fun ω => (ω.2.2.1, ω.2.2.2))
        (fun ω => fullTranscript π c ω.1 ω.2.2.1 ω.2.2.2) (fun ω => ω.2.1) := by
  have := disj_infoCost_ge (by norm_num) μ π hdepth herr
  simpa using this

/-! ### INDEX -/

/-- At `n = 1024`: two-way, `11` bits suffice; one-way with error `1/3`, more than `68` bits are
needed. -/
example : HasProtocol (index 1024) 11 ∧
    ∀ c : ℕ, HasOneWayPublicCoinProtocol (index 1024) (1 / 3) c → 68 < c := by
  obtain ⟨h2, -, h1⟩ := index_separation 1024
  have hlog : Nat.clog 2 1024 = 10 := by
    rw [show 1024 = 2 ^ 10 by norm_num]
    exact Nat.clog_pow 2 10 one_lt_two
  rw [hlog] at h2
  refine ⟨h2, fun c h => ?_⟩
  have hb := h1 c h
  have hlt : (68 : ℝ) < c := by
    push_cast at hb
    linarith
  exact_mod_cast hlt

/-- The deterministic one-way protocol of cost `n` of `index_separation` is a one-way public-coin
protocol with error `1/3`, so the hypothesis of the lower bound is satisfiable. -/
example (n : ℕ) : (n : ℝ) / 15 ≤ n := by
  obtain ⟨-, ⟨π, hd, hw, hπ⟩, h1⟩ := index_separation n
  refine h1 n ⟨1, pointDist, fun _ => π, fun _ _ => ⟨hd, hw⟩, fun x y hv => ?_⟩
  simp [oneWayErrProb, wrong, hπ x y hv]

end CommunicationComplexityChecks
