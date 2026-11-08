import CommunicationComplexity.NOF.Cylinder

/-!
# Randomized NOF protocols and the discrepancy methods

`NOF_PLAN.md` §2.1, item 8 (Stage 2 in §4); [LS09] §8.1 and Theorem 8.4 (dual form).

## Public coins

* `HasNOFProtocol.hasNOFPublicCoin`: deterministic protocols are public-coin protocols with any
  error `ε ≥ 0`.
* `HasNOFPublicCoinProtocol.mono` (error and cost), `.of_reduction` (coordinatewise reductions),
  `hasNOFPublicCoinProtocol_compl_iff`, `hasNOFPublicCoinProtocol_relabel_iff`.

## Distributional error and coin fixing

* `nofDistErr P ν π`: the `ν`-average error of a deterministic protocol.
* `HasNOFDistributionalProtocol P ν ε c`: `ν` is supported on valid inputs, and one deterministic
  protocol of cost `c` has `ν`-average error at most `ε`.
* `HasNOFPublicCoinProtocol.hasNOFDistributional`: coin fixing, the easy direction of Yao's
  principle.

## Discrepancy

* `abs_sum_mul_sgn_run_le`: if every cylinder intersection has `ψ`-mass at most `γ`, then a
  protocol `π` has `|∑ₓ ψ(x) sgn(π x)| ≤ 2 ^ π.depth · γ`. Proof: split the sum over the at most
  `2 ^ depth` pieces of `NOFProtocol.exists_cylinder_partition`, on each of which `π` is constant.
  Here `γ ≥ 0` because `univ` is a cylinder intersection.
* `nofGeneralizedDiscrepancy : NofGeneralizedDiscrepancy`: pointwise,
  `ψ(x) sgn(P x) ≤ ψ(x) sgn(π x) + 2 |ψ(x)| [π x ≠ P x]`. Averaging over the seeds (a seed of
  probability `0` contributes `0`; every other seed has depth `≤ c`) and using that `ψ` lives on
  valid inputs, where the error probability is at most `ε`, gives `δ ≤ 2^c γ + 2ε`.
* `nofDiscrepancyMethod : NofDiscrepancyMethod`: the case `ψ = ν · sgn P`, with `δ = 1`,
  `∑ |ψ| = ∑ ν = 1` and `cylMass ψ = cylBias P ν` (`cylBias_eq_cylMass`).
* `HasNOFDistributionalProtocol.one_sub_two_mul_le`: the distributional form of the ordinary
  method.
-/

namespace CommunicationComplexity.NOF

open CommunicationComplexity

universe u u' v v'

/-! ### Public coins -/

section PublicCoin

variable {ι : Type u} {X : ι → Type v} {X' : ι → Type v'} {P : NOFProblem X} {ε ε' : ℝ}
  {c c' : ℕ}

theorem nofWrong_nonneg (P : NOFProblem X) (o : Bool) (x : ∀ i, X i) : 0 ≤ nofWrong P o x := by
  unfold nofWrong
  split_ifs <;> norm_num

theorem nofErrProb_nonneg (P : NOFProblem X) {n : ℕ} (μ : FinDist (Fin n))
    (π : Fin n → NOFProtocol X Bool) (x : ∀ i, X i) : 0 ≤ nofErrProb P μ π x :=
  Finset.sum_nonneg fun r _ => mul_nonneg (μ.nonneg r) (nofWrong_nonneg P _ x)

@[simp] theorem nofWrong_compl (P : NOFProblem X) (o : Bool) (x : ∀ i, X i) :
    nofWrong P.compl (!o) x = nofWrong P o x := by
  unfold nofWrong
  rcases Bool.eq_false_or_eq_true (P.value x) with hv | hv <;> cases o <;> simp [hv]

/-- Deterministic protocols are public-coin protocols with any error `ε ≥ 0`. -/
theorem HasNOFProtocol.hasNOFPublicCoin (h : HasNOFProtocol P c) (hε : 0 ≤ ε) :
    HasNOFPublicCoinProtocol P ε c := by
  obtain ⟨π, hd, hπ⟩ := h
  refine ⟨1, pointDist, fun _ => π, fun _ _ => hd, fun x hx => ?_⟩
  simp [nofErrProb, nofWrong, hπ x hx, hε]

theorem HasNOFPublicCoinProtocol.mono (h : HasNOFPublicCoinProtocol P ε c) (hε : ε ≤ ε')
    (hc : c ≤ c') : HasNOFPublicCoinProtocol P ε' c' := by
  obtain ⟨n, μ, π, hd, herr⟩ := h
  exact ⟨n, μ, π, fun r hr => (hd r hr).trans hc, fun x hx => (herr x hx).trans hε⟩

/-- Public-coin protocols pull back along coordinatewise reductions, seed by seed. -/
theorem HasNOFPublicCoinProtocol.of_reduction {Q : NOFProblem X'} (r : P.Reduction Q)
    (h : HasNOFPublicCoinProtocol Q ε c) : HasNOFPublicCoinProtocol P ε c := by
  obtain ⟨n, μ, π, hd, herr⟩ := h
  refine ⟨n, μ, fun s => r.protocol (π s), fun s hs => by simpa using hd s hs, fun x hx => ?_⟩
  have := herr _ (r.valid x hx)
  simpa [nofErrProb, nofWrong, r.value_eq x hx] using this

theorem HasNOFPublicCoinProtocol.compl (h : HasNOFPublicCoinProtocol P ε c) :
    HasNOFPublicCoinProtocol P.compl ε c := by
  obtain ⟨n, μ, π, hd, herr⟩ := h
  refine ⟨n, μ, fun r => (π r).map (!·), fun r hr => by simpa using hd r hr, fun x hx => ?_⟩
  have heq : nofErrProb P.compl μ (fun r => (π r).map (!·)) x = nofErrProb P μ π x := by
    simp only [nofErrProb, NOFProtocol.run_map, nofWrong_compl]
  rw [heq]
  exact herr x hx

/-- Complementing the answers does not change the public-coin cost at any error. -/
theorem hasNOFPublicCoinProtocol_compl_iff :
    HasNOFPublicCoinProtocol P.compl ε c ↔ HasNOFPublicCoinProtocol P ε c :=
  ⟨fun h => by simpa using h.compl, fun h => h.compl⟩

/-- Relabeling the players does not change the public-coin cost at any error. -/
theorem hasNOFPublicCoinProtocol_relabel_iff {ι' : Type u'} (e : ι' ≃ ι) :
    HasNOFPublicCoinProtocol (P.relabel e) ε c ↔ HasNOFPublicCoinProtocol P ε c := by
  constructor
  · rintro ⟨n, μ, π, hd, herr⟩
    refine ⟨n, μ, fun r => (π r).unrelabel e, fun r hr => by simpa using hd r hr,
      fun x hx => ?_⟩
    have hx' : (Equiv.piCongrLeft X e).symm x ∈ (P.relabel e).domain := by
      simpa [NOFProblem.relabel_domain] using hx
    have h := herr _ hx'
    simpa [nofErrProb, nofWrong, NOFProblem.relabel_value] using h
  · rintro ⟨n, μ, π, hd, herr⟩
    refine ⟨n, μ, fun r => (π r).relabel e, fun r hr => by simpa using hd r hr,
      fun x hx => ?_⟩
    have h := herr _ hx
    simpa [nofErrProb, nofWrong, NOFProblem.relabel_value] using h

end PublicCoin

/-! ### Distributional error and coin fixing -/

section Distributional

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {X : ι → Type v} [∀ i, Fintype (X i)]
  {P : NOFProblem X} {ν : FinDist (∀ i, X i)} {ε ε' : ℝ} {c c' : ℕ}

/-- The `ν`-average error of a deterministic protocol. -/
noncomputable def nofDistErr (P : NOFProblem X) (ν : FinDist (∀ i, X i))
    (π : NOFProtocol X Bool) : ℝ :=
  ∑ x, ν.prob x * nofWrong P (π.run x) x

/-- `ν` is supported on valid inputs of `P`, and `P` has a deterministic protocol of cost at most
`c` with `ν`-average error at most `ε`. -/
def HasNOFDistributionalProtocol (P : NOFProblem X) (ν : FinDist (∀ i, X i)) (ε : ℝ) (c : ℕ) :
    Prop :=
  (∀ x, ν.prob x ≠ 0 → x ∈ P.domain) ∧
    ∃ π : NOFProtocol X Bool, π.depth ≤ c ∧ nofDistErr P ν π ≤ ε

theorem HasNOFDistributionalProtocol.mono (h : HasNOFDistributionalProtocol P ν ε c)
    (hε : ε ≤ ε') (hc : c ≤ c') : HasNOFDistributionalProtocol P ν ε' c' := by
  obtain ⟨hν, π, hd, herr⟩ := h
  exact ⟨hν, π, hd.trans hc, herr.trans hε⟩

/-- **Coin fixing.** A public-coin protocol with worst-case error `ε` gives, for every input
distribution `ν` supported on valid inputs, a deterministic protocol of the same cost with
`ν`-average error at most `ε`: the expected `ν`-error over the seed is at most `ε`, so some
supported seed achieves it. -/
theorem HasNOFPublicCoinProtocol.hasNOFDistributional (h : HasNOFPublicCoinProtocol P ε c)
    (ν : FinDist (∀ i, X i)) (hν : ∀ x, ν.prob x ≠ 0 → x ∈ P.domain) :
    HasNOFDistributionalProtocol P ν ε c := by
  obtain ⟨n, μ, π, hd, herr⟩ := h
  have hswap : ∑ r, μ.prob r * nofDistErr P ν (π r) = ∑ x, ν.prob x * nofErrProb P μ π x := by
    simp only [nofDistErr, nofErrProb, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => by ring
  have havg : ∑ r, μ.prob r * nofDistErr P ν (π r) ≤ ε := by
    rw [hswap]
    calc ∑ x, ν.prob x * nofErrProb P μ π x ≤ ∑ x, ν.prob x * ε :=
          Finset.sum_le_sum fun x _ => by
            by_cases hx : ν.prob x = 0
            · simp [hx]
            · exact mul_le_mul_of_nonneg_left (herr _ (hν x hx)) (ν.nonneg x)
      _ = ε := by rw [← Finset.sum_mul, ν.sum_eq_one, one_mul]
  obtain ⟨r, hr, hle⟩ : ∃ r, μ.prob r ≠ 0 ∧ nofDistErr P ν (π r) ≤ ε := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r₀, hr₀⟩ : ∃ r₀, μ.prob r₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      have := μ.sum_eq_one
      simp [h0] at this
    have hlt : ε < ∑ r, μ.prob r * nofDistErr P ν (π r) := by
      calc ε = ∑ r, μ.prob r * ε := by rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
        _ < ∑ r, μ.prob r * nofDistErr P ν (π r) := by
          refine Finset.sum_lt_sum (fun r _ => ?_) ⟨r₀, Finset.mem_univ _, ?_⟩
          · by_cases hr : μ.prob r = 0
            · simp [hr]
            · exact mul_le_mul_of_nonneg_left (hcon r hr).le (μ.nonneg r)
          · exact mul_lt_mul_of_pos_left (hcon r₀ hr₀)
              (lt_of_le_of_ne (μ.nonneg r₀) (Ne.symm hr₀))
    linarith
  exact ⟨hν, π r, hd r hr, hle⟩

end Distributional

/-! ### Discrepancy -/

section Discrepancy

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {X : ι → Type v} [∀ i, Fintype (X i)]

/-- A mass bound on every cylinder intersection is nonnegative, because `univ` is one. -/
theorem nonneg_of_cylMass_le {ψ : (∀ i, X i) → ℝ} {γ : ℝ}
    (hγ : ∀ C : Set (∀ i, X i), IsCylIntersection C → |cylMass ψ C| ≤ γ) : 0 ≤ γ :=
  (abs_nonneg _).trans (hγ Set.univ isCylIntersection_univ)

/-- **Correlation with a protocol.** If every cylinder intersection has `ψ`-mass at most `γ` in
absolute value, then `|∑ₓ ψ(x) sgn(π x)| ≤ 2 ^ π.depth · γ`. -/
theorem abs_sum_mul_sgn_run_le (π : NOFProtocol X Bool) {ψ : (∀ i, X i) → ℝ} {γ : ℝ}
    (hγ : ∀ C : Set (∀ i, X i), IsCylIntersection C → |cylMass ψ C| ≤ γ) :
    |∑ x, ψ x * sgn (π.run x)| ≤ 2 ^ π.depth * γ := by
  have hγ0 := nonneg_of_cylMass_le hγ
  obtain ⟨r, C, o, hr, hC, hdisj, hcov, ho⟩ := π.exists_cylinder_partition
  have hsplit : ∑ x, ψ x * sgn (π.run x) = ∑ t, sgn (o t) * cylMass ψ (C t) := by
    rw [Model.sum_eq_sum_indicator C hdisj hcov]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [cylMass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ C t
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ho t x hx, mul_comm]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  calc |∑ x, ψ x * sgn (π.run x)| = |∑ t, sgn (o t) * cylMass ψ (C t)| := by rw [hsplit]
    _ ≤ ∑ t, |sgn (o t) * cylMass ψ (C t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Fin r, γ := Finset.sum_le_sum fun t _ => by
        rw [abs_mul, abs_sgn, one_mul]
        exact hγ _ (hC t)
    _ = r * γ := by simp
    _ ≤ 2 ^ π.depth * γ := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hγ0

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] in
/-- Pointwise: changing the output `o` to the correct answer gains at most `2 |a|`. -/
theorem Model.mul_sgn_le (P : NOFProblem X) (a : ℝ) (o : Bool) (x : ∀ i, X i) :
    a * sgn (P.value x) ≤ a * sgn o + 2 * (|a| * nofWrong P o x) := by
  unfold nofWrong
  rcases Bool.eq_false_or_eq_true (P.value x) with hv | hv <;> cases o <;>
    simp [hv, sgn] <;> linarith [neg_abs_le a, le_abs_self a]

/-- **The generalized discrepancy method** ([LS09] Theorem 8.4, dual form). -/
theorem nofGeneralizedDiscrepancy : NofGeneralizedDiscrepancy := by
  intro ι _ _ X _ P ψ δ γ ε c hsupp habs hδ hγ hP
  obtain ⟨n, μ, π, hd, herr⟩ := hP
  have hγ0 := nonneg_of_cylMass_le hγ
  set A := ∑ x, ψ x * sgn (P.value x) with hA
  set W : Fin n → ℝ := fun r => ∑ x, |ψ x| * nofWrong P ((π r).run x) x with hW
  have hseed : ∀ r, μ.prob r * A ≤ μ.prob r * (2 ^ c * γ) + 2 * (μ.prob r * W r) := by
    intro r
    by_cases hr : μ.prob r = 0
    · simp [hr]
    · have hcorr : ∑ x, ψ x * sgn ((π r).run x) ≤ 2 ^ c * γ :=
        (le_abs_self _).trans ((abs_sum_mul_sgn_run_le (π r) hγ).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (hd r hr)) hγ0))
      have hpt : A ≤ ∑ x, ψ x * sgn ((π r).run x) + 2 * W r := by
        rw [hA, hW, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun x _ => Model.mul_sgn_le P (ψ x) _ x
      have hμ := μ.nonneg r
      nlinarith
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hseed r
  rw [← Finset.sum_mul, μ.sum_eq_one, one_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    μ.sum_eq_one, one_mul, ← Finset.mul_sum] at hsum
  have herr' : ∑ r, μ.prob r * W r ≤ ε := by
    calc ∑ r, μ.prob r * W r = ∑ x, |ψ x| * nofErrProb P μ π x := by
          simp only [hW, nofErrProb, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ∑ x, |ψ x| * ε := Finset.sum_le_sum fun x _ => by
          by_cases hx : ψ x = 0
          · simp [hx]
          · exact mul_le_mul_of_nonneg_left (herr x (hsupp x hx)) (abs_nonneg _)
      _ = ε := by rw [← Finset.sum_mul, habs, one_mul]
  linarith

/-- The `ν`-bias of `P` is the mass of the signed weight `ν · sgn P`. -/
theorem cylBias_eq_cylMass (P : NOFProblem X) (ν : FinDist (∀ i, X i)) (C : Set (∀ i, X i)) :
    cylBias P ν C = cylMass (fun x => ν.prob x * sgn (P.value x)) C := by
  rw [cylBias, cylMass]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ C
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]

/-- **The discrepancy method**: the generalized method at `ψ = ν · sgn P` and `δ = 1`. -/
theorem nofDiscrepancyMethod : NofDiscrepancyMethod := by
  intro ι _ _ X _ P ν γ ε c hsupp hγ hP
  have hsq : ∀ b : Bool, sgn b * sgn b = 1 := fun b => by cases b <;> norm_num [sgn]
  refine nofGeneralizedDiscrepancy P (fun x => ν.prob x * sgn (P.value x)) 1 γ ε c
    (fun x hx => hsupp x (left_ne_zero_of_mul hx)) ?_ ?_ (fun C hC => ?_) hP
  · simp only [abs_mul, abs_sgn, mul_one, abs_of_nonneg (ν.nonneg _)]
    exact ν.sum_eq_one
  · simp only [mul_assoc, hsq, mul_one, ν.sum_eq_one, le_refl]
  · rw [← cylBias_eq_cylMass]
    exact hγ C hC

/-- **The discrepancy method, distributional form.** A deterministic protocol of cost `c` with
`ν`-average error at most `ε` gives `1 − 2ε ≤ 2^c γ` when every cylinder intersection has
`ν`-bias at most `γ`. -/
theorem HasNOFDistributionalProtocol.one_sub_two_mul_le {P : NOFProblem X}
    {ν : FinDist (∀ i, X i)} {γ ε : ℝ} {c : ℕ} (h : HasNOFDistributionalProtocol P ν ε c)
    (hγ : CylDiscBound P ν γ) : 1 - 2 * ε ≤ 2 ^ c * γ := by
  obtain ⟨-, π, hd, herr⟩ := h
  have hγ' : ∀ C : Set (∀ i, X i), IsCylIntersection C →
      |cylMass (fun x => ν.prob x * sgn (P.value x)) C| ≤ γ := fun C hC => by
    rw [← cylBias_eq_cylMass]
    exact hγ C hC
  have hγ0 := nonneg_of_cylMass_le hγ'
  have hcorr : ∑ x, ν.prob x * sgn (P.value x) * sgn (π.run x) = 1 - 2 * nofDistErr P ν π := by
    have hpt : ∀ x, ν.prob x * sgn (P.value x) * sgn (π.run x) =
        ν.prob x - 2 * (ν.prob x * nofWrong P (π.run x) x) := fun x => by
      rw [mul_assoc, mul_comm (sgn _), sgn_mul_sgn]
      unfold nofWrong
      ring
    simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ν.sum_eq_one, nofDistErr]
  calc 1 - 2 * ε ≤ 1 - 2 * nofDistErr P ν π := by linarith
    _ = ∑ x, ν.prob x * sgn (P.value x) * sgn (π.run x) := hcorr.symm
    _ ≤ |∑ x, ν.prob x * sgn (P.value x) * sgn (π.run x)| := le_abs_self _
    _ ≤ 2 ^ π.depth * γ := abs_sum_mul_sgn_run_le π hγ'
    _ ≤ 2 ^ c * γ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hd) hγ0

end Discrepancy

end CommunicationComplexity.NOF
