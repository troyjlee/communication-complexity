import CommunicationComplexity.Randomized.Basic
import CommunicationComplexity.Probability.Independent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field

/-!
# Newman's theorem

`HasPublicCoinProtocol.hasPrivateCoin_newman`: a public-coin protocol of cost `c` and error `ε`
gives a private-coin protocol of cost `c + ⌈log₂ t⌉` and error `ε + δ`, whenever
`|X| · |Y| < exp(t δ² / 2)` and `ε + δ ≤ 1/2`.

**Proof.** Draw `t` public seeds independently. For a fixed valid input, the number `W` of wrong
runs exceeds `(ε + δ) t` with probability at most `exp(-t δ²/2)` (`tail_le_exp`). This is a
Chernoff bound by exponential moments with base `1 + δ`, using `log(1 + δ) ≥ δ - δ²`. A union
bound over the `|X| |Y|` inputs leaves some supported tuple of seeds that is good for every valid
input. Alice privately picks a uniform index `i < t`, announces it in `⌈log₂ t⌉` bits, and both
run the protocol of the `i`-th fixed seed. Bob's private seed is trivial.

The hypothesis `ε + δ ≤ 1/2` keeps the elementary tail bound valid. Error above `1/2` is useless
anyway. Choosing `t` of order `(log |X| + log |Y|) / δ²` gives the usual
`O(log n + log(1/δ))` overhead for `n`-bit inputs.
-/

namespace CommunicationComplexity

open Protocol Real

variable {X Y : Type*} {P : Problem X Y}

/-- `log (1 + δ) ≥ δ - δ²` for `δ ≥ 0`. -/
theorem sub_sq_le_log_one_add {δ : ℝ} (hδ : 0 ≤ δ) : δ - δ ^ 2 ≤ log (1 + δ) := by
  have h1 : 0 < 1 + δ := by linarith
  refine le_trans ?_ (one_sub_inv_le_log_of_pos h1)
  rw [show 1 - (1 + δ)⁻¹ = δ / (1 + δ) by field_simp; ring, le_div_iff₀ h1]
  nlinarith [pow_nonneg hδ 3]

/-- **Chernoff-type tail bound.** If each of `t` independent draws is bad with probability at
most `ε`, then at least `(ε + δ) t` draws are bad with probability at most `exp(-t δ² / 2)`, for
`ε ≥ 0`, `δ > 0` and `ε + δ ≤ 1/2`. -/
theorem tail_le_exp {n : ℕ} (μ : FinDist (Fin n)) (bad : Fin n → Prop) [DecidablePred bad]
    {ε δ : ℝ} (t : ℕ) (hp : ∑ r, μ.prob r * (if bad r then 1 else 0) ≤ ε) (hε : 0 ≤ ε)
    (hδ : 0 < δ) (hεδ : ε + δ ≤ 1 / 2) :
    ∑ s, (μ.pi t).prob s *
        (if (ε + δ) * t ≤ ((Finset.univ.filter fun i => bad (s i)).card : ℝ) then 1 else 0) ≤
      exp (-(t * δ ^ 2 / 2)) := by
  set L := log (1 + δ) with hL
  have hL0 : 0 ≤ L := log_nonneg (by linarith)
  have hLδ := sub_sq_le_log_one_add hδ.le
  let g : Fin n → ℝ := fun r => if bad r then 1 + δ else 1
  set E0 := exp ((ε + δ) * t * L) with hE0
  have hE0pos : 0 < E0 := exp_pos _
  -- Pointwise: the indicator is at most `∏ g / E0`.
  have hpt : ∀ s : Fin t → Fin n,
      (if (ε + δ) * t ≤ ((Finset.univ.filter fun i => bad (s i)).card : ℝ) then (1 : ℝ) else 0) ≤
        (∏ i, g (s i)) / E0 := by
    intro s
    set W := (Finset.univ.filter fun i => bad (s i)).card
    have hprod : ∏ i, g (s i) = exp (W * L) := by
      simp only [g]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, exp_nat_mul, hL,
        exp_log (by linarith)]
    rw [hprod]
    split_ifs with hW
    · rw [le_div_iff₀ hE0pos, one_mul, hE0]
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_right hW hL0)
    · positivity
  -- One draw: `E g = 1 + δ p ≤ exp(δ ε)`.
  have hg : ∑ r, μ.prob r * g r ≤ exp (δ * ε) := by
    have hgw : ∀ r, g r = 1 + δ * (if bad r then 1 else 0) := fun r => by
      simp only [g]
      split_ifs <;> ring
    have hsum : ∑ r, μ.prob r * g r = 1 + δ * ∑ r, μ.prob r * (if bad r then 1 else 0) := by
      simp only [hgw, mul_add, mul_one, Finset.sum_add_distrib, μ.sum_eq_one, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hsum]
    calc 1 + δ * ∑ r, μ.prob r * (if bad r then 1 else 0) ≤ 1 + δ * ε := by
          have := mul_le_mul_of_nonneg_left hp hδ.le
          linarith
      _ ≤ exp (δ * ε) := by linarith [add_one_le_exp (δ * ε)]
  have hg0 : 0 ≤ ∑ r, μ.prob r * g r :=
    Finset.sum_nonneg fun r _ => mul_nonneg (μ.nonneg r) (by simp only [g]; split_ifs <;> linarith)
  calc ∑ s, (μ.pi t).prob s *
        (if (ε + δ) * t ≤ ((Finset.univ.filter fun i => bad (s i)).card : ℝ) then 1 else 0)
      ≤ ∑ s, (μ.pi t).prob s * ((∏ i, g (s i)) / E0) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) ((μ.pi t).nonneg s)
    _ = (∑ r, μ.prob r * g r) ^ t / E0 := by
        rw [← FinDist.sum_pi_mul_prod, Finset.sum_div]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ exp (δ * ε) ^ t / E0 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hg0 hg t) hE0pos.le
    _ = exp (t * (δ * ε) - (ε + δ) * t * L) := by
        rw [← exp_nat_mul, hE0, exp_sub]
    _ ≤ exp (-(t * δ ^ 2 / 2)) := by
        apply exp_le_exp.2
        have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        have hεδ0 : 0 ≤ (ε + δ) * t := mul_nonneg (by linarith) ht0
        have h1 : (ε + δ) * t * (δ - δ ^ 2) ≤ (ε + δ) * t * L :=
          mul_le_mul_of_nonneg_left hLδ hεδ0
        have h2 : t * (δ * ε) - (ε + δ) * t * (δ - δ ^ 2) = t * δ ^ 2 * (ε + δ - 1) := by ring
        have h3 : t * δ ^ 2 * (ε + δ - 1) ≤ -(t * δ ^ 2 / 2) := by
          have : 0 ≤ t * δ ^ 2 := mul_nonneg ht0 (sq_nonneg δ)
          nlinarith
        linarith

/-- **Newman's theorem.** Public coins can be replaced by private coins at the cost of
`⌈log₂ t⌉` extra bits and `δ` extra error, provided `|X| · |Y| < exp(t δ² / 2)`. -/
theorem HasPublicCoinProtocol.hasPrivateCoin_newman [Fintype X] [Fintype Y] {ε δ : ℝ} {c t : ℕ}
    (h : HasPublicCoinProtocol P ε c) (hε : 0 ≤ ε) (hδ : 0 < δ) (hεδ : ε + δ ≤ 1 / 2)
    (ht : 0 < t) (hcard : (Fintype.card X * Fintype.card Y : ℝ) < exp (t * δ ^ 2 / 2)) :
    HasPrivateCoinProtocol P (ε + δ) (c + Nat.clog 2 t) := by
  classical
  obtain ⟨n, μ, π, hd, herr⟩ := h
  -- Bad tuples for the input `(x, y)`.
  let W : X → Y → (Fin t → Fin n) → ℕ := fun x y s =>
    (Finset.univ.filter fun i => ¬ (π (s i)).run x y = P.value x y).card
  -- Some supported tuple is good for every valid input.
  obtain ⟨s, hs, hgood⟩ : ∃ s : Fin t → Fin n, (μ.pi t).prob s ≠ 0 ∧
      ∀ x y, (x, y) ∈ P.domain → ¬ (ε + δ) * t ≤ (W x y s : ℝ) := by
    by_contra hno
    push Not at hno
    let D : Finset (X × Y) := Finset.univ.filter fun p => p ∈ P.domain
    let ind : X × Y → (Fin t → Fin n) → ℝ := fun p s =>
      if (ε + δ) * t ≤ (W p.1 p.2 s : ℝ) then 1 else 0
    have hcover : ∀ s, (μ.pi t).prob s ≤ (μ.pi t).prob s * ∑ p ∈ D, ind p s := by
      intro s
      by_cases hs0 : (μ.pi t).prob s = 0
      · rw [hs0, zero_mul]
      · obtain ⟨x, y, hv, hbad⟩ := hno s hs0
        have hone : 1 ≤ ∑ p ∈ D, ind p s := by
          have hmem : (x, y) ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
          have : ind (x, y) s = 1 := by simp [ind, hbad]
          rw [← this]
          exact Finset.single_le_sum (f := fun p => ind p s)
            (fun p _ => by simp only [ind]; split_ifs <;> norm_num) hmem
        nlinarith [(μ.pi t).nonneg s]
    have htail : ∀ p ∈ D, ∑ s, (μ.pi t).prob s * ind p s ≤ exp (-(t * δ ^ 2 / 2)) := by
      rintro ⟨x, y⟩ hp
      have hv : (x, y) ∈ P.domain := (Finset.mem_filter.1 hp).2
      have hbad : ∑ r, μ.prob r * (if ¬ (π r).run x y = P.value x y then 1 else 0) ≤ ε := by
        have := herr x y hv
        simpa [errProb, wrong, ite_not] using this
      exact tail_le_exp μ (fun r => ¬ (π r).run x y = P.value x y) t hbad hε hδ hεδ
    have hD : (D.card : ℝ) ≤ Fintype.card X * Fintype.card Y := by
      have := Finset.card_le_univ D
      rw [Fintype.card_prod] at this
      exact_mod_cast this
    have hlt : (Fintype.card X * Fintype.card Y : ℝ) * exp (-(t * δ ^ 2 / 2)) < 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
      exact hcard
    have : (1 : ℝ) < 1 := by
      calc (1 : ℝ) = ∑ s, (μ.pi t).prob s := (μ.pi t).sum_eq_one.symm
        _ ≤ ∑ s, (μ.pi t).prob s * ∑ p ∈ D, ind p s := Finset.sum_le_sum fun s _ => hcover s
        _ = ∑ p ∈ D, ∑ s, (μ.pi t).prob s * ind p s := by
            simp only [Finset.mul_sum]
            exact Finset.sum_comm
        _ ≤ ∑ _p ∈ D, exp (-(t * δ ^ 2 / 2)) := Finset.sum_le_sum htail
        _ = D.card * exp (-(t * δ ^ 2 / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card X * Fintype.card Y : ℝ) * exp (-(t * δ ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right hD (exp_pos _).le
        _ < 1 := hlt
    exact lt_irrefl _ this
  -- Alice announces a private uniform index; both run the protocol of that seed.
  have hsupp : ∀ i, (π (s i)).depth ≤ c := fun i => hd _ (FinDist.pi_prob_ne_zero μ hs i)
  set k := Nat.clog 2 t
  obtain ⟨e⟩ : Nonempty (Fin t ↪ (Fin k → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
      exact Nat.le_pow_clog (by norm_num) t)
  let dec : (Fin k → Bool) → Fin t := fun w => if hw : ∃ i, e i = w then hw.choose else ⟨0, ht⟩
  have hdec : ∀ i, dec (e i) = i := fun i => by
    have hw : ∃ j, e j = e i := ⟨i, rfl⟩
    simp only [dec]
    rw [dite_eq_left hw]
    exact e.injective hw.choose_spec
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let μA : FinDist (Fin t) := FinDist.uniform Finset.univ Finset.univ_nonempty
  let ρ : Protocol (X × Fin t) (Y × Fin 1) Bool :=
    aliceSends k (fun xa => e xa.2) fun w => (π (s (dec w))).comap Prod.fst Prod.fst
  refine ⟨t, 1, μA, pointDist, ρ, ?_, fun x y hv => ?_⟩
  · refine (depth_aliceSends_le k _ _ (d := c) fun w => ?_).trans (by omega)
    rw [depth_comap]
    exact hsupp _
  · have hrun : ∀ i r, ρ.run (x, i) (y, r) = (π (s i)).run x y := fun i r => by
      simp only [ρ, run_aliceSends, run_comap, hdec]
    have hcount : ∑ i : Fin t, wrong P ((π (s i)).run x y) x y = (W x y s : ℝ) := by
      simp only [wrong, W]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht
    have hpriv : privErrProb P μA pointDist ρ x y = (W x y s : ℝ) / t := by
      simp only [privErrProb, hrun, μA, FinDist.uniform_prob, pointDist, Finset.mem_univ,
        ite_true, Finset.card_univ, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, one_smul, Nat.cast_one, inv_one, mul_one]
      rw [← hcount, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [hpriv, div_le_iff₀ htpos]
    have := hgood x y hv
    push Not at this
    linarith
end CommunicationComplexity
