import CommunicationComplexity.Rounds.Interfaces
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Cycles and collision bounds (Zhang, Lemma 7.3, Claim 7.4, Lemmas 7.6 and 7.7)

The single-round inequalities of `BOUNDED_ROUNDS_PLAN.md` (§2 item 4, Stage 2b), as statements
about permutations of `Fin n`, bit vectors and finite distributions. Paper references are to
`docs/nondeterministic.pdf`.

## Counting by cycles

* `card_invariant`: the functions `Fin n → β` that are constant on the cycles of `σ` number
  `|β|^{cyc(σ)}`. `card_fixedVectors` is the case `β = Bool` in the paper's form: `σ w = w` for
  the permutation matrix `σ` (`permAct`).
* `sum_pow_cycleCount`: `∑_{σ ∈ S_n} q^{cyc(σ)} = q (q + 1) ⋯ (q + n − 1)`. Under
  `Perm.decomposeFin`, `decomposeFin.symm (p, e)` has one cycle more than `e` if `p = 0` and as
  many otherwise. This is seen by counting invariant colorings
  (`card_invariant_decomposeFin_zero`, `card_invariant_decomposeFin_succ`), not cycles.
* For `q = n`: `∑_σ n^{cyc(σ)} ≤ n! · 4^n` and `≤ 2^n n^n`. The second bound and Markov's
  inequality give the counting claim of Claim 7.4 (`card_cycleCount_tail_le`).

## Claim 7.4 and Lemma 7.3

The plan splits the expectation at a threshold. Here the power-mean inequality does the work
(`sum_mul_two_pow_le`): for `p = log₂ n ≥ 1`,
`E_Q 2^C ≤ (E_Q 2^{pC})^{1/p} = (E_Q n^C)^{1/p} ≤ (M ∑ n^C)^{1/p}`, and the bound
`∑ n^C ≤ (n! · 4^n)^m` finishes. This gives
* `K = 2` in Claim 7.4 (`cycleMoment_le`, `cycleMomentBound`);
* `K = 4` in Lemma 7.3 (`collisionGain_le`, `collisionGainBound`).

## Identity (14), the step inequality and the final inequality

* `sum_sq_bias_eq`: Identity (14), with `(−1)^x` for `x ∈ ZMod 2` written
  `if x = 0 then 1 else -1`. `law_inv_mul_prob_le`: the law `Q'` of `a⁻¹ b` has
  `max Q' ≤ n! · max Q`.
* `collision_step`: the core of Lemmas 7.6 and 7.9.2, with `K₁ = 6`.
* `bias_final`: the core of Lemmas 7.7 and 7.9.3, with the constant `2`.

`D∞(Q) ≤ d` is written `(n!)² Q(p) ≤ 2^d` for all `p`, and `D₂(P) ≤ φ` is written
`4^n ∑ P² ≤ 2^φ`. Since `d` is arbitrary, larger constants follow by enlarging `d`
(`collision_step_of_le`, `bias_final_of_le`). Logarithms are `Real.logb 2 n` with `2 ≤ n`, so
`log₂ n ≥ 1`. No statement divides by a quantity that may vanish.
-/

namespace CommunicationComplexity.Rounds

open Equiv Finset

variable {n : ℕ}

/-! ### Invariant colorings and fixed bit vectors -/

/-- An invariant function is invariant under every power. -/
theorem apply_pow_apply_eq {β : Type*} {σ : Perm (Fin n)} {w : Fin n → β}
    (hw : ∀ x, w (σ x) = w x) (k : ℕ) (x : Fin n) : w ((σ ^ k) x) = w x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, hw, ih]

/-- Functions invariant under `σ` are the functions on the cycles of `σ`. -/
def invariantEquiv (σ : Perm (Fin n)) (β : Type*) :
    {w : Fin n → β // ∀ x, w (σ x) = w x} ≃ (Quotient (Perm.SameCycle.setoid σ) → β) where
  toFun w := Quotient.lift w.1 fun a b h => by
    obtain ⟨i, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq h
    exact (apply_pow_apply_eq w.2 i a).symm
  invFun g := ⟨fun x => g (Quotient.mk _ x), fun x =>
    congrArg g (Quotient.sound (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl σ x)))⟩
  left_inv _ := rfl
  right_inv g := funext fun q => Quotient.inductionOn q fun _ => rfl

/-- A permutation with `c` cycles has `|β|^c` invariant colorings by `β`. -/
theorem card_invariant (σ : Perm (Fin n)) (β : Type*) :
    Nat.card {w : Fin n → β // ∀ x, w (σ x) = w x} = Nat.card β ^ cycleCount σ := by
  rw [Nat.card_congr (invariantEquiv σ β), Nat.card_fun]
  rfl

/-- `a' w = a w` for permutation matrices iff `w` is invariant under `a⁻¹ a'`. -/
theorem permAct_eq_permAct_iff (a a' : Perm (Fin n)) (w : Fin n → Bool) :
    permAct a' w = permAct a w ↔ ∀ x, w ((a⁻¹ * a') x) = w x := by
  constructor
  · intro h x
    have := congrFun h (a' x)
    simp only [permAct, Perm.coe_inv, symm_apply_apply] at this
    rw [Perm.mul_apply, Perm.coe_inv, ← this]
  · intro h
    funext j
    have := h (a'⁻¹ j)
    simp only [Perm.mul_apply, Perm.coe_inv, apply_symm_apply] at this
    simp only [permAct, ← this, Perm.coe_inv]

/-- Exactly `2^{cyc(a⁻¹ a')}` bit vectors `w` satisfy `a' w = a w` (proof of Lemma 7.3). -/
theorem card_permAct_eq (a a' : Perm (Fin n)) :
    (univ.filter fun w : Fin n → Bool => permAct a' w = permAct a w).card =
      2 ^ cycleCount (a⁻¹ * a') := by
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card,
    Nat.card_congr (Equiv.subtypeEquivRight (permAct_eq_permAct_iff a a')), card_invariant,
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- **Fixed bit vectors** (proof of Lemma 7.3). A permutation `σ` fixes exactly
`2^{cyc(σ)}` bit vectors: those constant on the cycles of `σ`. -/
theorem card_fixedVectors (σ : Perm (Fin n)) :
    (univ.filter fun w : Fin n → Bool => permAct σ w = w).card = 2 ^ cycleCount σ := by
  have h : ∀ w : Fin n → Bool, permAct σ w = w ↔ permAct σ w = permAct 1 w := fun w => by
    have : permAct 1 w = w := by funext j; simp [permAct]
    rw [this]
  rw [filter_congr fun w _ => h w, card_permAct_eq, inv_one, one_mul]

/-! ### Counting permutations by cycles -/

/-- `w` is invariant under `decomposeFin.symm (p, e) = swap 0 p ∘ (e on the successors)` iff
`w p = w 0` and the tail of `w` is invariant under `e`. -/
theorem invariant_decomposeFin_iff {β : Type*} (p : Fin (n + 1)) (e : Perm (Fin n))
    (w : Fin (n + 1) → β) :
    (∀ x, w (Perm.decomposeFin.symm (p, e) x) = w x) ↔
      w p = w 0 ∧ ∀ y, w (e y).succ = w y.succ := by
  have hswap : w p = w 0 → ∀ z, w (swap 0 p z) = w z := by
    intro h z
    rw [swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, h]
    · rw [h2, h]
    · rfl
  constructor
  · intro h
    have h0 : w p = w 0 := by simpa using h 0
    refine ⟨h0, fun y => ?_⟩
    have := h y.succ
    rwa [Perm.decomposeFin_symm_apply_succ, hswap h0] at this
  · rintro ⟨h0, h⟩ x
    refine Fin.cases ?_ (fun y => ?_) x
    · simpa using h0
    · rw [Perm.decomposeFin_symm_apply_succ, hswap h0]
      exact h y

/-- For `p = 0`, the new point `0` is a fixed point: one more free color. -/
theorem card_invariant_decomposeFin_zero (β : Type*) (e : Perm (Fin n)) :
    Nat.card {w : Fin (n + 1) → β // ∀ x, w (Perm.decomposeFin.symm (0, e) x) = w x} =
      Nat.card β * Nat.card {v : Fin n → β // ∀ x, v (e x) = v x} := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun w => (w.1 0, ⟨Fin.tail w.1, ((invariant_decomposeFin_iff 0 e w.1).1 w.2).2⟩)
      invFun := fun q => ⟨Fin.cons q.1 q.2.1,
        (invariant_decomposeFin_iff 0 e _).2 ⟨rfl, fun y => by simpa using q.2.2 y⟩⟩
      left_inv := fun w => Subtype.ext (Fin.cons_self_tail w.1)
      right_inv := fun q => Prod.ext (by simp) (Subtype.ext (by simp)) }

/-- For `p ≠ 0`, the point `0` joins the cycle of `p`: the color of `0` is forced. -/
theorem card_invariant_decomposeFin_succ (β : Type*) (p : Fin n) (e : Perm (Fin n)) :
    Nat.card {w : Fin (n + 1) → β // ∀ x, w (Perm.decomposeFin.symm (p.succ, e) x) = w x} =
      Nat.card {v : Fin n → β // ∀ x, v (e x) = v x} := by
  refine Nat.card_congr
    { toFun := fun w => ⟨Fin.tail w.1, ((invariant_decomposeFin_iff p.succ e w.1).1 w.2).2⟩
      invFun := fun v => ⟨Fin.cons (v.1 p) v.1,
        (invariant_decomposeFin_iff p.succ e _).2 ⟨by simp, fun y => by simpa using v.2 y⟩⟩
      left_inv := fun w => Subtype.ext (funext fun x => ?_)
      right_inv := fun v => Subtype.ext (by simp) }
  refine Fin.cases ?_ (fun y => ?_) x
  · simpa [Fin.tail] using ((invariant_decomposeFin_iff p.succ e w.1).1 w.2).1
  · simp [Fin.tail]

/-- The recursion `∑_{τ ∈ S_{n+1}} |β|^{cyc(τ)} = (|β| + n) ∑_{e ∈ S_n} |β|^{cyc(e)}`, in terms
of invariant colorings. -/
theorem sum_card_invariant_succ (β : Type*) [Fintype β] :
    ∑ τ : Perm (Fin (n + 1)), Nat.card {w : Fin (n + 1) → β // ∀ x, w (τ x) = w x} =
      (Fintype.card β + n) *
        ∑ e : Perm (Fin n), Nat.card {v : Fin n → β // ∀ x, v (e x) = v x} := by
  rw [← Equiv.sum_comp Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp only [card_invariant_decomposeFin_zero, card_invariant_decomposeFin_succ, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum, Nat.card_eq_fintype_card]
  ring

/-- The number of pairs `(σ, w)` with `w : Fin n → β` invariant under `σ ∈ S_n`. -/
theorem sum_card_invariant (β : Type*) [Fintype β] (n : ℕ) :
    ∑ σ : Perm (Fin n), Nat.card {w : Fin n → β // ∀ x, w (σ x) = w x} =
      ∏ k ∈ range n, (Fintype.card β + k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_card_invariant_succ, ih, prod_range_succ, mul_comm]

/-- **Counting permutations by cycles.** `∑_{σ ∈ S_n} q^{cyc(σ)} = q (q + 1) ⋯ (q + n − 1)`. -/
theorem sum_pow_cycleCount (q n : ℕ) :
    ∑ σ : Perm (Fin n), q ^ cycleCount σ = ∏ k ∈ range n, (q + k) := by
  have h := sum_card_invariant (Fin q) n
  simp only [card_invariant] at h
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using h

/-- `n (n + 1) ⋯ (2n − 1) ≤ n! · 4^n`, since `(n + 1) ⋯ (2n) = n! · C(2n, n)`. -/
theorem prod_range_add_self_le (n : ℕ) : ∏ k ∈ range n, (n + k) ≤ n.factorial * 4 ^ n := by
  have h2n : (2 * n).factorial = n.factorial * ∏ k ∈ range n, (n + k + 1) := by
    rw [two_mul, ← prod_range_add_one_eq_factorial, prod_range_add,
      prod_range_add_one_eq_factorial]
  have hch := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega, h2n] at hch
  have hprod : ∏ k ∈ range n, (n + k + 1) = (2 * n).choose n * n.factorial := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n)
    rw [← hch]
    ring
  calc ∏ k ∈ range n, (n + k) ≤ ∏ k ∈ range n, (n + k + 1) :=
        prod_le_prod fun _ _ => Nat.le_succ _
    _ = (2 * n).choose n * n.factorial := hprod
    _ ≤ 4 ^ n * n.factorial := by
        gcongr
        calc (2 * n).choose n ≤ 2 ^ (2 * n) := Nat.choose_le_two_pow _ _
          _ = 4 ^ n := by rw [pow_mul]; norm_num
    _ = n.factorial * 4 ^ n := mul_comm _ _

/-- `∑_{σ ∈ S_n} n^{cyc(σ)} ≤ n! · 4^n`, the case `q = n` of `sum_pow_cycleCount`. -/
theorem sum_pow_cycleCount_self_le (n : ℕ) :
    ∑ σ : Perm (Fin n), n ^ cycleCount σ ≤ n.factorial * 4 ^ n := by
  rw [sum_pow_cycleCount]
  exact prod_range_add_self_le n

/-- `∑_{σ ∈ S_n} n^{cyc(σ)} ≤ 2^n · n^n`: each factor `n + k` is at most `2n`. -/
theorem sum_pow_cycleCount_self_le_two_pow (n : ℕ) :
    ∑ σ : Perm (Fin n), n ^ cycleCount σ ≤ 2 ^ n * n ^ n := by
  rw [sum_pow_cycleCount, ← mul_pow]
  calc ∏ k ∈ range n, (n + k) ≤ (2 * n) ^ (range n).card :=
        prod_le_pow_card _ _ _ fun k hk => by rw [mem_range] at hk; omega
    _ = (2 * n) ^ n := by rw [card_range]

/-- `#{σ ∈ S_n : cyc(σ) = s} · n^s ≤ 2^n n^n`, the plan's form of counting by cycles. -/
theorem card_cycleCount_eq_mul_pow_le (n s : ℕ) :
    (univ.filter fun σ : Perm (Fin n) => cycleCount σ = s).card * n ^ s ≤ 2 ^ n * n ^ n :=
  calc (univ.filter fun σ : Perm (Fin n) => cycleCount σ = s).card * n ^ s
      = ∑ σ ∈ univ.filter fun σ : Perm (Fin n) => cycleCount σ = s, n ^ cycleCount σ := by
        rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2], sum_const, smul_eq_mul]
    _ ≤ ∑ σ : Perm (Fin n), n ^ cycleCount σ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
    _ ≤ 2 ^ n * n ^ n := sum_pow_cycleCount_self_le_two_pow n

/-- Left translation does not change the sum over `S_n`. -/
theorem sum_pow_cycleCount_mul_left {R : Type*} [CommSemiring R] (x : R) (a : Perm (Fin n)) :
    ∑ b : Perm (Fin n), x ^ cycleCount (a⁻¹ * b) = ∑ ρ : Perm (Fin n), x ^ cycleCount ρ :=
  Equiv.sum_comp (Equiv.mulLeft a⁻¹) fun ρ => x ^ cycleCount ρ

/-- The sum over `m`-tuples factors: `∑_τ x^{∑ᵢ cyc(σᵢ⁻¹ τᵢ)} = (∑_ρ x^{cyc(ρ)})^m`. -/
theorem sum_pow_sum_cycleCount {R : Type*} [CommSemiring R] (x : R) {m : ℕ}
    (σ : Fin m → Perm (Fin n)) :
    ∑ τ : Fin m → Perm (Fin n), x ^ (∑ i, cycleCount ((σ i)⁻¹ * τ i)) =
      (∑ ρ : Perm (Fin n), x ^ cycleCount ρ) ^ m := by
  simp_rw [← prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun i ρ => x ^ cycleCount ((σ i)⁻¹ * ρ))]
  rw [prod_congr rfl fun i _ => sum_pow_cycleCount_mul_left x (σ i)]
  simp

/-- **The counting claim in Claim 7.4.** At most `2^{mn} n^{mn − t}` tuples
`τ ∈ (S_n)^m` have `∑ᵢ cyc(τᵢ) > t`. The proof is Markov's inequality for `n^{∑ᵢ cyc(τᵢ)}`
together with `sum_pow_cycleCount_self_le_two_pow`; the paper encodes permutations by their
cycle minima instead. -/
theorem card_cycleCount_tail_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (t : ℝ) :
    ((univ.filter fun τ : Fin m → Perm (Fin n) => t < ∑ i, (cycleCount (τ i) : ℝ)).card : ℝ) ≤
      2 ^ (m * n) * (n : ℝ) ^ ((m * n : ℝ) - t) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum : ∑ τ : Fin m → Perm (Fin n), (n : ℝ) ^ (∑ i, cycleCount (τ i)) ≤
      ((2 : ℝ) ^ n * (n : ℝ) ^ n) ^ m := by
    have := sum_pow_sum_cycleCount (n : ℝ) (fun _ : Fin m => (1 : Perm (Fin n)))
    simp only [inv_one, one_mul] at this
    rw [this]
    gcongr
    exact_mod_cast sum_pow_cycleCount_self_le_two_pow n
  calc ((univ.filter fun τ : Fin m → Perm (Fin n) =>
          t < ∑ i, (cycleCount (τ i) : ℝ)).card : ℝ)
      = ∑ _τ ∈ univ.filter fun τ : Fin m → Perm (Fin n) =>
          t < ∑ i, (cycleCount (τ i) : ℝ), (1 : ℝ) := by simp
    _ ≤ ∑ τ ∈ univ.filter fun τ : Fin m → Perm (Fin n) =>
          t < ∑ i, (cycleCount (τ i) : ℝ),
          (n : ℝ) ^ (((∑ i, cycleCount (τ i) : ℕ) : ℝ) - t) := by
        refine sum_le_sum fun τ hτ => Real.one_le_rpow hn1 ?_
        rw [mem_filter] at hτ
        push_cast
        linarith [hτ.2]
    _ ≤ ∑ τ : Fin m → Perm (Fin n), (n : ℝ) ^ (((∑ i, cycleCount (τ i) : ℕ) : ℝ) - t) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = (∑ τ : Fin m → Perm (Fin n), (n : ℝ) ^ (∑ i, cycleCount (τ i))) * (n : ℝ) ^ (-t) := by
        rw [sum_mul]
        refine sum_congr rfl fun τ _ => ?_
        rw [sub_eq_add_neg, Real.rpow_add hn', Real.rpow_natCast]
    _ ≤ ((2 : ℝ) ^ n * (n : ℝ) ^ n) ^ m * (n : ℝ) ^ (-t) := by gcongr
    _ = 2 ^ (m * n) * (n : ℝ) ^ ((m * n : ℝ) - t) := by
        rw [sub_eq_add_neg, Real.rpow_add hn', mul_pow, ← pow_mul, ← pow_mul,
          show ((m * n : ℝ)) = ((m * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        ring

/-! ### Claim 7.4 -/

/-- `log₂ n ≥ 1` for `n ≥ 2`. -/
theorem one_le_logb_two {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.logb 2 n :=
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
    _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le one_lt_two two_pos (by exact_mod_cast hn)

/-- **The moment step of Claim 7.4**, by the power-mean inequality with exponent
`p = log₂ n ≥ 1`: `E_Q 2^C ≤ (E_Q n^C)^{1/p} ≤ (M · ∑ n^C)^{1/p}`, since `2^{pC} = n^C`. -/
theorem sum_mul_two_pow_le {Ω : Type*} [Fintype Ω] (hn : 2 ≤ n) (Q : FinDist Ω) (C : Ω → ℕ)
    {M S : ℝ} (hQ : ∀ ω, Q.prob ω ≤ M) (hS : ∑ ω, (n : ℝ) ^ C ω ≤ S) :
    ∑ ω, Q.prob ω * (2 : ℝ) ^ C ω ≤ (M * S) ^ (1 / Real.logb 2 n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := one_le_logb_two hn
  have hM : 0 ≤ M := by
    by_contra hM
    rw [not_le] at hM
    have h1 : ∑ ω, Q.prob ω ≤ ∑ _ω : Ω, M := sum_le_sum fun ω _ => hQ ω
    rw [Q.sum_eq_one, sum_const, card_univ, nsmul_eq_mul] at h1
    nlinarith [(Nat.cast_nonneg (Fintype.card Ω) : (0 : ℝ) ≤ _)]
  have hpow : ∀ ω, ((2 : ℝ) ^ C ω) ^ Real.logb 2 n = (n : ℝ) ^ C ω := by
    intro ω
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm, Real.rpow_mul two_pos.le,
      Real.rpow_logb two_pos (by norm_num) (by linarith), Real.rpow_natCast]
  calc ∑ ω, Q.prob ω * (2 : ℝ) ^ C ω
      ≤ (∑ ω, Q.prob ω * ((2 : ℝ) ^ C ω) ^ Real.logb 2 n) ^ (1 / Real.logb 2 n) :=
        Real.arith_mean_le_rpow_mean univ Q.prob _ (fun ω _ => Q.nonneg ω) Q.sum_eq_one
          (fun ω _ => by positivity) hp
    _ ≤ (M * S) ^ (1 / Real.logb 2 n) := by
        refine Real.rpow_le_rpow (sum_nonneg fun ω _ => mul_nonneg (Q.nonneg ω) (by positivity))
          ?_ (div_nonneg zero_le_one (by linarith))
        simp only [hpow]
        calc ∑ ω, Q.prob ω * (n : ℝ) ^ C ω ≤ ∑ ω, M * (n : ℝ) ^ C ω :=
              sum_le_sum fun ω _ => mul_le_mul_of_nonneg_right (hQ ω) (by positivity)
          _ = M * ∑ ω, (n : ℝ) ^ C ω := (mul_sum _ _ _).symm
          _ ≤ M * S := mul_le_mul_of_nonneg_left hS hM

/-- **Claim 7.4** with the explicit constant `K = 2`:
`E_{τ ∼ Q} 2^{∑ᵢ cyc(σᵢ⁻¹ τᵢ)} ≤ ((n!)^m M 2^{2mn})^{1 / log₂ n}` when every probability of
`Q` is at most `M`. -/
theorem cycleMoment_le {m : ℕ} (hn : 2 ≤ n) (σ : Fin m → Perm (Fin n))
    (Q : FinDist (Fin m → Perm (Fin n))) (M : ℝ) (hQ : ∀ τ, Q.prob τ ≤ M) :
    ∑ τ, Q.prob τ * (2 : ℝ) ^ (∑ i, cycleCount ((σ i)⁻¹ * τ i)) ≤
      ((n.factorial : ℝ) ^ m * M * (2 : ℝ) ^ ((2 : ℝ) * m * n)) ^ (1 / Real.logb 2 n) := by
  have hS : ∑ τ : Fin m → Perm (Fin n), (n : ℝ) ^ (∑ i, cycleCount ((σ i)⁻¹ * τ i)) ≤
      ((n.factorial : ℝ) * 4 ^ n) ^ m := by
    rw [sum_pow_sum_cycleCount]
    gcongr
    exact_mod_cast sum_pow_cycleCount_self_le n
  refine (sum_mul_two_pow_le hn Q _ hQ hS).trans (le_of_eq ?_)
  congr 1
  rw [show (2 : ℝ) * m * n = ((2 * m * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    mul_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
  ring_nf

/-- **Claim 7.4** (`CycleMomentBound`), with `K = 2`. -/
theorem cycleMomentBound : CycleMomentBound :=
  ⟨2, fun _ _ hn σ Q M hQ => cycleMoment_le hn σ Q M hQ⟩

/-! ### Lemma 7.3 -/

/-- Reordering four finite sums. -/
theorem sum_comm₄ {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := sum_congr rfl fun _ _ => sum_comm

/-- The collision probability of a law: `∑_a P(X = a)² = E_ω P(X = X(ω))`. -/
theorem sum_law_prob_sq {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] (μ : FinDist Ω)
    (X : Ω → α) :
    ∑ a, (μ.law X).prob a ^ 2 = ∑ ω, μ.prob ω * ∑ ω', if X ω' = X ω then μ.prob ω' else 0 := by
  simp only [sq]
  exact FinDist.sum_law_mul μ X (μ.law X).prob

/-- `card_permAct_eq` as a real sum of indicators. -/
theorem sum_ite_permAct_eq (a a' : Perm (Fin n)) :
    ∑ w : Fin n → Bool, (if permAct a' w = permAct a w then (1 : ℝ) else 0) =
      2 ^ cycleCount (a⁻¹ * a') := by
  rw [sum_boole, card_permAct_eq]
  push_cast
  rfl

/-- `#{(w, z) : (a' w, b' z) = (a w, b z)} = 2^{cyc(a⁻¹ a') + cyc(b⁻¹ b')}` (proof of
Lemma 7.3), weighted by `c`. -/
theorem sum_sum_ite_pair_eq (p p' : Perm (Fin n) × Perm (Fin n)) (c : ℝ) :
    ∑ w : Fin n → Bool, ∑ z : Fin n → Bool,
        (if (permAct p'.1 w, permAct p'.2 z) = (permAct p.1 w, permAct p.2 z) then c else 0) =
      c * 2 ^ (cycleCount (p.1⁻¹ * p'.1) + cycleCount (p.2⁻¹ * p'.2)) := by
  rw [pow_add, ← sum_ite_permAct_eq, ← sum_ite_permAct_eq, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases h1 : permAct p'.1 w = permAct p.1 w <;> by_cases h2 : permAct p'.2 z = permAct p.2 z <;>
    simp [h1, h2]

/-- **Lemma 7.3** with the explicit constant `K = 4`:
`E_{w,z} 2^{D₂(Q^{(w,z)})} = ∑_{w,z} ∑_u Q^{(w,z)}(u)² ≤ ((n!)² M 2^{4n})^{1 / log₂ n}`. By the
paper's expansion the left side is `E_{(a,b),(a',b') ∼ Q} 2^{cyc(a⁻¹a') + cyc(b⁻¹b')}`
(`card_permAct_eq`), and Claim 7.4 with `m = 2` bounds the inner expectation. -/
theorem collisionGain_le (hn : 2 ≤ n) (Q : FinDist (Perm (Fin n) × Perm (Fin n))) (M : ℝ)
    (hQ : ∀ p, Q.prob p ≤ M) :
    ∑ w : Fin n → Bool, ∑ z : Fin n → Bool,
        ∑ u, ((Q.law fun p => (permAct p.1 w, permAct p.2 z)).prob u) ^ 2 ≤
      ((n.factorial : ℝ) ^ 2 * M * (2 : ℝ) ^ ((4 : ℝ) * n)) ^ (1 / Real.logb 2 n) := by
  set B := ((n.factorial : ℝ) ^ 2 * M * (2 : ℝ) ^ ((4 : ℝ) * n)) ^ (1 / Real.logb 2 n) with hB
  have key : ∀ p : Perm (Fin n) × Perm (Fin n), ∑ p', Q.prob p' *
      (2 : ℝ) ^ (cycleCount (p.1⁻¹ * p'.1) + cycleCount (p.2⁻¹ * p'.2)) ≤ B := by
    intro p
    have hS : ∑ p' : Perm (Fin n) × Perm (Fin n),
        (n : ℝ) ^ (cycleCount (p.1⁻¹ * p'.1) + cycleCount (p.2⁻¹ * p'.2)) ≤
          ((n.factorial : ℝ) * 4 ^ n) ^ 2 := by
      simp only [pow_add, Fintype.sum_prod_type, ← mul_sum, ← sum_mul,
        sum_pow_cycleCount_mul_left]
      rw [← sq]
      gcongr
      exact_mod_cast sum_pow_cycleCount_self_le n
    refine (sum_mul_two_pow_le hn Q _ hQ hS).trans (le_of_eq ?_)
    rw [hB]
    congr 1
    rw [show (4 : ℝ) * n = ((4 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      mul_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    ring_nf
  calc ∑ w : Fin n → Bool, ∑ z : Fin n → Bool,
        ∑ u, ((Q.law fun p => (permAct p.1 w, permAct p.2 z)).prob u) ^ 2
      = ∑ p, Q.prob p * ∑ p', Q.prob p' *
          (2 : ℝ) ^ (cycleCount (p.1⁻¹ * p'.1) + cycleCount (p.2⁻¹ * p'.2)) := by
        simp only [sum_law_prob_sq, mul_sum, ← sum_sum_ite_pair_eq]
        rw [sum_comm₄]
    _ ≤ ∑ p, Q.prob p * B := sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (key p) (Q.nonneg p)
    _ = B := by rw [← sum_mul, Q.sum_eq_one, one_mul]

/-- **Lemma 7.3** (`CollisionGainBound`), with `K = 4`. -/
theorem collisionGainBound : CollisionGainBound :=
  ⟨4, fun _ hn Q M hQ => collisionGain_le hn Q M hQ⟩

/-! ### Identity (14) -/

/-- `(−1)^{x + y} = (−1)^x (−1)^y` on `ZMod 2`. -/
theorem zmodSign_add (x y : ZMod 2) :
    (if x + y = 0 then (1 : ℝ) else -1) =
      (if x = 0 then (1 : ℝ) else -1) * (if y = 0 then (1 : ℝ) else -1) := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> simp [h11, h10]

/-- `(−1)^{∑ xⱼ} = ∏ (−1)^{xⱼ}` on `ZMod 2`. -/
theorem zmodSign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (if ∑ j ∈ s, f j = 0 then (1 : ℝ) else -1) = ∏ j ∈ s, (if f j = 0 then (1 : ℝ) else -1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj, zmodSign_add, ih]

/-- `(−1)^{⟨u, v⟩}` as a product over coordinates. -/
theorem zmodSign_dot (u v : Fin n → Bool) :
    (if Examples.dot u v = 0 then (1 : ℝ) else -1) =
      ∏ j, (if (u j && v j) = true then (-1 : ℝ) else 1) := by
  rw [Examples.dot, zmodSign_sum]
  refine prod_congr rfl fun j _ => ?_
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  by_cases h : (u j && v j) = true <;> simp [Examples.dotTerm, h, h10]

/-- **Orthogonality of characters:** `∑_w (−1)^{⟨w, u⟩ + ⟨w, v⟩} = 2^n [u = v]`. -/
theorem sum_sign_dot_mul_sign_dot (u v : Fin n → Bool) :
    ∑ w : Fin n → Bool, (if Examples.dot w u = 0 then (1 : ℝ) else -1) *
        (if Examples.dot w v = 0 then (1 : ℝ) else -1) =
      if u = v then 2 ^ n else 0 := by
  simp only [zmodSign_dot, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j b => (if (b && u j) = true then (-1 : ℝ) else 1) *
    (if (b && v j) = true then (-1 : ℝ) else 1))]
  have h : ∀ j, ∑ b : Bool, (if (b && u j) = true then (-1 : ℝ) else 1) *
      (if (b && v j) = true then (-1 : ℝ) else 1) = if u j = v j then 2 else 0 := by
    intro j
    cases u j <;> cases v j <;> norm_num
  simp only [h, prod_ite_zero, mem_univ, true_implies, prod_const, card_univ, Fintype.card_fin]
  simp only [funext_iff]

/-- Permutations move from one side of the inner product to the other:
`⟨a w, b z⟩ = ⟨w, a⁻¹ b z⟩`. -/
theorem dot_permAct (a b : Perm (Fin n)) (w z : Fin n → Bool) :
    Examples.dot (permAct a w) (permAct b z) = Examples.dot w (permAct (a⁻¹ * b) z) := by
  rw [Examples.dot, ← Equiv.sum_comp a]
  simp [Examples.dot, Examples.dotTerm, permAct, mul_inv_rev]

/-- **Identity (14)** (proof of Lemma 7.7). For `Q` on pairs of permutations and `Q'` the law of
`a⁻¹ b`:
`∑_{w,z} (E_{(a,b) ∼ Q} (−1)^{⟨a w, b z⟩})² = 2^n E_{c,c' ∼ Q'} 2^{cyc(c⁻¹ c')}`.
Here `(−1)^x` for `x ∈ ZMod 2` is written `if x = 0 then 1 else -1`. -/
theorem sum_sq_bias_eq (Q : FinDist (Perm (Fin n) × Perm (Fin n))) :
    ∑ w : Fin n → Bool, ∑ z : Fin n → Bool,
        (∑ p, Q.prob p *
          (if Examples.dot (permAct p.1 w) (permAct p.2 z) = 0 then (1 : ℝ) else -1)) ^ 2 =
      2 ^ n * ∑ c, ∑ c', (Q.law fun p => p.1⁻¹ * p.2).prob c *
        (Q.law fun p => p.1⁻¹ * p.2).prob c' * 2 ^ cycleCount (c⁻¹ * c') := by
  have hpair : ∀ p p' : Perm (Fin n) × Perm (Fin n), ∑ w : Fin n → Bool, ∑ z : Fin n → Bool,
      (if Examples.dot (permAct p.1 w) (permAct p.2 z) = 0 then (1 : ℝ) else -1) *
        (if Examples.dot (permAct p'.1 w) (permAct p'.2 z) = 0 then (1 : ℝ) else -1) =
      2 ^ n * 2 ^ cycleCount ((p.1⁻¹ * p.2)⁻¹ * (p'.1⁻¹ * p'.2)) := by
    intro p p'
    simp only [dot_permAct]
    rw [sum_comm]
    simp only [sum_sign_dot_mul_sign_dot]
    rw [← sum_ite_permAct_eq, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : permAct (p.1⁻¹ * p.2) z = permAct (p'.1⁻¹ * p'.2) z
    · simp [h]
    · simp [h, Ne.symm h]
  have hsq : ∀ (w z : Fin n → Bool), (∑ p, Q.prob p *
      (if Examples.dot (permAct p.1 w) (permAct p.2 z) = 0 then (1 : ℝ) else -1)) ^ 2 =
      ∑ p, ∑ p', Q.prob p * Q.prob p' *
        ((if Examples.dot (permAct p.1 w) (permAct p.2 z) = 0 then (1 : ℝ) else -1) *
          (if Examples.dot (permAct p'.1 w) (permAct p'.2 z) = 0 then (1 : ℝ) else -1)) := by
    intro w z
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun p' _ => ?_
    ring
  simp only [hsq]
  rw [sum_comm₄]
  simp only [← mul_sum, hpair]
  simp only [mul_assoc, ← mul_sum]
  rw [FinDist.sum_law_mul Q (fun p => p.1⁻¹ * p.2)
    (fun c => ∑ c', (Q.law fun p => p.1⁻¹ * p.2).prob c' * 2 ^ cycleCount (c⁻¹ * c'))]
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [FinDist.sum_law_mul Q (fun p => p.1⁻¹ * p.2)
    (fun c' => (2 : ℝ) ^ cycleCount ((p.1⁻¹ * p.2)⁻¹ * c')), mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun p' _ => ?_
  ring

/-- The law of `a⁻¹ b` has probabilities at most `n! · M`: the paper's `D∞(Q') ≤ D∞(Q)`. -/
theorem law_inv_mul_prob_le (Q : FinDist (Perm (Fin n) × Perm (Fin n))) {M : ℝ}
    (hQ : ∀ p, Q.prob p ≤ M) (c : Perm (Fin n)) :
    (Q.law fun p => p.1⁻¹ * p.2).prob c ≤ n.factorial * M := by
  rw [FinDist.law_prob, Fintype.sum_prod_type]
  have h : ∀ a : Perm (Fin n),
      ∑ b, (if a⁻¹ * b = c then Q.prob (a, b) else 0) = Q.prob (a, a * c) := by
    intro a
    rw [sum_eq_single (a * c)]
    · simp
    · intro b _ hb
      rw [ite_eq_right_iff]
      rintro rfl
      exact absurd (by simp) hb
    · simp
  simp only [h]
  calc ∑ a, Q.prob (a, a * c) ≤ ∑ _a : Perm (Fin n), M := sum_le_sum fun a _ => hQ _
    _ = n.factorial * M := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-! ### The step and final inequalities -/

/-- `(2^x)² = 2^{2x}`. -/
theorem two_rpow_sq (x : ℝ) : ((2 : ℝ) ^ x) ^ 2 = (2 : ℝ) ^ (2 * x) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  norm_num [mul_comm]

/-- `(2^a)^{1/L} = 2^{a/L}`. -/
theorem two_rpow_rpow_one_div (a L : ℝ) : ((2 : ℝ) ^ a) ^ (1 / L) = (2 : ℝ) ^ (a / L) := by
  rw [← Real.rpow_mul two_pos.le, mul_one_div]

/-- **Claim 7.4 with `m = 1`**, for the law `Q'` of Identity (14):
`E_{c' ∼ Q'} 2^{cyc(c⁻¹ c')} ≤ (n! M 2^{2n})^{1 / log₂ n}`. -/
theorem cycleMoment_one_le (hn : 2 ≤ n) (Q : FinDist (Perm (Fin n))) {M : ℝ}
    (hQ : ∀ c, Q.prob c ≤ M) (c : Perm (Fin n)) :
    ∑ c', Q.prob c' * (2 : ℝ) ^ cycleCount (c⁻¹ * c') ≤
      ((n.factorial : ℝ) * M * (2 : ℝ) ^ ((2 : ℝ) * n)) ^ (1 / Real.logb 2 n) := by
  have hS : ∑ c', (n : ℝ) ^ cycleCount (c⁻¹ * c') ≤ (n.factorial : ℝ) * 4 ^ n := by
    rw [sum_pow_cycleCount_mul_left]
    exact_mod_cast sum_pow_cycleCount_self_le n
  refine (sum_mul_two_pow_le hn Q _ hQ hS).trans (le_of_eq ?_)
  congr 1
  rw [show (2 : ℝ) * n = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  ring

/-- **The step inequality** (the core of Lemmas 7.6 and 7.9.2), with `K₁ = 6`. Let
`4^n ∑_u P(u)² ≤ 2^φ` (for a law `P` on `({0,1}^n)²` this says `D₂(P) ≤ φ`), and let every
probability of `Q` be at most `2^d / (n!)²` (`D∞(Q) ≤ d`). Then the `P`-mass of the pairs
`u = (w, z)` with `D₂(Q^{(w,z)}) > φ + (d + 6n) / log₂ n` is at most `2^{−n / log₂ n}`. Here
`2^{D₂(Q^u)} = 4^n ∑_v Q^u(v)²`. As in the paper: Markov's inequality on Lemma 7.3 bounds the
number of such `u`, and Cauchy–Schwarz against `∑ P²` bounds their mass. `P` may be any real
function; a larger constant `K₁` follows by enlarging `d`. -/
theorem collision_step (hn : 2 ≤ n) (P : (Fin n → Bool) × (Fin n → Bool) → ℝ) {φ d : ℝ}
    (hP : (4 : ℝ) ^ n * ∑ u, P u ^ 2 ≤ 2 ^ φ) (Q : FinDist (Perm (Fin n) × Perm (Fin n)))
    (hQ : ∀ p, (n.factorial : ℝ) ^ 2 * Q.prob p ≤ 2 ^ d) :
    ∑ u ∈ univ.filter (fun u : (Fin n → Bool) × (Fin n → Bool) =>
        (2 : ℝ) ^ (φ + (d + 6 * n) / Real.logb 2 n) <
          4 ^ n * ∑ v, ((Q.law fun p => (permAct p.1 u.1, permAct p.2 u.2)).prob v) ^ 2),
      P u ≤ (2 : ℝ) ^ (-(n : ℝ) / Real.logb 2 n) := by
  have hL1 := one_le_logb_two hn
  have hL : 0 < Real.logb 2 n := by linarith
  have hfac : (0 : ℝ) < (n.factorial : ℝ) ^ 2 := by positivity
  set L := Real.logb 2 n with hLdef
  set T : ℝ := (2 : ℝ) ^ (φ + (d + 6 * n) / L) with hTdef
  set G : (Fin n → Bool) × (Fin n → Bool) → ℝ := fun u =>
    4 ^ n * ∑ v, ((Q.law fun p => (permAct p.1 u.1, permAct p.2 u.2)).prob v) ^ 2 with hG
  set B := univ.filter fun u : (Fin n → Bool) × (Fin n → Bool) => T < G u with hB
  have hGnn : ∀ u, 0 ≤ G u := fun u => by positivity
  have htot : ∑ u, G u ≤ 4 ^ n * 2 ^ ((d + 4 * n) / L) := by
    have h := collisionGain_le hn Q (2 ^ d / (n.factorial : ℝ) ^ 2)
      (fun p => by rw [le_div_iff₀ hfac, mul_comm]; exact hQ p)
    rw [mul_div_cancel₀ _ hfac.ne', ← Real.rpow_add two_pos, two_rpow_rpow_one_div] at h
    rw [hG, ← mul_sum, Fintype.sum_prod_type]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hmarkov : (B.card : ℝ) * T ≤ ∑ u, G u :=
    calc (B.card : ℝ) * T = ∑ _u ∈ B, T := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ B, G u := sum_le_sum fun u hu => (mem_filter.1 hu).2.le
      _ ≤ ∑ u, G u := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => hGnn u
  have hcs : (∑ u ∈ B, P u) ^ 2 ≤ B.card * ∑ u, P u ^ 2 :=
    sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
      (Nat.cast_nonneg _))
  have hT : 0 < T := by positivity
  have hP2 : 0 ≤ ∑ u, P u ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have key : (∑ u ∈ B, P u) ^ 2 * T ≤ 2 ^ ((d + 4 * n) / L + φ) :=
    calc (∑ u ∈ B, P u) ^ 2 * T ≤ B.card * (∑ u, P u ^ 2) * T := by gcongr
      _ = (B.card * T) * ∑ u, P u ^ 2 := by ring
      _ ≤ (4 ^ n * 2 ^ ((d + 4 * n) / L)) * ∑ u, P u ^ 2 :=
          mul_le_mul_of_nonneg_right (hmarkov.trans htot) hP2
      _ = 2 ^ ((d + 4 * n) / L) * (4 ^ n * ∑ u, P u ^ 2) := by ring
      _ ≤ 2 ^ ((d + 4 * n) / L) * 2 ^ φ := by gcongr
      _ = 2 ^ ((d + 4 * n) / L + φ) := (Real.rpow_add two_pos _ _).symm
  have hsq : (∑ u ∈ B, P u) ^ 2 ≤ ((2 : ℝ) ^ (-(n : ℝ) / L)) ^ 2 := by
    refine ((le_div_iff₀ hT).2 key).trans (le_of_eq ?_)
    rw [hTdef, ← Real.rpow_sub two_pos, two_rpow_sq]
    congr 1
    field_simp
    ring
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (by positivity))

/-- **The final inequality** (the core of Lemmas 7.7 and 7.9.3), with the constant `2` in place
of the plan's `5`. Let `4^n ∑_u f(u)² ≤ 2^φ` (for instance `|f| ≤ P` with `D₂(P) ≤ φ`, as in
Equation (13)), and let every probability of `Q` be at most `2^d / (n!)²`. Then
`|∑_{w,z} f(w,z) E_{(a,b) ∼ Q} (−1)^{⟨a w, b z⟩}| ≤ 2^{(−n + φ + (d + 2n) / log₂ n) / 2}`.
The proof is Equation (12) (Cauchy–Schwarz), Identity (14), `D∞(Q') ≤ D∞(Q)` and Claim 7.4 with
`m = 1`. -/
theorem bias_final (hn : 2 ≤ n) (f : (Fin n → Bool) × (Fin n → Bool) → ℝ) {φ d : ℝ}
    (hf : (4 : ℝ) ^ n * ∑ u, f u ^ 2 ≤ 2 ^ φ) (Q : FinDist (Perm (Fin n) × Perm (Fin n)))
    (hQ : ∀ p, (n.factorial : ℝ) ^ 2 * Q.prob p ≤ 2 ^ d) :
    |∑ w : Fin n → Bool, ∑ z : Fin n → Bool, f (w, z) *
        ∑ p, Q.prob p *
          (if Examples.dot (permAct p.1 w) (permAct p.2 z) = 0 then (1 : ℝ) else -1)| ≤
      (2 : ℝ) ^ ((-(n : ℝ) + φ + (d + 2 * n) / Real.logb 2 n) / 2) := by
  have hL1 := one_le_logb_two hn
  have hfac : (0 : ℝ) < n.factorial := by positivity
  set L := Real.logb 2 n with hLdef
  set g : (Fin n → Bool) × (Fin n → Bool) → ℝ := fun u => ∑ p, Q.prob p *
    (if Examples.dot (permAct p.1 u.1) (permAct p.2 u.2) = 0 then (1 : ℝ) else -1) with hg
  set Q' := Q.law fun p => p.1⁻¹ * p.2 with hQ'def
  have hQ' : ∀ c, Q'.prob c ≤ 2 ^ d / n.factorial := by
    intro c
    refine (law_inv_mul_prob_le Q (M := 2 ^ d / (n.factorial : ℝ) ^ 2)
      (fun p => by rw [le_div_iff₀ (by positivity), mul_comm]; exact hQ p) c).trans
      (le_of_eq ?_)
    field_simp
  have hmom : ∀ c, ∑ c', Q'.prob c' * (2 : ℝ) ^ cycleCount (c⁻¹ * c') ≤
      2 ^ ((d + 2 * n) / L) := by
    intro c
    refine (cycleMoment_one_le hn Q' hQ' c).trans (le_of_eq ?_)
    rw [mul_div_cancel₀ _ hfac.ne', ← Real.rpow_add two_pos, two_rpow_rpow_one_div]
  have hgsq : ∑ u, g u ^ 2 ≤ 2 ^ n * 2 ^ ((d + 2 * n) / L) := by
    rw [Fintype.sum_prod_type]
    refine (sum_sq_bias_eq Q).le.trans ?_
    gcongr
    calc ∑ c, ∑ c', Q'.prob c * Q'.prob c' * (2 : ℝ) ^ cycleCount (c⁻¹ * c')
        = ∑ c, Q'.prob c * ∑ c', Q'.prob c' * (2 : ℝ) ^ cycleCount (c⁻¹ * c') := by
          simp only [mul_sum, mul_assoc]
      _ ≤ ∑ c, Q'.prob c * 2 ^ ((d + 2 * n) / L) :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hmom c) (Q'.nonneg c)
      _ = 2 ^ ((d + 2 * n) / L) := by rw [← sum_mul, Q'.sum_eq_one, one_mul]
  have hsum : ∑ w : Fin n → Bool, ∑ z : Fin n → Bool, f (w, z) * ∑ p, Q.prob p *
      (if Examples.dot (permAct p.1 w) (permAct p.2 z) = 0 then (1 : ℝ) else -1) =
      ∑ u, f u * g u := by
    rw [Fintype.sum_prod_type]
  have hf2 : 0 ≤ ∑ u, f u ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have key : (∑ u, f u * g u) ^ 2 * 4 ^ n ≤ 2 ^ φ * (2 ^ n * 2 ^ ((d + 2 * n) / L)) :=
    calc (∑ u, f u * g u) ^ 2 * 4 ^ n ≤ (∑ u, f u ^ 2) * (∑ u, g u ^ 2) * 4 ^ n := by
          gcongr
          exact sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (4 ^ n * ∑ u, f u ^ 2) * ∑ u, g u ^ 2 := by ring
      _ ≤ 2 ^ φ * (2 ^ n * 2 ^ ((d + 2 * n) / L)) := by gcongr
  have hsq : (∑ u, f u * g u) ^ 2 ≤
      ((2 : ℝ) ^ ((-(n : ℝ) + φ + (d + 2 * n) / L) / 2)) ^ 2 := by
    refine ((le_div_iff₀ h4).2 key).trans (le_of_eq ?_)
    rw [two_rpow_sq, show (4 : ℝ) ^ n = (2 : ℝ) ^ ((2 * n : ℕ) : ℝ) by
      rw [Real.rpow_natCast, pow_mul]; norm_num, ← Real.rpow_natCast 2 n,
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_sub two_pos]
    congr 1
    push_cast
    ring
  rw [hsum]
  exact abs_le_of_sq_le_sq hsq (by positivity)

/-- `collision_step` with any constant `K₁ ≥ 6`, for instance the plan's `K₁ = 13`. -/
theorem collision_step_of_le (hn : 2 ≤ n) (P : (Fin n → Bool) × (Fin n → Bool) → ℝ)
    {φ d K₁ : ℝ} (hK₁ : 6 ≤ K₁) (hP : (4 : ℝ) ^ n * ∑ u, P u ^ 2 ≤ 2 ^ φ)
    (Q : FinDist (Perm (Fin n) × Perm (Fin n)))
    (hQ : ∀ p, (n.factorial : ℝ) ^ 2 * Q.prob p ≤ 2 ^ d) :
    ∑ u ∈ univ.filter (fun u : (Fin n → Bool) × (Fin n → Bool) =>
        (2 : ℝ) ^ (φ + (d + K₁ * n) / Real.logb 2 n) <
          4 ^ n * ∑ v, ((Q.law fun p => (permAct p.1 u.1, permAct p.2 u.2)).prob v) ^ 2),
      P u ≤ (2 : ℝ) ^ (-(n : ℝ) / Real.logb 2 n) := by
  have hQ' : ∀ p, (n.factorial : ℝ) ^ 2 * Q.prob p ≤ 2 ^ (d + (K₁ - 6) * n) := fun p =>
    (hQ p).trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (le_add_of_nonneg_right (mul_nonneg (by linarith) (Nat.cast_nonneg n))))
  have h := collision_step hn P hP Q hQ'
  rwa [show d + (K₁ - 6) * n + 6 * n = d + K₁ * n by ring] at h

/-- `bias_final` with any constant `K ≥ 2`, for instance the plan's `K = 5`. -/
theorem bias_final_of_le (hn : 2 ≤ n) (f : (Fin n → Bool) × (Fin n → Bool) → ℝ)
    {φ d K : ℝ} (hK : 2 ≤ K) (hf : (4 : ℝ) ^ n * ∑ u, f u ^ 2 ≤ 2 ^ φ)
    (Q : FinDist (Perm (Fin n) × Perm (Fin n)))
    (hQ : ∀ p, (n.factorial : ℝ) ^ 2 * Q.prob p ≤ 2 ^ d) :
    |∑ w : Fin n → Bool, ∑ z : Fin n → Bool, f (w, z) *
        ∑ p, Q.prob p *
          (if Examples.dot (permAct p.1 w) (permAct p.2 z) = 0 then (1 : ℝ) else -1)| ≤
      (2 : ℝ) ^ ((-(n : ℝ) + φ + (d + K * n) / Real.logb 2 n) / 2) := by
  have hQ' : ∀ p, (n.factorial : ℝ) ^ 2 * Q.prob p ≤ 2 ^ (d + (K - 2) * n) := fun p =>
    (hQ p).trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (le_add_of_nonneg_right (mul_nonneg (by linarith) (Nat.cast_nonneg n))))
  have h := bias_final hn f hf Q hQ'
  rwa [show d + (K - 2) * n + 2 * n = d + K * n by ring] at h

end CommunicationComplexity.Rounds
