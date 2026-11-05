import CommunicationComplexity.Probability.MutualInformation

/-!
# INDEX: one-way versus two-way communication

Stage 4 of `INFORMATION_COMPLEXITY_PLAN.md`. In `index n` Alice holds `x : Fin n → Bool`, Bob
holds `i : Fin n`, and the answer is `x i`. Two-way, Bob sends `i` and Alice answers, so
`⌈log₂ n⌉ + 1` bits suffice. One-way from Alice to Bob, even with public coins and error
`ε ≤ 1/2`, at least `n (1 − h(ε))` bits are needed (Kremer–Nisan–Ron), where `h` is the binary
entropy in bits (`binEntropyBits`).

## Main results

* `indexOneWayLowerBound : IndexOneWayLowerBound`: a one-way public-coin protocol for `index n`
  with error `ε ∈ [0, 1/2]` has cost at least `n (1 − h(ε))`.
* `index_hasProtocol`: `HasProtocol (index n) (Nat.clog 2 n + 1)`.
* `index_hasOneWayProtocol`: `HasOneWayProtocol (index n) n`.
* `index_oneWay_twoWay_separation`: at `ε = 1/3` the constant `1 − h(1/3)` is positive, so the
  one-way cost is linear in `n` while the two-way cost is logarithmic.
* `index_oneThird_gap_gt`: the explicit bound `1/15 < 1 − h(1/3)`.

## Alice's message in a one-way protocol

For a one-way `LProtocol` (`IsOneWay`), `oneWayMessage π x` is the list of bits Alice sends on
input `x`. It depends on `x` alone, and Bob's output is a function of it
(`oneWayOutput_oneWayMessage`). Every message lies in `oneWayMessages π`, a set of at most
`2 ^ depth` lists (`card_oneWayMessages_le`).

## Route of the lower bound (plan §2 item 7), one seed at a time

1. Fix a supported seed `r`, so that `π r` is one-way of depth at most `c`. Draw `x` uniformly
   and let `M = oneWayMessage (π r) x`, `ε_{r,i} = Pr_x[(π r).run x i ≠ x i]`. Then
   `n = H(X) ≤ H(M) + H(X | M) ≤ depth + ∑ᵢ H(Xᵢ | M) ≤ depth + ∑ᵢ h(ε_{r,i})`
   (`index_card_le_depth_add_sum`): the chain rule, the support bound for `M`, conditional
   subadditivity (`condEntropy_pi_le`) and binary Fano (`condEntropy_le_binEntropyBits`) with
   Bob's guess `oneWayOutput · i`.
2. Averaging the worst-case error bound over uniform `x` and over `i` gives
   `∑_r μ(r) ∑ᵢ ε_{r,i} ≤ n ε`, so some supported seed has `∑ᵢ ε_{r,i} ≤ n ε`
   (`index_exists_seed_sum_err_le`).
3. For `n ≥ 1`, concavity of `h` on `[0, 1]` and its monotonicity on `[0, 1/2]` give
   `∑ᵢ h(ε_{r,i}) ≤ n h((1/n) ∑ᵢ ε_{r,i}) ≤ n h(ε)` (`index_sum_binEntropyBits_le`). Hence
   `n (1 − h(ε)) ≤ depth ≤ c`. The case `n = 0` is trivial.

No conditioning on the seed is needed. The binary entropy is only evaluated at numbers in
`[0, 1]`: the error probabilities `ε_{r,i}`, their average, and `ε`. The only divisions are by
`n ≥ 1` and by `log 2 > 0`.
-/

namespace CommunicationComplexity

/-! ### Alice's message in a one-way protocol -/

namespace LProtocol

variable {X Y O : Type*}

/-- The bits Alice sends on input `x`, in order, until the protocol reaches a leaf or Bob would
speak. For a one-way protocol (`IsOneWay`) this is the whole message, and Bob's output is a
function of it (`oneWayOutput_oneWayMessage`). -/
def oneWayMessage : LProtocol X Y O → X → List Bool
  | outA _, _ => []
  | outB _, _ => []
  | alice f next, x => f x :: (next (f x)).oneWayMessage x
  | bob _ _, _ => []

/-- Bob's output in a one-way protocol after receiving the bits `w` from Alice. Branches that a
one-way protocol never reaches output `false`. -/
def oneWayOutput : LProtocol X Y Bool → List Bool → Y → Bool
  | outA _, _, _ => false
  | outB g, _, y => g y
  | alice _ _, [], _ => false
  | alice _ next, b :: w, y => (next b).oneWayOutput w y
  | bob _ _, _, _ => false

/-- The messages Alice can send: the root-to-leaf paths through Alice's nodes. -/
def oneWayMessages : LProtocol X Y O → Finset (List Bool)
  | outA _ => {[]}
  | outB _ => {[]}
  | alice _ next =>
    (next false).oneWayMessages.map ⟨List.cons false, List.cons_injective⟩ ∪
      (next true).oneWayMessages.map ⟨List.cons true, List.cons_injective⟩
  | bob _ _ => {[]}

/-- **Bob's output is a function of Alice's message.** In a one-way protocol, Bob outputs
`oneWayOutput π (oneWayMessage π x) y`. -/
theorem oneWayOutput_oneWayMessage {π : LProtocol X Y Bool} (hπ : π.IsOneWay) (x : X) (y : Y) :
    π.oneWayOutput (π.oneWayMessage x) y = π.run x y := by
  induction π with
  | outA f => exact hπ.elim
  | outB g => rfl
  | alice f next ih => exact ih (f x) (hπ (f x))
  | bob g next ih => exact hπ.elim

/-- Every message Alice sends lies in `oneWayMessages`. -/
theorem oneWayMessage_mem_oneWayMessages (π : LProtocol X Y O) (x : X) :
    π.oneWayMessage x ∈ π.oneWayMessages := by
  induction π with
  | outA f => simp [oneWayMessage, oneWayMessages]
  | outB g => simp [oneWayMessage, oneWayMessages]
  | alice f next ih =>
    have := ih (f x)
    cases hf : f x <;> simp_all [oneWayMessage, oneWayMessages]
  | bob g next ih => simp [oneWayMessage, oneWayMessages]

/-- **At most `2 ^ depth` messages.** -/
theorem card_oneWayMessages_le (π : LProtocol X Y O) :
    π.oneWayMessages.card ≤ 2 ^ π.depth := by
  induction π with
  | outA f => simp [oneWayMessages, depth]
  | outB g => simp [oneWayMessages, depth]
  | alice f next ih =>
    simp only [oneWayMessages, depth]
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_map, Finset.card_map, pow_succ, mul_two]
    exact add_le_add ((ih false).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      ((ih true).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
  | bob g next ih => simpa [oneWayMessages, depth] using Nat.one_le_two_pow

end LProtocol

/-! ### The entropy bound for one seed -/

section EntropyBound

variable {n : ℕ}

/-- The error probability of a protocol for `index n` at coordinate `i`, under a uniformly
random input `x`: `Pr_x[π.run x i ≠ x i]`. -/
noncomputable def indexCoordErr (π : LProtocol (Fin n → Bool) (Fin n) Bool) (i : Fin n) : ℝ :=
  (FinDist.unif (Fin n → Bool)).eventMass {x | π.run x i ≠ x i}

/-- The error probability at a coordinate is nonnegative. -/
theorem indexCoordErr_nonneg (π : LProtocol (Fin n → Bool) (Fin n) Bool) (i : Fin n) :
    0 ≤ indexCoordErr π i :=
  FinDist.eventMass_nonneg _ _

/-- The error probability at a coordinate is at most one. -/
theorem indexCoordErr_le_one (π : LProtocol (Fin n → Bool) (Fin n) Bool) (i : Fin n) :
    indexCoordErr π i ≤ 1 :=
  FinDist.eventMass_le_one _ _

/-- `indexCoordErr` as an average of `wrong` over the uniform input. -/
theorem indexCoordErr_eq_sum (π : LProtocol (Fin n → Bool) (Fin n) Bool) (i : Fin n) :
    indexCoordErr π i =
      ∑ x, (FinDist.unif (Fin n → Bool)).prob x * wrong (index n) (π.run x i) x i := by
  classical
  rw [indexCoordErr, FinDist.eventMass_eq_sum_ite]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : π.run x i = x i <;> simp [h, wrong, index]

/-- **The entropy bound for one seed.** For a one-way protocol `π` for `index n`,
`n ≤ depth π + ∑ᵢ h(ε_i)`, where `ε_i` is the error at coordinate `i` under a uniform input.
Proof: `n = H(X) ≤ H(M) + H(X | M)`, `H(M) ≤ depth` because there are at most `2 ^ depth`
messages, conditional subadditivity, and binary Fano with Bob's guess. -/
theorem index_card_le_depth_add_sum (π : LProtocol (Fin n → Bool) (Fin n) Bool)
    (hπ : π.IsOneWay) :
    (n : ℝ) ≤ π.depth + ∑ i, binEntropyBits (indexCoordErr π i) := by
  classical
  set μ := FinDist.unif (Fin n → Bool)
  set S := π.oneWayMessages
  -- Alice's message, as a random variable with values in the finite set `S`.
  let M : (Fin n → Bool) → S := fun x =>
    ⟨π.oneWayMessage x, π.oneWayMessage_mem_oneWayMessages x⟩
  -- `H(X) = n`.
  have hX : (μ.law fun x => x).entropy = n := by
    have h := FinDist.entropy_law_unif_of_injective (Ω := Fin n → Bool) (β := Fin n → Bool)
      (Y := fun x => x) fun _ _ h => h
    rw [h, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  -- `H(X) ≤ H(X, M) = H(M) + H(X | M)`.
  have hXM : (μ.law fun x => x).entropy ≤ (μ.law fun x => (x, M x)).entropy :=
    FinDist.entropy_law_comp_le μ (fun x => (x, M x)) Prod.fst
  have hchain := FinDist.chain_rule μ (fun x => x) M
  -- `H(M) ≤ depth`.
  have hM : (μ.law M).entropy ≤ π.depth := by
    have h := (μ.law M).entropy_le_logb_card (s := Finset.univ) fun a _ => Finset.mem_univ a
    rw [Finset.card_univ, Fintype.card_coe] at h
    have hpos : (0 : ℝ) < S.card := by
      exact_mod_cast Finset.card_pos.2 ⟨_, π.oneWayMessage_mem_oneWayMessages (fun _ => false)⟩
    have hle : (S.card : ℝ) ≤ (2 : ℝ) ^ π.depth := by
      exact_mod_cast π.card_oneWayMessages_le
    refine h.trans ((Real.logb_le_logb_of_le one_lt_two hpos hle).trans_eq ?_)
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  -- `H(X | M) ≤ ∑ᵢ H(Xᵢ | M) ≤ ∑ᵢ h(ε_i)`.
  have hsub := FinDist.condEntropy_pi_le μ (fun x => x) M
  have hfano : ∀ i,
      FinDist.condEntropy μ (fun x => x i) M ≤ binEntropyBits (indexCoordErr π i) := by
    intro i
    have h := FinDist.condEntropy_le_binEntropyBits μ (fun x => x i) M
      (fun m => π.oneWayOutput m.1 i)
    have hset : {x : Fin n → Bool | π.oneWayOutput (M x).1 i ≠ x i} =
        {x | π.run x i ≠ x i} := by
      ext x
      simp only [Set.mem_ofPred_eq, M, LProtocol.oneWayOutput_oneWayMessage hπ]
    rw [hset] at h
    exact h
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hfano i
  linarith

end EntropyBound

/-! ### Choosing a seed -/

/-- **Averaging over seeds.** If a public-coin protocol for `index n` has worst-case error at
most `ε`, then some supported seed has total error `∑ᵢ ε_{r,i} ≤ n ε` under a uniform input. -/
theorem index_exists_seed_sum_err_le {n m : ℕ} {ε : ℝ} (μ : FinDist (Fin m))
    (π : Fin m → LProtocol (Fin n → Bool) (Fin n) Bool)
    (herr : ∀ x i, (x, i) ∈ (index n).domain → oneWayErrProb (index n) μ π x i ≤ ε) :
    ∃ r, μ.prob r ≠ 0 ∧ ∑ i, indexCoordErr (π r) i ≤ n * ε := by
  set ν := FinDist.unif (Fin n → Bool)
  -- The average over seeds of the total error is at most `n ε`.
  have havg : ∑ r, μ.prob r * ∑ i, indexCoordErr (π r) i ≤ n * ε := by
    calc ∑ r, μ.prob r * ∑ i, indexCoordErr (π r) i
        = ∑ i, ∑ x, ν.prob x * oneWayErrProb (index n) μ π x i := by
          simp only [indexCoordErr_eq_sum, oneWayErrProb_eq, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ∑ i : Fin n, ∑ x, ν.prob x * ε :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (herr x i (Set.mem_univ _)) (ν.nonneg x)
      _ = n * ε := by
          simp only [← Finset.sum_mul, ν.sum_eq_one, one_mul, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_contra hne
  push Not at hne
  have hlt : ∑ r, μ.prob r * (n * ε) < ∑ r, μ.prob r * ∑ i, indexCoordErr (π r) i := by
    obtain ⟨r₀, -, hr₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (μ.sum_eq_one.symm ▸ one_ne_zero : ∑ r, μ.prob r ≠ 0)
    refine Finset.sum_lt_sum (fun r _ => ?_) ⟨r₀, Finset.mem_univ _, ?_⟩
    · by_cases hr : μ.prob r = 0
      · simp [hr]
      · exact mul_le_mul_of_nonneg_left (hne r hr).le (μ.nonneg r)
    · exact mul_lt_mul_of_pos_left (hne r₀ hr₀) (lt_of_le_of_ne (μ.nonneg r₀) (Ne.symm hr₀))
  rw [← Finset.sum_mul, μ.sum_eq_one, one_mul] at hlt
  linarith

/-! ### Concavity -/

/-- **Concavity and monotonicity of `h`.** If `n ≥ 1` numbers `a i ∈ [0, 1]` sum to at most
`n ε` with `0 ≤ ε ≤ 1/2`, then `∑ᵢ h(a i) ≤ n h(ε)`. -/
theorem index_sum_binEntropyBits_le {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 2) (a : Fin n → ℝ) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hsum : ∑ i, a i ≤ n * ε) :
    ∑ i, binEntropyBits (a i) ≤ n * binEntropyBits ε := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Jensen with the uniform weights `1/n`.
  have hjensen := Real.strictConcave_binEntropy.concaveOn.le_map_sum (t := Finset.univ)
    (w := fun _ : Fin n => (n : ℝ)⁻¹) (p := a) (fun _ _ => inv_nonneg.2 hn'.le)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn'.ne']) fun i _ => ⟨ha0 i, ha1 i⟩
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  -- The average lies in `[0, ε] ⊆ [0, 1/2]`.
  have havg0 : 0 ≤ (n : ℝ)⁻¹ * ∑ i, a i :=
    mul_nonneg (inv_nonneg.2 hn'.le) (Finset.sum_nonneg fun i _ => ha0 i)
  have havgε : (n : ℝ)⁻¹ * ∑ i, a i ≤ ε := by
    rw [inv_mul_le_iff₀ hn']
    exact hsum
  have hmono : Real.binEntropy ((n : ℝ)⁻¹ * ∑ i, a i) ≤ Real.binEntropy ε :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨havg0, havgε.trans (by linarith)⟩
      ⟨hε0, by linarith⟩ havgε
  have hb : ∑ i, Real.binEntropy (a i) ≤ n * Real.binEntropy ε := by
    have h := hjensen.trans hmono
    rw [inv_mul_le_iff₀ hn'] at h
    exact h
  simp only [binEntropyBits, ← Finset.sum_div]
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right hb hlog.le

/-! ### The lower bound -/

/-- **INDEX, one-way (Kremer–Nisan–Ron).** A one-way public-coin protocol for `index n` with
error `ε ∈ [0, 1/2]` has cost at least `n (1 − h(ε))`. -/
theorem indexOneWayLowerBound : IndexOneWayLowerBound := by
  intro n ε c hε0 hε hP
  obtain ⟨m, μ, π, hπ, herr⟩ := hP
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨r, hr, hsum⟩ := index_exists_seed_sum_err_le μ π herr
  have h1 := index_card_le_depth_add_sum (π r) (hπ r hr).2
  have h2 := index_sum_binEntropyBits_le hn hε0 hε (fun i => indexCoordErr (π r) i)
    (indexCoordErr_nonneg (π r)) (indexCoordErr_le_one (π r)) hsum
  have h3 : ((π r).depth : ℝ) ≤ c := by exact_mod_cast (hπ r hr).1
  have h4 : (n : ℝ) * (1 - binEntropyBits ε) = n - n * binEntropyBits ε := by ring
  linarith

/-! ### Upper bounds -/

/-- **Two-way upper bound.** Bob sends `i` in `⌈log₂ n⌉` bits and Alice answers with `x i`. -/
theorem index_hasProtocol (n : ℕ) : HasProtocol (index n) (Nat.clog 2 n + 1) :=
  hasProtocol_swap_iff.1 (hasProtocol_of_card_le (index n).swap
    (by rw [Fintype.card_fin]; exact Nat.le_pow_clog Nat.one_lt_two n))

/-- **One-way upper bound.** Alice sends her whole input `x`, in `n` bits. -/
theorem index_hasOneWayProtocol (n : ℕ) : HasOneWayProtocol (index n) n :=
  hasOneWayProtocol_of_factor (index n) id (Function.Embedding.refl _)
    fun x x' y hxx' _ _ => by rw [show x = x' from hxx']

/-! ### The separation -/

/-- `h(1/3) < 1`, since `1/3 ≠ 1/2`. -/
theorem index_binEntropyBits_oneThird_lt_one : binEntropyBits (1 / 3) < 1 := by
  rw [binEntropyBits, div_lt_one (Real.log_pos one_lt_two)]
  exact Real.binEntropy_lt_log_two.2 (by norm_num)

/-- **An explicit gap.** `1/15 < 1 − h(1/3)`. Indeed `h(1/3) = log₂ 3 − 2/3`, and
`3^5 = 243 < 256 = 2^8` gives `log₂ 3 < 8/5`. -/
theorem index_oneThird_gap_gt : 1 / 15 < 1 - binEntropyBits (1 / 3) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h3 : 5 * Real.log 3 < 8 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num) (show (3 : ℝ) ^ 5 < 2 ^ 8 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    exact h
  have hbin : Real.binEntropy (1 / 3) = Real.log 3 - 2 / 3 * Real.log 2 := by
    rw [Real.binEntropy, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      show ((1 : ℝ) / 3)⁻¹ = 3 by norm_num, show ((2 : ℝ) / 3)⁻¹ = 3 / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  have hbits : binEntropyBits (1 / 3) < 14 / 15 := by
    rw [binEntropyBits, hbin, div_lt_iff₀ hlog]
    linarith
  linarith

/-- **One-way versus two-way for INDEX.** The constant `1 − h(1/3)` is positive; two-way,
`⌈log₂ n⌉ + 1` bits suffice; one-way with public coins and error `1/3`, at least
`n (1 − h(1/3))` bits are needed. -/
theorem index_oneWay_twoWay_separation :
    0 < 1 - binEntropyBits (1 / 3) ∧
      ∀ n : ℕ, HasProtocol (index n) (Nat.clog 2 n + 1) ∧
        ∀ c : ℕ, HasOneWayPublicCoinProtocol (index n) (1 / 3) c →
          (n : ℝ) * (1 - binEntropyBits (1 / 3)) ≤ c :=
  ⟨sub_pos.2 index_binEntropyBits_oneThird_lt_one, fun n =>
    ⟨index_hasProtocol n, fun c h =>
      indexOneWayLowerBound n (1 / 3) c (by norm_num) (by norm_num) h⟩⟩

end CommunicationComplexity
