import CommunicationComplexity

/-!
# Sanity checks for the symmetrization of [RY15]

These examples test `NOF/DisjRand/SymCount.lean` and `NOF/DisjRand/Symmetrize.lean` (Stage 3 of
`NOF_DISJ_RAND_PLAN.md`):

* **`numDisj`** on small concrete inputs (`decide`);
* **`γ` given its bit**: both classes have `2` arrangements at `k = 2, t = 0` and `60, 30` at
  `k = 2, t = 1`; the disjointness bit is a fair coin (`Sym.sum_gamma_isDisj` at `k = 2`);
* **re-randomization**, counted by `decide` at `k = 2`, `t = 0` (`1` permutation carries a block
  of the disjoint class to the other arrangement) and `t = 1` (`4 = 5! / 30` permutations), and
  matched with `Sym.sum_colPerm_class`;
* **the conditioning identity** `Σ_{numDisj x = s} γ^m(x) = C(m, s) / 2^m` at `k = 2`, `t = 0`,
  `m ≤ 2`, and `0` for `s > m`; the support count `#{x | numDisj x = 1, blocks in classes} = 8`
  at `m = 2` (`decide`);
* **the seed space**: `|Seed m ℓ| = m! ℓ!^m`;
* **`acceptGiven_mem_Icc`** on the trivial protocol `output true`: `acceptGiven = 1` for `s ≤ m`;
* **Lemma 9's hypotheses are satisfiable**: `hdisc` holds with `B = 1` for every `k ≥ 1`, `t`, `j`
  (`|Σ 1_C ψ| ≤ Σ γ^j = 1`), so Lemma 9 applies to every protocol; instances at `j = m = 1`, at
  `j = m = 2` (`J = m`, no filler) and at `j = 3, m = 4` (one filler block), with `t = 0`;
* **Lemma 9 at `j = m = 1` against a direct computation**: `parityCorr 1 1 f = (f 0 − f 1) / 2`;
* **the conclusion on the trivial protocol**: `parityCorr m j f = 0` for `1 ≤ j ≤ m = 2^{μ'}`.
-/

namespace CommunicationComplexityChecks.DisjRandSymmetrize

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.NOF.DisjRand
  Finset

/-! ### `numDisj` -/

example : numDisj (fun _ _ => true : Fin 2 → Fin 2 × Fin 2 → Bool) = 0 := by decide

example : numDisj (fun p _ => decide (p = 0) : Fin 2 → Fin 2 × Fin 2 → Bool) = 2 := by decide

example : numDisj (fun _ iu => decide (iu.1 = 0) : Fin 2 → Fin 2 × Fin 2 → Bool) = 1 := by
  decide

example : numDisj (fun p iu => decide (iu.1 = 0 ∧ iu.2 = 1) || decide (p = 0) :
    Fin 2 → Fin 3 × Fin 2 → Bool) = 2 := by decide

/-! ### `γ` given its bit -/

example : Sym.nArr 2 0 true = 2 ∧ Sym.nArr 2 0 false = 2 := by decide

set_option maxRecDepth 100000 in
example : Sym.nArr 2 1 true = 60 ∧ Sym.nArr 2 1 false = 30 := by decide +kernel

example (c : Bool) :
    ∑ x : Fin 2 → Fin (gammaLen 2 1) → Bool, (if Sym.isDisj x = c then gamma 2 1 x else 0) =
      1 / 2 :=
  Sym.sum_gamma_isDisj (by norm_num) c

/-! ### Re-randomization -/

/-- A block of the disjoint class at `k = 2`, `t = 0`: the columns `(1,0)` and `(0,1)`. -/
def F₀ : Fin 2 → Fin (gammaLen 2 0) → Bool := fun p u => decide (p.val = u.val)

/-- The other arrangement of the same columns. -/
def G₀ : Fin 2 → Fin (gammaLen 2 0) → Bool := fun p u => decide (p.val ≠ u.val)

example : hist F₀ = gammaHist 2 0 false ∧ hist G₀ = gammaHist 2 0 false := by decide

example : (univ.filter fun σ : Equiv.Perm (Fin (gammaLen 2 0)) =>
    Sym.colPerm F₀ σ = G₀).card = 1 := by decide

/-- The general count: `∑_σ 1[colPerm F₀ σ = G₀] = 2! · 2γ(G₀) = 2 · 2 · (1/4) = 1`. -/
example : (∑ σ : Equiv.Perm (Fin (gammaLen 2 0)),
    if Sym.colPerm F₀ σ = G₀ then (1 : ℝ) else 0) = 1 := by
  have hF : hist F₀ = gammaHist 2 0 false := by decide
  have hG : hist G₀ = gammaHist 2 0 false := by decide
  have hn : Sym.nArr 2 0 false = 2 := by decide
  rw [Sym.sum_colPerm_class (by norm_num) hF, Sym.gamma_of_hist hG, hn,
    Sym.isDisj_of_hist hF, Sym.isDisj_of_hist hG]
  norm_num [gammaLen, Nat.factorial]

/-- A block of the disjoint class at `k = 2`, `t = 1`: `(1,0)` and `(0,1)` twice, `(0,0)` once. -/
def F₁ : Fin 2 → Fin (gammaLen 2 1) → Bool :=
  ![![true, false, false, true, false], ![false, true, false, false, true]]

/-- Another arrangement of the same columns. -/
def G₁ : Fin 2 → Fin (gammaLen 2 1) → Bool :=
  ![![false, true, false, false, true], ![true, false, false, true, false]]

example : hist F₁ = gammaHist 2 1 false ∧ hist G₁ = gammaHist 2 1 false := by decide

-- `4 = 5! / 30` column permutations carry `F₁` to `G₁`.
set_option maxRecDepth 100000 in
example : (univ.filter fun σ : Equiv.Perm (Fin (gammaLen 2 1)) =>
    Sym.colPerm F₁ σ = G₁).card = 4 := by decide +kernel

/-! ### Conditioning `γ^m` on the number of disjoint blocks -/

example : ∑ x : Fin 2 → Fin 0 × Fin (gammaLen 2 0) → Bool,
    (if numDisj x = 0 then ∏ i, gamma 2 0 (block x i) else 0) = 1 := by
  rw [Sym.sum_numDisj_eq (by norm_num)]
  norm_num

example (s : ℕ) (hs : s ≤ 1) : ∑ x : Fin 2 → Fin 1 × Fin (gammaLen 2 0) → Bool,
    (if numDisj x = s then ∏ i, gamma 2 0 (block x i) else 0) = 1 / 2 := by
  rw [Sym.sum_numDisj_eq (by norm_num)]
  interval_cases s <;> norm_num

example : ∑ x : Fin 2 → Fin 2 × Fin (gammaLen 2 0) → Bool,
    (if numDisj x = 1 then ∏ i, gamma 2 0 (block x i) else 0) = 1 / 2 := by
  rw [Sym.sum_numDisj_eq (by norm_num)]
  norm_num

example (s : ℕ) (hs : s = 0 ∨ s = 2) : ∑ x : Fin 2 → Fin 2 × Fin (gammaLen 2 0) → Bool,
    (if numDisj x = s then ∏ i, gamma 2 0 (block x i) else 0) = 1 / 4 := by
  rw [Sym.sum_numDisj_eq (by norm_num)]
  rcases hs with rfl | rfl <;> norm_num

/-- For `s > m` the conditioning event is empty (the denominator of `acceptGiven` vanishes, which
is why `acceptGiven_mem_Icc` assumes `s ≤ m`). -/
example : ∑ x : Fin 2 → Fin 2 × Fin (gammaLen 2 0) → Bool,
    (if numDisj x = 3 then ∏ i, gamma 2 0 (block x i) else 0) = 0 := by
  rw [Sym.sum_numDisj_eq (by norm_num)]
  norm_num

-- The support of `γ^2` conditioned on one disjoint block: `C(2, 1) · 2 · 2 = 8` inputs.
set_option maxRecDepth 100000 in
example : (univ.filter fun x : Fin 2 → Fin 2 × Fin (gammaLen 2 0) → Bool =>
    numDisj x = 1 ∧ ∀ i, ∃ b, hist (block x i) = gammaHist 2 0 b).card = 8 := by decide +kernel

/-! ### The seed space -/

example : Fintype.card (Sym.Seed 2 (gammaLen 2 0)) = 8 := by
  rw [Sym.card_seed]
  decide

/-! ### The trivial protocol -/

/-- The protocol that always accepts. -/
def acceptAll (k m ℓ : ℕ) : Fin 1 → NOFProtocol (fun _ : Fin k => Fin m × Fin ℓ → Bool) Bool :=
  fun _ => NOFProtocol.output true

theorem acceptProb_acceptAll {k m ℓ : ℕ} (x : Fin k → Fin m × Fin ℓ → Bool) :
    acceptProb pointDist (acceptAll k m ℓ) x = 1 := by
  simp only [acceptProb, acceptAll, NOFProtocol.run_output, ↓reduceIte, mul_one]
  exact pointDist.sum_eq_one

/-- `acceptGiven_mem_Icc` with `a = b = 1`: the trivial protocol has `f(s) = 1` for `s ≤ m`. -/
theorem acceptGiven_acceptAll {k t m s : ℕ} (hk : 1 ≤ k) (hs : s ≤ m) :
    acceptGiven k t m pointDist (acceptAll k m (gammaLen k t)) s = 1 := by
  have h := acceptGiven_mem_Icc (t := t) hk pointDist (acceptAll k m (gammaLen k t)) hs
    (a := 1) (b := 1) fun x _ => by rw [acceptProb_acceptAll]; exact ⟨le_rfl, le_rfl⟩
  exact le_antisymm h.2 h.1

/-- `Σ_{y ∈ {0,1}^j} (−1)^{|y|} = 0` for `j ≥ 1`. -/
theorem sum_neg_one_pow_card {j : ℕ} (hj : 1 ≤ j) :
    ∑ y : Fin j → Bool, (-1 : ℝ) ^ (univ.filter fun i => y i = true).card = 0 := by
  have h : ∀ y : Fin j → Bool, (-1 : ℝ) ^ (univ.filter fun i => y i = true).card =
      ∏ i, (if y i = true then -1 else 1) := by
    intro y
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [Finset.sum_congr rfl fun y _ => h y,
    ← Fintype.prod_sum (fun _ b => if b = true then (-1 : ℝ) else 1)]
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [Fin.prod_univ_succ]
  simp

/-- Lemma 9's conclusion on the trivial protocol: its acceptance function is constant on
`{0, …, m}`, so it has zero correlation with every parity of `1 ≤ j ≤ m = 2^{μ'}` bits. -/
theorem parityCorr_acceptAll {k t μ' j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hjm : j ≤ 2 ^ μ') :
    parityCorr (2 ^ μ') j (acceptGiven k t (2 ^ μ') pointDist (acceptAll k _ _)) = 0 := by
  have hjJ : j ≤ pow2Ceil j := Nat.le_pow_clog one_lt_two j
  have hJ : pow2Ceil j ∣ 2 ^ μ' := Nat.pow_dvd_pow 2 (Nat.clog_le_of_le_pow hjm)
  rw [parityCorr]
  rw [Finset.sum_congr rfl fun y _ => by
    rw [acceptGiven_acceptAll hk (by
      calc 2 ^ μ' / pow2Ceil j * (univ.filter fun i => y i = true).card
          ≤ 2 ^ μ' / pow2Ceil j * pow2Ceil j :=
            Nat.mul_le_mul_left _ ((card_filter_le _ _).trans (by simpa using hjJ))
        _ = 2 ^ μ' := Nat.div_mul_cancel hJ), one_mul]]
  rw [sum_neg_one_pow_card hj, zero_div]

/-! ### Lemma 9's hypotheses are satisfiable -/

/-- `γ^j` is a distribution for `k ≥ 1`. -/
theorem sum_gamma_pow {k t j : ℕ} (hk : 1 ≤ k) :
    ∑ x : Fin k → Fin j × Fin (gammaLen k t) → Bool, ∏ i, gamma k t (block x i) = 1 := by
  have h := Sym.sum_gamma_mul_dvec (t := t) (m := j) hk (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [h]
  push_cast
  exact div_self (by positivity)

/-- `hdisc` with `B = 1`: every cylinder intersection has correlation at most `Σ γ^j = 1`. -/
theorem hdisc_one {k t j : ℕ} (hk : 1 ≤ k)
    (C : Set (Fin k → Fin j × Fin (gammaLen k t) → Bool)) (_ : IsCylIntersection C) :
    (∑ x, C.indicator (fun x => (∏ i, gamma k t (block x i)) *
      ∏ i, disjSign (block x i)) x) ^ 4 ≤ (1 : ℝ) ^ j := by
  have hγ : ∀ x : Fin k → Fin j × Fin (gammaLen k t) → Bool, 0 ≤ ∏ i, gamma k t (block x i) :=
    fun x => Finset.prod_nonneg fun i _ => Sym.gamma_nonneg _
  have h : |∑ x, C.indicator (fun x => (∏ i, gamma k t (block x i)) *
      ∏ i, disjSign (block x i)) x| ≤ 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_gamma_pow (t := t) (j := j) hk]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ C
    · rw [Set.indicator_of_mem hx, abs_mul, abs_of_nonneg (hγ x), Sym.prod_disjSign,
        abs_pow, abs_neg, abs_one, one_pow, mul_one]
    · rw [Set.indicator_of_notMem hx, abs_zero]
      exact hγ x
  rw [one_pow, ← Even.pow_abs (by decide)]
  exact pow_le_one₀ (abs_nonneg _) h

/-- Lemma 9 at `j = m = 1` (`μ' = 0`), for every protocol of cost `c`, against the direct
computation `parityCorr 1 1 f = (f 0 − f 1) / 2`. -/
example {N c : ℕ} (μ : FinDist (Fin N))
    (π : Fin N → NOFProtocol (fun _ : Fin 2 => Fin (2 ^ 0) × Fin (gammaLen 2 0) → Bool) Bool)
    (hπ : ∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c) :
    ((acceptGiven 2 0 (2 ^ 0) μ π 0 - acceptGiven 2 0 (2 ^ 0) μ π 1) / 2) ^ 4 ≤
      2 ^ (4 * c) := by
  have h := parityCorr_acceptGiven_pow_four_le (t := 0) (μ' := 0) (j := 1) (by norm_num) le_rfl
    (by norm_num) zero_le_one (hdisc_one (by norm_num)) μ π hπ
  have h1 : pow2Ceil 1 = 1 := by simp [pow2Ceil, Nat.clog]
  have hsum : ∀ g : (Fin 1 → Bool) → ℝ, ∑ y, g y = g (fun _ => false) + g (fun _ => true) := by
    intro g
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
    rfl
  rw [parityCorr, h1, hsum] at h
  simpa [sub_eq_add_neg] using h

/-- Lemma 9 at `j = m = 2` (`J = m`: no repetition, no filler). -/
example {N c : ℕ} (μ : FinDist (Fin N))
    (π : Fin N → NOFProtocol (fun _ : Fin 2 => Fin (2 ^ 1) × Fin (gammaLen 2 0) → Bool) Bool)
    (hπ : ∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c) :
    parityCorr (2 ^ 1) 2 (acceptGiven 2 0 (2 ^ 1) μ π) ^ 4 ≤ 2 ^ (4 * c) * 1 ^ 2 :=
  parityCorr_acceptGiven_pow_four_le (by norm_num) (by norm_num) (by norm_num) zero_le_one
    (hdisc_one (by norm_num)) μ π hπ

/-- Lemma 9 at `j = 3`, `m = 4` (`J = 4`: one filler block). -/
example {N c : ℕ} (μ : FinDist (Fin N))
    (π : Fin N → NOFProtocol (fun _ : Fin 3 => Fin (2 ^ 2) × Fin (gammaLen 3 0) → Bool) Bool)
    (hπ : ∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c) :
    parityCorr (2 ^ 2) 3 (acceptGiven 3 0 (2 ^ 2) μ π) ^ 4 ≤ 2 ^ (4 * c) * 1 ^ 3 :=
  parityCorr_acceptGiven_pow_four_le (by norm_num) (by norm_num) (by norm_num) zero_le_one
    (hdisc_one (by norm_num)) μ π hπ

/-- On the trivial protocol (cost `0`) the conclusion of Lemma 9 reads `0 ≤ 1`. -/
example : parityCorr (2 ^ 2) 3 (acceptGiven 2 1 (2 ^ 2) pointDist (acceptAll 2 _ _)) ^ 4 ≤
    2 ^ (4 * 0) * 1 ^ 3 ∧
      parityCorr (2 ^ 2) 3 (acceptGiven 2 1 (2 ^ 2) pointDist (acceptAll 2 _ _)) = 0 :=
  ⟨parityCorr_acceptGiven_pow_four_le (by norm_num) (by norm_num) (by norm_num) zero_le_one
      (hdisc_one (by norm_num)) pointDist _ (fun _ _ => le_rfl),
    parityCorr_acceptAll (by norm_num) (by norm_num) (by norm_num)⟩

end CommunicationComplexityChecks.DisjRandSymmetrize
