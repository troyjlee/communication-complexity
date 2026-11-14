import CommunicationComplexity

/-!
# Sanity checks for Stage 7 of `NOF_DISJ_RAND_PLAN.md` ([She13] §4.2, Theorem 4.12)

These examples test `NOF/DisjRand/LamCount.lean`, `LamHist.lean`, `LamLaw.lean`, `NuHist.lean`,
`StatL1.lean`, `StatTails.lean` and `Statistics.lean`:

* **arrangement counts**: `|arrSet 3 H'_2| = 3! = 6` and `|arrSet 3 h| = 3` for a histogram
  with a repeated column (`decide`), against the multinomial count `card_arrSet_mul_prod`;
* **column-permutation invariance of `λ`**: `λ_{k,m}(x)` depends on `x` only through its column
  histograms (from `lam_eq`, `lamA_eq`, `lamB_eq`; general `k ≥ 1`, `m ≥ 1`);
* **Proposition 4.5**: Algorithm 3's histograms equal Definition 4.6's for `P(J, J')` at `k = 2`,
  `m = 1` and `m = 2`, for concrete `J, J'` and both `i` (`decide`), and in general; `P_1, P_2,
  P_4` have no all-ones column; Algorithm 3's histograms are the pattern-count histograms
  (`decide` at `k = 2`, `m = 2`);
* **`Σ λ = 1` and `Σ ν = 1`** in general (`k, m ≥ 1`) and at `k = 2`, `m = 1`; the Algorithm 3
  weights add up to `1`;
* **Lemma 4.9** at `k = 2`, `m = 2` and at `m = 100`, where the bound `√(27 · 4 / 100) < 2` is not
  vacuous;
* **Lemmas 4.10–4.11** at `k = 2`, `α = 1/2`, `m = 16` (the hypothesis `8 ≤ α m` holds);
* **Theorem 4.12** (`lambdaDecomposition`) at `k = 2`, `m = 1`, `α = 1/2` (the trivial branch:
  `c α² m ≤ k`) and at `k = 2`, `m = 10⁵`, `α = 1/2` (the conical branch: `c α² m > k`), with
  `c = 1/1024`; the exponential comparison of the conical branch.
-/

namespace CommunicationComplexityChecks.DisjRandStatistics

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.NOF.DisjRand
  CommunicationComplexity.NOF.DisjRand.P1 CommunicationComplexity.NOF.DisjRand.St Finset

/-! ### Arrangement counts -/

/-- `H'_2` (three distinct columns) has `3! = 6` arrangements as a `2 × 3` matrix. -/
example : (arrSet 3 (fun v : Col 2 => if v = fun _ => true then 0 else 1)).card = 6 := by decide

/-- A histogram with a repeated column: `3! / 2! = 3` arrangements. -/
example : (arrSet 3 (fun v : Col 1 => if v 0 then 2 else 1)).card = 3 := by decide

/-- The multinomial count, in general. -/
example (k w : ℕ) (h : Col k → ℕ) (hs : size h = w) :
    (arrSet w h).card * ∏ v, (h v).factorial = w.factorial :=
  card_arrSet_mul_prod hs

/-- The multinomial count at a concrete histogram: `3 · 2! · 1! = 3!`. -/
example : (arrSet 3 (fun v : Col 1 => if v 0 then 2 else 1)).card *
    ∏ v : Col 1, ((if v 0 then 2 else 1 : ℕ)).factorial = (3 : ℕ).factorial :=
  card_arrSet_mul_prod (by decide)

/-! ### Column-permutation invariance of `λ` -/

private theorem arrW_congr {k N : ℕ} (h : Col k → ℕ) {X Y : Fin k → Fin N → Bool}
    (hXY : hist X = hist Y) :
    arrW h X = arrW h Y := by
  simp only [arrW, hXY]

/-- `λ_{k,m}` depends on a sample only through its two column histograms, so it is invariant
under column permutations ([She13] p. 35). -/
example (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (x y : LamSpace k m) (h1 : hist x.1 = hist y.1)
    (h2 : hist x.2 = hist y.2) : lam k m x = lam k m y := by
  simp only [lam_eq hk, lamA_eq hk hm, lamB_eq hk hm, arrW_congr _ h1, arrW_congr _ h2]

/-! ### Proposition 4.5 -/

/-- `k = 2`, `m = 1`, `i = 0`, `f = 1`, `f' = 0`. -/
example : nuCountA 2 1 true false (fun z => if z 0 then 0 else 1) =
    nuHistA 2 (Pof false 2 1 (fun z => if z 0 then 0 else 1) (fun _ => 0)) true false := by
  decide

/-- `k = 2`, `m = 1`, `i = 1`. -/
example : nuCountB true 2 1 true true (fun _ => 0) =
    nuHistB true 2 (Pof true 2 1 (fun _ => 1) (fun _ => 0)) true true := by
  decide

/-- `k = 2`, `m = 2`, `i = 1`, `f = 0`, `f' = 1`. -/
example : nuCountB true 2 2 false true (fun z => if z 0 then 1 else 0) =
    nuHistB true 2 (Pof true 2 2 (fun z => if z 0 then 3 else 2) (fun z => if z 0 then 1 else 0))
      false true := by
  decide

/-- `k = 2`, `m = 2`, `i = 0`: both matrices. -/
example : nuCountA 2 2 false false (fun z => if z 0 then 1 else 3) =
      nuHistA 2 (Pof false 2 2 (fun z => if z 0 then 1 else 3) (fun _ => 1)) false false ∧
    nuCountB false 2 2 false false (fun _ => 1) =
      nuHistB false 2 (Pof false 2 2 (fun z => if z 0 then 1 else 3) (fun _ => 1)) false false := by
  decide

/-- Proposition 4.5 in general (`k ≥ 2`). -/
example (k m : ℕ) (hk : 2 ≤ k) (i : Bool) (x : LamSpace k m) :
    nu i k m x = ∑ J : Col (k - 1) → Fin (2 * m), ∑ J' : Col (k - 1) → Fin m,
      wJ k m J J' * nuP i k m (Pof i k m (fun z => J z) (fun z => J' z)) x :=
  nu_eq_sum_nuP hk i x

/-- `P_1, P_2, P_4` contain no all-ones column. -/
example (i : Bool) (k m : ℕ) (J J' : Col (k - 1) → ℕ) :
    Pof i k m J J' 0 (allOnes (k - 1)) = 0 ∧ Pof i k m J J' 1 (allOnes (k - 1)) = 0 ∧
      Pof i k m J J' 3 (allOnes (k - 1)) = 0 :=
  Pof_allOnes i k m J J'

/-- Algorithm 3's histogram is the pattern-count histogram, at `k = 2`, `m = 2`. -/
example : nuCountA 2 2 true false (fun z => if z 0 then 0 else 2) =
    GA 2 2 true false (kapA 2 2 true false (fun z => if z 0 then 0 else 2)) := by
  decide

/-! ### `λ` and `ν` are probability distributions -/

example (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) : ∑ x : LamSpace k m, lam k m x = 1 := sum_lam hk hm

example (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (i : Bool) :
    ∑ x : LamSpace k m, nu i k m x = 1 := sum_nu hk i hm

example : ∑ x : LamSpace 2 1, lam 2 1 x = 1 := sum_lam (by norm_num) le_rfl

example : ∑ x : LamSpace 2 1, nu true 2 1 x = 1 ∧ ∑ x : LamSpace 2 1, nu false 2 1 x = 1 :=
  ⟨sum_nu (by norm_num) true le_rfl, sum_nu (by norm_num) false le_rfl⟩

example : ∑ J : Col 1 → Fin 2, ∑ J' : Col 1 → Fin 1, wJ 2 1 J J' = 1 := sum_wJ 2 1 le_rfl

/-! ### Lemma 4.9 -/

example (i : Bool) : ∑ x : LamSpace 2 2, |lam 2 2 x - nu i 2 2 x| ≤
    Real.sqrt (27 * 2 ^ 2 / (2 : ℕ)) :=
  lemma49 le_rfl i le_rfl

/-- At `m = 100` the bound is below the trivial `2`. -/
example (i : Bool) : ∑ x : LamSpace 2 100, |lam 2 100 x - nu i 2 100 x| < 2 := by
  refine lt_of_le_of_lt (lemma49 le_rfl i (by norm_num)) ?_
  rw [show (2 : ℝ) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-! ### Lemmas 4.10–4.11 -/

/-- The hypotheses of the tail lemmas are satisfiable: `α = 1/2`, `m = 16`. -/
example (S : Finset (LamSpace 2 16)) (hS : ∀ x ∈ S, ¬ IsGood 2 16 (1 / 2) x) :
    ∑ x ∈ S, lam 2 16 x ≤ 2 ^ (2 + 1) * Real.exp (-((1 / 2 : ℝ) ^ 2 * (16 : ℕ) / 24)) :=
  lemma410 (by norm_num) (by norm_num) (by norm_num) (by norm_num) S hS

example : ∑ J : Col (2 - 1) → Fin (2 * 16), ∑ J' : Col (2 - 1) → Fin 16,
    (if GoodJ 2 (1 / 2) 16 J J' then 0 else wJ 2 16 J J') ≤
      2 ^ (2 + 1) * Real.exp (-((1 / 2 : ℝ) ^ 2 * (16 : ℕ) / 24)) :=
  lemma411 (k := 2) (m := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `m' = ⌈(1 − α) m / 2⌉ = 4` at `α = 1/2`, `m = 16`. -/
example : mPrime (1 / 2) 16 = 4 := by
  unfold mPrime
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-! ### Theorem 4.12 -/

/-- The trivial branch: `k = 2`, `m = 1`, `α = 1/2` (`c α² m = 1/4096 ≤ 2`). -/
example (i : Bool) : ∃ (N : ℕ) (w : Fin N → ℝ) (P : Fin N → Fin 8 → Col (2 - 1) → ℕ)
    (lam₂ lam₃ : LamSpace 2 1 → ℝ),
    (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ 1 ∧
    (∀ j, InG i 2 1 (1 / 2) (P j) ∧ P j 0 (allOnes (2 - 1)) = 0 ∧
      P j 1 (allOnes (2 - 1)) = 0 ∧ P j 3 (allOnes (2 - 1)) = 0) ∧
    (∀ x, lam₂ x ≠ 0 → IsGood 2 1 (1 / 2) x) ∧
    ∑ x, |lam₂ x| ≤ Real.sqrt (2 ^ 2 / (1 / 1024 * (1 : ℕ))) +
      2 ^ 2 / (2 : ℝ) ^ (1 / 1024 * (1 / 2 : ℝ) ^ 2 * (1 : ℕ)) ∧
    ∑ x, |lam₃ x| ≤ 2 ^ 2 / (2 : ℝ) ^ (1 / 1024 * (1 / 2 : ℝ) ^ 2 * (1 : ℕ)) ∧
    ∀ x, lam 2 1 x = ∑ j, w j * nuP i 2 1 (P j) x + lam₂ x + lam₃ x :=
  lambdaDecomposition_explicit (by norm_num) (by norm_num) le_rfl le_rfl i

example : (1 / 1024 : ℝ) * (1 / 2) ^ 2 * (1 : ℕ) ≤ (2 : ℕ) := by norm_num

/-- The conical branch: `k = 2`, `m = 10⁵`, `α = 1/2` (`c α² m ≈ 24.4 > 2`). -/
example (i : Bool) : ∃ (N : ℕ) (w : Fin N → ℝ) (P : Fin N → Fin 8 → Col (2 - 1) → ℕ)
    (lam₂ lam₃ : LamSpace 2 100000 → ℝ),
    (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ 1 ∧
    (∀ j, InG i 2 100000 (1 / 2) (P j) ∧ P j 0 (allOnes (2 - 1)) = 0 ∧
      P j 1 (allOnes (2 - 1)) = 0 ∧ P j 3 (allOnes (2 - 1)) = 0) ∧
    (∀ x, lam₂ x ≠ 0 → IsGood 2 100000 (1 / 2) x) ∧
    ∑ x, |lam₂ x| ≤ Real.sqrt (2 ^ 2 / (1 / 1024 * (100000 : ℕ))) +
      2 ^ 2 / (2 : ℝ) ^ (1 / 1024 * (1 / 2 : ℝ) ^ 2 * (100000 : ℕ)) ∧
    ∑ x, |lam₃ x| ≤ 2 ^ 2 / (2 : ℝ) ^ (1 / 1024 * (1 / 2 : ℝ) ^ 2 * (100000 : ℕ)) ∧
    ∀ x, lam 2 100000 x = ∑ j, w j * nuP i 2 100000 (P j) x + lam₂ x + lam₃ x :=
  lambdaDecomposition_explicit (by norm_num) (by norm_num) le_rfl (by norm_num) i

example : ((2 : ℕ) : ℝ) < 1 / 1024 * (1 / 2) ^ 2 * (100000 : ℕ) := by norm_num

/-- The exponential comparison used in the conical branch. -/
example : 4 * Real.exp (-((3000 : ℝ) / 24)) * (2 : ℝ) ^ (1 / 1024 * (3000 : ℝ)) ≤ 1 :=
  exp_tail_le (by norm_num)

/-- The pinned statement. -/
example : LambdaDecomposition := lambdaDecomposition

end CommunicationComplexityChecks.DisjRandStatistics
