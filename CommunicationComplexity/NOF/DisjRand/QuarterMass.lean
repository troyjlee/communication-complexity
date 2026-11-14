import CommunicationComplexity.NOF.DisjDet.Main
import CommunicationComplexity.NOF.Walsh
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The mass bound behind [She12]'s `Ω((n / 4^k)^{1/4})`

Stage A of `NOF_DISJ_RAND_PLAN.md` (§4, Stage A), first half: the counting and Fourier estimates
for the witness of `NOF/DisjRand/Quarter.lean`. Sources: [She12] A. Sherstov, *The multiparty
communication complexity of set disjointness*, STOC 2012 (the block discrepancy bound is its
Theorem 4.2); the block distribution is `µ` of [RY15] A. Rao and A. Yehudayoff, *Simplified lower
bounds on the multiparty communication complexity of disjointness*, CCC 2015, Figure 1. [She13]
(Corollary 4.19) is not used here.

The setting is that of `NOF/DisjDet/Interfaces.lean`: players `Option (Fin p)` (the free player
`none` and the `p` constrained players `some j`), pairwise disjoint blocks `B : I → Finset U`, a
default `y` off the blocks, and the valid inputs `V = validSet B y`: exactly one common element
of the constrained players in each block.

## Main results

* `meetBits B x : I → Bool`: bit `i` is `true` when the `p + 1` sets meet in block `i` (block `i`
  is not disjoint). Block `i` is disjoint exactly when bit `i` is `false`; with `false` padding
  off the blocks (the layout of `Quarter.lean`), the whole input is disjoint exactly when every
  bit is `false`.
* **The meeting bits are uniform** (`two_pow_mul_card_meetBits_eq`,
  `two_pow_mul_sum_meetBits`): every bit vector is taken by a `2^{−|I|}` fraction of `V`. The
  count factorizes over the blocks (`sum_validSet_prod`), and in each block toggling the free
  player's bit at the common element swaps meeting and disjoint configurations
  (`two_mul_card_blockValid_meet`).
* **Sub-block correlations** (`subBlock_bound`, plan Stage A, step 2): for every `T ⊆ I` and
  every cylinder intersection `C`,
  `(Σ_{x ∈ V} 1_C(x) ∏_{i ∈ T} σᵢ(x))² ∏_{i ∈ T} |Bᵢ| ≤ |V|² (2^p − 1)^{2|T|}`, with `σᵢ` the sign
  of block `i`. Group `V` by the restriction to the blocks outside `T` (`resetOn` resets the
  blocks in `T` to `y`). Each class is `validSet (B restricted to T) w` for a default `w` that
  agrees with the class off the blocks of `T` (`filter_resetOn_eq`), so the block discrepancy
  bound `disjBlockDiscBound` with index type `T` and default `w` bounds it. The class bounds are
  compared through square roots (`Real.sqrt` of nonnegative numbers only) and summed. At `T = I`
  this is `disjBlockDiscBound` itself. For blocks of size `L²`, `abs_sum_blockSign_le` reads
  `|Σ_{x ∈ V} 1_C(x) ∏_{i ∈ T} σᵢ(x)| ≤ |V| ε^{|T|}` with `ε = (2^p − 1) / L`.
* `chi_meetBits`: the Walsh character `chi T` of the meeting bits is `(−1)^{|T|} ∏_{i ∈ T} σᵢ`.
* **The mass bound** (`two_pow_mul_abs_sum_le`, plan Stage A, step 4): let `ψ` on `{0,1}^m` have
  `Σ |ψ| = 1` and be orthogonal to every character of degree `≤ D`. For `m` blocks of size `L²`
  and every cylinder intersection `C`,
  `2^m |Σ_{x ∈ V} 1_C(x) ψ(meetBits x)| ≤ |V| Σ_{|T| > D} ε^{|T|}`. Expand `ψ = Σ_T ψ̂_T chi_T`
  (`Walsh.expansion`), with `ψ̂_T = 0` for `|T| ≤ D` and `|ψ̂_T| ≤ 2^{−m}`.
* **The tail** (`sum_tail_le`, plan Stage A, step 5): if `8 ε m ≤ D`, then
  `Σ_{|T| > D} ε^{|T|} ≤ 2^{−D}`. Instead of `C(m, s) ≤ (e m / s)^s`, a Chernoff-type estimate:
  `4^D Σ_{|T| > D} ε^{|T|} ≤ Σ_T (4ε)^{|T|} = (1 + 4ε)^m ≤ e^{4εm} ≤ e^{D/2} ≤ 2^D`.

Helpers live in the namespace `DisjRand.Quarter`. Every division is by a quantity proved
positive.
-/

namespace CommunicationComplexity.NOF.DisjRand.Quarter

open CommunicationComplexity Finset DisjDet
open scoped BigOperators

variable {p : ℕ} {U I : Type}

/-! ### The meeting bits and their uniformity -/

/-- **The meeting bits**: bit `i` is `true` when the `p + 1` sets meet in block `i`, that is,
some element of `B i` lies in every player's set. -/
def meetBits (B : I → Finset U) (x : Inp p U) (i : I) : Bool :=
  decide (∃ u ∈ B i, ∀ j, x j u = true)

theorem meetBits_def (B : I → Finset U) (x : Inp p U) (i : I) :
    meetBits B x i = decide (∃ u ∈ B i, ∀ j, x j u = true) :=
  rfl

/-- The meeting bit of block `i` depends only on the coordinates in `B i`. -/
theorem meetBits_congr {B : I → Finset U} {x x' : Inp p U} {i : I}
    (h : ∀ j, ∀ u ∈ B i, x j u = x' j u) : meetBits B x i = meetBits B x' i :=
  decide_eq_decide.mpr (exists_congr fun u => and_congr_right fun hu =>
    forall_congr' fun j => by rw [h j u hu])

/-- **Half of the configurations of a block meet, half are disjoint**, for either value `b` of
the meeting bit. -/
theorem two_mul_card_blockValid_meet [Fintype U] [DecidableEq U] (B : Finset U) (b : Bool) :
    2 * ((blockValid B : Finset (Inp p U)).filter fun x =>
        decide (∃ u ∈ B, ∀ j, x j u = true) = b).card =
      (blockValid B : Finset (Inp p U)).card := by
  cases b
  · have h : ((blockValid B : Finset (Inp p U)).filter fun x =>
        decide (∃ u ∈ B, ∀ j, x j u = true) = false) =
          (blockValid B : Finset (Inp p U)).filter fun x => ¬ ∃ u ∈ B, ∀ j, x j u = true :=
      filter_congr fun x _ => decide_eq_false_iff_not
    rw [h]
    exact two_mul_card_blockValid_disjoint B
  · have h : ((blockValid B : Finset (Inp p U)).filter fun x =>
        decide (∃ u ∈ B, ∀ j, x j u = true) = true) =
          (blockValid B : Finset (Inp p U)).filter fun x => ∃ u ∈ B, ∀ j, x j u = true :=
      filter_congr fun x _ => decide_eq_true_iff
    rw [h, Blocks.card_blockValid_disjoint_eq]
    exact two_mul_card_blockValid_disjoint B

/-- **The meeting bits are uniform** on the valid inputs: for pairwise disjoint blocks, each bit
vector `b` is taken by exactly a `2^{−|I|}` fraction of `validSet B y`. -/
theorem two_pow_mul_card_meetBits_eq [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
    {B : I → Finset U} (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (y : Inp p U)
    (b : I → Bool) :
    2 ^ Fintype.card I * ((validSet B y).filter fun x => meetBits B x = b).card =
      (validSet B y).card := by
  have h := Blocks.sum_validSet_prod' (R := ℕ) hB y
    (fun i x => if meetBits B x i = b i then 1 else 0) fun i x x' h => by
      rw [meetBits_congr (i := i) h]
  simp only [Fintype.prod_boole] at h
  rw [← card_filter] at h
  have hf : ((validSet B y).filter fun x => meetBits B x = b) =
      (validSet B y).filter fun x => ∀ i, meetBits B x i = b i :=
    filter_congr fun x _ => funext_iff
  rw [hf, h, card_validSet hB, ← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← card_filter]
  exact two_mul_card_blockValid_meet (B i) (b i)

/-- **Averages of functions of the meeting bits**: `2^{|I|} Σ_{x ∈ V} g(meetBits x) = |V| Σ_b g(b)`,
i.e. under the uniform distribution on `V` the meeting bits are uniform on `{0,1}^I`. -/
theorem two_pow_mul_sum_meetBits [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
    {B : I → Finset U} (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (y : Inp p U)
    (g : (I → Bool) → ℝ) :
    2 ^ Fintype.card I * ∑ x ∈ validSet B y, g (meetBits B x) =
      ((validSet B y).card : ℝ) * ∑ b, g b := by
  rw [← sum_fiberwise (validSet B y) (meetBits B) fun x => g (meetBits B x), mul_sum, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]
  have h : (2 : ℝ) ^ Fintype.card I * ((validSet B y).filter fun x => meetBits B x = b).card =
      (validSet B y).card := by
    exact_mod_cast two_pow_mul_card_meetBits_eq hB y b
  rw [← h]
  ring

/-! ### Sub-block correlations -/

/-- Reset the blocks indexed by `T` to the default `y`: the restriction of `x` to the rest. -/
def resetOn [DecidableEq U] (B : I → Finset U) (T : Finset I) (y x : Inp p U) : Inp p U :=
  fun j u => if ∃ i ∈ T, u ∈ B i then y j u else x j u

theorem resetOn_def [DecidableEq U] (B : I → Finset U) (T : Finset I) (y x : Inp p U) :
    resetOn B T y x = fun j u => if ∃ i ∈ T, u ∈ B i then y j u else x j u :=
  rfl

/-- **The classes of the restriction off `T`.** For `x₀ ∈ V`, the valid inputs that agree with
`x₀` off the blocks of `T` form `validSet` of the blocks of `T`, with the default
`resetOn B T y x₀`. -/
theorem filter_resetOn_eq [Fintype U] [DecidableEq U] [Fintype I] {B : I → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (y : Inp p U) (T : Finset I)
    {x₀ : Inp p U} (hx₀ : x₀ ∈ validSet B y) :
    (validSet B y).filter (fun x => resetOn B T y x = resetOn B T y x₀) =
      validSet (fun i : T => B i) (resetOn B T y x₀) := by
  rw [mem_validSet] at hx₀
  ext x
  rw [mem_filter, mem_validSet, mem_validSet]
  constructor
  · rintro ⟨⟨-, hcom⟩, hr⟩
    refine ⟨fun u hu j => ?_, fun i => hcom i⟩
    have hu' : ¬ ∃ i ∈ T, u ∈ B i := fun ⟨i, hi, hui⟩ => hu ⟨i, hi⟩ hui
    have h := congrFun (congrFun hr j) u
    simp only [resetOn, ite_eq_right hu'] at h
    simp only [resetOn, ite_eq_right hu']
    exact h
  · rintro ⟨hoff, hcom⟩
    -- Off the blocks of `T`, `x` agrees with `x₀`.
    have hagree : ∀ u, (¬ ∃ i ∈ T, u ∈ B i) → ∀ j, x j u = x₀ j u := by
      intro u hu j
      rw [hoff u (fun i hui => hu ⟨i, i.2, hui⟩) j, resetOn, ite_eq_right hu]
    refine ⟨⟨fun u hu j => ?_, fun i => ?_⟩, ?_⟩
    · rw [hagree u (fun ⟨i, _, hui⟩ => hu i hui) j]
      exact hx₀.1 u hu j
    · by_cases hi : i ∈ T
      · exact hcom ⟨i, hi⟩
      · have hnot : ∀ u ∈ B i, ¬ ∃ i' ∈ T, u ∈ B i' := by
          rintro u hu ⟨i', hi', hu'⟩
          have hne : i ≠ i' := fun h => hi (h ▸ hi')
          exact Finset.disjoint_left.mp (hB hne) hu hu'
        rw [Blocks.common_congr fun j u hu => hagree u (hnot u hu) (some j)]
        exact hx₀.2 i
    · funext j u
      by_cases hu : ∃ i ∈ T, u ∈ B i
      · simp only [resetOn, ite_eq_left hu]
      · simp only [resetOn, ite_eq_right hu]
        exact hagree u hu j

/-- **Sub-block correlations** (plan Stage A, step 2). For pairwise disjoint blocks, a set `T` of
blocks and a cylinder intersection `C`, the correlation of `1_C` with the product of the signs of
the blocks in `T` satisfies
`(Σ_{x ∈ V} 1_C(x) ∏_{i ∈ T} σᵢ(x))² ∏_{i ∈ T} |Bᵢ| ≤ |V|² (2^p − 1)^{2|T|}`, `V = validSet B y`.
At `T = univ` this is `DisjBlockDiscBound`. -/
theorem subBlock_bound [Fintype U] [DecidableEq U] [Fintype I] {B : I → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (y : Inp p U) (T : Finset I)
    (C : Set (Inp p U)) (hC : IsCylIntersection C) :
    (∑ x ∈ validSet B y, C.indicator (blockSign fun i : T => B i) x) ^ 2 *
        ∏ i ∈ T, ((B i).card : ℝ) ≤
      ((validSet B y).card : ℝ) ^ 2 * ((2 : ℝ) ^ p - 1) ^ (2 * T.card) := by
  classical
  set V := validSet B y with hV
  set r := resetOn B T y with hr
  set f := C.indicator (blockSign fun i : T => B i) with hf
  set P := ∏ i ∈ T, ((B i).card : ℝ) with hP
  set A := ((2 : ℝ) ^ p - 1) ^ (2 * T.card) with hA
  have hP0 : 0 ≤ P := prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hA0 : 0 ≤ A := by
    rw [hA, pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hBT : Pairwise fun i i' : T => Disjoint (B i) (B i') :=
    fun i i' h => hB fun h' => h (Subtype.ext h')
  -- Each class satisfies the block discrepancy bound, compared through square roots.
  have hfib : ∀ w ∈ V.image r,
      |∑ x ∈ V.filter (fun x => r x = w), f x| * Real.sqrt P ≤
        ((V.filter fun x => r x = w).card : ℝ) * Real.sqrt A := by
    intro w hw
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hw
    rw [filter_resetOn_eq hB y T hx₀]
    have h := disjBlockDiscBound p (fun i : T => B i) (r x₀) C hBT hC
    rw [Fintype.card_coe, prod_coe_sort T fun i => ((B i).card : ℝ)] at h
    have h' := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      Real.sqrt_sq (Nat.cast_nonneg _)] at h'
  have hmaps : ∀ x ∈ V, r x ∈ V.image r := fun x hx => mem_image_of_mem r hx
  have hcard : (V.card : ℝ) = ∑ w ∈ V.image r, ((V.filter fun x => r x = w).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise fun x hx => mem_coe.mpr (hmaps x (mem_coe.mp hx))
  have hsum : |∑ x ∈ V, f x| * Real.sqrt P ≤ (V.card : ℝ) * Real.sqrt A := by
    rw [← sum_fiberwise_of_maps_to hmaps f, hcard, sum_mul]
    calc |∑ w ∈ V.image r, ∑ x ∈ V with r x = w, f x| * Real.sqrt P
        ≤ (∑ w ∈ V.image r, |∑ x ∈ V with r x = w, f x|) * Real.sqrt P :=
          mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)
      _ = ∑ w ∈ V.image r, |∑ x ∈ V with r x = w, f x| * Real.sqrt P := sum_mul _ _ _
      _ ≤ _ := sum_le_sum hfib
  have h2 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hsum 2
  rwa [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hP0, Real.sq_sqrt hA0] at h2

/-- `2^p − 1 ≥ 0`. -/
theorem two_pow_sub_one_nonneg (p : ℕ) : (0 : ℝ) ≤ 2 ^ p - 1 :=
  sub_nonneg.mpr (one_le_pow₀ (by norm_num))

/-- **Sub-block correlations for blocks of size `L²`**:
`|Σ_{x ∈ V} 1_C(x) ∏_{i ∈ T} σᵢ(x)| ≤ |V| ε^{|T|}` with `ε = (2^p − 1) / L`. -/
theorem abs_sum_blockSign_le [Fintype U] [DecidableEq U] [Fintype I] {B : I → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) {L : ℕ} (hL : 0 < L)
    (hcard : ∀ i, (B i).card = L ^ 2) (y : Inp p U) (T : Finset I) (C : Set (Inp p U))
    (hC : IsCylIntersection C) :
    |∑ x ∈ validSet B y, C.indicator (blockSign fun i : T => B i) x| ≤
      ((validSet B y).card : ℝ) * (((2 : ℝ) ^ p - 1) / L) ^ T.card := by
  have h := subBlock_bound hB y T C hC
  rw [prod_congr rfl fun i _ => by rw [hcard i], prod_const] at h
  set S := ∑ x ∈ validSet B y, C.indicator (blockSign fun i : T => B i) x
  set N := ((validSet B y).card : ℝ)
  set a := (2 : ℝ) ^ p - 1 with ha
  have ha0 : 0 ≤ a := two_pow_sub_one_nonneg p
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 : (|S| * (L : ℝ) ^ T.card) ^ 2 ≤ (N * a ^ T.card) ^ 2 := by
    calc (|S| * (L : ℝ) ^ T.card) ^ 2 = S ^ 2 * (((L ^ 2 : ℕ) : ℝ)) ^ T.card := by
          push_cast
          rw [mul_pow, sq_abs, ← pow_mul, ← pow_mul, mul_comm T.card 2]
      _ ≤ N ^ 2 * a ^ (2 * T.card) := h
      _ = (N * a ^ T.card) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm T.card 2]
  have h2 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1
  rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
  exact h2

/-- **Characters of the meeting bits**: `chi_T(meetBits x) = (−1)^{|T|} ∏_{i ∈ T} σᵢ(x)`, where
`∏_{i ∈ T} σᵢ` is the block sign of the blocks in `T`. -/
theorem chi_meetBits {m : ℕ} (B : Fin m → Finset U) (T : Finset (Fin m)) (x : Inp p U) :
    chi T (meetBits B x) = (-1) ^ T.card * blockSign (fun i : T => B i) x := by
  rw [chi_def, blockSign_def,
    prod_coe_sort T fun i => if ∃ u ∈ B i, ∀ j, x j u = true then (1 : ℝ) else -1, ← prod_neg]
  refine prod_congr rfl fun t _ => ?_
  by_cases h : ∃ u ∈ B t, ∀ j, x j u = true
  · rw [ite_eq_left h, meetBits_def, decide_eq_true h]
    norm_num
  · rw [ite_eq_right h, meetBits_def, decide_eq_false h]
    norm_num

/-! ### The mass bound -/

/-- **The mass bound** (plan Stage A, step 4). Let `ψ` on `{0,1}^m` have `Σ |ψ| = 1` and be
orthogonal to every Walsh character of degree at most `D`. For `m` pairwise disjoint blocks of
size `L²` and every cylinder intersection `C`,
`2^m |Σ_{x ∈ V} 1_C(x) ψ(meetBits x)| ≤ |V| Σ_{|T| > D} ε^{|T|}` with `ε = (2^p − 1) / L`. -/
theorem two_pow_mul_abs_sum_le [Fintype U] [DecidableEq U] {m L D : ℕ} {B : Fin m → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (hL : 0 < L)
    (hcard : ∀ i, (B i).card = L ^ 2) (y : Inp p U) (ψ : (Fin m → Bool) → ℝ)
    (hψ : ∑ z, |ψ z| = 1) (horth : ∀ T : Finset (Fin m), T.card ≤ D → ∑ z, ψ z * chi T z = 0)
    (C : Set (Inp p U)) (hC : IsCylIntersection C) :
    2 ^ m * |∑ x ∈ validSet B y, C.indicator (fun x => ψ (meetBits B x)) x| ≤
      ((validSet B y).card : ℝ) *
        ∑ T : Finset (Fin m), if D < T.card then (((2 : ℝ) ^ p - 1) / L) ^ T.card else 0 := by
  set V := validSet B y
  set ε := ((2 : ℝ) ^ p - 1) / L
  set b : Finset (Fin m) → ℝ := fun T =>
    ∑ x ∈ V, C.indicator (fun x => chi T (meetBits B x)) x with hb
  -- Expand `ψ` in the Walsh basis.
  have hpt : ∀ x, C.indicator (fun x => ψ (meetBits B x)) x =
      ∑ T, Walsh.coeff ψ T * C.indicator (fun x => chi T (meetBits B x)) x := by
    intro x
    by_cases hx : x ∈ C
    · rw [Set.indicator_of_mem hx, Walsh.expansion ψ (meetBits B x)]
      exact sum_congr rfl fun T _ => by rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      exact (sum_eq_zero fun T _ => by rw [Set.indicator_of_notMem hx, mul_zero]).symm
  have hexp : ∑ x ∈ V, C.indicator (fun x => ψ (meetBits B x)) x =
      ∑ T, Walsh.coeff ψ T * b T := by
    rw [sum_congr rfl fun x _ => hpt x, sum_comm]
    exact sum_congr rfl fun T _ => (mul_sum _ _ _).symm
  -- The correlation with each character, by the sub-block bound.
  have hbT : ∀ T, |b T| ≤ (V.card : ℝ) * ε ^ T.card := by
    intro T
    have h : b T = (-1) ^ T.card *
        ∑ x ∈ V, C.indicator (blockSign fun i : T => B i) x := by
      rw [hb, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ C
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, chi_meetBits]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
    rw [h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_sum_blockSign_le hB hL hcard y T C hC
  have hterm : ∀ T : Finset (Fin m), 2 ^ m * |Walsh.coeff ψ T * b T| ≤
      (V.card : ℝ) * if D < T.card then ε ^ T.card else 0 := by
    intro T
    by_cases hT : D < T.card
    · rw [ite_eq_left hT, abs_mul]
      have hc := Walsh.abs_coeff_le ψ T
      rw [hψ, mul_one] at hc
      have hc' : 2 ^ m * |Walsh.coeff ψ T| ≤ 1 := by
        rw [← mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ m ≠ 0)]
        exact mul_le_mul_of_nonneg_left hc (by positivity)
      calc 2 ^ m * (|Walsh.coeff ψ T| * |b T|) = (2 ^ m * |Walsh.coeff ψ T|) * |b T| := by ring
        _ ≤ 1 * ((V.card : ℝ) * ε ^ T.card) :=
          mul_le_mul hc' (hbT T) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [ite_eq_right hT, Walsh.coeff_eq_zero ψ T (horth T (not_lt.mp hT))]
      simp
  rw [hexp, mul_sum]
  calc 2 ^ m * |∑ T, Walsh.coeff ψ T * b T| ≤ 2 ^ m * ∑ T, |Walsh.coeff ψ T * b T| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ T, 2 ^ m * |Walsh.coeff ψ T * b T| := mul_sum _ _ _
    _ ≤ _ := sum_le_sum fun T _ => hterm T

/-! ### The tail -/

/-- `e^{D/2} ≤ 2^D`, since `e ≤ 4`. -/
theorem exp_half_le_two_pow (D : ℕ) : Real.exp (D / 2) ≤ 2 ^ D := by
  have h : Real.exp (D / 2) ^ 2 ≤ ((2 : ℝ) ^ D) ^ 2 := by
    rw [← Real.exp_nat_mul, ← pow_mul, pow_mul',
      show ((2 : ℕ) : ℝ) * (D / 2) = D * 1 by push_cast; ring, Real.exp_nat_mul]
    have h3 : Real.exp 1 ≤ 2 ^ 2 := by linarith [Real.exp_one_lt_three]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le h3 D
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by positivity) two_ne_zero).mp h

/-- **The tail** (plan Stage A, step 5): if `ε ≥ 0` and `8 ε m ≤ D`, then
`Σ_{|T| > D} ε^{|T|} ≤ 2^{−D}`. Proof: `4^D Σ_{|T| > D} ε^{|T|} ≤ Σ_T (4ε)^{|T|} = (1 + 4ε)^m`,
and `(1 + 4ε)^m ≤ e^{4εm} ≤ e^{D/2} ≤ 2^D`. -/
theorem sum_tail_le {m D : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (h : 8 * ε * m ≤ D) :
    ∑ T : Finset (Fin m), (if D < T.card then ε ^ T.card else 0) ≤ 1 / 2 ^ D := by
  have hterm : ∀ T : Finset (Fin m),
      4 ^ D * (if D < T.card then ε ^ T.card else 0) ≤ (4 * ε) ^ T.card := by
    intro T
    by_cases hT : D < T.card
    · rw [ite_eq_left hT, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hT.le)
        (pow_nonneg hε _)
    · rw [ite_eq_right hT, mul_zero]
      positivity
  have hbin : ∑ T : Finset (Fin m), (4 * ε) ^ T.card = (4 * ε + 1) ^ m := by
    have := sum_pow_mul_eq_add_pow (4 * ε) 1 (univ : Finset (Fin m))
    simp only [one_pow, mul_one, powerset_univ, card_univ, Fintype.card_fin] at this
    exact this
  have hexp : (4 * ε + 1) ^ m ≤ 2 ^ D := by
    calc (4 * ε + 1) ^ m ≤ Real.exp (4 * ε) ^ m :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) m
      _ = Real.exp (m * (4 * ε)) := (Real.exp_nat_mul _ m).symm
      _ ≤ Real.exp (D / 2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2 ^ D := exp_half_le_two_pow D
  have h4 : (4 : ℝ) ^ D = 2 ^ D * 2 ^ D := by rw [← mul_pow]; norm_num
  have hsum : 4 ^ D * ∑ T : Finset (Fin m), (if D < T.card then ε ^ T.card else 0) ≤ 2 ^ D := by
    rw [mul_sum]
    exact (sum_le_sum fun T _ => hterm T).trans (hbin.le.trans hexp)
  rw [h4, mul_assoc] at hsum
  have h2 : (0 : ℝ) < 2 ^ D := by positivity
  rw [le_div_iff₀ h2]
  nlinarith

end CommunicationComplexity.NOF.DisjRand.Quarter
