import CommunicationComplexity.NOF.Walsh
import CommunicationComplexity.NOF.CubeBound
import CommunicationComplexity.NOF.GIP
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The pattern-tensor bound

Stage 9 of `NOF_PLAN.md` (route §2.8): [LS09] Lemma 8.2, in the normalized form
`PatternTensorBound`. `patternTensorBound_of` derives it from the cube bound, which it takes as a
hypothesis (`CubeBound`, proved in `NOF/CubeBound.lean`).

Let `Q(w) = v(select w)` on the inputs `w : ∀ i, PatIn p m M i`: player `none` holds a table
`Fin m → (Fin p → Fin M) → Bool`, player `some i` holds pointers `Fin m → Fin M`. The pointers of
`w` at index `t` are `Pattern.ptrs w t : Fin p → Fin M`.

## Route

1. **Cube bound** with `i₀ = none`: since `|Option (Fin p)| − 1 = p`,
   `|𝔼 1_C Q|^{2^p} ≤ 𝔼_{a,b} |𝔼_z ∏_{U ⊆ univ.erase none} Q(update (U.piecewise b a) none z)|`.
   The input types are nonempty: if `m = 0` the theorem is proved directly (orthogonality to
   `chi ∅` forces `v = 0`), and if `m ≥ 1` the hypothesis `2 e p 2^{2^p} m ≤ d M` forces `M ≥ 1`.
2. **One pair of pointer tuples** (`Pattern.abs_expect_corner_le`). Corner `U` reads the table
   entry `(t, Pattern.cornerPtrs a b U t)` at index `t` (`Pattern.select_update`). Off the
   *degenerate set* `D(a, b) = {t | ∃ i, a_i(t) = b_i(t)}` (`Pattern.degSet`) distinct corners
   read distinct entries (`Pattern.cornerPtrs_injective`), so `Walsh.abs_expect_prod_le` gives
   `|𝔼_z ∏_U Q| ≤ (∑_{T ⊆ D} |v̂_T|)^{2^p}`; there are `2^p` corners (`Pattern.card_corners`).
3. **Coefficients** (`Pattern.pow_sum_coeff_le`). `∑_{T ⊆ D} |v̂_T|` is `0` if `|D| ≤ d`, and at
   most `2^{|D|} 2^{−m}` otherwise. So its `2^p`-th power is at most
   `2^{−m 2^p} ∑_{S, |S| > d} (2^{2^p})^{|S|} [S ⊆ D]` (the term `S = D`).
4. **Degeneracy probability** (`Pattern.expect_subset_degSet_le`). For fixed `a` and `S`,
   `Pr_b[S ⊆ D(a, b)] ≤ (p/M)^{|S|}`: `[S ⊆ D] ≤ ∏_{t ∈ S} ∑_i [a_i(t) = b_i(t)]` (union bound),
   the pointer columns of `b` are independent and uniform (`Pattern.expect_ptrs`, after splitting
   `b` into its table and its transposed pointers with `Pattern.splitEquiv`;
   `GIP.expect_pi_prod`), and `Pr[a_i(t) = b_i(t)] = 1/M` (`Cube.expect_comp_eval`).
5. **Summing** (`Pattern.sum_card_gt_le`). With `r = 2^{2^p} p / M`,
   `∑_{|S| > d} r^{|S|} = ∑_{g > d} C(m, g) r^g ≤ ∑_{g > d} (e m r / g)^g ≤ ∑_{g > d} 2^{−g}
   ≤ 2^{−d}`, using `C(m, g) ≤ m^g / g!` (`Nat.choose_le_pow_div`), `g^g / g! ≤ e^g`
   (`Real.pow_div_factorial_le_exp`), `e m r / g ≤ e m r / d ≤ 1/2`, and the geometric tail
   `geom_sum_Ico_le_of_lt_one`. Steps 2–5 give `Pattern.cornerAvg_le`:
   `𝔼_{a,b} |𝔼_z ∏_U Q| ≤ 2^{−m 2^p} 2^{−d}`.
6. **Root** (`Pattern.le_rpow_of_pow_le`): both sides are nonnegative, so
   `|𝔼 1_C Q| ≤ 2^{−m} 2^{−d/2^p}`.

The plan's even-multiplicity identity is replaced by the odd-variable identity
(`Walsh.expect_prod_sg_eq_zero`), which suffices.
-/

namespace CommunicationComplexity.NOF

open Finset
open scoped BigOperators

namespace Pattern

variable {p m M : ℕ}

/-! ### Pointers, corners and the degenerate set -/

/-- With `M ≥ 1`, every input type is nonempty. -/
theorem nonempty (hM : 0 < M) : ∀ i, Nonempty (PatIn p m M i)
  | none => ⟨fun _ _ => false⟩
  | some _ => ⟨fun _ => ⟨0, hM⟩⟩

/-- The pointers of `w` at index `t`: `(y 0 t, …, y (p − 1) t)`. -/
def ptrs (w : ∀ i, PatIn p m M i) (t : Fin m) : Fin p → Fin M :=
  fun i => (w (some i) : Fin m → Fin M) t

theorem select_eq_ptrs (w : ∀ i, PatIn p m M i) (t : Fin m) :
    select w t = (w none : Fin m → (Fin p → Fin M) → Bool) t (ptrs w t) :=
  rfl

/-- Replacing the table of `f` by `z`: the selected entries are `z t (ptrs f t)`. -/
theorem select_update (f : ∀ i, PatIn p m M i) (z : PatIn p m M none) :
    select (Function.update f none z) =
      fun t => (z : Fin m → (Fin p → Fin M) → Bool) t (ptrs f t) := by
  funext t
  rw [select_apply, Function.update_self]
  exact congrArg _ (funext fun i => congrFun (Function.update_of_ne (Option.some_ne_none i) z f) t)

/-- The **degenerate set** of two inputs: the indices `t` at which some pointer of `a` agrees
with the corresponding pointer of `b`. Only the pointers matter. -/
def degSet (a b : ∀ i, PatIn p m M i) : Finset (Fin m) :=
  univ.filter fun t => ∃ i, ptrs a t i = ptrs b t i

theorem mem_degSet {a b : ∀ i, PatIn p m M i} {t : Fin m} :
    t ∈ degSet a b ↔ ∃ i, ptrs a t i = ptrs b t i := by
  simp [degSet]

/-- The corners of the cube: the subsets of the pointer players. -/
abbrev corners (p : ℕ) : Finset (Finset (Option (Fin p))) :=
  (univ.erase none).powerset

/-- There are `2^p` corners. -/
theorem card_corners (p : ℕ) : Fintype.card (corners p) = 2 ^ p := by
  rw [Fintype.card_coe, card_powerset, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_option, Fintype.card_fin, Nat.add_sub_cancel]

/-- The pointers that corner `U` reads at index `t`: those of `b` for the players in `U`, those
of `a` for the others. -/
def cornerPtrs (a b : ∀ i, PatIn p m M i) (U : corners p) (t : Fin m) : Fin p → Fin M :=
  ptrs (U.1.piecewise b a) t

/-- **A nondegenerate index separates the corners**: off `D(a, b)`, distinct corners read
distinct pointer tuples. -/
theorem cornerPtrs_injective (a b : ∀ i, PatIn p m M i) (t : Fin m) (ht : t ∉ degSet a b) :
    Function.Injective fun U : corners p => cornerPtrs a b U t := by
  intro U U' h
  have hnd : ∀ i, ptrs a t i ≠ ptrs b t i := fun i hi => ht (mem_degSet.mpr ⟨i, hi⟩)
  have hU := mem_powerset.mp U.2
  have hU' := mem_powerset.mp U'.2
  apply Subtype.ext
  ext j
  cases j with
  | none =>
    constructor <;> intro hj
    · exact absurd (hU hj) (by simp)
    · exact absurd (hU' hj) (by simp)
  | some i =>
    have hi : ((U.1.piecewise b a) (some i) : Fin m → Fin M) t =
        ((U'.1.piecewise b a) (some i) : Fin m → Fin M) t := congrFun h i
    by_cases h1 : some i ∈ U.1 <;> by_cases h2 : some i ∈ U'.1
    · exact iff_of_true h1 h2
    · rw [piecewise_eq_of_mem _ _ _ h1, piecewise_eq_of_notMem _ _ _ h2] at hi
      exact absurd hi.symm (hnd i)
    · rw [piecewise_eq_of_notMem _ _ _ h1, piecewise_eq_of_mem _ _ _ h2] at hi
      exact absurd hi (hnd i)
    · exact iff_of_false h1 h2

/-! ### One pair of pointer tuples -/

/-- **The corner product for fixed pointers**:
`|𝔼_z ∏_U v(select (corner U))| ≤ (∑_{T ⊆ D(a,b)} |v̂_T|)^{2^p}`. -/
theorem abs_expect_corner_le (v : (Fin m → Bool) → ℝ) (a b : ∀ i, PatIn p m M i) :
    |𝔼 z : PatIn p m M none, ∏ U ∈ (univ.erase none).powerset,
        v (select (Function.update (U.piecewise b a) none z))| ≤
      (∑ T ∈ (degSet a b).powerset, |Walsh.coeff v T|) ^ 2 ^ p := by
  have h1 : (𝔼 z : PatIn p m M none, ∏ U ∈ (univ.erase none).powerset,
        v (select (Function.update (U.piecewise b a) none z))) =
      𝔼 z : Fin m → (Fin p → Fin M) → Bool,
        ∏ U : corners p, v (fun t => z t (cornerPtrs a b U t)) := by
    refine Fintype.expect_equiv (Equiv.refl _) _ _ fun z => ?_
    rw [← Finset.prod_coe_sort]
    simp only [select_update]
    rfl
  rw [h1, ← card_corners p]
  exact Walsh.abs_expect_prod_le v (cornerPtrs a b) (degSet a b)
    fun t ht => cornerPtrs_injective a b t ht

/-! ### The Walsh coefficients inside the degenerate set -/

/-- **The coefficient bound**: if `∑ |v| ≤ 1` and `v` is orthogonal to the characters of degree
at most `d`, then `(∑_{T ⊆ D} |v̂_T|)^N ≤ 2^{−m N} ∑_{|S| > d} (2^N)^{|S|} [S ⊆ D]`. -/
theorem pow_sum_coeff_le {d : ℕ} (v : (Fin m → Bool) → ℝ) (hv : ∑ z, |v z| ≤ 1)
    (horth : ∀ T : Finset (Fin m), T.card ≤ d → ∑ z, v z * chi T z = 0) {N : ℕ} (hN : N ≠ 0)
    (D : Finset (Fin m)) :
    (∑ T ∈ D.powerset, |Walsh.coeff v T|) ^ N ≤
      (((2 : ℝ) ^ m) ^ N)⁻¹ * ∑ S : Finset (Fin m) with d < S.card,
        ((2 : ℝ) ^ N) ^ S.card * (if S ⊆ D then 1 else 0) := by
  have hsum0 : 0 ≤ ∑ S : Finset (Fin m) with d < S.card,
      ((2 : ℝ) ^ N) ^ S.card * (if S ⊆ D then 1 else 0) :=
    sum_nonneg fun S _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)
  by_cases hD : d < D.card
  · have hW0 : 0 ≤ ∑ T ∈ D.powerset, |Walsh.coeff v T| := sum_nonneg fun _ _ => abs_nonneg _
    have hW : ∑ T ∈ D.powerset, |Walsh.coeff v T| ≤ 2 ^ D.card * ((2 : ℝ) ^ m)⁻¹ := by
      refine (Walsh.sum_powerset_abs_coeff_le v D).trans ?_
      have : ((2 : ℝ) ^ m)⁻¹ * ∑ z, |v z| ≤ ((2 : ℝ) ^ m)⁻¹ :=
        mul_le_of_le_one_right (by positivity) hv
      gcongr
    have hsingle : ((2 : ℝ) ^ N) ^ D.card ≤ ∑ S : Finset (Fin m) with d < S.card,
        ((2 : ℝ) ^ N) ^ S.card * (if S ⊆ D then 1 else 0) := by
      have hmem : D ∈ (univ.filter fun S : Finset (Fin m) => d < S.card) := by simp [hD]
      calc ((2 : ℝ) ^ N) ^ D.card = ((2 : ℝ) ^ N) ^ D.card * (if D ⊆ D then 1 else 0) := by
            simp
        _ ≤ _ := single_le_sum (f := fun S : Finset (Fin m) =>
              ((2 : ℝ) ^ N) ^ S.card * (if S ⊆ D then 1 else 0))
            (fun S _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)) hmem
    calc (∑ T ∈ D.powerset, |Walsh.coeff v T|) ^ N
        ≤ (2 ^ D.card * ((2 : ℝ) ^ m)⁻¹) ^ N := pow_le_pow_left₀ hW0 hW N
      _ = (((2 : ℝ) ^ m) ^ N)⁻¹ * ((2 : ℝ) ^ N) ^ D.card := by
        rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm D.card N, mul_comm]
      _ ≤ _ := by gcongr
  · rw [Walsh.sum_powerset_abs_coeff_eq_zero v horth (not_lt.mp hD), zero_pow hN]
    exact mul_nonneg (by positivity) hsum0

/-! ### The probability of degeneracy -/

/-- An input is its table together with its pointers, transposed: index first. -/
def splitEquiv : (∀ i, PatIn p m M i) ≃ PatIn p m M none × (Fin m → Fin p → Fin M) where
  toFun w := (w none, ptrs w)
  invFun x i := match i with
    | none => x.1
    | some i => fun t => x.2 t i
  left_inv w := by
    funext i
    cases i <;> rfl
  right_inv _ := rfl

/-- The pointers of a uniform input are uniform. -/
theorem expect_ptrs (h : (Fin m → Fin p → Fin M) → ℝ) :
    𝔼 w : (∀ i, PatIn p m M i), h (ptrs w) = 𝔼 c : Fin m → Fin p → Fin M, h c := by
  have : Nonempty (PatIn p m M none) := ⟨fun _ _ => false⟩
  calc 𝔼 w : (∀ i, PatIn p m M i), h (ptrs w)
      = 𝔼 x : PatIn p m M none × (Fin m → Fin p → Fin M), h x.2 :=
        Fintype.expect_equiv splitEquiv _ _ fun _ => rfl
    _ = 𝔼 c, h c := by
        rw [← Finset.univ_product_univ, Finset.expect_product]
        exact Fintype.expect_const (𝔼 c, h c)

/-- One pointer of a uniform tuple hits a fixed value with probability `1/M`. -/
theorem expect_ptr_eq (hM : 0 < M) (i : Fin p) (k : Fin M) :
    𝔼 y : Fin p → Fin M, (if k = y i then (1 : ℝ) else 0) = 1 / M := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [Cube.expect_comp_eval (X := fun _ : Fin p => Fin M) i fun x => if k = x then (1 : ℝ) else 0,
    Fintype.expect_eq_sum_div_card]
  simp

/-- **The probability of degeneracy**: for fixed `a` and `S`, a uniform `b` has
`S ⊆ D(a, b)` with probability at most `(p/M)^{|S|}`. -/
theorem expect_subset_degSet_le (hM : 0 < M) (a : ∀ i, PatIn p m M i) (S : Finset (Fin m)) :
    𝔼 b : (∀ i, PatIn p m M i), (if S ⊆ degSet a b then (1 : ℝ) else 0) ≤
      ((p : ℝ) / M) ^ S.card := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  set g : Fin m → (Fin p → Fin M) → ℝ := fun t y =>
    if t ∈ S then ∑ i, (if ptrs a t i = y i then (1 : ℝ) else 0) else 1 with hg
  have hg0 : ∀ t y, 0 ≤ g t y := fun t y => by
    simp only [hg]
    split_ifs
    · exact sum_nonneg fun i _ => by split_ifs <;> norm_num
    · norm_num
  have hpt : ∀ b : ∀ i, PatIn p m M i,
      (if S ⊆ degSet a b then (1 : ℝ) else 0) ≤ ∏ t, g t (ptrs b t) := by
    intro b
    split_ifs with hS
    · refine one_le_prod₀ fun t _ => ?_
      simp only [hg]
      split_ifs with htS
      · obtain ⟨i, hi⟩ := mem_degSet.mp (hS htS)
        calc (1 : ℝ) = if ptrs a t i = ptrs b t i then 1 else 0 := (ite_eq_left hi).symm
          _ ≤ _ := single_le_sum (f := fun i => if ptrs a t i = ptrs b t i then (1 : ℝ)
              else 0) (fun i _ => by split_ifs <;> norm_num) (mem_univ i)
      · exact le_rfl
    · exact prod_nonneg fun t _ => hg0 _ _
  have hg1 : ∀ t, 𝔼 y, g t y = if t ∈ S then (p : ℝ) / M else 1 := by
    intro t
    simp only [hg]
    split_ifs
    · rw [Finset.expect_sum_comm]
      simp only [expect_ptr_eq hM, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · exact Fintype.expect_const _
  calc 𝔼 b : (∀ i, PatIn p m M i), (if S ⊆ degSet a b then (1 : ℝ) else 0)
      ≤ 𝔼 b : (∀ i, PatIn p m M i), ∏ t, g t (ptrs b t) := expect_le_expect fun b _ => hpt b
    _ = 𝔼 c : Fin m → Fin p → Fin M, ∏ t, g t (c t) := expect_ptrs fun c => ∏ t, g t (c t)
    _ = ∏ t, 𝔼 y, g t y := GIP.expect_pi_prod g
    _ = ((p : ℝ) / M) ^ S.card := by
        simp only [hg1]
        rw [Fintype.prod_ite_mem, prod_const]

/-! ### Summing over the degenerate sets -/

/-- **The binomial tail**: if `r ≥ 0` and `2 e m r ≤ d`, then `∑_{|S| > d} r^{|S|} ≤ 2^{−d}`,
over the subsets `S` of `Fin m`. -/
theorem sum_card_gt_le {m d : ℕ} {r : ℝ} (hr : 0 ≤ r) (h : 2 * Real.exp 1 * m * r ≤ d) :
    ∑ S : Finset (Fin m) with d < S.card, r ^ S.card ≤ (1 / 2) ^ d := by
  have hterm : ∀ g, d < g → (m.choose g : ℝ) * r ^ g ≤ (1 / 2) ^ g := by
    intro g hg
    have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
    have hdg : (d : ℝ) < g := by exact_mod_cast hg
    have hfac : (g : ℝ) ^ g / g.factorial ≤ Real.exp g := Real.pow_div_factorial_le_exp _ hg0.le g
    have hinv : (1 : ℝ) / g.factorial ≤ Real.exp g / (g : ℝ) ^ g := by
      rw [le_div_iff₀ (by positivity)]
      calc (1 : ℝ) / g.factorial * (g : ℝ) ^ g = (g : ℝ) ^ g / g.factorial := by ring
        _ ≤ Real.exp g := hfac
    have hbase : Real.exp 1 * m * r / g ≤ 1 / 2 := by
      rw [div_le_iff₀ hg0]
      nlinarith
    calc (m.choose g : ℝ) * r ^ g ≤ (m : ℝ) ^ g / g.factorial * r ^ g := by
          gcongr
          exact Nat.choose_le_pow_div g m
      _ = ((m : ℝ) * r) ^ g * (1 / g.factorial) := by ring
      _ ≤ ((m : ℝ) * r) ^ g * (Real.exp g / (g : ℝ) ^ g) := by gcongr
      _ = (Real.exp 1 * m * r / g) ^ g := by
          rw [div_pow, mul_pow, mul_pow, ← Real.exp_one_pow]
          ring
      _ ≤ (1 / 2) ^ g := pow_le_pow_left₀ (by positivity) hbase g
  calc ∑ S : Finset (Fin m) with d < S.card, r ^ S.card
      = ∑ S ∈ (univ : Finset (Fin m)).powerset,
          (fun g : ℕ => if d < g then r ^ g else 0) S.card := by
        rw [powerset_univ, sum_filter]
    _ = ∑ g ∈ range (m + 1), m.choose g • (if d < g then r ^ g else 0) := by
        rw [sum_powerset_apply_card (fun g : ℕ => if d < g then r ^ g else 0), card_univ,
          Fintype.card_fin]
    _ ≤ ∑ g ∈ range (m + 1), (if d < g then (1 / 2 : ℝ) ^ g else 0) := by
        refine sum_le_sum fun g _ => ?_
        rw [nsmul_eq_mul]
        split_ifs with hg
        · exact hterm g hg
        · simp
    _ = ∑ g ∈ Ico (d + 1) (m + 1), (1 / 2 : ℝ) ^ g := by
        rw [← sum_filter]
        congr 1
        ext g
        simp only [mem_filter, mem_range, mem_Ico]
        omega
    _ ≤ (1 / 2) ^ (d + 1) / (1 - 1 / 2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = (1 / 2) ^ d := by ring

/-! ### The corner average -/

/-- **The corner average** (steps 2–5): under the hypotheses of `PatternTensorBound`, with
`M ≥ 1`, the right side of the cube bound is at most `2^{−m 2^p} 2^{−d}`. -/
theorem cornerAvg_le (hM : 0 < M) {d : ℕ} (v : (Fin m → Bool) → ℝ) (hv : ∑ z, |v z| ≤ 1)
    (horth : ∀ T : Finset (Fin m), T.card ≤ d → ∑ z, v z * chi T z = 0)
    (hpar : 2 * Real.exp 1 * p * 2 ^ 2 ^ p * m ≤ (d : ℝ) * M) :
    𝔼 a : (∀ i, PatIn p m M i), 𝔼 b : (∀ i, PatIn p m M i),
      |𝔼 z : PatIn p m M none, ∏ U ∈ (univ.erase none).powerset,
        v (select (Function.update (U.piecewise b a) none z))| ≤
      (((2 : ℝ) ^ m) ^ 2 ^ p)⁻¹ * (1 / 2) ^ d := by
  have := nonempty (p := p) (m := m) hM
  have hN : 2 ^ p ≠ 0 := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set c : ℝ := (((2 : ℝ) ^ m) ^ 2 ^ p)⁻¹ with hc
  set q : ℝ := (2 : ℝ) ^ 2 ^ p with hq
  have hr : 2 * Real.exp 1 * m * (q * (p / M)) ≤ d := by
    have : 2 * Real.exp 1 * m * (q * (p / M)) = (2 * Real.exp 1 * p * q * m) / M := by ring
    rw [this, div_le_iff₀ hMr]
    exact hpar
  calc 𝔼 a : (∀ i, PatIn p m M i), 𝔼 b : (∀ i, PatIn p m M i),
        |𝔼 z : PatIn p m M none, ∏ U ∈ (univ.erase none).powerset,
          v (select (Function.update (U.piecewise b a) none z))|
      ≤ 𝔼 a : (∀ i, PatIn p m M i), 𝔼 b : (∀ i, PatIn p m M i),
          (∑ T ∈ (degSet a b).powerset, |Walsh.coeff v T|) ^ 2 ^ p :=
        expect_le_expect fun a _ => expect_le_expect fun b _ => abs_expect_corner_le v a b
    _ ≤ 𝔼 a : (∀ i, PatIn p m M i), 𝔼 b : (∀ i, PatIn p m M i),
          c * ∑ S : Finset (Fin m) with d < S.card,
            q ^ S.card * (if S ⊆ degSet a b then 1 else 0) :=
        expect_le_expect fun a _ => expect_le_expect fun b _ =>
          pow_sum_coeff_le v hv horth hN _
    _ = c * ∑ S : Finset (Fin m) with d < S.card, q ^ S.card *
          𝔼 a : (∀ i, PatIn p m M i), 𝔼 b : (∀ i, PatIn p m M i),
            (if S ⊆ degSet a b then (1 : ℝ) else 0) := by
        simp only [← Finset.mul_expect, Finset.expect_sum_comm]
    _ ≤ c * ∑ S : Finset (Fin m) with d < S.card, q ^ S.card * ((p : ℝ) / M) ^ S.card := by
        gcongr with S
        exact expect_le univ_nonempty fun a _ => expect_subset_degSet_le hM a S
    _ = c * ∑ S : Finset (Fin m) with d < S.card, (q * (p / M)) ^ S.card := by
        simp only [mul_pow]
    _ ≤ c * (1 / 2) ^ d := by
        gcongr
        exact sum_card_gt_le (by positivity) hr

/-! ### The root -/

/-- **The root**: from `X^N ≤ 2^{−m N} 2^{−d}` with `X ≥ 0` and `N ≥ 1`,
`X ≤ 2^{−m} 2^{−d/N}` (real powers). -/
theorem le_rpow_of_pow_le {X : ℝ} {m d N : ℕ} (hN : N ≠ 0) (hX : 0 ≤ X)
    (h : X ^ N ≤ (((2 : ℝ) ^ m) ^ N)⁻¹ * (1 / 2) ^ d) :
    X ≤ (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-(d : ℝ) / N) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have h1 : ((2 : ℝ) ^ (-(m : ℝ))) ^ N = (((2 : ℝ) ^ m) ^ N)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  have h2 : ((2 : ℝ) ^ (-(d : ℝ) / N)) ^ N = (1 / 2) ^ d := by
    rw [← Real.rpow_mul_natCast (by norm_num), div_mul_cancel₀ _ hNr, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, one_div_pow, one_div]
  rw [← pow_le_pow_iff_left₀ hX (by positivity) hN, mul_pow, h1, h2]
  exact h

end Pattern

/-! ### The pattern-tensor bound -/

/-- **The pattern-tensor bound** ([LS09] Lemma 8.2), from the cube bound. Let `v` have `ℓ¹` mass
at most `1` and be orthogonal to every Walsh character of degree at most `d`, and let
`d M ≥ 2 e p 2^{2^p} m`. Then every cylinder intersection `C` of the pattern-tensor inputs has
`|𝔼_w 1_C(w) v(select w)| ≤ 2^{−m} 2^{−d/2^p}`. -/
theorem patternTensorBound_of (hC : CubeBound) : PatternTensorBound := by
  intro p m M d v hp _hd hv horth hpar C hCyl
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- `m = 0`: orthogonality to `chi ∅` forces `v = 0`
    have hv0 : ∀ z, v z = 0 := by
      intro z
      have h := horth ∅ (by simp)
      simp only [chi_def, prod_empty, mul_one] at h
      rwa [Fintype.sum_subsingleton _ z] at h
    have h0 : ∀ w, C.indicator (fun w => v (select w)) w = 0 := fun w => by
      simp [Set.indicator, hv0]
    simp only [h0, Finset.expect_const_zero, abs_zero]
    positivity
  -- `m ≥ 1`: the hypothesis forces `M ≥ 1`
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · exfalso
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have : (0 : ℝ) < 2 * Real.exp 1 * p * 2 ^ 2 ^ p * m := by positivity
      simp only [CharP.cast_eq_zero, mul_zero] at hpar
      linarith
    · exact hM
  have := Pattern.nonempty (p := p) (m := m) hM
  have hcube := hC none (fun w => v (select w)) C hCyl
  rw [Fintype.card_option, Fintype.card_fin, Nat.add_sub_cancel] at hcube
  have h := Pattern.le_rpow_of_pow_le (X := |𝔼 w, C.indicator (fun w => v (select w)) w|)
    (m := m) (d := d) (N := 2 ^ p) (by positivity) (abs_nonneg _)
    (hcube.trans (Pattern.cornerAvg_le hM v hv horth hpar))
  push_cast at h
  exact h

end CommunicationComplexity.NOF
