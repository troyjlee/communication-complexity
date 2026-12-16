import CommunicationComplexity.Bounds.SubpolyRank.Local.Pins
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The selection of anchors (§6.3)

Luo, *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon 2612.02635v1), §6.3,
l.1288–1304 ("Maintaining a common set of columns"). This file proves the pinned statement
`Selection` (`Local/Pins.lean`) as `selection`, for an abstract eligibility `good xs i` of the
row `i` after the anchors `xs`: from the one-step guarantee (6.6) it chooses `m` anchors that keep
eligible rows and common columns of product mass at least `(cρ)^{2m}`.

The proof is the paper's potential argument over `m`-tuples of columns.

* `omega E xs` is `Ω(xs) = ⋂_{x ∈ xs} E_x`; `rowSet E good xs 𝐲` is `A(xs, 𝐲)`, the rows eligible
  after `xs` whose `E_i` contains every entry of the tuple `𝐲 ∈ Y^m`.
* `wpot μ ν E good m e xs = ∑_{𝐲 ∈ Ω(xs)^m} ν^m(𝐲) μ(A(xs, 𝐲))^e`; the paper's `W_u` is
  `wpot … (2m - u) xs` for `|xs| = u`.
* `base` (l.1292–1293): `(c^m)^e ≤ W_e([])`, since the mean of `μ(A([], 𝐲))` is
  `∑_x μ_x ν(E_x)^m ≥ c^m` (`sum_tuple`, Jensen twice).
* `core` and `step_sum` (l.1293–1299): for one tuple with `a = μ(A) > 0`, (6.6) for `μ`
  conditioned on `A` and Jensen give `∑_{x ∈ A} μ_x μ{i ∈ A : eligible after x :: xs}^e ≥ ρ^e
  a^{e+1}`, and the anchors `x ∈ A` keep the tuple; so `ρ^e W_{e+1}(xs) ≤ ∑_x μ_x W_e(x :: xs)`
  and some anchor has `W_e(x :: xs) ≥ ρ^e W_{e+1}(xs)` (`exists_ge_of_le_avg`).
* `iterate`: `(c^m)^{2m} (ρ^{2m})^u ≤ W_{2m-u}(xs)` for some `xs` of length `u ≤ m`, using
  `ρ^{2m-u-1} ≥ ρ^{2m}`; `wpot_le` (l.1301–1303): `W_m(xs) ≤ (μ(eligible) ν(Ω(xs)))^m`.

## Notes on the paper

* `ρ ≤ 1` is derived from (6.6) at the start (with `p = μ`), which needs `m > 0`; for `m = 0` the
  step hypothesis is vacuous (any `ρ > 0` meets it) and the empty list is the witness, as the
  conclusion is then `1 ≤ μ(all rows) ν(all columns) = 1`.
* The paper writes `W_u` with exponent `2m - u`, which is a natural number for `u ≤ m`; here the
  exponent is a separate parameter `e`, and the iteration uses `2m - u` only for `u ≤ m`.
* Rows eligible after `x :: xs` need not be eligible after `xs` (eligibility is abstract), so the
  step counts only the rows of `A(xs, 𝐲)` that are eligible after `x :: xs`, as the paper does.
-/

namespace CommunicationComplexity.SubpolyRank.Local.Select

universe w

section Defs

variable {X : Type} [Fintype X] [DecidableEq X] {Y : Type w} [Fintype Y] [DecidableEq Y]

/-- `Ω(xs)`: the columns lying in `E_x` for every anchor `x ∈ xs`. -/
def omega (E : X → Finset Y) (xs : List X) : Finset Y :=
  Finset.univ.filter fun y => ∀ x ∈ xs, y ∈ E x

/-- `A(xs, 𝐲)`: the rows eligible after `xs` whose `E_i` contains every entry of `𝐲`. -/
def rowSet (E : X → Finset Y) (good : List X → X → Bool) (xs : List X) {m : ℕ}
    (ys : Fin m → Y) : Finset X :=
  Finset.univ.filter fun i => good xs i = true ∧ ∀ k, ys k ∈ E i

/-- The potential `W_e(xs) = ∑_{𝐲 ∈ Ω(xs)^m} ν^m(𝐲) μ(A(xs, 𝐲))^e`; the paper's `W_u` is
`W_{2m-u}(xs)` for `|xs| = u`. -/
noncomputable def wpot (μ : FinDist X) (ν : FinDist Y) (E : X → Finset Y)
    (good : List X → X → Bool) (m e : ℕ) (xs : List X) : ℝ :=
  ∑ ys : Fin m → Y, if ∀ k, ys k ∈ omega E xs then
    (∏ k, ν.prob (ys k)) * (∑ i ∈ rowSet E good xs ys, μ.prob i) ^ e else 0

end Defs

section Lemmas

variable {X : Type} [Fintype X] [DecidableEq X] {Y : Type w} [Fintype Y] [DecidableEq Y]

/-- `∑_{𝐲 ∈ F^m} ν^m(𝐲) = ν(F)^m`. -/
theorem sum_tuple (ν : FinDist Y) (F : Finset Y) (m : ℕ) :
    (∑ ys : Fin m → Y, if ∀ k, ys k ∈ F then ∏ k, ν.prob (ys k) else 0) =
      (∑ y ∈ F, ν.prob y) ^ m := by
  rw [← Fin.prod_const, Finset.prod_univ_sum, ← Finset.sum_filter]
  congr 1
  ext ys
  simp [Fintype.mem_piFinset]

/-- The potential is nonnegative. -/
theorem wpot_nonneg (μ : FinDist X) (ν : FinDist Y) (E : X → Finset Y)
    (good : List X → X → Bool) (m e : ℕ) (xs : List X) : 0 ≤ wpot μ ν E good m e xs := by
  refine Finset.sum_nonneg fun ys _ => ?_
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun k _ => ν.nonneg _)
      (pow_nonneg (Finset.sum_nonneg fun i _ => μ.nonneg i) e)
  · exact le_rfl

omit [DecidableEq X] in
/-- Some outcome is at least an average. -/
theorem exists_ge_of_le_avg (μ : FinDist X) {K : ℝ} {F : X → ℝ}
    (h : K ≤ ∑ x, μ.prob x * F x) : ∃ x, K ≤ F x := by
  by_contra hne
  push Not at hne
  obtain ⟨x₀, hx₀⟩ : ∃ x, 0 < μ.prob x := by
    by_contra h0
    push Not at h0
    have : ∑ x, μ.prob x = 0 :=
      Finset.sum_eq_zero fun x _ => le_antisymm (h0 x) (μ.nonneg x)
    rw [μ.sum_eq_one] at this
    exact one_ne_zero this
  have hlt : ∑ x, μ.prob x * F x < ∑ x, μ.prob x * K :=
    Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (hne x).le (μ.nonneg x))
      ⟨x₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hne x₀) hx₀⟩
  rw [← Finset.sum_mul, μ.sum_eq_one, one_mul] at hlt
  linarith

/-- **The step for one tuple**: if the rows `A` are eligible after `xs` and (6.6) holds after
`xs`, then the anchors `x ∈ A` keep, on average, `ρ^e μ(A)^{e+1}`:
`ρ^e μ(A)^{e+1} ≤ ∑_{x ∈ A} μ_x μ{i ∈ A : i eligible after x :: xs}^e` (Jensen). -/
theorem core (μ : FinDist X) (good : List X → X → Bool) (xs : List X) {ρ : ℝ} (hρ : 0 < ρ)
    (hstep : ∀ p : FinDist X, (∀ i, p.prob i ≠ 0 → good xs i) →
      ρ ≤ ∑ i, ∑ x, if good (x :: xs) i then p.prob i * p.prob x else 0)
    (A : Finset X) (hA : ∀ i ∈ A, good xs i = true) (e : ℕ) :
    ρ ^ e * (∑ i ∈ A, μ.prob i) ^ (e + 1) ≤
      ∑ x ∈ A, μ.prob x * (∑ i ∈ A.filter (fun i => good (x :: xs) i = true), μ.prob i) ^ e := by
  set a := ∑ i ∈ A, μ.prob i with ha
  set g : X → ℝ := fun x => ∑ i ∈ A.filter (fun i => good (x :: xs) i = true), μ.prob i
    with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun i _ => μ.nonneg i
  have hR0 : 0 ≤ ∑ x ∈ A, μ.prob x * g x ^ e :=
    Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (pow_nonneg (hg0 x) e)
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => μ.nonneg i
  rcases ha0.eq_or_lt with ha0 | hapos
  · rw [← ha0, zero_pow (Nat.succ_ne_zero e), mul_zero]
    exact hR0
  -- the conditional law of `μ` on `A`
  let p : FinDist X :=
    { prob := fun i => if i ∈ A then μ.prob i / a else 0
      nonneg := fun i => by
        split_ifs
        · exact div_nonneg (μ.nonneg i) ha0
        · exact le_rfl
      sum_eq_one := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, div_self hapos.ne'] }
  have hp : ∀ i, p.prob i ≠ 0 → good xs i := fun i hi => by
    by_contra hni
    apply hi
    have : i ∉ A := fun hiA => hni (hA i hiA)
    simp [p, this]
  have h1 := hstep p hp
  -- the double sum is `∑_{x ∈ A} (μ_x / a) (g x / a)`
  have h2 : (∑ i, ∑ x, if good (x :: xs) i then p.prob i * p.prob x else 0) =
      ∑ x ∈ A, μ.prob x / a * (g x / a) := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ A)]
    have hz : ∀ x ∈ Finset.univ.filter (fun x => ¬ x ∈ A),
        (∑ i, if good (x :: xs) i then p.prob i * p.prob x else 0) = 0 := fun x hx => by
      have hxA : x ∉ A := (Finset.mem_filter.1 hx).2
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [p, hxA]
    rw [Finset.sum_eq_zero hz, add_zero, Finset.filter_univ_mem]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [p, hx, ite_true, hg]
    rw [Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ A)]
    have hz2 : ∀ i ∈ Finset.univ.filter (fun i => ¬ i ∈ A),
        (if good (x :: xs) i = true then (if i ∈ A then μ.prob i / a else 0) * (μ.prob x / a)
          else 0) = 0 := fun i hi => by
      have hiA : i ∉ A := (Finset.mem_filter.1 hi).2
      simp [hiA]
    rw [Finset.sum_eq_zero hz2, add_zero, Finset.filter_univ_mem]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hi, ite_true]
    split_ifs <;> ring
  rw [h2] at h1
  -- `ρ a ≤ ∑_{x ∈ A} (μ_x / a) g x`
  have h3 : ρ * a ≤ ∑ x ∈ A, μ.prob x / a * g x := by
    have := mul_le_mul_of_nonneg_right h1 hapos.le
    rw [Finset.sum_mul] at this
    convert this using 2 with x _
    field_simp
  -- Jensen
  have hw : ∑ x ∈ A, μ.prob x / a = 1 := by rw [← Finset.sum_div, div_self hapos.ne']
  have hJ := Real.pow_arith_mean_le_arith_mean_pow A (fun x => μ.prob x / a) g
    (fun x _ => div_nonneg (μ.nonneg x) hapos.le) hw (fun x _ => hg0 x) e
  have h4 : (ρ * a) ^ e ≤ ∑ x ∈ A, μ.prob x / a * g x ^ e :=
    (pow_le_pow_left₀ (mul_nonneg hρ.le hapos.le) h3 e).trans hJ
  have h5 : ∑ x ∈ A, μ.prob x / a * g x ^ e = (∑ x ∈ A, μ.prob x * g x ^ e) / a := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h5, le_div_iff₀ hapos] at h4
  calc ρ ^ e * a ^ (e + 1) = (ρ * a) ^ e * a := by ring
    _ ≤ ∑ x ∈ A, μ.prob x * g x ^ e := h4

/-- **One anchor** (l.1295–1301): if (6.6) holds after `xs`, then
`ρ^e W_{e+1}(xs) ≤ ∑_x μ_x W_e(x :: xs)`. -/
theorem step_sum (μ : FinDist X) (ν : FinDist Y) (E : X → Finset Y) (good : List X → X → Bool)
    (m : ℕ) (xs : List X) {ρ : ℝ} (hρ : 0 < ρ)
    (hstep : ∀ p : FinDist X, (∀ i, p.prob i ≠ 0 → good xs i) →
      ρ ≤ ∑ i, ∑ x, if good (x :: xs) i then p.prob i * p.prob x else 0) (e : ℕ) :
    ρ ^ e * wpot μ ν E good m (e + 1) xs ≤ ∑ x, μ.prob x * wpot μ ν E good m e (x :: xs) := by
  simp only [wpot, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ys _ => ?_
  have hw0 : 0 ≤ ∏ k, ν.prob (ys k) := Finset.prod_nonneg fun k _ => ν.nonneg _
  have hterm0 : ∀ x, 0 ≤ μ.prob x * (if ∀ k, ys k ∈ omega E (x :: xs) then
      (∏ k, ν.prob (ys k)) * (∑ i ∈ rowSet E good (x :: xs) ys, μ.prob i) ^ e else 0) :=
    fun x => mul_nonneg (μ.nonneg x) (by
      split_ifs
      · exact mul_nonneg hw0 (pow_nonneg (Finset.sum_nonneg fun i _ => μ.nonneg i) e)
      · exact le_rfl)
  split_ifs with hok
  swap
  · rw [mul_zero]; exact Finset.sum_nonneg fun x _ => hterm0 x
  set A := rowSet E good xs ys with hAdef
  have hA : ∀ i ∈ A, good xs i = true := fun i hi => (Finset.mem_filter.1 hi).2.1
  have hcore := core μ good xs hρ hstep A hA e
  -- keep only the anchors `x ∈ A`
  calc ρ ^ e * ((∏ k, ν.prob (ys k)) * (∑ i ∈ A, μ.prob i) ^ (e + 1))
      = (∏ k, ν.prob (ys k)) * (ρ ^ e * (∑ i ∈ A, μ.prob i) ^ (e + 1)) := by ring
    _ ≤ (∏ k, ν.prob (ys k)) * ∑ x ∈ A, μ.prob x *
          (∑ i ∈ A.filter (fun i => good (x :: xs) i = true), μ.prob i) ^ e :=
        mul_le_mul_of_nonneg_left hcore hw0
    _ = ∑ x ∈ A, μ.prob x * ((∏ k, ν.prob (ys k)) *
          (∑ i ∈ A.filter (fun i => good (x :: xs) i = true), μ.prob i) ^ e) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x ∈ A, μ.prob x * (if ∀ k, ys k ∈ omega E (x :: xs) then
          (∏ k, ν.prob (ys k)) * (∑ i ∈ rowSet E good (x :: xs) ys, μ.prob i) ^ e else 0) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hxE : ∀ k, ys k ∈ E x := (Finset.mem_filter.1 hx).2.2
        have hok' : ∀ k, ys k ∈ omega E (x :: xs) := fun k => by
          have := hok k
          simp only [omega, Finset.mem_filter, Finset.mem_univ, true_and,
            List.forall_mem_cons] at this ⊢
          exact ⟨hxE k, this⟩
        rw [ite_eq_left hok']
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => μ.nonneg i) ?_ e) hw0) (μ.nonneg x)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => μ.nonneg i
        intro i hi
        obtain ⟨hiA, hig⟩ := Finset.mem_filter.1 hi
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hig, (Finset.mem_filter.1 hiA).2.2⟩
    _ ≤ ∑ x, μ.prob x * (if ∀ k, ys k ∈ omega E (x :: xs) then
          (∏ k, ν.prob (ys k)) * (∑ i ∈ rowSet E good (x :: xs) ys, μ.prob i) ^ e else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ => hterm0 x

/-- **The start** (l.1292–1293): `(c^m)^e ≤ W_e([])` when every row is eligible and
`c ≤ ∑_x μ_x ν(E_x)` (Jensen twice). -/
theorem base (μ : FinDist X) (ν : FinDist Y) (E : X → Finset Y) (good : List X → X → Bool)
    (hgood : ∀ i, good [] i) {c : ℝ} (hc : 0 < c) (hcE : c ≤ ∑ x, μ.prob x * ∑ y ∈ E x, ν.prob y)
    (m e : ℕ) : (c ^ m) ^ e ≤ wpot μ ν E good m e [] := by
  have hok : ∀ ys : Fin m → Y, ∀ k, ys k ∈ omega E [] := fun ys k => by simp [omega]
  have hA : ∀ ys : Fin m → Y, rowSet E good [] ys = Finset.univ.filter fun i => ∀ k, ys k ∈ E i :=
    fun ys => by simp [rowSet, hgood]
  set w : (Fin m → Y) → ℝ := fun ys => ∏ k, ν.prob (ys k) with hw
  have hw0 : ∀ ys, 0 ≤ w ys := fun ys => Finset.prod_nonneg fun k _ => ν.nonneg _
  have hw1 : ∑ ys, w ys = 1 := by
    have := sum_tuple ν Finset.univ m
    simp only [Finset.mem_univ, implies_true, ite_true, ν.sum_eq_one, one_pow] at this
    exact this
  have hW : wpot μ ν E good m e [] = ∑ ys, w ys * (∑ i ∈ rowSet E good [] ys, μ.prob i) ^ e :=
    Finset.sum_congr rfl fun ys _ => by rw [ite_eq_left (hok ys)]
  -- the mean of `μ(A(𝐲))` is `∑_x μ_x ν(E_x)^m`
  have hmean : ∑ ys, w ys * (∑ i ∈ rowSet E good [] ys, μ.prob i) =
      ∑ x, μ.prob x * (∑ y ∈ E x, ν.prob y) ^ m := by
    simp only [hA, Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sum_tuple ν (E x) m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ys _ => ?_
    split_ifs <;> simp [hw, mul_comm]
  have hJ1 := Real.pow_arith_mean_le_arith_mean_pow Finset.univ w
    (fun ys => ∑ i ∈ rowSet E good [] ys, μ.prob i) (fun ys _ => hw0 ys) hw1
    (fun ys _ => Finset.sum_nonneg fun i _ => μ.nonneg i) e
  have hJ2 := Real.pow_arith_mean_le_arith_mean_pow Finset.univ μ.prob
    (fun x => ∑ y ∈ E x, ν.prob y) (fun x _ => μ.nonneg x) μ.sum_eq_one
    (fun x _ => Finset.sum_nonneg fun y _ => ν.nonneg y) m
  rw [hW]
  refine le_trans ?_ hJ1
  rw [hmean]
  exact pow_le_pow_left₀ (pow_nonneg hc.le m)
    ((pow_le_pow_left₀ hc.le hcE m).trans hJ2) e

/-- **The end** (l.1301–1303): `W_m(xs) ≤ (μ(eligible after xs) ν(Ω(xs)))^m`. -/
theorem wpot_le (μ : FinDist X) (ν : FinDist Y) (E : X → Finset Y) (good : List X → X → Bool)
    (m : ℕ) (xs : List X) :
    wpot μ ν E good m m xs ≤ ((∑ i ∈ Finset.univ.filter (fun i => good xs i), μ.prob i) *
      ∑ y ∈ Finset.univ.filter (fun y => ∀ x ∈ xs, y ∈ E x), ν.prob y) ^ m := by
  set G := ∑ i ∈ Finset.univ.filter (fun i => good xs i), μ.prob i with hG
  have hle : wpot μ ν E good m m xs ≤
      ∑ ys : Fin m → Y, G ^ m * (if ∀ k, ys k ∈ omega E xs then ∏ k, ν.prob (ys k) else 0) := by
    refine Finset.sum_le_sum fun ys _ => ?_
    split_ifs
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (Finset.sum_nonneg fun i _ => μ.nonneg i) ?_ m)
        (Finset.prod_nonneg fun k _ => ν.nonneg _)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => μ.nonneg i
      intro i hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.1⟩
    · rw [mul_zero]
  rw [← Finset.mul_sum, sum_tuple, ← mul_pow] at hle
  exact hle

/-- **The iteration**: for `u ≤ m` there are anchors `xs` of length `u` with
`(c^m)^{2m} (ρ^{2m})^u ≤ W_{2m-u}(xs)`. -/
theorem iterate (μ : FinDist X) (ν : FinDist Y) (E : X → Finset Y) (good : List X → X → Bool)
    (hgood : ∀ i, good [] i) {c : ℝ} (hc : 0 < c) (hcE : c ≤ ∑ x, μ.prob x * ∑ y ∈ E x, ν.prob y)
    (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hstep : ∀ xs : List X, xs.length < m → ∀ p : FinDist X, (∀ i, p.prob i ≠ 0 → good xs i) →
      ρ ≤ ∑ i, ∑ x, if good (x :: xs) i then p.prob i * p.prob x else 0) :
    ∀ u ≤ m, ∃ xs : List X, xs.length = u ∧
      (c ^ m) ^ (2 * m) * (ρ ^ (2 * m)) ^ u ≤ wpot μ ν E good m (2 * m - u) xs := by
  intro u
  induction u with
  | zero =>
    intro _
    refine ⟨[], rfl, ?_⟩
    rw [pow_zero, mul_one, Nat.sub_zero]
    exact base μ ν E good hgood hc hcE m (2 * m)
  | succ u ih =>
    intro hu
    obtain ⟨xs, hlen, hW⟩ := ih (by omega)
    have he : 2 * m - u = (2 * m - (u + 1)) + 1 := by omega
    have hs := step_sum μ ν E good m xs hρ (hstep xs (by omega)) (2 * m - (u + 1))
    rw [← he] at hs
    obtain ⟨x, hx⟩ := exists_ge_of_le_avg μ hs
    refine ⟨x :: xs, by simp [hlen], ?_⟩
    have hρe : ρ ^ (2 * m) ≤ ρ ^ (2 * m - (u + 1)) :=
      pow_le_pow_of_le_one hρ.le hρ1 (by omega)
    calc (c ^ m) ^ (2 * m) * (ρ ^ (2 * m)) ^ (u + 1)
        = (c ^ m) ^ (2 * m) * (ρ ^ (2 * m)) ^ u * ρ ^ (2 * m) := by ring
      _ ≤ wpot μ ν E good m (2 * m - u) xs * ρ ^ (2 * m - (u + 1)) :=
          mul_le_mul hW hρe (pow_nonneg hρ.le _) (wpot_nonneg μ ν E good m _ xs)
      _ = ρ ^ (2 * m - (u + 1)) * wpot μ ν E good m (2 * m - u) xs := by ring
      _ ≤ wpot μ ν E good m (2 * m - (u + 1)) (x :: xs) := hx

end Lemmas

end CommunicationComplexity.SubpolyRank.Local.Select

namespace CommunicationComplexity.SubpolyRank.Local

open Select

universe w

/-- **The selection of anchors** (l.1288–1304), for an abstract eligibility `good`: from (6.6)
after every `xs` of length `u < m`, some `m` anchors leave eligible rows and common columns of
product mass at least `(cρ)^{2m}`. -/
theorem selection : Selection.{w} := by
  intro X _ _ Y _ _ μ ν E c hc hcE good m ρ hρ hgood hstep
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- no anchor: the empty list
    refine ⟨[], rfl, ?_⟩
    simp [hgood, μ.sum_eq_one, ν.sum_eq_one]
  -- `ρ ≤ 1`, from (6.6) at the start with `p = μ` (this needs `m > 0`)
  have hρ1 : ρ ≤ 1 := by
    have h := hstep [] (by simp; omega) μ (fun i _ => hgood i)
    refine h.trans ?_
    calc (∑ i, ∑ x, if good [x] i then μ.prob i * μ.prob x else 0)
        ≤ ∑ i, ∑ x, μ.prob i * μ.prob x := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (μ.nonneg i) (μ.nonneg x)
      _ = 1 := by rw [← Finset.sum_mul_sum, μ.sum_eq_one, one_mul]
  obtain ⟨xs, hlen, hW⟩ := iterate μ ν E good hgood hc hcE m hρ hρ1 hstep m le_rfl
  refine ⟨xs, hlen, ?_⟩
  have hfin := wpot_le μ ν E good m xs
  rw [show 2 * m - m = m by omega] at hW
  have h1 : ((c * ρ) ^ (2 * m)) ^ m ≤
      ((∑ i ∈ Finset.univ.filter (fun i => good xs i), μ.prob i) *
        ∑ y ∈ Finset.univ.filter (fun y => ∀ x ∈ xs, y ∈ E x), ν.prob y) ^ m := by
    refine le_trans (le_of_eq ?_) (hW.trans hfin)
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm m (2 * m)]
  exact (pow_le_pow_iff_left₀ (pow_nonneg (mul_nonneg hc.le hρ.le) _)
    (mul_nonneg (Finset.sum_nonneg fun i _ => μ.nonneg i)
      (Finset.sum_nonneg fun y _ => ν.nonneg y)) hm.ne').1 h1

end CommunicationComplexity.SubpolyRank.Local
