import CommunicationComplexity.Bounds.SubpolyRank.Construct.Append.Defs
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Counting the appended entries of one round by grade (§4.7)

Luo, *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon 2612.02635v1), §4.7, lines
846–856 ("To count coordinates, suppose there are at most `r^{Ci}` variables of grade `i` …"),
and §4.4, lines 681–686 (the grade of an appended coordinate). This file proves the count used by
the construction of the names (`Names/Build.lean`): if a set `S` of variables has at most `r^{c g}`
variables of each grade `g ≥ 1` (and so does the base), then the entries of the arrays of one
round with moments in `S` number at most `r^{(c+1) g} · K` in grade `g`, where
`K = (D + 1)² (gridN + 1) 9^{D+1} r` (`card_fiber_le`).

## The proof

Instead of the paper's compositions and cuts, we use a weight: for `0 < λ`,
`#{x : grade x = g} ≤ λ^{-g} ∑_x λ^{grade x}` (`card_fiber_le_weight`), and the weight is
multiplicative over the product structure of an entry (moment, external monomials on the active
slots, base monomials on the unused slots, column position; `entryWeight_eq`). With
`λ = r^{-(c+1)}`:
* the monomials of `S` of grade at most `b` have total weight
  `∑_ν λ^{grade ν} ≤ ∏_{v ∈ S} (1 + 2 λ^{gr v}) ≤ exp(2 ∑_{v ∈ S} λ^{gr v}) ≤ e² ≤ 8`, since `∑_{v ∈ S} λ^{gr v} ≤ ∑_{g ≥ 1} r^{c g} r^{-(c+1) g}
  ≤ 1/(r - 1) ≤ 1` (`monWeight_le`);
* an entry of key `κ = (a, s', g)` has weight at most `8 · 9^a · 8^{s'} · r ≤ 9^{D+1} r`, and there
  are at most `(D + 1)² (gridN + 1)` keys.

The grade of an entry is at least one (its moment has positive degree) and at most
`b_a + D g₀ ≤ G` (`one_le_agrade`, `agrade_le`; line 685).
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Append.Names

open Heat Finset

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-! ### The entries of one round and their grades -/

/-- The entries of the arrays of one round whose moments lie in `S`: a key and an entry of the
array of that key (`AIdx`). For `S = loc e` these are the entries of round `e + 1` (`NIdx`). -/
abbrev Ent (gr : τ → ℕ) (base : Finset τ) (E G r : ℕ) (S : Finset τ) : Type :=
  Σ κ : AKey E, AIdx gr base E G r S κ

/-- The grade of an entry: the grade of its moment plus the grades of its external monomials,
as in `dgrade` (line 685). -/
noncomputable def agrade (gr : τ → ℕ) (base : Finset τ) (E G r : ℕ) (S : Finset τ)
    (x : Ent gr base E G r S) : ℕ :=
  mgrade gr x.2.1.1.1.1 + ∑ k, mgrade gr (omon gr base (g0 E G) (x.2.1.1.2 k)) +
    ∑ j, mgrade gr (bmon gr base (g0 E G) (x.2.1.2 j))

/-- `dgrade` is `agrade` of the round of the entry. -/
theorem dgrade_eq (gr : τ → ℕ) (base : Finset τ) (E G r : ℕ) (loc : ℕ → Finset τ)
    (d : NIdx gr base E G r loc) :
    dgrade gr base E G r loc d = agrade gr base E G r (loc d.1) d.2 :=
  rfl

omit [DecidableEq τ] in
theorem mdeg_le_mgrade {gr : τ → ℕ} (hgr : ∀ v, 1 ≤ gr v) (ν : τ → ℕ) :
    mdeg ν ≤ mgrade gr ν :=
  sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (hgr i)

theorem mem_monSet' {gr : τ → ℕ} {S : Finset τ} {b : ℕ} {ν : τ → ℕ}
    (h : ν ∈ monSet gr S b) : 0 < mdeg ν ∧ mgrade gr ν ≤ b :=
  (mem_filter.1 h).2

theorem mgrade_bmon_le (gr : τ → ℕ) (base : Finset τ) (g : ℕ) (i : Fin (nB gr base g)) :
    mgrade gr (bmon gr base g i) ≤ g :=
  (mem_monSet' ((Fintype.equivFin (Mon gr base g)).symm i).2).2

omit [DecidableEq τ] in
@[simp] theorem mgrade_zero (gr : τ → ℕ) : mgrade gr (0 : τ → ℕ) = 0 := by
  simp [mgrade]

theorem mgrade_omon_le (gr : τ → ℕ) (base : Finset τ) (g : ℕ) (o : Option (Fin (nB gr base g))) :
    mgrade gr (omon gr base g o) ≤ g := by
  cases o with
  | none => simp [omon]
  | some i => exact mgrade_bmon_le gr base g i

/-- An entry has grade at least one: its moment has positive degree. -/
theorem one_le_agrade {gr : τ → ℕ} (hgr : ∀ v, 1 ≤ gr v) (base : Finset τ) (E G r : ℕ)
    (S : Finset τ) (x : Ent gr base E G r S) : 1 ≤ agrade gr base E G r S x := by
  have h1 := (mem_monSet' x.2.1.1.1.2).1
  have h2 := mdeg_le_mgrade hgr x.2.1.1.1.1
  unfold agrade
  omega

/-- `2 D g₀ ≤ G`. -/
theorem two_mul_dD_g0_le (E G : ℕ) : 2 * (dD E * g0 E G) ≤ G := by
  rcases Nat.eq_zero_or_pos (dD E) with hD | hD
  · simp [hD]
  · have h1 : 100 * dD E ^ 2 * g0 E G ≤ G := Nat.mul_div_le G (100 * dD E ^ 2)
    have h2 : 2 * (dD E * g0 E G) ≤ 100 * dD E ^ 2 * g0 E G := by
      have : 2 * dD E ≤ 100 * dD E ^ 2 := by nlinarith
      calc 2 * (dD E * g0 E G) = (2 * dD E) * g0 E G := by ring
        _ ≤ (100 * dD E ^ 2) * g0 E G := Nat.mul_le_mul_right _ this
    omega

/-- An entry has grade at most `b_a + D g₀ ≤ G` (line 685). -/
theorem agrade_le (gr : τ → ℕ) (base : Finset τ) (E G r : ℕ) (S : Finset τ)
    (x : Ent gr base E G r S) : agrade gr base E G r S x ≤ G := by
  have h1 : mgrade gr x.2.1.1.1.1 ≤ G / 2 :=
    (mem_monSet' x.2.1.1.1.2).2.trans (Nat.sub_le _ _)
  have h2 : ∑ k, mgrade gr (omon gr base (g0 E G) (x.2.1.1.2 k)) ≤ x.1.ka * g0 E G := by
    calc ∑ k, mgrade gr (omon gr base (g0 E G) (x.2.1.1.2 k)) ≤ ∑ _k : Fin x.1.ka, g0 E G :=
          sum_le_sum fun k _ => mgrade_omon_le gr base _ _
      _ = x.1.ka * g0 E G := by simp
  have h3 : ∑ j, mgrade gr (bmon gr base (g0 E G) (x.2.1.2 j)) ≤ x.1.ks * g0 E G := by
    calc ∑ j, mgrade gr (bmon gr base (g0 E G) (x.2.1.2 j)) ≤ ∑ _j : Fin x.1.ks, g0 E G :=
          sum_le_sum fun j _ => mgrade_bmon_le gr base _ _
      _ = x.1.ks * g0 E G := by simp
  have h4 : (x.1.ka + x.1.ks) * g0 E G ≤ dD E * g0 E G :=
    Nat.mul_le_mul_right _ x.1.ka_add_ks_le
  have h5 := two_mul_dD_g0_le E G
  have h6 : G / 2 * 2 ≤ G := Nat.div_mul_le_self G 2
  unfold agrade
  rw [add_mul] at h4
  omega

/-! ### Weights -/

/-- The number of elements of grade `g` is at most `λ^{-g} ∑_a λ^{grade a}`. -/
theorem card_fiber_le_weight {A : Type*} [Fintype A] (f : A → ℕ) {l : ℝ} (hl : 0 < l) (g : ℕ) :
    ((univ.filter fun a => f a = g).card : ℝ) ≤ (l ^ g)⁻¹ * ∑ a, l ^ f a := by
  have hlg : 0 < l ^ g := pow_pos hl g
  have h1 : ∑ a ∈ univ.filter (fun a => f a = g), l ^ f a =
      ((univ.filter fun a => f a = g).card : ℝ) * l ^ g := by
    rw [sum_congr rfl (g := fun _ => l ^ g) fun a ha => by rw [(mem_filter.1 ha).2], sum_const,
      nsmul_eq_mul]
  have h2 : ∑ a ∈ univ.filter (fun a => f a = g), l ^ f a ≤ ∑ a, l ^ f a :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (pow_pos hl _).le
  rw [h1] at h2
  rw [le_inv_mul_iff₀ hlg, mul_comm]
  exact h2

/-- `∑_{k ≤ b} x^k ≤ 1 + 2x` for `0 ≤ x ≤ 1/2`. -/
theorem geom_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (b : ℕ) :
    ∑ k ∈ range (b + 1), x ^ k ≤ 1 + 2 * x := by
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := b + 1) hx0 (by linarith)
  rw [← range_eq_Ico, pow_zero] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The weight of the monomials of `S` is at most the product over the variables of the weights
of their powers. -/
theorem monWeight_le_prod (gr : τ → ℕ) (S : Finset τ) (b : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    ∑ ν : Mon gr S b, l ^ mgrade gr ν.1 ≤
      ∏ i, ∑ k ∈ (if i ∈ S then range (b + 1) else {0}), l ^ (gr i * k) := by
  rw [prod_univ_sum]
  have h : ∑ ν : Mon gr S b, l ^ mgrade gr ν.1 = ∑ ν ∈ monSet gr S b, l ^ mgrade gr ν :=
    sum_coe_sort (monSet gr S b) (fun ν => l ^ mgrade gr ν)
  rw [h]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun _ _ _ => pow_nonneg hl _).trans_eq ?_
  refine sum_congr rfl fun ν _ => ?_
  rw [mgrade, ← prod_pow_eq_pow_sum]

omit [Fintype τ] [DecidableEq τ] in
/-- `∑_{v ∈ S} λ^{gr v} ≤ 1` for `λ = r^{-(c+1)}`, when `S` has at most `r^{c g}` variables of
each grade `g ≥ 1`. -/
theorem varWeight_le {gr : τ → ℕ} (hgr : ∀ v, 1 ≤ gr v) (S : Finset τ) (c : ℕ) {r : ℝ}
    (hr : 2 ≤ r) (hS : ∀ g : ℕ, 1 ≤ g → ((S.filter (gr · = g)).card : ℝ) ≤ r ^ (c * g)) :
    ∑ v ∈ S, (r⁻¹ ^ (c + 1)) ^ gr v ≤ 1 := by
  have hr0 : 0 < r := by linarith
  have hri : 0 ≤ r⁻¹ := inv_nonneg.2 hr0.le
  have hri1 : r⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le two_pos hr
  set M := S.sup gr
  have hmaps : ∀ v ∈ S, gr v ∈ Ico 1 (M + 1) := fun v hv =>
    mem_Ico.2 ⟨hgr v, Nat.lt_succ_of_le (le_sup (f := gr) hv)⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ g ∈ Ico 1 (M + 1),
      ∑ v ∈ S with gr v = g, (r⁻¹ ^ (c + 1)) ^ gr v ≤ r⁻¹ ^ g := by
    intro g hg
    have hg1 : 1 ≤ g := (mem_Ico.1 hg).1
    rw [sum_congr rfl (g := fun _ => (r⁻¹ ^ (c + 1)) ^ g) fun v hv => by
      rw [(mem_filter.1 hv).2], sum_const, nsmul_eq_mul]
    have h1 : (r⁻¹ ^ (c + 1)) ^ g = r⁻¹ ^ (c * g) * r⁻¹ ^ g := by
      rw [← pow_mul, ← pow_add]; ring_nf
    have h2 : r ^ (c * g) * r⁻¹ ^ (c * g) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hr0.ne', one_pow]
    rw [h1]
    calc ((S.filter (gr · = g)).card : ℝ) * (r⁻¹ ^ (c * g) * r⁻¹ ^ g)
        ≤ r ^ (c * g) * (r⁻¹ ^ (c * g) * r⁻¹ ^ g) :=
          mul_le_mul_of_nonneg_right (hS g hg1) (by positivity)
      _ = r⁻¹ ^ g := by rw [← mul_assoc, h2, one_mul]
  refine (sum_le_sum hfib).trans ?_
  refine (geom_sum_Ico_le_of_lt_one hri (by linarith)).trans ?_
  rw [pow_one, div_le_one (by linarith)]
  linarith

/-- **The weight of the monomials** of a set `S` with at most `r^{c g}` variables of each grade
`g ≥ 1`: `∑_ν λ^{grade ν} ≤ 8` for `λ = r^{-(c+1)}`. -/
theorem monWeight_le {gr : τ → ℕ} (hgr : ∀ v, 1 ≤ gr v) (S : Finset τ) (b c : ℕ) {r : ℝ}
    (hr : 2 ≤ r) (hS : ∀ g : ℕ, 1 ≤ g → ((S.filter (gr · = g)).card : ℝ) ≤ r ^ (c * g)) :
    ∑ ν : Mon gr S b, (r⁻¹ ^ (c + 1)) ^ mgrade gr ν.1 ≤ 8 := by
  have hr0 : 0 < r := by linarith
  set l := r⁻¹ ^ (c + 1) with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 / 2 := by
    have hri : r⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le two_pos hr
    have hri0 : 0 ≤ r⁻¹ := inv_nonneg.2 hr0.le
    calc l = r⁻¹ ^ (c + 1) := rfl
      _ ≤ r⁻¹ ^ 1 := pow_le_pow_of_le_one hri0 (by linarith) (by omega)
      _ ≤ 1 / 2 := by rw [pow_one]; exact hri
  refine (monWeight_le_prod gr S b hl0).trans ?_
  have hfac : ∀ i ∈ (univ : Finset τ),
      ∑ k ∈ (if i ∈ S then range (b + 1) else {0}), l ^ (gr i * k) ≤
        Real.exp (2 * if i ∈ S then l ^ gr i else 0) := by
    intro i _
    split_ifs with hi
    · have hx0 : 0 ≤ l ^ gr i := pow_nonneg hl0 _
      have hx1 : l ^ gr i ≤ 1 / 2 :=
        (pow_le_of_le_one hl0 (by linarith) (by have := hgr i; omega)).trans hl1
      have := geom_le hx0 hx1 b
      simp only [pow_mul] at this ⊢
      refine this.trans ?_
      have := Real.add_one_le_exp (2 * l ^ gr i)
      linarith
    · simp
  refine (prod_le_prod₀ (fun i _ => sum_nonneg fun k _ => pow_nonneg hl0 _) hfac).trans ?_
  rw [← Real.exp_sum, ← mul_sum, sum_ite_mem, univ_inter]
  have hsum := varWeight_le hgr S c hr hS
  have he : Real.exp 2 ≤ 8 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 := Real.exp_pos 1
    nlinarith
  calc Real.exp (2 * ∑ v ∈ S, l ^ gr v) ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith)
    _ ≤ 8 := he

/-! ### The weight of the entries of one round -/

/-- The weight of the base monomials, indexed by the coordinates of `V`. -/
theorem baseWeight_eq (gr : τ → ℕ) (base : Finset τ) (g : ℕ) (l : ℝ) :
    ∑ i : Fin (nB gr base g), l ^ mgrade gr (bmon gr base g i) =
      ∑ ν : Mon gr base g, l ^ mgrade gr ν.1 :=
  Equiv.sum_comp (Fintype.equivFin (Mon gr base g)).symm (fun ν => l ^ mgrade gr ν.1)

/-- The weight of `V⁺`: the unit (grade `0`) and the base monomials. -/
theorem optWeight_eq (gr : τ → ℕ) (base : Finset τ) (g : ℕ) (l : ℝ) :
    ∑ o : Option (Fin (nB gr base g)), l ^ mgrade gr (omon gr base g o) =
      1 + ∑ i : Fin (nB gr base g), l ^ mgrade gr (bmon gr base g i) := by
  rw [Fintype.sum_option]
  simp [omon]

/-- The weight of the entries of an array of key `κ` is multiplicative: moment, external
monomials on the `a` active slots, base monomials on the `s'` unused slots, `r` column
positions. -/
theorem entryWeight_eq (gr : τ → ℕ) (base : Finset τ) (E G r : ℕ) (S : Finset τ) (κ : AKey E)
    (l : ℝ) :
    ∑ y : AIdx gr base E G r S κ, l ^ agrade gr base E G r S ⟨κ, y⟩ =
      (∑ ν : Mon gr S (pbu E G κ.ka), l ^ mgrade gr ν.1) *
        (∑ o : Option (Fin (nV gr base E G)), l ^ mgrade gr (omon gr base (g0 E G) o)) ^ κ.ka *
        (∑ i : Fin (nV gr base E G), l ^ mgrade gr (bmon gr base (g0 E G) i)) ^ κ.ks * r := by
  have key : ∀ y : AIdx gr base E G r S κ, l ^ agrade gr base E G r S ⟨κ, y⟩ =
      l ^ mgrade gr y.1.1.1.1 * (∏ k, l ^ mgrade gr (omon gr base (g0 E G) (y.1.1.2 k))) *
        ∏ j, l ^ mgrade gr (bmon gr base (g0 E G) (y.1.2 j)) := by
    intro y
    simp only [agrade, pow_add, prod_pow_eq_pow_sum]
  rw [sum_congr rfl fun y _ => key y, Fintype.sum_pow, Fintype.sum_pow]
  simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  ring

/-- The weight of the entries of an array of key `κ` is at most `9^{D+1} r`. -/
theorem entryWeight_le {gr : τ → ℕ} (hgr : ∀ v, 1 ≤ gr v) (base S : Finset τ) (E G r c : ℕ)
    (hr : 2 ≤ (r : ℝ))
    (hS : ∀ g : ℕ, 1 ≤ g → ((S.filter (gr · = g)).card : ℝ) ≤ (r : ℝ) ^ (c * g))
    (hB : ∀ g : ℕ, 1 ≤ g → ((base.filter (gr · = g)).card : ℝ) ≤ (r : ℝ) ^ (c * g))
    (κ : AKey E) :
    ∑ y : AIdx gr base E G r S κ, ((r : ℝ)⁻¹ ^ (c + 1)) ^ agrade gr base E G r S ⟨κ, y⟩ ≤
      9 ^ (dD E + 1) * r := by
  rw [entryWeight_eq, optWeight_eq, baseWeight_eq]
  have h1 := monWeight_le hgr S (pbu E G κ.ka) c hr hS
  have h2 := monWeight_le hgr base (g0 E G) c hr hB
  have h10 : 0 ≤ ∑ ν : Mon gr S (pbu E G κ.ka), ((r : ℝ)⁻¹ ^ (c + 1)) ^ mgrade gr ν.1 :=
    sum_nonneg fun _ _ => by positivity
  have h20 : 0 ≤ ∑ ν : Mon gr base (g0 E G), ((r : ℝ)⁻¹ ^ (c + 1)) ^ mgrade gr ν.1 :=
    sum_nonneg fun _ _ => by positivity
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hk := κ.ka_add_ks_le
  calc (∑ ν : Mon gr S (pbu E G κ.ka), ((r : ℝ)⁻¹ ^ (c + 1)) ^ mgrade gr ν.1) *
        (1 + ∑ ν : Mon gr base (g0 E G), ((r : ℝ)⁻¹ ^ (c + 1)) ^ mgrade gr ν.1) ^ κ.ka *
        (∑ ν : Mon gr base (g0 E G), ((r : ℝ)⁻¹ ^ (c + 1)) ^ mgrade gr ν.1) ^ κ.ks * r
      ≤ 9 * 9 ^ κ.ka * 9 ^ κ.ks * r := by
        gcongr
        · linarith
        · linarith
        · linarith
    _ = 9 ^ (κ.ka + κ.ks + 1) * r := by ring
    _ ≤ 9 ^ (dD E + 1) * r :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hr0

/-- There are at most `(D + 1)² (gridN + 1)` keys. -/
theorem card_aKey_le (E : ℕ) :
    Fintype.card (AKey E) ≤ (dD E + 1) * (dD E + 1) * (gridN E + 1) := by
  have h := Fintype.card_le_of_injective (fun κ : AKey E => κ.1) Subtype.val_injective
  simpa [Fintype.card_prod, Fintype.card_fin, mul_assoc] using h

/-- **The count of one round** (§4.7, lines 846–856): if `S` and the base have at most `r^{c g}`
variables of each grade `g ≥ 1`, the entries of one round with moments in `S` number at most
`r^{(c+1) g} (D + 1)² (gridN + 1) 9^{D+1} r` in grade `g`. -/
theorem card_fiber_le {gr : τ → ℕ} (hgr : ∀ v, 1 ≤ gr v) (base S : Finset τ) (E G r c : ℕ)
    (hr : 2 ≤ (r : ℝ))
    (hS : ∀ g : ℕ, 1 ≤ g → ((S.filter (gr · = g)).card : ℝ) ≤ (r : ℝ) ^ (c * g))
    (hB : ∀ g : ℕ, 1 ≤ g → ((base.filter (gr · = g)).card : ℝ) ≤ (r : ℝ) ^ (c * g)) (g : ℕ) :
    ((univ.filter fun x : Ent gr base E G r S => agrade gr base E G r S x = g).card : ℝ) ≤
      ((r : ℝ) ^ (c + 1)) ^ g *
        (((dD E : ℝ) + 1) ^ 2 * ((gridN E : ℝ) + 1) * 9 ^ (dD E + 1) * r) := by
  have hr0 : (0 : ℝ) < r := by linarith
  have hl : (0 : ℝ) < (r : ℝ)⁻¹ ^ (c + 1) := by positivity
  refine (card_fiber_le_weight _ hl g).trans ?_
  have hinv : (((r : ℝ)⁻¹ ^ (c + 1)) ^ g)⁻¹ = ((r : ℝ) ^ (c + 1)) ^ g := by
    rw [inv_pow, inv_pow, inv_inv]
  rw [hinv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Fintype.sum_sigma]
  refine (sum_le_sum fun κ _ => entryWeight_le hgr base S E G r c hr hS hB κ).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (AKey E) : ℝ) ≤ ((dD E : ℝ) + 1) ^ 2 * ((gridN E : ℝ) + 1) := by
    have := card_aKey_le E
    have h' : (Fintype.card (AKey E) : ℝ) ≤ ((dD E + 1) * (dD E + 1) * (gridN E + 1) : ℕ) := by
      exact_mod_cast this
    simpa [sq] using h'
  calc (Fintype.card (AKey E) : ℝ) * (9 ^ (dD E + 1) * r)
      ≤ (((dD E : ℝ) + 1) ^ 2 * ((gridN E : ℝ) + 1)) * (9 ^ (dD E + 1) * r) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((dD E : ℝ) + 1) ^ 2 * ((gridN E : ℝ) + 1) * 9 ^ (dD E + 1) * r := by ring

end CommunicationComplexity.SubpolyRank.Construct.Append.Names
