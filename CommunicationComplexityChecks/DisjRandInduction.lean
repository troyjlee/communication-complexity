import CommunicationComplexity

/-!
# Sanity checks for [She13] Lemma 4.15 (Stage 9a of `NOF_DISJ_RAND_PLAN.md`)

These examples test `NOF/DisjRand/CauchySchwarz.lean` and `NOF/DisjRand/Induction.lean`:

* **the fibre Cauchy–Schwarz lemma** (`Ind.sq_sum_le_fibre`) on `X = Bool × Bool` with two
  fibres (`T = Prod.fst`), unit weights, `s = ±1` by fibre and `G` the indicator of one point:
  both sides are computed (`1 ≤ 4 · 1/2`), and the fibre kernel and fibre weights at that
  instance; the equality case `G = s` (`16 ≤ 16`);
* **pairs with equal tops are `λ` samples**: `Ind.mergeRows` inverts `(view₁, view₂)` on a concrete
  `3`-row matrix, and the tops of `view₁ X`, `view₂ X` agree (`decide`);
* **the count of the `ι`** (`Ind.card_fin3_filter`, `Ind.card_iota`): for `|α| = 3` all values
  `C(3, i) C(3 − i, j)`, `i, j ≤ 3`, against a direct count (`decide`), including the empty
  classes `j > 3 − i`; and the count over `ι : AIdx Z → {0, 1, 2}` at `n = 1`, `Z_0 = {0,1}^1`
  (`|Z_0| = 2`) by `decide`, matched with the formula `C(2, i) C(2 − i, j)`;
* **the multilinear expansion**: the identity behind `Ind.phiInner_sum`,
  `∏_a Σ_u f(a, u) = Σ_ι ∏_a f(a, ι a)`, with `Fin 3` and one or two indices (`decide`);
  `Ind.phiInner_sum` itself; and `∏_a (1, p, q)(ι a) = ∏_t p^{i_t} q^{j_t}`
  (`Ind.prod_pick_eq`) on a concrete `ι`;
* **`P1.corr_sq_le_phiInner`** at `k = 2` and `k = 3` (hypotheses satisfiable: `C = univ`), and
  its consequence `⟨Φ_χ, ⊗ λ⟩ ≥ 0` for the witness;
* **`Ind.gammaRecurrence_explicit` at `c = 1/1024`** through Stage 7's
  `St.lambdaDecomposition_explicit` (with `Claim416` still a hypothesis), and the `k = 1` end of
  the recurrence: at `k = 2` the bounds `M i j` may be taken `0` except when
  `ℓ_t ≤ i_t + (d + 1) j_t` for every `t`, by `Gamma_one_eq_zero` (and `Gamma_le_one`);
  `gammaRecurrence_of_claim416 lambdaDecomposition`.
-/

namespace CommunicationComplexityChecks.DisjRandInduction

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.NOF.DisjRand
  CommunicationComplexity.NOF.DisjRand.P1 Finset

/-! ### The fibre Cauchy–Schwarz lemma on two fibres -/

/-- `s = +1` on the fibre `true`, `−1` on the fibre `false`. -/
def sF (_ : Unit) (x : Bool × Bool) : ℝ := if x.1 then 1 else -1

/-- The indicator of the point `(true, true)`. -/
def gF (_ : Unit) (x : Bool × Bool) : ℝ := if x = (true, true) then 1 else 0

theorem card_fibre (b : Bool) : (univ.filter fun x : Bool × Bool => x.1 = b).card = 2 := by
  cases b <;> decide

/-- The fibre weights are `2`. -/
example (τ : Bool) : Ind.fibreW Prod.fst (fun _ : Bool × Bool => (1 : ℝ)) τ = 2 := by
  simp [Ind.fibreW, card_fibre]

/-- The kernel is `1/2` on pairs in the same fibre and `0` across fibres. -/
example : Ind.fibreKer Prod.fst (fun _ : Bool × Bool => (1 : ℝ)) (true, false) (true, true) = 1 / 2
    ∧ Ind.fibreKer Prod.fst (fun _ : Bool × Bool => (1 : ℝ)) (true, true) (false, true) = 0 := by
  simp [Ind.fibreKer, Ind.fibreW, card_fibre]

/-- The lemma at this instance: `1 ≤ 4 · 1/2`. -/
example : (∑ σ : Unit, ∑ x : Bool × Bool, (1 : ℝ) * sF σ x * gF σ x) ^ 2 ≤
    (∑ _σ : Unit, ∑ _x : Bool × Bool, (1 : ℝ)) *
      ∑ σ : Unit, ∑ x : Bool × Bool, ∑ x' : Bool × Bool,
        Ind.fibreKer Prod.fst (fun _ => (1 : ℝ)) x x' * (gF σ x * gF σ x') :=
  Ind.sq_sum_le_fibre Prod.fst (fun _ => 1) (fun _ => zero_le_one) sF
    (fun _ x => by unfold sF; split_ifs <;> norm_num)
    (fun _ x x' h => by simp only [sF, h]) gF

/-- Both sides computed: the left side is `1`, the right side `2`. -/
example : (∑ σ : Unit, ∑ x : Bool × Bool, (1 : ℝ) * sF σ x * gF σ x) ^ 2 = 1 ∧
    (∑ _σ : Unit, ∑ _x : Bool × Bool, (1 : ℝ)) *
      ∑ σ : Unit, ∑ x : Bool × Bool, ∑ x' : Bool × Bool,
        Ind.fibreKer Prod.fst (fun _ => (1 : ℝ)) x x' * (gF σ x * gF σ x') = 2 := by
  simp [sF, gF, Ind.fibreKer, Ind.fibreW, card_fibre]
  norm_num

/-- The equality case `G = s`: both sides are `16`. -/
example : (∑ σ : Unit, ∑ x : Bool × Bool, (1 : ℝ) * sF σ x * sF σ x) ^ 2 = 16 ∧
    (∑ _σ : Unit, ∑ _x : Bool × Bool, (1 : ℝ)) *
      ∑ σ : Unit, ∑ x : Bool × Bool, ∑ x' : Bool × Bool,
        Ind.fibreKer Prod.fst (fun _ => (1 : ℝ)) x x' * (sF σ x * sF σ x') = 16 := by
  simp [sF, Ind.fibreKer, Ind.fibreW, Fintype.sum_prod_type, card_fibre]
  norm_num

/-! ### Pairs with equal tops are `λ` samples -/

/-- A `3`-row matrix with two columns (`k = 2`): rows `[1 0]`, `[0 1]`, `[1 1]`. -/
def X3 : Fin 3 → Fin 2 → Bool := ![![true, false], ![false, true], ![true, true]]

example : Ind.mergeRows (k := 2) (by norm_num) (view₁ X3) (view₂ X3) = X3 := by decide

example : view₁ X3 = ![![true, false], ![false, true]] ∧
    view₂ X3 = ![![true, false], ![true, true]] := by decide

example : TopEq (view₁ X3) (view₂ X3) := Ind.topEq_view X3

/-- `mergeRows` needs the tops to agree: with different top rows, `view₂` does not recover the
second matrix. -/
example : view₂ (Ind.mergeRows (k := 2) (by norm_num) ![![true, false], ![false, true]]
    ![![false, false], ![true, true]]) ≠ ![![false, false], ![true, true]] := by decide

/-! ### The count of the `ι` -/

/-- `Ind.card_fin3_filter` at `|α| = 3`: all values `C(3, i) C(3 − i, j)`, including the empty
classes `j > 3 − i`, against a direct count. -/
example : ∀ i j : Fin 4,
    (univ.filter fun g : Fin 3 → Fin 3 =>
        (univ.filter fun z => g z = 1).card = i ∧ (univ.filter fun z => g z = 2).card = j).card =
      (3 : ℕ).choose (i : ℕ) * (3 - (i : ℕ)).choose (j : ℕ) := by
  decide

example : (univ.filter fun g : Fin 3 → Fin 3 =>
    (univ.filter fun z => g z = 1).card = 1 ∧ (univ.filter fun z => g z = 2).card = 1).card = 6 :=
  (Ind.card_fin3_filter (α := Fin 3) 1 1).trans (by decide)

/-- `n = 1`, `Z_0 = {0,1}^1`: two vertices. -/
def Z1 : Fin 1 → Finset (Fin 1 → Bool) := fun _ => univ

/-- The direct count of the `ι : AIdx Z1 → {0, 1, 2}` with one `1` and one `2`: `2`. -/
example : (univ.filter fun ι : AIdx Z1 → Fin 3 =>
    ∀ t, Ind.cnt Z1 ι 1 t = 1 ∧ Ind.cnt Z1 ι 2 t = 1).card = 2 := by
  decide

/-- `Ind.card_iota` at `Z1` gives the same count `C(2, 1) C(1, 1) = 2`, and `C(2, 0) C(2, 2) = 1`
for no `1` and two `2`s. -/
example : (univ.filter fun ι : AIdx Z1 → Fin 3 =>
    ∀ t, Ind.cnt Z1 ι 1 t = 1 ∧ Ind.cnt Z1 ι 2 t = 1).card = 2 ∧
    (univ.filter fun ι : AIdx Z1 → Fin 3 =>
      ∀ t, Ind.cnt Z1 ι 1 t = 0 ∧ Ind.cnt Z1 ι 2 t = 2).card = 1 := by
  rw [Ind.card_iota, Ind.card_iota]
  decide

/-! ### The multilinear expansion -/

/-- `∏_a Σ_u f(a, u) = Σ_ι ∏_a f(a, ι a)` with one index and `Fin 3`. -/
example : ∏ _a : Fin 1, ∑ u : Fin 3, ((u : ℕ) + 2) =
    ∑ ι : Fin 1 → Fin 3, ∏ a : Fin 1, ((ι a : ℕ) + 2) := by
  decide

/-- ... and with two indices (`9` maps `ι`). -/
example : ∏ a : Fin 2, ∑ u : Fin 3, ((a : ℕ) + 1) * ((u : ℕ) + 1) =
    ∑ ι : Fin 2 → Fin 3, ∏ a : Fin 2, ((a : ℕ) + 1) * ((ι a : ℕ) + 1) := by
  decide

example : Fintype.card (Fin 2 → Fin 3) = 9 := by decide

/-- `Ind.phiInner_sum` at `d = 0` (one vertex per `t`). -/
example (k m n : ℕ) (χ : Set (LInp (k + 1) (encWidth k m (Z0 n))))
    (f : AIdx (Z0 n) → Fin 3 → LamSpace k m → ℝ) :
    phiInner k m 0 (Z0 n) χ (fun a x => ∑ u, f a u x) =
      ∑ ι : AIdx (Z0 n) → Fin 3, phiInner k m 0 (Z0 n) χ (fun a => f a (ι a)) :=
  Ind.phiInner_sum (Z0 n) χ f

/-- `∏_a (1, p, q)(ι a) = ∏_t p^{i_t} q^{j_t}` on the `ι` with `ι(0) = 1`, `ι(1) = 2` at `Z1`:
`p q`. -/
example (p q : ℝ) : ∏ t : Fin 1, p ^ Ind.cnt Z1 (fun a => if a.2.1 0 then 1 else 2) 1 t *
    q ^ Ind.cnt Z1 (fun a => if a.2.1 0 then 1 else 2) 2 t = p * q := by
  have h1 : Ind.cnt Z1 (fun a => if a.2.1 0 then 1 else 2) 1 0 = 1 := by decide
  have h2 : Ind.cnt Z1 (fun a => if a.2.1 0 then 1 else 2) 2 0 = 1 := by decide
  rw [Fin.prod_univ_one, h1, h2, pow_one, pow_one]

example (Z : Fin 2 → Finset (Fin 3 → Bool)) (ι : AIdx Z → Fin 3) (p q : ℝ) :
    ∏ a, (![1, p, q] : Fin 3 → ℝ) (ι a) = ∏ t, p ^ Ind.cnt Z ι 1 t * q ^ Ind.cnt Z ι 2 t :=
  Ind.prod_pick_eq Z ι p q

/-! ### The Cauchy–Schwarz step -/

/-- [She13] (4.32) at `k = 2`. -/
example (m d n : ℕ) (Z : Fin n → Finset (Fin d → Bool)) (C : Set (LInp 2 (encWidth 2 m Z)))
    (hC : IsCylIntersection C) :
    ∃ χ : Set (LInp 3 (encWidth 2 m Z)), IsCylSlices χ ∧
      corr 2 m d Z C ^ 2 ≤ phiInner 2 m d Z χ (fun _ => lam 2 m) :=
  corr_sq_le_phiInner le_rfl Z C hC

/-- ... at `k = 3` with `C = univ` (the hypotheses are satisfiable), and the witness has
`⟨Φ_χ, ⊗ λ⟩ ≥ 0`. -/
example (m d n : ℕ) (Z : Fin n → Finset (Fin d → Bool)) :
    ∃ χ : Set (LInp 4 (encWidth 3 m Z)), IsCylSlices χ ∧
      0 ≤ phiInner 3 m d Z χ (fun _ => lam 3 m) := by
  obtain ⟨χ, hχ, h⟩ := corr_sq_le_phiInner (k := 3) (m := m) (d := d) (by norm_num) Z Set.univ
    isCylIntersection_univ
  exact ⟨χ, hχ, (sq_nonneg _).trans h⟩

/-! ### The recurrence -/

/-- `Ind.gammaRecurrence_explicit` at `c = 1/1024` from Stage 7's decomposition, `Claim416` still a
hypothesis. -/
example (h₂ : Claim416) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k m d n : ℕ} (hk : 2 ≤ k)
    (hm : 1 ≤ m) (ℓ : Fin n → ℕ) (hℓ : ∀ t, ℓ t ≤ 2 ^ d) (M : (Fin n → ℕ) → (Fin n → ℕ) → ℝ)
    (hM : ∀ i j ℓ' : Fin n → ℕ, (∀ t, 2 * (ℓ t - i t - (d + 1) * j t) ≤ ℓ' t) →
      (∀ t, ℓ' t ≤ 2 ^ (d + 1)) → Gamma (k - 1) ⌈(1 - α) * m / 2⌉₊ (d + 1) ℓ' ≤ M i j) :
    Gamma k m d ℓ ^ 2 ≤
      ∑ i ∈ Fintype.piFinset fun t => range (ℓ t + 1),
        ∑ j ∈ Fintype.piFinset fun t => range (ℓ t + 1),
          (∏ t, ((ℓ t).choose (i t) * (ℓ t - i t).choose (j t) : ℝ) *
            (Real.sqrt (2 ^ k / (1 / 1024 * m)) + 2 ^ k / (2 : ℝ) ^ (1 / 1024 * α ^ 2 * m)) ^ i t *
            (2 ^ k / (2 : ℝ) ^ (1 / 1024 * α ^ 2 * m)) ^ j t) * M i j :=
  Ind.gammaRecurrence_explicit (c := 1 / 1024)
    (fun _ hα0 hα1 _ _ hk hm i => St.lambdaDecomposition_explicit hα0 hα1 hk hm i) h₂
    α hα0 hα1 k m d n hk hm ℓ hℓ M hM

/-- **The `k = 1` end of the recurrence**: at `k = 2`, `Γ(1, ·, ℓ') = 0` whenever some
`ℓ'_t ≠ 0` (`Gamma_one_eq_zero`), so `M i j` may be `0` unless `ℓ_t ≤ i_t + (d + 1) j_t` for
every `t` (where `Γ(1, ·) ≤ 1`). -/
example (h₂ : Claim416) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {m d n : ℕ} (hm : 1 ≤ m)
    (ℓ : Fin n → ℕ) (hℓ : ∀ t, ℓ t ≤ 2 ^ d) :
    Gamma 2 m d ℓ ^ 2 ≤
      ∑ i ∈ Fintype.piFinset fun t => range (ℓ t + 1),
        ∑ j ∈ Fintype.piFinset fun t => range (ℓ t + 1),
          (∏ t, ((ℓ t).choose (i t) * (ℓ t - i t).choose (j t) : ℝ) *
            (Real.sqrt (2 ^ 2 / (1 / 1024 * m)) + 2 ^ 2 / (2 : ℝ) ^ (1 / 1024 * α ^ 2 * m)) ^ i t *
            (2 ^ 2 / (2 : ℝ) ^ (1 / 1024 * α ^ 2 * m)) ^ j t) *
            (if ∀ t, ℓ t ≤ i t + (d + 1) * j t then 1 else 0) := by
  refine Ind.gammaRecurrence_explicit (c := 1 / 1024)
    (fun _ hα0 hα1 _ _ hk hm i => St.lambdaDecomposition_explicit hα0 hα1 hk hm i) h₂
    α hα0 hα1 2 m d n le_rfl hm ℓ hℓ _ fun i j ℓ' h1 _ => ?_
  split_ifs with h
  · exact Gamma_le_one _ _ _ _
  · push Not at h
    obtain ⟨t, ht⟩ := h
    exact le_of_eq (Gamma_one_eq_zero _ _ ⟨t, by have := h1 t; omega⟩)

/-- [She13] Lemma 4.15 from Stage 7's `lambdaDecomposition` and Claim 4.16. -/
example (h₂ : Claim416) : GammaRecurrence := gammaRecurrence_of_claim416 lambdaDecomposition h₂

end CommunicationComplexityChecks.DisjRandInduction
