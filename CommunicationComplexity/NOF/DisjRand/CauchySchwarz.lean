import CommunicationComplexity.NOF.DisjRand.Simulate
import CommunicationComplexity.NOF.DisjRand.LamCount

/-!
# The Cauchy–Schwarz step of [She13] Lemma 4.15

Stage 9a of `NOF_DISJ_RAND_PLAN.md` (§2.2.4, first bullet; §4 Stage 9). Source: [She13]
A. Sherstov, *Communication lower bounds using directional derivatives*, STOC 2013 (ECCC
TR13-005), §4.3, pp. 48–49, (4.31)–(4.32).

**[She13] (4.32)** (`P1.corr_sq_le_phiInner`): for `k ≥ 2` and a `k`-dimensional cylinder
intersection `C` of the encoded list there is a set `χ` of `(k+1)`-row encoded lists that is a
`(k−1)`-dimensional cylinder intersection for every fixed value of the last two rows
(`P1.IsCylSlices`) with `corr(C)² ≤ ⟨Φ_χ, ⊗_a λ_{k,m}⟩` (`P1.phiInner`).

## Route

1. **Split `C`** (`P1.exists_cylSlices_split`, Stage 8): `C = S ∩ χ'` with `S` a cylinder in the
   direction of the last row; the witness is `χ = {X | rowsA X ∈ χ' ∧ rowsB X ∈ χ'}`.
2. **Matrix form** (`Sim.corr_eq_sum_mu_listPerm`): `corr` is
   `(1/N) Σ_σ Σ_x w(x) DISJ(x) 1_C(σ · enc x)` with `w(x) = ∏_a μ(x a)` (`Ind.wMu`),
   `N = ∏_e (w_e)!` the number of `σ`.
3. **`S` sees only `σ` and the tops** (`Ind.indicator_listPerm_encMat_eq`): `S` does not depend
   on the last row, and rows `0, …, k − 2` of `σ · enc x` depend only on `σ` and the top `k − 1`
   rows of the pairs (`Ind.encMat_row_eq`; the bar acts on row `0`, which is a top row since
   `k ≥ 2`). So `1_S(σ · enc x) = s(σ, x)` is constant on the fibres of `Ind.tops`.
4. **Weighted Cauchy–Schwarz over the fibres** (`Ind.sq_sum_le_fibre`, abstract): for weights
   `w ≥ 0`, a map `T`, `|s| ≤ 1` constant on the fibres of `T` and any `G`,
   `(Σ_σ Σ_x w s G)² ≤ (Σ_σ Σ_x w) · Σ_σ Σ_{x,x'} K(x, x') G(σ, x) G(σ, x')`, where
   `K = Ind.fibreKer T w` is `w(x) w(x') / W(T x)` on pairs with `T x = T x'` in a fibre of
   positive weight `W` (`Ind.fibreW`) and `0` otherwise. Proof: group by the fibres, factor out
   `s`, and apply `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul` with the fibre weights.
5. **Pairs with equal tops are `λ` samples** (`Ind.sum_fibreKer_eq_sum_lam`): pairs `(x, x')`
   with equal tops correspond to `X : AIdx Z → LamSpace k m` (`x = vw₁ ∘ X`, `x' = vw₂ ∘ X`,
   inverse `Ind.mergeP`), and `K(vw₁ ∘ X, vw₂ ∘ X) = ∏_a λ(X a)` (`Ind.prod_lam_eq_fibreKer`),
   because `W(tops x) = ∏_a μ_top(x a)` (`Ind.fibreW_tops`) and `λ` is [She13]'s conditional
   product with the guarded case `μ_top = 0`.
6. **The two `χ'` factors make `χ`**: `rowsA`, `rowsB` commute with `listPerm` and `encMat`
   (`Sim.rowsA_listPerm`, `Sim.rowsA_encMat`, `Sim.rowsB_encMat` with `k ≥ 2`), so
   `1_{χ'}(σ · enc(vw₁ ∘ X)) 1_{χ'}(σ · enc(vw₂ ∘ X)) = 1_χ(σ · enc X)`.
7. **Back to histograms** (`Sim.sum_listPerm_encMat`): `(1/N) Σ_σ 1_χ(σ · enc X)` is the first
   factor of `P1.phi`, and `Σ_σ Σ_x w = N` (`Σ μ = 1`). Assembling, `corr² ≤ ⟨Φ_χ, ⊗ λ⟩`.

Helpers live in `CommunicationComplexity.NOF.DisjRand.Ind`; the required theorem is in
`CommunicationComplexity.NOF.DisjRand.P1`.
-/

open Finset

namespace CommunicationComplexity.NOF.DisjRand.Ind

section Fibre

variable {Sg X Tau : Type*} [Fintype X] [DecidableEq Tau]

/-- The weight `W(τ) = Σ_{x : T x = τ} w x` of the fibre of `T` over `τ`. -/
def fibreW (T : X → Tau) (w : X → ℝ) (τ : Tau) : ℝ := ∑ x, if T x = τ then w x else 0

theorem fibreW_def (T : X → Tau) (w : X → ℝ) (τ : Tau) :
    fibreW T w τ = ∑ x, if T x = τ then w x else 0 :=
  rfl

/-- The conditional pair kernel: `w x w x' / W(T x)` on pairs with `T x = T x'` in a fibre of
positive weight, and `0` elsewhere (the division is guarded). -/
noncomputable def fibreKer (T : X → Tau) (w : X → ℝ) (x x' : X) : ℝ :=
  if T x = T x' ∧ 0 < fibreW T w (T x) then w x * w x' / fibreW T w (T x) else 0

theorem fibreKer_def (T : X → Tau) (w : X → ℝ) (x x' : X) :
    fibreKer T w x x' =
      if T x = T x' ∧ 0 < fibreW T w (T x) then w x * w x' / fibreW T w (T x) else 0 :=
  rfl

theorem fibreW_nonneg {T : X → Tau} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (τ : Tau) :
    0 ≤ fibreW T w τ :=
  Finset.sum_nonneg fun x _ => by split_ifs; exacts [hw x, le_rfl]

variable [Fintype Sg] [Fintype Tau]

/-- A sum over `X` regrouped by the fibres of `T`. -/
theorem sum_eq_sum_fibre (T : X → Tau) (f : X → ℝ) :
    ∑ x, f x = ∑ τ, ∑ x, if T x = τ then f x else 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_ite_eq]; simp

/-- **Weighted Cauchy–Schwarz over the fibres of `T`** ([She13] (4.31)–(4.32), abstractly): if
`s` has modulus at most `1` and is constant on the fibres of `T`, then
`(Σ_σ Σ_x w x s(σ, x) G(σ, x))² ≤ (Σ_σ Σ_x w x) · Σ_σ Σ_{x, x'} K(x, x') G(σ, x) G(σ, x')`
with the conditional pair kernel `K = fibreKer T w`. -/
theorem sq_sum_le_fibre (T : X → Tau) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (s : Sg → X → ℝ)
    (hs : ∀ σ x, |s σ x| ≤ 1) (hsT : ∀ σ x x', T x = T x' → s σ x = s σ x')
    (G : Sg → X → ℝ) :
    (∑ σ : Sg, ∑ x : X, w x * s σ x * G σ x) ^ 2 ≤
      (∑ _σ : Sg, ∑ x : X, w x) *
        ∑ σ : Sg, ∑ x : X, ∑ x' : X, fibreKer T w x x' * (G σ x * G σ x') := by
  set W := fibreW T w with hWdef
  set F : Sg → Tau → ℝ := fun σ τ => ∑ x, if T x = τ then w x * G σ x else 0 with hFdef
  set r : Sg → Tau → ℝ := fun σ τ => ∑ x, if T x = τ then w x * s σ x * G σ x else 0
    with hrdef
  set g : Sg → Tau → ℝ := fun σ τ => if 0 < W τ then F σ τ ^ 2 / W τ else 0 with hgdef
  have hW0 : ∀ τ, 0 ≤ W τ := fibreW_nonneg hw
  have hg0 : ∀ σ τ, 0 ≤ g σ τ := fun σ τ => by
    simp only [hgdef]
    split_ifs with h
    · exact div_nonneg (sq_nonneg _) h.le
    · exact le_rfl
  -- on a fibre of weight `0` every weight vanishes
  have hF0 : ∀ σ τ, ¬ 0 < W τ → F σ τ = 0 := by
    intro σ τ hτ
    have hWτ : W τ = 0 := le_antisymm (not_lt.mp hτ) (hW0 τ)
    have hx : ∀ x, T x = τ → w x = 0 := by
      intro x hx
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ => by
        split_ifs; exacts [hw x', le_rfl])).mp hWτ x (mem_univ x)
      simpa only [hx, ↓reduceIte] using h1
    exact Finset.sum_eq_zero fun x _ => by
      split_ifs with h
      · rw [hx x h, zero_mul]
      · rfl
  -- the fibre sums of `w s G` are bounded through `W` and `g`
  have hr : ∀ p : Sg × Tau, r p.1 p.2 ^ 2 ≤ W p.2 * g p.1 p.2 := by
    rintro ⟨σ, τ⟩
    by_cases hne : ∃ x₀, T x₀ = τ
    · obtain ⟨x₀, hx₀⟩ := hne
      have hrF : r σ τ = s σ x₀ * F σ τ := by
        simp only [hrdef, hFdef, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with h
        · rw [hsT σ x x₀ (h.trans hx₀.symm)]; ring
        · rw [mul_zero]
      have hs2 : s σ x₀ ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hs σ x₀)
      simp only
      rw [hrF, mul_pow]
      by_cases hτ : 0 < W τ
      · simp only [hgdef, hτ, ↓reduceIte]
        rw [mul_div_cancel₀ _ hτ.ne']
        exact mul_le_of_le_one_left (sq_nonneg _) hs2
      · rw [hF0 σ τ hτ]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        exact mul_nonneg (hW0 τ) (hg0 σ τ)
    · push Not at hne
      have h0 : r σ τ = 0 := Finset.sum_eq_zero fun x _ => by simp [hne x]
      simp only
      rw [h0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (hW0 τ) (hg0 σ τ)
  have hL : ∑ σ : Sg, ∑ x : X, w x * s σ x * G σ x = ∑ p : Sg × Tau, r p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun σ _ => sum_eq_sum_fibre T _
  have hWs : ∑ _σ : Sg, ∑ x : X, w x = ∑ p : Sg × Tau, W p.2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun σ _ => sum_eq_sum_fibre T _
  have hgs : ∑ p : Sg × Tau, g p.1 p.2 =
      ∑ σ : Sg, ∑ x : X, ∑ x' : X, fibreKer T w x x' * (G σ x * G σ x') := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    -- regroup the double sum by the fibre of `x`
    rw [sum_eq_sum_fibre T]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hτ : 0 < W τ
    · have hF2 : F σ τ ^ 2 = ∑ x, ∑ x', (if T x = τ then w x * G σ x else 0) *
          (if T x' = τ then w x' * G σ x' else 0) := by
        rw [sq, hFdef, Finset.sum_mul_sum]
      simp only [hgdef, hτ, ↓reduceIte, hF2, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · refine Finset.sum_congr rfl fun x' _ => ?_
        simp only [fibreKer, hx]
        split_ifs with hx' h2 h2
        · rw [← hWdef]; field_simp
        · exact absurd ⟨hx'.symm, hτ⟩ h2
        · exact absurd h2.1 (Ne.symm hx')
        · simp
      · simp
    · simp only [hgdef, hτ, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with hx
      · refine Finset.sum_eq_zero fun x' _ => ?_
        simp only [fibreKer, hx, ← hWdef, hτ, and_false, ↓reduceIte, zero_mul]
      · rfl
  rw [hL, hWs, ← hgs]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => hW0 p.2) (fun p _ => hg0 p.1 p.2)
    (fun p _ => hr p)

end Fibre

/-! ### Pairs with equal tops are `λ` samples -/

open P1

variable {k m : ℕ}

/-- `[A; a; a']` from `Y = [A; a]` and `Y' = [A; a']`: the rows of `Y`, then the last row of
`Y'`. -/
def mergeRows (hk : 1 ≤ k) {N : ℕ} (Y Y' : Fin k → Fin N → Bool) : Fin (k + 1) → Fin N → Bool :=
  fun p => if h : p.val < k then Y ⟨p.val, h⟩ else Y' ⟨k - 1, by omega⟩

theorem mergeRows_def (hk : 1 ≤ k) {N : ℕ} (Y Y' : Fin k → Fin N → Bool) :
    mergeRows hk Y Y' =
      fun p => if h : p.val < k then Y ⟨p.val, h⟩ else Y' ⟨k - 1, by omega⟩ :=
  rfl

theorem view₁_mergeRows (hk : 1 ≤ k) {N : ℕ} (Y Y' : Fin k → Fin N → Bool) :
    view₁ (mergeRows hk Y Y') = Y := by
  funext p
  simp [view₁, mergeRows, p.isLt]

theorem view₂_mergeRows (hk : 1 ≤ k) {N : ℕ} {Y Y' : Fin k → Fin N → Bool} (h : TopEq Y Y') :
    view₂ (mergeRows hk Y Y') = Y' := by
  funext p
  simp only [view₂, mergeRows, Fin.val_last, lt_irrefl, dite_false, Fin.val_castSucc, p.isLt,
    dite_true]
  split_ifs with hp
  · congr 1; ext; simp only; omega
  · exact h p (by have := p.isLt; omega)

theorem mergeRows_view (hk : 1 ≤ k) {N : ℕ} (X : Fin (k + 1) → Fin N → Bool) :
    mergeRows hk (view₁ X) (view₂ X) = X := by
  funext p
  simp only [mergeRows, view₁, view₂]
  split_ifs with h1 h2
  · rfl
  · congr 1; ext; simp only [Fin.val_last]; have := p.isLt; omega
  · omega

theorem topEq_view {N : ℕ} (X : Fin (k + 1) → Fin N → Bool) : TopEq (view₁ X) (view₂ X) := by
  intro p hp
  simp only [view₁, view₂, show p.val + 1 ≠ k by omega, ↓reduceIte]

/-- `[A; a]` and `[B; b]` of a `λ` sample `([A; a; a'], [B; b; b'])`. -/
def vw₁ (X : LamSpace k m) : MuSpace k m := (view₁ X.1, view₁ X.2)

theorem vw₁_def (X : LamSpace k m) : vw₁ X = (view₁ X.1, view₁ X.2) :=
  rfl

/-- `[A; a']` and `[B; b']` of a `λ` sample `([A; a; a'], [B; b; b'])`. -/
def vw₂ (X : LamSpace k m) : MuSpace k m := (view₂ X.1, view₂ X.2)

theorem vw₂_def (X : LamSpace k m) : vw₂ X = (view₂ X.1, view₂ X.2) :=
  rfl

/-- The `λ` sample with `vw₁ = y` and (when the tops agree) `vw₂ = y'`. -/
def mergeP (hk : 1 ≤ k) (y y' : MuSpace k m) : LamSpace k m :=
  (mergeRows hk y.1 y'.1, mergeRows hk y.2 y'.2)

theorem mergeP_def (hk : 1 ≤ k) (y y' : MuSpace k m) :
    mergeP hk y y' = (mergeRows hk y.1 y'.1, mergeRows hk y.2 y'.2) :=
  rfl

theorem lam_eq_vw (X : LamSpace k m) : lam k m X =
    if 0 < muTop k m (vw₁ X) then mu k m (vw₁ X) * mu k m (vw₂ X) / muTop k m (vw₁ X) else 0 :=
  rfl

theorem muTop_nonneg (y : MuSpace k m) : 0 ≤ muTop k m y :=
  Finset.sum_nonneg fun _ _ => by split_ifs; exacts [mu_nonneg _, le_rfl]

variable {ι : Type*}

/-- The top `k − 1` rows of `μ` samples at every index. -/
def tops (x : ι → MuSpace k m) :
    ι → (Fin (k - 1) → Fin (gammaLen k (2 * m)) → Bool) × (Fin (k - 1) → Fin (bLen k m) → Bool) :=
  fun a => (St.rowsTop (x a).1, St.rowsTop (x a).2)

theorem tops_def (x : ι → MuSpace k m) :
    tops x = fun a => (St.rowsTop (x a).1, St.rowsTop (x a).2) :=
  rfl

theorem tops_eq_iff (x x' : ι → MuSpace k m) :
    tops x' = tops x ↔ ∀ a, TopEq (x a).1 (x' a).1 ∧ TopEq (x a).2 (x' a).2 := by
  constructor
  · intro h a
    have h1 := congrFun h a
    simp only [tops, Prod.mk.injEq] at h1
    exact ⟨(St.topEq_iff _ _).mpr h1.1.symm, (St.topEq_iff _ _).mpr h1.2.symm⟩
  · intro h
    funext a
    simp only [tops, Prod.mk.injEq]
    exact ⟨((St.topEq_iff _ _).mp (h a).1).symm, ((St.topEq_iff _ _).mp (h a).2).symm⟩

variable [Fintype ι]

/-- The weight `∏_a μ(x a)` of independent `μ_{k,m}` samples. -/
noncomputable def wMu (x : ι → MuSpace k m) : ℝ := ∏ a, mu k m (x a)

theorem wMu_def (x : ι → MuSpace k m) : wMu x = ∏ a, mu k m (x a) :=
  rfl

theorem wMu_nonneg (x : ι → MuSpace k m) : 0 ≤ wMu x :=
  Finset.prod_nonneg fun _ _ => mu_nonneg _

variable [DecidableEq ι]

/-- The fibre weight of the tops is the product of the top marginals `μ_top`. -/
theorem fibreW_tops (x : ι → MuSpace k m) :
    fibreW tops wMu (tops x) = ∏ a, muTop k m (x a) := by
  have h1 : ∀ x' : ι → MuSpace k m, (if tops x' = tops x then wMu x' else 0) =
      ∏ a, if TopEq (x a).1 (x' a).1 ∧ TopEq (x a).2 (x' a).2 then mu k m (x' a) else 0 := by
    intro x'
    rw [Fintype.prod_ite_zero, wMu]
    exact if_congr (tops_eq_iff x x') rfl rfl
  rw [fibreW, Finset.sum_congr rfl fun x' _ => h1 x', ← Fintype.prod_sum (fun a (y : MuSpace k m) =>
    if TopEq (x a).1 y.1 ∧ TopEq (x a).2 y.2 then mu k m y else 0)]
  rfl

/-- **`∏_a λ(X a)` is the conditional pair kernel** at `(vw₁ ∘ X, vw₂ ∘ X)`. -/
theorem prod_lam_eq_fibreKer (X : ι → LamSpace k m) :
    ∏ a, lam k m (X a) = fibreKer tops wMu (fun a => vw₁ (X a)) (fun a => vw₂ (X a)) := by
  have htop : tops (fun a => vw₂ (X a)) = tops (fun a => vw₁ (X a)) :=
    (tops_eq_iff _ _).mpr fun a => ⟨topEq_view _, topEq_view _⟩
  rw [fibreKer, fibreW_tops, if_congr (and_iff_right htop.symm) rfl rfl]
  simp only [lam_eq_vw]
  by_cases hall : ∀ a, 0 < muTop k m (vw₁ (X a))
  · rw [ite_eq_left (Finset.prod_pos fun a _ => hall a), Finset.prod_congr rfl fun a _ =>
      ite_eq_left (hall a), Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rfl
  · push Not at hall
    obtain ⟨a₀, ha₀⟩ := hall
    have h0 : muTop k m (vw₁ (X a₀)) = 0 := le_antisymm ha₀ (muTop_nonneg _)
    rw [Finset.prod_eq_zero (Finset.mem_univ a₀) (by rw [h0]; simp),
      Finset.prod_eq_zero (Finset.mem_univ a₀) h0]
    simp

/-- **Pairs with equal tops are `λ` samples** ([She13] p. 49): summing a function of pairs
`(x, x')` of `μ`-sample tuples against the conditional pair kernel is summing it against
`∏_a λ_{k,m}(X a)` over `λ`-sample tuples `X`, with `x = vw₁ ∘ X` and `x' = vw₂ ∘ X`. -/
theorem sum_fibreKer_eq_sum_lam (hk : 1 ≤ k) (H : (ι → MuSpace k m) → (ι → MuSpace k m) → ℝ) :
    ∑ x, ∑ x', fibreKer tops wMu x x' * H x x' =
      ∑ X : ι → LamSpace k m, (∏ a, lam k m (X a)) *
        H (fun a => vw₁ (X a)) (fun a => vw₂ (X a)) := by
  rw [← Fintype.sum_prod_type' (f := fun x x' => fibreKer tops wMu x x' * H x x'),
    ← Finset.sum_filter_of_ne (p := fun p => tops p.1 = tops p.2) (fun p _ hp => by
      by_contra h
      exact hp (by rw [fibreKer, ite_eq_right fun h' => h h'.1, zero_mul]))]
  symm
  refine Finset.sum_nbij' (fun X => (fun a => vw₁ (X a), fun a => vw₂ (X a)))
    (fun p a => mergeP hk (p.1 a) (p.2 a)) (fun X _ => ?_) (fun _ _ => Finset.mem_univ _)
    (fun X _ => ?_) (fun p hp => ?_) (fun X _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ((tops_eq_iff _ _).mpr fun a => ⟨topEq_view _, topEq_view _⟩).symm
  · funext a
    exact Prod.ext (mergeRows_view hk _) (mergeRows_view hk _)
  · obtain ⟨x, x'⟩ := p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h := (tops_eq_iff x x').mp hp.symm
    refine Prod.ext (funext fun a => Prod.ext (view₁_mergeRows hk _ _) (view₁_mergeRows hk _ _))
      (funext fun a => Prod.ext (view₂_mergeRows hk (h a).1) (view₂_mergeRows hk (h a).2))
  · rw [prod_lam_eq_fibreKer]

/-! ### The cylinder of the last player sees only `σ` and the tops -/

/-- Row `p` of `enc` depends only on row `p` of the pairs (the bar complements row `0` of an
entry, which is computed from row `0`). -/
theorem encMat_row_eq {d n r : ℕ} {Z : Fin n → Finset (Fin d → Bool)}
    {x x' : AIdx Z → (Fin r → Fin (gammaLen k (2 * m)) → Bool) × (Fin r → Fin (bLen k m) → Bool)}
    {p : Fin r} (h : ∀ a, (x a).1 p = (x' a).1 p ∧ (x a).2 p = (x' a).2 p) :
    encMat k m Z x p = encMat k m Z x' p := by
  funext c
  rcases c with ⟨a | ⟨q, _ | _⟩, u⟩
  · simp only [encMat, (h a).1]
  · simp only [encMat, concat, (h q.fst).2, (h q.snd).2]
  · simp only [encMat, concat, matBar_def, (h q.fst).2, (h q.snd).2]

/-- **`S` sees only `σ` and the tops** ([She13] p. 48): if `S` does not depend on the last row,
then whether `σ · enc(x) ∈ S` depends on `x` only through its tops. -/
theorem indicator_listPerm_encMat_eq {d n : ℕ} (hk : 1 ≤ k) {Z : Fin n → Finset (Fin d → Bool)}
    {S : Set (LInp k (encWidth k m Z))} (hS : IsCylinder (⟨k - 1, by omega⟩ : Fin k) S)
    (σ : ∀ e, Equiv.Perm (Fin (encWidth k m Z e))) {x x' : AIdx Z → MuSpace k m}
    (h : tops x = tops x') :
    S.indicator (fun _ => (1 : ℝ)) (listPerm σ (encMat k m Z x)) =
      S.indicator (fun _ => (1 : ℝ)) (listPerm σ (encMat k m Z x')) := by
  classical
  have hrows : ∀ p : Fin k, p ≠ ⟨k - 1, by omega⟩ →
      listPerm σ (encMat k m Z x) p = listPerm σ (encMat k m Z x') p := by
    intro p hp
    have hp' : p.val < k - 1 := by
      have h1 := p.isLt
      have h2 : p.val ≠ k - 1 := fun h' => hp (Fin.ext h')
      omega
    have hrow : encMat k m Z x p = encMat k m Z x' p := encMat_row_eq fun a => by
      have h1 := congrFun h a
      simp only [tops, Prod.mk.injEq] at h1
      exact ⟨by simpa [St.rowsTop] using congrFun h1.1 ⟨p.val, hp'⟩,
        by simpa [St.rowsTop] using congrFun h1.2 ⟨p.val, hp'⟩⟩
    change (fun c : LCol (encWidth k m Z) => encMat k m Z x p ⟨c.1, σ c.1 c.2⟩) =
      fun c : LCol (encWidth k m Z) => encMat k m Z x' p ⟨c.1, σ c.1 c.2⟩
    rw [hrow]
  simp only [Set.indicator_apply]
  exact if_congr (hS _ _ hrows) rfl rfl

end CommunicationComplexity.NOF.DisjRand.Ind

namespace CommunicationComplexity.NOF.DisjRand.P1

/-- **[She13] (4.32)**, the Cauchy–Schwarz step of Lemma 4.15: for a `k`-dimensional cylinder
intersection `C` (`k ≥ 2`) there is a set `χ` of `(k+1)`-row encoded lists that is a
`(k−1)`-dimensional cylinder intersection for every fixed value of the last two rows, with
`corr(C)² ≤ ⟨Φ_χ, ⊗_a λ_{k,m}⟩`. -/
theorem corr_sq_le_phiInner {k m d n : ℕ} (hk : 2 ≤ k) (Z : Fin n → Finset (Fin d → Bool))
    (C : Set (LInp k (encWidth k m Z))) (hC : IsCylIntersection C) :
    ∃ χ : Set (LInp (k + 1) (encWidth k m Z)), IsCylSlices χ ∧
      corr k m d Z C ^ 2 ≤ phiInner k m d Z χ (fun _ => lam k m) := by
  classical
  have hk1 : 1 ≤ k := by omega
  obtain ⟨S, χ', hS, rfl, hχ⟩ := exists_cylSlices_split hk1 hC
  refine ⟨_, hχ, ?_⟩
  set χ := {X : LInp (k + 1) (encWidth k m Z) | rowsA X ∈ χ' ∧ rowsB X ∈ χ'} with hχdef
  set N : ℝ := ∏ e, ((encWidth k m Z e).factorial : ℝ) with hN
  have hNpos : 0 < N := Finset.prod_pos fun e _ => by exact_mod_cast Nat.factorial_pos _
  set D : (AIdx Z → MuSpace k m) → ℝ := fun x => ∏ a, disjSign (x a).1 with hD
  set s : (∀ e, Equiv.Perm (Fin (encWidth k m Z e))) → (AIdx Z → MuSpace k m) → ℝ :=
    fun σ x => S.indicator (fun _ => 1) (listPerm σ (encMat k m Z x)) with hs
  set G : (∀ e, Equiv.Perm (Fin (encWidth k m Z e))) → (AIdx Z → MuSpace k m) → ℝ :=
    fun σ x => D x * χ'.indicator (fun _ => 1) (listPerm σ (encMat k m Z x)) with hG
  -- the correlation as a sum over `σ` and `x`
  have hcorr : corr k m d Z (S ∩ χ') =
      (1 / N) * ∑ σ, ∑ x, Ind.wMu x * s σ x * G σ x := by
    have hind : ∀ y : LInp k (encWidth k m Z), (S ∩ χ').indicator (fun _ => (1 : ℝ)) y =
        S.indicator (fun _ => 1) y * χ'.indicator (fun _ => 1) y := by
      intro y
      by_cases h1 : y ∈ S
      · by_cases h2 : y ∈ χ'
        · rw [Set.indicator_of_mem (show y ∈ S ∩ χ' from ⟨h1, h2⟩), Set.indicator_of_mem h1,
            Set.indicator_of_mem h2, mul_one]
        · rw [Set.indicator_of_notMem (show y ∉ S ∩ χ' from fun h => h2 h.2),
            Set.indicator_of_notMem h2, mul_zero]
      · rw [Set.indicator_of_notMem (show y ∉ S ∩ χ' from fun h => h1 h.1),
          Set.indicator_of_notMem h1, zero_mul]
    rw [Sim.corr_eq_sum_mu_listPerm hk1, ← hN]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun x _ => ?_
    rw [hind, Finset.prod_mul_distrib, Ind.wMu]
    ring
  -- Cauchy–Schwarz over the fibres of the tops
  have hCS := Ind.sq_sum_le_fibre Ind.tops Ind.wMu Ind.wMu_nonneg s
    (fun σ x => by
      simp only [hs]
      rw [Set.indicator_apply]
      split_ifs <;> norm_num)
    (fun σ x x' h => Ind.indicator_listPerm_encMat_eq hk1 hS σ h) G
  -- normalization: `Σ_σ Σ_x w x = ∏_e (w_e)!`
  have hW : ∑ _σ : (∀ e, Equiv.Perm (Fin (encWidth k m Z e))),
      ∑ x : AIdx Z → MuSpace k m, Ind.wMu x = N := by
    have h1 : ∑ x : AIdx Z → MuSpace k m, Ind.wMu x = 1 := by
      simp only [Ind.wMu]
      rw [← Fintype.prod_sum (fun (_ : AIdx Z) (y : MuSpace k m) => mu k m y), sum_mu hk1,
        Finset.prod_const_one]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hN]
    push_cast
    rfl
  -- the pair sum is `N` times `⟨Φ, ⊗ λ⟩`
  have hR : ∑ σ, ∑ x, ∑ x', Ind.fibreKer Ind.tops Ind.wMu x x' * (G σ x * G σ x') =
      N * phiInner k m d Z χ (fun _ => lam k m) := by
    have h1 : ∑ σ, ∑ x, ∑ x', Ind.fibreKer Ind.tops Ind.wMu x x' * (G σ x * G σ x') =
        ∑ x, ∑ x', Ind.fibreKer Ind.tops Ind.wMu x x' * ∑ σ, G σ x * G σ x' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    rw [h1, Ind.sum_fibreKer_eq_sum_lam hk1, phiInner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    have hG2 : ∀ σ, G σ (fun a => Ind.vw₁ (X a)) * G σ (fun a => Ind.vw₂ (X a)) =
        (∏ a, disjSign (view₁ (X a).1) * disjSign (view₂ (X a).1)) *
          χ.indicator (fun _ => 1) (listPerm σ (encMat k m Z X)) := by
      intro σ
      have hA : rowsA (listPerm σ (encMat k m Z X)) =
          listPerm σ (encMat k m Z (fun a => Ind.vw₁ (X a))) := by
        rw [Sim.rowsA_listPerm, Sim.rowsA_encMat]; rfl
      have hB : rowsB (listPerm σ (encMat k m Z X)) =
          listPerm σ (encMat k m Z (fun a => Ind.vw₂ (X a))) := by
        rw [Sim.rowsB_listPerm, Sim.rowsB_encMat k m hk]; rfl
      have hχX : χ.indicator (fun _ => (1 : ℝ)) (listPerm σ (encMat k m Z X)) =
          χ'.indicator (fun _ => 1) (listPerm σ (encMat k m Z (fun a => Ind.vw₁ (X a)))) *
            χ'.indicator (fun _ => 1) (listPerm σ (encMat k m Z (fun a => Ind.vw₂ (X a)))) := by
        rw [← hA, ← hB]
        set Y := listPerm σ (encMat k m Z X)
        by_cases h1 : rowsA Y ∈ χ'
        · by_cases h2 : rowsB Y ∈ χ'
          · rw [Set.indicator_of_mem (show Y ∈ χ from ⟨h1, h2⟩), Set.indicator_of_mem h1,
              Set.indicator_of_mem h2, mul_one]
          · rw [Set.indicator_of_notMem (show Y ∉ χ from fun h => h2 h.2),
              Set.indicator_of_notMem h2, mul_zero]
        · rw [Set.indicator_of_notMem (show Y ∉ χ from fun h => h1 h.1),
            Set.indicator_of_notMem h1, zero_mul]
      rw [hχX, Finset.prod_mul_distrib]
      simp only [hG, hD, Ind.vw₁, Ind.vw₂]
      ring
    rw [Finset.sum_congr rfl fun σ _ => hG2 σ, ← Finset.mul_sum, Sim.sum_listPerm_encMat, phi]
    have hy : ∀ y, listArrW (encH Z (fun a => hist (X a).1) (fun a => hist (X a).2)) y *
        χ.indicator (fun _ => (1 : ℝ)) y =
          χ.indicator (listArrW (encH Z (fun a => hist (X a).1) (fun a => hist (X a).2))) y := by
      intro y
      by_cases h : y ∈ χ
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    simp only [hy]
    ring
  -- conclusion
  rw [hcorr, mul_pow]
  calc (1 / N) ^ 2 * (∑ σ, ∑ x, Ind.wMu x * s σ x * G σ x) ^ 2
      ≤ (1 / N) ^ 2 * (N * (N * phiInner k m d Z χ (fun _ => lam k m))) := by
        refine mul_le_mul_of_nonneg_left (hCS.trans (le_of_eq ?_)) (sq_nonneg _)
        rw [hW, hR]
    _ = phiInner k m d Z χ (fun _ => lam k m) := by
        field_simp

end CommunicationComplexity.NOF.DisjRand.P1
