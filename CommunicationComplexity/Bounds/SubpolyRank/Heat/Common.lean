import CommunicationComplexity.Bounds.SubpolyRank.Heat.Pins
import CommunicationComplexity.Bounds.SubpolyRank.Heat.ProductRule
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Shared facts about the Fock model

Facts about the objects of `Heat/FockModel.lean` that several of the independent steps of the
proof of Proposition 3.1 (Luo, §3.2–§3.3, lines 278–444 of the source) use: the square step
(3.6), the error step (3.7), the shared-argument steps (3.8) and the initial bounds (3.9). Each
is proved once here, in the namespace `Heat`.

* Words: `gw_cons`, `gw_append`, `gw_comp_perm` (`g^ι` for words `ι`), and
  `sum_fin_succ_eq_Icc` (`∑_{u < N} F(u + 1) = ∑_{s=1}^{N} F(s)`).
* Degrees: `totalDegree_gw`, `totalDegree_ev`, `totalDegree_dw`, and for the curves of §3.3
  `totalDegree_fFock` (`deg f ≤ D`), `totalDegree_xFock` (`deg X ≤ 2D`), `totalDegree_bOp`
  (`𝓑_u` lowers the degree by `u`) and `totalDegree_wFock` (`deg W_u ≤ 2D - u`).
* The Fock form: `fock_one_left`, `fock_monomial_right`, `fock_gw` (`⟨g^ι, p⟩ = (∂_ι p)(0)`),
  `dop_gw` (`g^a(∂) = ∂_a`) and `fock_gw_mul` (`⟨g^a p, r⟩ = ⟨p, ∂_a r⟩`).
* The tensor evaluation bound `fockSq_ev_le`: `‖⟨W, g^{⊗m}⟩‖² ≤ m! ‖W‖²` for every `W`
  (§3.2, lines 316–320), from `⟨g^ι, p⟩ = (∂_ι p)(0)` and the normal ordering of Lemma 3.2
  (`sum_coeff0_dw_sq_le`).
* Normalized coordinates: `embH_smul`, `embH_sum`, `norm_embH_sq_le` and `norm_embH_sq` (the
  coordinates see at most the Fock norm, and all of it in degree at most `2D`), the coordinate
  pairing `inner_embH_left` (`⟪[p], x⟫ = ⟨p, x̃⟩_Fock`), `inner_embG`, `unembH_embH`,
  `bOp_sum`, and `clm_apply_eq_sum` (a linear map between coordinate spaces in terms of its
  matrix entries).
* The first identity of (3.6), `𝓑 X = 2 W + C` in coordinates (`bH_xH`).
* The heat flow `Ż_s = -A_s Z_s` (`hasDerivAt_heatZ`).
* Constants: `lam_nonneg`, `lL_eq`.
-/

namespace CommunicationComplexity.SubpolyRank.Heat

open MvPolynomial Finset
open scoped InnerProductSpace

variable {n : ℕ}

/-! ### Words -/

theorem gw_cons {m : ℕ} (i : Fin n) (ι : Fin m → Fin n) :
    gw (Fin.cons i ι : Fin (m + 1) → Fin n) = X i * gw ι := by
  simp [gw, Fin.prod_univ_succ]

theorem gw_append {a b : ℕ} (κ : Fin a → Fin n) (κ' : Fin b → Fin n) :
    gw (Fin.append κ κ') = gw κ * gw κ' := by
  simp [gw, Fin.prod_univ_add]

/-- `g^{a ∘ π} = g^a`. -/
theorem gw_comp_perm {u : ℕ} (a : Fin u → Fin n) (π : Equiv.Perm (Fin u)) :
    gw (a ∘ π) = gw a := by
  unfold gw
  exact Fintype.prod_equiv π _ _ (fun r => rfl)

/-- `∑_{u' < N} F(u' + 1) = ∑_{s = 1}^{N} F(s)`. -/
theorem sum_fin_succ_eq_Icc {M : Type*} [AddCommMonoid M] (N : ℕ) (F : ℕ → M) :
    ∑ u' : Fin N, F (u' + 1) = ∑ s ∈ Icc 1 N, F s := by
  rw [Fin.sum_univ_eq_sum_range (fun i => F (i + 1)) N, Finset.range_eq_Ico,
    Finset.sum_Ico_add' F 0 N 1]
  rfl

/-! ### Degrees -/

theorem totalDegree_gw {s : ℕ} (ι : Fin s → Fin n) : (gw ι).totalDegree ≤ s := by
  unfold gw
  exact (totalDegree_finsetProd _ _).trans (by simp)

theorem totalDegree_ev {s : ℕ} (Z : VT n s) : (ev Z).totalDegree ≤ s :=
  totalDegree_finsetSum_le fun ι _ => (totalDegree_smul_le _ _).trans (totalDegree_gw ι)

theorem totalDegree_dw {d : ℕ} {p : Pol n} (h : p.totalDegree ≤ d) {u : ℕ}
    (ι : Fin u → Fin n) : (dw ι p).totalDegree ≤ d - u := by
  apply Finset.sup_le
  exact fun α hα => Nat.le_of_lt_succ (degLT_dw_sub (degLT_of_totalDegree_le h) ι α hα)

section Model

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

theorem totalDegree_fFock (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (t : ℝ) : (fFock E Φ T t).totalDegree ≤ dD E :=
  totalDegree_finsetSum_le fun _ hs =>
    (totalDegree_smul_le _ _).trans ((totalDegree_ev _).trans (mem_Icc.mp hs).2)

theorem totalDegree_xFock (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (t : ℝ) : (xFock E Φ T t).totalDegree ≤ 2 * dD E :=
  (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (totalDegree_fFock E Φ T t))

theorem totalDegree_bOp (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (u : ℕ)
    (q : CodIdx n μ u) {d : ℕ} {p : Pol n} (hp : p.totalDegree ≤ d) :
    (bOp E Φ u p q).totalDegree ≤ d - u :=
  (totalDegree_smul_le _ _).trans (totalDegree_finsetSum_le fun ι _ =>
    (totalDegree_smul_le _ _).trans (totalDegree_dw hp ι))

/-- `W_u = f 𝓑_u f` has degree at most `2D - u`. -/
theorem totalDegree_wFock (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (t : ℝ) (u : ℕ) (q : CodIdx n μ u) :
    (wFock E Φ T u t q).totalDegree ≤ 2 * dD E - u := by
  by_cases h : u ≤ dD E
  · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (totalDegree_fFock E Φ T t)
      (totalDegree_bOp E Φ u q (totalDegree_fFock E Φ T t))).trans (by omega))
  · have hh : DegLT (fFock E Φ T t) u :=
      (degLT_of_totalDegree_le (totalDegree_fFock E Φ T t)).mono (by omega)
    simp [wFock, bOp, dw_eq_zero hh]

end Model

/-! ### The Fock form -/

theorem fock_one_left (p : Pol n) : fock 1 p = p.coeff 0 := by
  rw [fock_eq_left (s := {0}) (by simp), sum_singleton]
  simp [mfact]

theorem fock_monomial_right (p : Pol n) (β : Fin n →₀ ℕ) :
    fock p (MvPolynomial.monomial β 1) = (mfact β : ℝ) * p.coeff β := by
  classical
  rw [fock_eq_right (s := {β}) (MvPolynomial.support_monomial_subset), sum_singleton,
    MvPolynomial.coeff_monomial]
  simp

/-- `⟨g^ι, p⟩ = (∂_ι p)(0)`. -/
theorem fock_gw {m : ℕ} (ι : Fin m → Fin n) (p : Pol n) : fock (gw ι) p = (dw ι p).coeff 0 := by
  induction m generalizing p with
  | zero =>
    have : gw ι = 1 := by simp [gw]
    rw [this, fock_one_left, dw_zero]
  | succ m ih =>
    rw [← Fin.cons_self_tail ι, gw_cons, fock_X_mul, ih, dw_pderiv, dw_cons]

/-- `g^a(∂) = ∂_a`. -/
theorem dop_gw {h : ℕ} (a : Fin h → Fin n) (r : Pol n) : dop (gw a) r = dw a r := by
  induction h generalizing r with
  | zero =>
    have : gw a = C 1 := by simp [gw]
    rw [this, dop_C]
    simp
  | succ h ih =>
    have : gw a = gw (Fin.tail a) * X (a 0) := by
      unfold gw
      rw [Fin.prod_univ_succ, mul_comm]
      rfl
    rw [this, dop_mul_X, ih, dw_pderiv, dw_succ]

/-- `⟨g^a p, r⟩ = ⟨p, ∂_a r⟩`: insertion is the Fock adjoint of the ordered derivative. -/
theorem fock_gw_mul {h : ℕ} (a : Fin h → Fin n) (p r : Pol n) :
    fock (gw a * p) r = fock p (dw a r) := by
  rw [fock_mul_dop, dop_gw]

/-! ### The tensor evaluation bound -/

theorem coeff_zero_sq_le (q : Pol n) : (q.coeff 0) ^ 2 ≤ fockSq q := by
  by_cases h : q.coeff 0 = 0
  · rw [h, zero_pow two_ne_zero]; exact fockSq_nonneg q
  have hm : (0 : Fin n →₀ ℕ) ∈ q.support := mem_support_iff.mpr h
  rw [fockSq, fock_eq_left (s := q.support) Subset.rfl]
  have ht : ∀ α ∈ q.support, 0 ≤ (mfact α : ℝ) * q.coeff α * q.coeff α := fun α _ => by
    rw [mul_assoc]; exact mul_nonneg (mfact_pos _).le (mul_self_nonneg _)
  simpa [mfact, sq] using single_le_sum ht hm

theorem coeff_zero_dop_one (r : Pol n) : (dop r 1).coeff 0 = r.coeff 0 := by
  rw [← fock_one_left, ← fock_mul_dop, mul_one, fock_comm, fock_one_left]

/-- `∑_{ι ∈ [n]^m} (∂_ι p)(0)² ≤ m! ‖p‖²`. -/
theorem sum_coeff0_dw_sq_le (p : Pol n) (m : ℕ) :
    ∑ ι : Fin m → Fin n, ((dw ι p).coeff 0) ^ 2 ≤ m.factorial * fockSq p := by
  set H := p.totalDegree
  have hp : DegLT p (H + 1) := degLT_of_totalDegree_le le_rfl
  by_cases hm : m ≤ H
  · have e := fockSq_mul_expand hp 1
    rw [mul_one] at e
    have hterm : ((m.factorial : ℝ))⁻¹ * ∑ ι : Fin m → Fin n, fockSq (dop (dw ι p) 1) ≤
        fockSq p := by
      rw [e]
      exact single_le_sum (f := fun h => ((h.factorial : ℝ))⁻¹ *
          ∑ ι : Fin h → Fin n, fockSq (dop (dw ι p) 1))
        (fun h _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ => fockSq_nonneg _))
        (mem_range.mpr (by omega))
    have h2 : ∑ ι : Fin m → Fin n, ((dw ι p).coeff 0) ^ 2 ≤
        ∑ ι : Fin m → Fin n, fockSq (dop (dw ι p) 1) := sum_le_sum fun ι _ => by
      rw [← coeff_zero_dop_one]; exact coeff_zero_sq_le _
    have hf : (0 : ℝ) < m.factorial := by positivity
    calc ∑ ι : Fin m → Fin n, ((dw ι p).coeff 0) ^ 2
        ≤ ∑ ι : Fin m → Fin n, fockSq (dop (dw ι p) 1) := h2
      _ = m.factorial * (((m.factorial : ℝ))⁻¹ *
            ∑ ι : Fin m → Fin n, fockSq (dop (dw ι p) 1)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hf.ne', one_mul]
      _ ≤ m.factorial * fockSq p := mul_le_mul_of_nonneg_left hterm hf.le
  · have h0 : ∀ ι : Fin m → Fin n, dw ι p = 0 := fun ι => dw_eq_zero (hp.mono (by omega)) ι
    have h1 : ∑ ι : Fin m → Fin n, ((dw ι p).coeff 0) ^ 2 = 0 :=
      sum_eq_zero fun ι _ => by rw [h0]; simp
    rw [h1]
    exact mul_nonneg (by positivity) (fockSq_nonneg p)

/-- **Gaussian insertion**: `‖⟨W, g^{⊗m}⟩‖² ≤ m! ‖W‖²`. -/
theorem fockSq_ev_le {m : ℕ} (W : VT n m) : fockSq (ev W) ≤ m.factorial * ‖W‖ ^ 2 := by
  set x := fockSq (ev W)
  have hx0 : 0 ≤ x := fockSq_nonneg _
  have h1 : x = ∑ ι, W ι * (dw ι (ev W)).coeff 0 := by
    simp only [x, fockSq]
    conv_lhs => arg 1; rw [ev]
    rw [fock_sum_left]
    simp [fock_smul_left, fock_gw]
  have h2 : x ^ 2 ≤ (∑ ι, W ι ^ 2) * ∑ ι : Fin m → Fin n, ((dw ι (ev W)).coeff 0) ^ 2 := by
    rw [h1]; exact sum_mul_sq_le_sq_mul_sq _ _ _
  rw [← EuclideanSpace.real_norm_sq_eq] at h2
  have h3 := sum_coeff0_dw_sq_le (ev W) m
  have h4 : x * x ≤ (m.factorial * ‖W‖ ^ 2) * x := by
    have := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    nlinarith
  rcases hx0.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_right h4 hpos
  · rw [← hzero]; positivity

/-! ### Normalized coordinates -/

/-- `fockSq` as a weighted sum of squares over any finite set containing the support. -/
theorem fockSq_eq_sum {p : Pol n} {s : Finset (Fin n →₀ ℕ)} (hs : p.support ⊆ s) :
    fockSq p = ∑ α ∈ s, (mfact α : ℝ) * p.coeff α ^ 2 := by
  rw [fockSq, fock_eq_left hs]
  exact Finset.sum_congr rfl fun α _ => by ring

/-- The coordinates of degree at most `d` capture at most the Fock norm. -/
theorem sum_mono_le (d : ℕ) (p : Pol n) :
    ∑ α : Mono n d, (mfact α.1 : ℝ) * p.coeff α.1 ^ 2 ≤ fockSq p := by
  classical
  set e : Mono n d ↪ (Fin n →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
  rw [fockSq_eq_sum (s := Finset.univ.map e ∪ p.support) subset_union_right]
  calc ∑ α : Mono n d, (mfact α.1 : ℝ) * p.coeff α.1 ^ 2
      = ∑ α ∈ Finset.univ.map e, (mfact α : ℝ) * p.coeff α ^ 2 := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg subset_union_left fun α _ _ =>
        mul_nonneg (mfact_pos α).le (sq_nonneg _)

/-- ... with equality for polynomials of degree at most `d`. -/
theorem sum_mono_eq {d : ℕ} {p : Pol n} (hp : p.totalDegree ≤ d) :
    ∑ α : Mono n d, (mfact α.1 : ℝ) * p.coeff α.1 ^ 2 = fockSq p := by
  classical
  set e : Mono n d ↪ (Fin n →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
  have hs : p.support ⊆ Finset.univ.map e := fun α hα =>
    Finset.mem_map.mpr ⟨⟨α, (le_totalDegree hα).trans hp⟩, Finset.mem_univ _, rfl⟩
  rw [fockSq_eq_sum hs, Finset.sum_map]
  rfl

/-- The normalized coordinates see at most the Fock norm: `‖embH p‖² ≤ ‖p‖²`. -/
theorem norm_embH_sq_le (E : ℕ) (p : Pol n) : ‖embH E p‖ ^ 2 ≤ fockSq p := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun α _ => ?_) (sum_mono_le (2 * dD E) p)
  simp only [embH, PiLp.toLp_apply]
  rw [mul_pow, Real.sq_sqrt (mfact_pos _).le]

/-- For degree at most `2D` the normalized coordinates see the whole Fock norm. -/
theorem norm_embH_sq (E : ℕ) {p : Pol n} (hp : p.totalDegree ≤ 2 * dD E) :
    ‖embH E p‖ ^ 2 = fockSq p := by
  rw [EuclideanSpace.real_norm_sq_eq, ← sum_mono_eq hp]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [embH, PiLp.toLp_apply]
  rw [mul_pow, Real.sq_sqrt (mfact_pos _).le]

theorem embH_smul (E : ℕ) (c : ℝ) (p : Pol n) : embH E (c • p) = c • embH E p := by
  ext α
  simp only [embH, coeff_smul, smul_eq_mul, PiLp.toLp_apply, PiLp.smul_apply]
  ring

theorem embH_sum (E : ℕ) {ι : Type*} (s : Finset ι) (p : ι → Pol n) :
    embH E (∑ i ∈ s, p i) = ∑ i ∈ s, embH E (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext α; simp [embH]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, embH_add, ih]

/-- The adjoint identity of the normalized coordinates: `⟪[p], x⟫ = ⟨p, x̃⟩_Fock` for every
polynomial `p`. The coordinates keep only the monomials of degree at most `2D`, so they are an
isometry only on polynomials of degree at most `2D` (`norm_embH_sq`); for example, at
`E = 1` the monomial `X^41` maps to zero. -/
theorem inner_embH_left (E : ℕ) (p : Pol n) (x : EuclideanSpace ℝ (HIdx E n)) :
    ⟪embH E p, x⟫_ℝ = fock p (unembH E x) := by
  simp only [unembH, fock_sum_right, fock_smul_right, fock_monomial_right, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, embH]
  refine sum_congr rfl fun α _ => ?_
  have hpos := mfact_pos α.1
  have hs : √(mfact α.1 : ℝ) ^ 2 = mfact α.1 := Real.sq_sqrt hpos.le
  have hs0 : √(mfact α.1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have key : ∀ y a c : ℝ, a ≠ 0 → y * (a * c) = y / a * (a ^ 2 * c) := by
    intro y a c ha; field_simp
  rw [key _ _ _ hs0, hs]

/-- A polynomial of degree at most `2D` is recovered from its coordinates. -/
theorem unembH_embH (E : ℕ) {p : Pol n} (h : p.totalDegree ≤ 2 * dD E) :
    unembH E (embH E p) = p := by
  classical
  set e : Mono n (2 * dD E) ↪ (Fin n →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
  have hsupp : p.support ⊆ univ.map e := fun α hα =>
    mem_map.mpr ⟨⟨α, (le_totalDegree hα).trans h⟩, mem_univ _, rfl⟩
  have hsum : ∑ α ∈ univ.map e, monomial α (p.coeff α) = p := by
    refine Eq.trans (sum_subset hsupp ?_).symm (support_sum_monomial_coeff p)
    intro α _ hα
    rw [notMem_support_iff.mp hα, map_zero]
  rw [sum_map] at hsum
  refine Eq.trans (sum_congr rfl ?_) hsum
  intro α _
  change (√(mfact α.val : ℝ) * p.coeff α.val / √(mfact α.val : ℝ)) •
    monomial α.val (1 : ℝ) = monomial α.val (p.coeff α.val)
  have hn := (Real.sqrt_pos.mpr (mfact_pos α.val)).ne'
  rw [mul_div_cancel_left₀ _ hn, smul_monomial, smul_eq_mul, mul_one]

section Model

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- The normalized coordinates of `G` capture its Fock form in each component, when the
component `u` has degree at most `2D - u`. -/
theorem inner_embG (E : ℕ) (K B : ∀ u, CodIdx n μ u → Pol n)
    (hK : ∀ u : Fin (2 * dD E), ∀ q, (K (u + 1) q).totalDegree ≤ 2 * dD E - (u + 1)) :
    ⟪embG E K, embG E B⟫_ℝ = ∑ u : Fin (2 * dD E), ∑ q, fock (K (u + 1) q) (B (u + 1) q) := by
  classical
  simp only [PiLp.inner_apply, embG, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  set e : Mono n (2 * dD E - (u + 1)) ↪ (Fin n →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
  have hs : (K (u + 1) q).support ⊆ Finset.univ.map e := fun α hα =>
    Finset.mem_map.mpr ⟨⟨α, (le_totalDegree hα).trans (hK u q)⟩, Finset.mem_univ _, rfl⟩
  rw [fock_eq_left hs, Finset.sum_map]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hs := Real.mul_self_sqrt (mfact_pos α.1).le
  simp only [e, Function.Embedding.coeFn_mk]
  calc _ = (√(mfact α.1 : ℝ) * √(mfact α.1 : ℝ)) * (K (u + 1) q).coeff α *
        (B (u + 1) q).coeff α := by ring
    _ = _ := by rw [hs]

theorem bOp_sum (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (u : ℕ) {ι : Type*}
    (s : Finset ι) (p : ι → Pol n) :
    bOp E Φ u (∑ i ∈ s, p i) = ∑ i ∈ s, bOp E Φ u (p i) :=
  map_sum ({ toFun := bOp E Φ u, map_add' := bOp_add E Φ u, map_smul' := bOp_smul E Φ u } :
    Pol n →ₗ[ℝ] (CodIdx n μ u → Pol n)) p s

/-- The first equality of (3.6), `𝓑 X = 2 W + C`, in the coordinates of `H` and `G`. -/
theorem bH_xH (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) (t : ℝ) :
    bH E Φ (xH E Φ T t) = (2 : ℝ) • wH E Φ T t + cH E Φ T t := by
  rw [xH, bH_apply, unembH_embH E (totalDegree_xFock E Φ T t), wH, cH, ← embG_smul, ← embG_add]
  apply congrArg (embG E)
  funext u q
  simp only [Pi.add_apply, Pi.smul_apply, wFock, cFock]
  rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
  ring

/-- `Ż_s = -A_s Z_s`. -/
theorem hasDerivAt_heatZ (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (s : ℕ) (t : ℝ) :
    HasDerivAt (fun x => heatZ E Φ T s x) (-(heatOp E Φ s (heatZ E Φ T s t))) t := by
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-heatOp E Φ s) t
  have h2 := h1.clm_apply (hasDerivAt_const t (T s))
  have e : ∀ x : ℝ, -(x • heatOp E Φ s) = x • -heatOp E Φ s := fun x => (smul_neg x _).symm
  simp only [heatZ, e]
  convert h2 using 1
  simp

end Model

/-- A linear map between coordinate spaces in terms of its matrix entries. -/
theorem clm_apply_eq_sum {K K' : Type*} [Fintype K] [DecidableEq K] [Fintype K']
    (G : EuclideanSpace ℝ K →L[ℝ] EuclideanSpace ℝ K') (x : EuclideanSpace ℝ K) (k' : K') :
    G x k' = ∑ k, ent G k' k * x k := by
  conv_lhs => rw [← (EuclideanSpace.basisFun K ℝ).sum_repr x]
  simp [map_sum, ent, mul_comm]

/-! ### Constants -/

theorem lam_nonneg (E u : ℕ) : 0 ≤ lam E u := by
  unfold lam lL rR
  positivity

theorem lL_eq (E : ℕ) : lL E = (dD E : ℝ) ^ (10 ^ 6 * dD E) := by
  unfold lL rR
  rw [← pow_mul]

end CommunicationComplexity.SubpolyRank.Heat
