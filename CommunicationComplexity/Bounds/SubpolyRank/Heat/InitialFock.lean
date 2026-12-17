import CommunicationComplexity.Bounds.SubpolyRank.Heat.Common

/-!
# Fock-space facts used by (3.9)

Facts about the Fock model of `Heat/FockModel.lean` that the three bounds (3.9) of the proof of
Proposition 3.1 (Luo, §3.3, lines 416–444 of the source) use; the statements are in the
sub-namespace `Heat.Initial`.

* The bound `‖⟨T, g^{⊗s}⟩_bil‖² ≤ s! ‖T‖²` for every `T ∈ V^{⊗s}` (§3.2, lines 316–317: for
  symmetric `T` it is an equality; the inequality is what the bounds use) is `fockSq_ev_le` of
  `Heat/Common.lean`; here `sqrt_fockSq_ev_le` and `norm_embH_ev_le` restate it. This file also
  has `ev_{s+1}(T) = ∑_i g_i ev_s(T(i, ·))` (`ev_succ`) and the insertion bound
  `‖∑_i g_i q_i‖² ≤ (d + 1) ∑_i ‖q_i‖²` for `deg q_i ≤ d` (`fockSq_sum_X_mul_le`), which uses
  `∂_i^* = M_{g_i}` and the one-derivative case of Lemma 3.2.
* `ev_mul_ev`, `norm_tensT`: `ev_a(x) ev_b(y) = ev_{a+b}(x ⊗ y)` and `‖x ⊗ y‖ = ‖x‖ ‖y‖`.
* `fockSq_sq_le`: `‖f‖⁴ ≤ ‖f²‖²`, the algebraic replacement of `‖f‖_4² ≥ ‖f‖_2²` (milestone-0
  report, F30): the `α = 0` weight of Lemma 3.2's expansion.
* `norm_embH_sq_le`, `norm_embH_sq` (`Heat/Common.lean`): the normalized coordinates of `H` see
  at most the Fock norm, and all of it for polynomials of degree at most `2D`.
* `fFock_zero`: `f(0) = ∑_{s=1}^{D} ζ^{s/2}/s! ⟨T_s, g^{⊗s}⟩`, since `Z_s(0) = T_s`.
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Initial

open MvPolynomial Finset
open scoped InnerProductSpace

variable {n : ℕ}

/-! ### The Fock form -/

theorem fockSq_one : fockSq (1 : Pol n) = 1 := by
  rw [fockSq, fock_one_left]; simp

theorem fock_sub_right (p q q' : Pol n) : fock p (q - q') = fock p q - fock p q' := by
  rw [fock_comm, fock_sub_left, fock_comm q, fock_comm q']

/-- `2 ⟨p, q⟩ ≤ ‖p‖² + ‖q‖²`. -/
theorem two_fock_le (p q : Pol n) : 2 * fock p q ≤ fockSq p + fockSq q := by
  have h := fockSq_nonneg (p - q)
  rw [fockSq, fock_sub_left, fock_sub_right, fock_sub_right, fock_comm q p] at h
  rw [fockSq, fockSq]
  linarith

/-- `‖p‖² ≥ p_0²`. -/
theorem sq_coeff_le_fockSq (q : Pol n) (α : Fin n →₀ ℕ) :
    (mfact α : ℝ) * q.coeff α ^ 2 ≤ fockSq q := by
  by_cases h : q.coeff α = 0
  · rw [h]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact fockSq_nonneg q
  have hm : α ∈ q.support := mem_support_iff.mpr h
  rw [fockSq, fock_eq_left (s := q.support) Subset.rfl]
  have ht : ∀ β ∈ q.support, 0 ≤ (mfact β : ℝ) * q.coeff β * q.coeff β :=
    fun β _ => by rw [mul_assoc]; exact mul_nonneg (mfact_pos _).le (mul_self_nonneg _)
  have := single_le_sum ht hm
  simpa [sq, mul_assoc] using this

/-- **`‖f‖⁴ ≤ ‖f²‖²`** (the step `‖f‖_4² ≥ ‖f‖_2²` of line 444, milestone-0 report F30): the
weight `w_0 = ‖f(∂) f‖²` of the expansion `‖f f‖² = ∑_α w_α` of Lemma 3.2 is at least the
square of the constant coefficient `(f(∂) f)(0) = ‖f‖²`. -/
theorem fockSq_sq_le (p : Pol n) : fockSq p ^ 2 ≤ fockSq (p ^ 2) := by
  have hc : (dop p p).coeff 0 = fockSq p := by
    rw [← fock_one_left, ← fock_mul_dop, mul_one]; rfl
  have hw := sq_coeff_le_fockSq (dop p p) 0
  rw [hc] at hw
  simp only [mfact, Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero, prod_const_one,
    Nat.cast_one, one_mul] at hw
  rw [pow_two p, fockSq_mul_expand (degLT_of_totalDegree_le (le_refl p.totalDegree))]
  refine hw.trans ?_
  let W (k : ℕ) := (k.factorial : ℝ)⁻¹ * ∑ i : Fin k → Fin n, fockSq (dop (dw i p) p)
  have hn (k : ℕ) (_ : k ∈ range (p.totalDegree + 1)) : 0 ≤ W k :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => fockSq_nonneg _)
  have h0 := single_le_sum hn (mem_range.mpr (Nat.zero_lt_succ _))
  simpa only [W, sum_words_zero, dw_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
    using h0

/-- **Insertion of one Gaussian factor**: `‖∑_i g_i q_i‖² ≤ (d + 1) ∑_i ‖q_i‖²` when every
`q_i` has degree at most `d` (§3.2, line 318, with `h = 1`). By `∂_i^* = M_{g_i}`,
`⟨g_i q_i, g_j q_j⟩ = [i = j] ⟨q_i, q_j⟩ + ⟨∂_i q_j, ∂_j q_i⟩`, and the cross terms are at most
`∑_{i,j} ‖∂_i q_j‖² ≤ d ∑_j ‖q_j‖²`. -/
theorem fockSq_sum_X_mul_le {d : ℕ} (q : Fin n → Pol n) (hq : ∀ i, DegLT (q i) (d + 1)) :
    fockSq (∑ i, X i * q i) ≤ (d + 1) * ∑ i, fockSq (q i) := by
  classical
  have key : ∀ i j, fock (X i * q i) (X j * q j) =
      (if i = j then fockSq (q i) else 0) + fock (pderiv i (q j)) (pderiv j (q i)) := by
    intro i j
    rw [fock_X_mul, Derivation.leibniz, pderiv_X, fock_add_right, smul_eq_mul, smul_eq_mul,
      fock_comm (q i) (X j * _), fock_X_mul, add_comm]
    congr 1
    by_cases hij : i = j
    · subst hij; simp [fockSq]
    · simp [Ne.symm hij, hij]
  have hexp : fockSq (∑ i, X i * q i) =
      ∑ i, fockSq (q i) + ∑ i, ∑ j, fock (pderiv i (q j)) (pderiv j (q i)) := by
    rw [fockSq, fock_sum_left]
    simp_rw [fock_sum_right, key, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hcross : ∑ i, ∑ j, fock (pderiv i (q j)) (pderiv j (q i)) ≤
      ∑ j, ∑ i, fockSq (pderiv i (q j)) := by
    have h2 : 2 * ∑ i, ∑ j, fock (pderiv i (q j)) (pderiv j (q i)) ≤
        ∑ i, ∑ j, fockSq (pderiv i (q j)) + ∑ i, ∑ j, fockSq (pderiv j (q i)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => two_fock_le _ _
    have h3 : ∑ i, ∑ j, fockSq (pderiv j (q i)) = ∑ i, ∑ j, fockSq (pderiv i (q j)) :=
      Finset.sum_comm
    rw [h3] at h2
    have h4 : ∑ i, ∑ j, fockSq (pderiv i (q j)) = ∑ j, ∑ i, fockSq (pderiv i (q j)) :=
      Finset.sum_comm
    linarith
  have hd : ∀ j, ∑ i, fockSq (pderiv i (q j)) ≤ d * fockSq (q j) := fun j => by
    simpa using sum_fockSq_pderiv_mul_le (hq j) 1
  rw [hexp]
  have hsum : ∑ j, ∑ i, fockSq (pderiv i (q j)) ≤ ∑ j, (d : ℝ) * fockSq (q j) :=
    Finset.sum_le_sum fun j _ => hd j
  rw [← Finset.mul_sum] at hsum
  linarith

/-! ### Words and the evaluation map `ev_s` -/

theorem gw_elim0 (ι : Fin 0 → Fin n) : gw ι = 1 := by
  simp [gw]

theorem ev_add {s : ℕ} (T T' : VT n s) : ev (T + T') = ev T + ev T' := by
  simp [ev, add_smul, Finset.sum_add_distrib]

theorem ev_smul {s : ℕ} (c : ℝ) (T : VT n s) : ev (c • T) = c • ev T := by
  simp [ev, smul_smul, Finset.smul_sum]

/-- `ev_s` as a linear map. -/
noncomputable def evL (s : ℕ) : VT n s →ₗ[ℝ] Pol n where
  toFun := ev
  map_add' := ev_add
  map_smul' := ev_smul

theorem evL_apply {s : ℕ} (T : VT n s) : evL s T = ev T := rfl

theorem ev_sum {s : ℕ} {ι : Type*} (S : Finset ι) (T : ι → VT n s) :
    ev (∑ i ∈ S, T i) = ∑ i ∈ S, ev (T i) :=
  map_sum (evL s) T S

theorem ev_neg {s : ℕ} (T : VT n s) : ev (-T) = -ev T := map_neg (evL s) T

theorem ev_sub {s : ℕ} (T T' : VT n s) : ev (T - T') = ev T - ev T' := map_sub (evL s) T T'

theorem ev_zero {s : ℕ} : ev (0 : VT n s) = 0 := map_zero (evL s)

theorem degLT_ev {s : ℕ} (T : VT n s) : DegLT (ev T) (s + 1) :=
  degLT_of_totalDegree_le (totalDegree_ev T)

/-- The slice `T(i, ·)` of `T ∈ V^{⊗(s+1)}`. -/
noncomputable def consSlice {s : ℕ} (T : VT n (s + 1)) (i : Fin n) : VT n s :=
  WithLp.toLp 2 fun ι => T (Fin.cons i ι)

/-- `ev_{s+1}(T) = ∑_i g_i ev_s(T(i, ·))`. -/
theorem ev_succ {s : ℕ} (T : VT n (s + 1)) : ev T = ∑ i, X i * ev (consSlice T i) := by
  unfold ev
  rw [sum_words_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [gw_cons, consSlice, PiLp.toLp_apply, mul_smul_comm]

theorem norm_sq_eq_sum_consSlice {s : ℕ} (T : VT n (s + 1)) :
    ‖T‖ ^ 2 = ∑ i, ‖consSlice T i‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, consSlice]
  rw [sum_words_succ]

theorem ev_order_zero (T : VT n 0) : ev T = C (T Fin.elim0) := by
  rw [ev, sum_words_zero, gw_elim0, smul_eq_C_mul, mul_one]

/-- `x ⊗ y ∈ V^{⊗(a+b)}`: `x` on the first `a` slots, `y` on the last `b`. -/
noncomputable def tensT {a b : ℕ} (x : VT n a) (y : VT n b) : VT n (a + b) :=
  WithLp.toLp 2 fun κ => x (fun i => κ (Fin.castAdd b i)) * y (fun j => κ (Fin.natAdd a j))

theorem sum_append {M : Type*} [AddCommMonoid M] {a b : ℕ} (F : (Fin (a + b) → Fin n) → M) :
    ∑ κ, F κ = ∑ α : Fin a → Fin n, ∑ β : Fin b → Fin n, F (Fin.append α β) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv a b) _ _ fun x => rfl).symm

theorem tensT_append {a b : ℕ} (x : VT n a) (y : VT n b) (α : Fin a → Fin n)
    (β : Fin b → Fin n) : tensT x y (Fin.append α β) = x α * y β := by
  simp [tensT, Fin.append_left, Fin.append_right]

/-- `ev_a(x) ev_b(y) = ev_{a+b}(x ⊗ y)`. -/
theorem ev_mul_ev {a b : ℕ} (x : VT n a) (y : VT n b) : ev x * ev y = ev (tensT x y) := by
  unfold ev
  rw [Finset.sum_mul_sum, sum_append]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [tensT_append, gw_append, smul_mul_smul_comm]

theorem norm_tensT {a b : ℕ} (x : VT n a) (y : VT n b) : ‖tensT x y‖ = ‖x‖ * ‖y‖ := by
  have h : ‖tensT x y‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, sum_append, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [tensT_append, mul_pow]
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

/-- `‖ev_s(T)‖ ≤ √(s!) ‖T‖` in the Fock norm. -/
theorem sqrt_fockSq_ev_le {s : ℕ} (T : VT n s) :
    √(fockSq (ev T)) ≤ √(s.factorial : ℝ) * ‖T‖ := by
  rw [← Real.sqrt_sq (norm_nonneg T), ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (fockSq_ev_le T)

/-! ### Normalized coordinates -/

/-- `embH` as a linear map. -/
noncomputable def embHL (E : ℕ) : Pol n →ₗ[ℝ] EuclideanSpace ℝ (HIdx E n) where
  toFun := embH E
  map_add' := embH_add E
  map_smul' := fun c p => by
    ext α
    simp only [embH, coeff_smul, smul_eq_mul, PiLp.toLp_apply, RingHom.id_apply,
      PiLp.smul_apply]
    ring

theorem embHL_apply (E : ℕ) (p : Pol n) : embHL E p = embH E p := rfl

theorem embH_neg (E : ℕ) (p : Pol n) : embH E (-p) = -embH E p := map_neg (embHL E) p

theorem embH_sub (E : ℕ) (p q : Pol n) : embH E (p - q) = embH E p - embH E q :=
  map_sub (embHL E) p q

/-- The embedding of the degree-bounded exponents. -/
def monoEmb (n d : ℕ) : Mono n d ↪ (Fin n →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩

theorem sum_sq_embH (E : ℕ) (p : Pol n) :
    ∑ α : HIdx E n, (embH E p α) ^ 2 =
      ∑ α ∈ univ.map (monoEmb n (2 * dD E)), (mfact α : ℝ) * p.coeff α * p.coeff α := by
  rw [sum_map]
  refine sum_congr rfl fun α _ => ?_
  change (√(mfact α.val : ℝ) * p.coeff α.val) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (mfact_pos _).le]
  change _ = (mfact α.val : ℝ) * p.coeff α.val * p.coeff α.val
  ring

theorem norm_embH_le (E : ℕ) (p : Pol n) : ‖embH E p‖ ≤ √(fockSq p) :=
  Real.le_sqrt_of_sq_le (norm_embH_sq_le E p)

/-- `‖embH(ev_s T)‖ ≤ √(s!) ‖T‖`. -/
theorem norm_embH_ev_le (E : ℕ) {s : ℕ} (T : VT n s) :
    ‖embH E (ev T)‖ ≤ √(s.factorial : ℝ) * ‖T‖ :=
  (norm_embH_le E _).trans (sqrt_fockSq_ev_le T)

/-! ### The heat flow at `t = 0` -/

section Flow

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

theorem heatZ_zero (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) (s : ℕ) :
    heatZ E Φ T s 0 = T s := by
  have hz : (0 : ℝ) • heatOp E Φ s = 0 := by ext x; simp
  rw [heatZ, hz, neg_zero, NormedSpace.exp_zero]
  rfl

/-- `f(0) = ∑_{s=1}^{D} ζ^{s/2}/s! ⟨T_s, g^{⊗s}⟩`. -/
theorem fFock_zero (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) :
    fFock E Φ T 0 =
      ∑ s ∈ Icc 1 (dD E), ((dD E : ℝ) ^ (20 * s) / s.factorial) • ev (T s) := by
  simp only [fFock, heatZ_zero]

end Flow

end CommunicationComplexity.SubpolyRank.Heat.Initial
