import CommunicationComplexity.Bounds.SubpolyRank.Construct.Pins
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The size of `T_s = Δ_s W` (§4.3, lines 595–603)

The norm estimate behind hypothesis (i) of Proposition 3.1 for the tensors of a cycle (Luo §4.3,
lines 597–602: "Splitting degree `l` costs at most `s^l` by the multinomial formula, and changing
basis costs at most `16^l`"), for the coordinate form `tensT` of `Maps.lean`.

* `sum_splitCoef_sq_le`: for a fixed monomial `ν` of degree `l`, the squared splitting
  coefficients of the decompositions `ν = κ_1 + ⋯ + κ_s` (`κ_k` monomials of distinct indices)
  sum to at most `s^{2l}`. The squared coefficient is a product of multinomial coefficients
  (`splitCoef_sq`): `multinomial(l; |κ_1|, …, |κ_s|) ∏_i multinomial(ν_i; κ_1 i, …, κ_s i)`; the
  first factor is at most `s^l`, and the second sums to `s^l` over all decompositions (the
  multinomial theorem, `Finset.sum_pow_eq_sum_piAntidiag`).
* `inv_damp_le`: `d_l⁻¹ = 8^l (1 + l) ≤ 16^l`.
* `norm_sq_tensT_le`: `‖tensT W s‖² ≤ ∑_{ν ∈ S, |ν| ≥ s} W_ν² (16 s)^{2|ν|}` for any coefficient
  function `W` supported on a finite set `S`.
* `norm_tensT_wPoly_le`: for `W = wPoly w a` (coefficients `R^{E-|ν|} w_ν / a`, line 547) with
  `a > 0`, `‖w‖ ≤ 2a` and `16 s ≤ R`, `‖T_s‖ ≤ 2 R^E (16 s / R)^s`.

The paper bounds `‖T_s‖ ≤ 2R^E ∑_{l ≥ s} (16 s/R)^l` (line 602) by bounding each degree `l`
separately, using `‖W_l‖ ≤ 2R^{E-l}`. Here the entries of different degrees are summed in
squares, and `∑_l ‖wprev_l‖² = ‖wprev‖² ≤ 4a²`; this gives the leading term `l = s` of the paper's
sum as the bound (milestone-0 report `sec4a-setup.md`, F27). Only upper bounds are used: the
tuples of `V`-monomials summing to `ν` are bounded by all tuples of monomials summing to `ν`, so
the grade truncation at `g₀` plays no role here.
-/
namespace CommunicationComplexity.SubpolyRank.Construct.Tensor

open Heat Finset
open scoped InnerProductSpace

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-! ### Multinomial coefficients -/

/-- `∑_{a ∈ piAntidiag univ N} multinomial a = s^N` (the multinomial theorem at `1, …, 1`). -/
theorem sum_multinomial_piAntidiag (s N : ℕ) :
    ∑ a ∈ piAntidiag (univ : Finset (Fin s)) N, (Nat.multinomial univ a : ℝ) = (s : ℝ) ^ N := by
  have h := Finset.sum_pow_eq_sum_piAntidiag (univ : Finset (Fin s)) (fun _ => (1 : ℝ)) N
  simp only [one_pow, prod_const_one, mul_one, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  rw [h]

/-- A multinomial coefficient over `Fin s` is at most `s^N`, `N` the sum of the parts. -/
theorem multinomial_le_pow {s : ℕ} (f : Fin s → ℕ) :
    (Nat.multinomial univ f : ℝ) ≤ (s : ℝ) ^ (∑ k, f k) := by
  rw [← sum_multinomial_piAntidiag]
  refine single_le_sum (f := fun k => (Nat.multinomial univ k : ℝ)) (fun _ _ => by positivity) ?_
  simp

/-! ### Degrees and splitting coefficients -/

omit [DecidableEq τ] in
/-- The degree is additive: `|∑_k κ_k| = ∑_k |κ_k|`. -/
theorem mdeg_sum {s : ℕ} (μ : Fin s → τ → ℕ) : mdeg (∑ k, μ k) = ∑ k, mdeg (μ k) := by
  unfold mdeg
  simp only [Finset.sum_apply]
  exact Finset.sum_comm

omit [DecidableEq τ] in
/-- The squared splitting coefficient of `ν = ∑_k κ_k` is
`multinomial(|ν|; |κ_1|, …, |κ_s|) · ∏_i multinomial(ν_i; κ_1 i, …, κ_s i)`. -/
theorem splitCoef_sq {s : ℕ} (μ : Fin s → τ → ℕ) :
    splitCoef (∑ k, μ k) μ ^ 2 =
      (Nat.multinomial univ (fun k => mdeg (μ k)) : ℝ) *
        ∏ i, (Nat.multinomial univ (fun k => μ k i) : ℝ) := by
  have h1 := Nat.multinomial_spec univ (fun k => mdeg (μ k))
  have h2 : ∀ i, (∏ k, (μ k i).factorial) * Nat.multinomial univ (fun k => μ k i) =
      (∑ k, μ k i).factorial := fun i => Nat.multinomial_spec univ (fun k => μ k i)
  rw [← mdeg_sum] at h1
  have key : (mdeg (∑ k, μ k)).factorial * mfact (∑ k, μ k) =
      ((∏ k, mfact (μ k)) * ∏ k, (mdeg (μ k)).factorial) *
        (Nat.multinomial univ (fun k => mdeg (μ k)) *
          ∏ i, Nat.multinomial univ (fun k => μ k i)) := by
    rw [← h1]
    have hm : mfact (∑ k, μ k) =
        (∏ k, mfact (μ k)) * ∏ i, Nat.multinomial univ (fun k => μ k i) := by
      unfold mfact
      simp only [Finset.sum_apply]
      rw [← Finset.prod_congr rfl (fun i _ => h2 i), Finset.prod_mul_distrib,
        Finset.prod_comm (s := (univ : Finset (Fin s))) (t := (univ : Finset τ))]
    rw [hm]
    ring
  have hden : (0 : ℝ) < ((∏ k, mfact (μ k) : ℕ) : ℝ) * ((∏ k, (mdeg (μ k)).factorial : ℕ) : ℝ) := by
    have h1 : 0 < ∏ k, mfact (μ k) := Finset.prod_pos fun k _ => by
      unfold mfact; exact Finset.prod_pos fun i _ => Nat.factorial_pos _
    have h2 : 0 < ∏ k, (mdeg (μ k)).factorial := Finset.prod_pos fun k _ => Nat.factorial_pos _
    exact mul_pos (by exact_mod_cast h1) (by exact_mod_cast h2)
  unfold splitCoef
  rw [Real.sq_sqrt (by positivity), div_eq_iff hden.ne']
  have := congrArg (Nat.cast : ℕ → ℝ) key
  push_cast at this ⊢
  rw [this]
  ring

/-- **Splitting degree `l` costs at most `s^l`** (lines 597–598): over the tuples `κ` of indices
whose monomials `b (κ k)` sum to `ν`, the squared splitting coefficients sum to at most
`s^{2|ν|}`. -/
theorem sum_splitCoef_sq_le {n s : ℕ} (b : Fin n → τ → ℕ) (hb : Function.Injective b)
    (ν : τ → ℕ) :
    ∑ κ ∈ (univ : Finset (Fin s → Fin n)).filter (fun κ => ∑ k, b (κ k) = ν),
      splitCoef ν (fun k => b (κ k)) ^ 2 ≤ (s : ℝ) ^ (2 * mdeg ν) := by
  set Fl := (univ : Finset (Fin s → Fin n)).filter (fun κ => ∑ k, b (κ k) = ν) with hFl
  set P := Fintype.piFinset (fun i : τ => piAntidiag (univ : Finset (Fin s)) (ν i)) with hP
  set φ : (Fin s → Fin n) → τ → Fin s → ℕ := fun κ i k => b (κ k) i with hφ
  set h : (τ → Fin s → ℕ) → ℝ := fun p =>
    (Nat.multinomial univ (fun k => ∑ i, p i k) : ℝ) * ∏ i, (Nat.multinomial univ (p i) : ℝ)
    with hh
  have hφinj : Set.InjOn φ Fl := by
    intro κ _ κ' _ hκ
    funext k
    apply hb
    funext i
    exact congrFun (congrFun hκ i) k
  have hφP : ∀ κ ∈ Fl, φ κ ∈ P := by
    intro κ hκ
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_piAntidiag]
    refine ⟨?_, fun _ _ => mem_univ _⟩
    have hν := (mem_filter.1 hκ).2
    rw [← hν, Finset.sum_apply]
  have hval : ∀ κ ∈ Fl, splitCoef ν (fun k => b (κ k)) ^ 2 = h (φ κ) := by
    intro κ hκ
    rw [← (mem_filter.1 hκ).2, splitCoef_sq]
    rfl
  have hsumP : ∀ p ∈ P, ∑ k, ∑ i, p i k = mdeg ν := by
    intro p hp
    rw [Finset.sum_comm]
    unfold mdeg
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (mem_piAntidiag.1 ((Fintype.mem_piFinset.1 hp) i)).1
    exact this
  calc ∑ κ ∈ Fl, splitCoef ν (fun k => b (κ k)) ^ 2 = ∑ κ ∈ Fl, h (φ κ) :=
        Finset.sum_congr rfl hval
    _ = ∑ p ∈ Fl.image φ, h p := (Finset.sum_image hφinj).symm
    _ ≤ ∑ p ∈ P, h p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hφP)
          (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ P, (s : ℝ) ^ mdeg ν * ∏ i, (Nat.multinomial univ (p i) : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := multinomial_le_pow (fun k => ∑ i, p i k)
        rwa [hsumP p hp] at this
    _ = (s : ℝ) ^ mdeg ν * ∏ i, ∑ a ∈ piAntidiag (univ : Finset (Fin s)) (ν i),
          (Nat.multinomial univ a : ℝ) := by
        rw [← Finset.mul_sum, Finset.prod_univ_sum]
    _ = (s : ℝ) ^ mdeg ν * ∏ i, (s : ℝ) ^ ν i := by
        simp_rw [sum_multinomial_piAntidiag]
    _ = (s : ℝ) ^ (2 * mdeg ν) := by
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
        unfold mdeg
        ring_nf

/-! ### The damped basis -/

theorem damp_pos (l : ℕ) : 0 < damp l := by
  unfold damp; positivity

/-- **Changing basis costs at most `16^l`** (lines 598–599): `d_l⁻¹ = 8^l (1 + l) ≤ 16^l`. -/
theorem inv_damp_le (l : ℕ) : (damp l)⁻¹ ≤ (16 : ℝ) ^ l := by
  unfold damp
  rw [inv_div]
  have h2 : (1 + l : ℝ) ≤ 2 ^ l := by
    have : l + 1 ≤ 2 ^ l := Nat.lt_two_pow_self
    have : ((l + 1 : ℕ) : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  calc (1 + l : ℝ) / ((8 : ℝ) ^ l)⁻¹ = (1 + l) * 8 ^ l := by rw [div_inv_eq_mul]
    _ ≤ 2 ^ l * 8 ^ l := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 16 ^ l := by rw [← mul_pow]; norm_num

/-! ### `V`-monomials -/

section Base

variable (gr : τ → ℕ) (base : Finset τ) (g : ℕ)

theorem bmon_injective : Function.Injective (bmon gr base g) := by
  intro i j h
  exact (Fintype.equivFin (Mon gr base g)).symm.injective (Subtype.ext h)

theorem one_le_mdeg_bmon (i : Fin (nB gr base g)) : 1 ≤ mdeg (bmon gr base g i) :=
  (mem_filter.1 ((Fintype.equivFin (Mon gr base g)).symm i).2).2.1

theorem tensT_apply (W : (τ → ℕ) → ℝ) (s : ℕ) (κ : Fin s → Fin (nB gr base g)) :
    tensT gr base g W s κ =
      W (∑ k, bmon gr base g (κ k)) *
          splitCoef (∑ k, bmon gr base g (κ k)) (fun k => bmon gr base g (κ k)) /
        ∏ k, damp (mdeg (bmon gr base g (κ k))) :=
  rfl

/-- The squared entry of `T_s` at `κ` is at most `W_ν² 16^{2|ν|} splitCoef²`, `ν = ∑ κ_k`. -/
theorem sq_tensT_apply_le (W : (τ → ℕ) → ℝ) (s : ℕ) (κ : Fin s → Fin (nB gr base g)) :
    tensT gr base g W s κ ^ 2 ≤
      W (∑ k, bmon gr base g (κ k)) ^ 2 * (16 : ℝ) ^ (2 * mdeg (∑ k, bmon gr base g (κ k))) *
        splitCoef (∑ k, bmon gr base g (κ k)) (fun k => bmon gr base g (κ k)) ^ 2 := by
  rw [tensT_apply]
  set ν := ∑ k, bmon gr base g (κ k)
  set c := splitCoef ν (fun k => bmon gr base g (κ k))
  set dprod := ∏ k, damp (mdeg (bmon gr base g (κ k)))
  have hd : 0 < dprod := Finset.prod_pos fun k _ => damp_pos _
  have hinv : dprod⁻¹ ≤ (16 : ℝ) ^ mdeg ν := by
    rw [mdeg_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib]
    exact Finset.prod_le_prod₀ (fun k _ => inv_nonneg.2 (damp_pos _).le)
      (fun k _ => inv_damp_le _)
  have hinv2 : dprod⁻¹ ^ 2 ≤ ((16 : ℝ) ^ mdeg ν) ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.2 hd.le) hinv 2
  calc (W ν * c / dprod) ^ 2 = (W ν ^ 2 * c ^ 2) * dprod⁻¹ ^ 2 := by
        rw [div_eq_mul_inv]; ring
    _ ≤ (W ν ^ 2 * c ^ 2) * ((16 : ℝ) ^ mdeg ν) ^ 2 :=
        mul_le_mul_of_nonneg_left hinv2 (by positivity)
    _ = W ν ^ 2 * (16 : ℝ) ^ (2 * mdeg ν) * c ^ 2 := by ring

/-- **The norm of `Δ_s W` in the damped basis**: for `W` supported on a finite set `S`,
`‖tensT W s‖² ≤ ∑_{ν ∈ S, |ν| ≥ s} W_ν² (16 s)^{2|ν|}`. -/
theorem norm_sq_tensT_le (W : (τ → ℕ) → ℝ) (S : Finset (τ → ℕ))
    (hS : ∀ ν, W ν ≠ 0 → ν ∈ S) (s : ℕ) :
    ‖tensT gr base g W s‖ ^ 2 ≤
      ∑ ν ∈ S.filter (fun ν => s ≤ mdeg ν), W ν ^ 2 * ((16 : ℝ) * s) ^ (2 * mdeg ν) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  set νf : (Fin s → Fin (nB gr base g)) → τ → ℕ := fun κ => ∑ k, bmon gr base g (κ k) with hνf
  set S' := S.filter (fun ν => s ≤ mdeg ν) with hS'
  set Fκ : (Fin s → Fin (nB gr base g)) → ℝ := fun κ =>
    W (νf κ) ^ 2 * (16 : ℝ) ^ (2 * mdeg (νf κ)) *
      splitCoef (νf κ) (fun k => bmon gr base g (κ k)) ^ 2 with hFκ
  have hdeg : ∀ κ, s ≤ mdeg (νf κ) := by
    intro κ
    simp only [hνf]
    rw [mdeg_sum]
    calc s = ∑ _k : Fin s, 1 := by simp
      _ ≤ ∑ k, mdeg (bmon gr base g (κ k)) :=
          Finset.sum_le_sum fun k _ => one_le_mdeg_bmon gr base g (κ k)
  have hmaps : ∀ κ ∈ (univ : Finset (Fin s → Fin (nB gr base g))).filter (fun κ => νf κ ∈ S'),
      νf κ ∈ S' := fun κ hκ => (mem_filter.1 hκ).2
  calc ∑ κ, tensT gr base g W s κ ^ 2 ≤ ∑ κ, Fκ κ :=
        Finset.sum_le_sum fun κ _ => sq_tensT_apply_le gr base g W s κ
    _ = ∑ κ ∈ (univ : Finset _).filter (fun κ => νf κ ∈ S'), Fκ κ := by
        refine (Finset.sum_filter_of_ne fun κ _ hκ => ?_).symm
        have hW : W (νf κ) ≠ 0 := by
          intro h0; apply hκ; simp only [hFκ, h0]; ring
        exact mem_filter.2 ⟨hS _ hW, hdeg κ⟩
    _ = ∑ ν ∈ S', ∑ κ ∈ ((univ : Finset _).filter (fun κ => νf κ ∈ S')).filter
          (fun κ => νf κ = ν), Fκ κ := (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ ν ∈ S', W ν ^ 2 * (16 : ℝ) ^ (2 * mdeg ν) *
          ∑ κ ∈ (univ : Finset (Fin s → Fin (nB gr base g))).filter (fun κ => νf κ = ν),
            splitCoef ν (fun k => bmon gr base g (κ k)) ^ 2 := by
        refine Finset.sum_le_sum fun ν _ => ?_
        rw [Finset.mul_sum]
        calc ∑ κ ∈ ((univ : Finset _).filter (fun κ => νf κ ∈ S')).filter
              (fun κ => νf κ = ν), Fκ κ
            = ∑ κ ∈ ((univ : Finset _).filter (fun κ => νf κ ∈ S')).filter
              (fun κ => νf κ = ν), W ν ^ 2 * (16 : ℝ) ^ (2 * mdeg ν) *
                splitCoef ν (fun k => bmon gr base g (κ k)) ^ 2 := by
              refine Finset.sum_congr rfl fun κ hκ => ?_
              rw [← (mem_filter.1 hκ).2]
          _ ≤ _ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro κ hκ
              exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hκ).2⟩
    _ ≤ ∑ ν ∈ S', W ν ^ 2 * (16 : ℝ) ^ (2 * mdeg ν) * (s : ℝ) ^ (2 * mdeg ν) := by
        refine Finset.sum_le_sum fun ν _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_splitCoef_sq_le (bmon gr base g) (bmon_injective gr base g) ν
    _ = ∑ ν ∈ S', W ν ^ 2 * ((16 : ℝ) * s) ^ (2 * mdeg ν) := by
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [mul_pow]; ring

end Base

/-! ### The tensors of a qualified column -/

section Poly

variable (gr : τ → ℕ) (base : Finset τ) (cs : ℝ) (r jp : ℕ)

/-- `W` is supported on the monomials of the preceding fit. -/
theorem wPoly_support (w : EuclideanSpace ℝ (Mon gr base (pG cs r jp))) (a : ℝ) (ν : τ → ℕ)
    (hν : wPoly gr base cs r jp w a ν ≠ 0) : ν ∈ monSet gr base (pG cs r jp) := by
  by_contra h
  exact hν (by simp [wPoly, h])

theorem wPoly_of_mem (w : EuclideanSpace ℝ (Mon gr base (pG cs r jp))) (a : ℝ) {ν : τ → ℕ}
    (hν : ν ∈ monSet gr base (pG cs r jp)) :
    wPoly gr base cs r jp w a ν = rR (pE cs r) ^ ((pE cs r : ℤ) - mdeg ν) * w ⟨ν, hν⟩ / a := by
  simp [wPoly, hν]

/-- **The size of `T_s`** (lines 597–602): if `a > 0`, `‖wprev‖ ≤ 2a` (a qualified column,
lines 541–542) and `16 s ≤ R`, then `‖Δ_s W‖ ≤ 2 R^E (16 s/R)^s` in the damped basis, for
`W = wPoly wprev a` (degree-`l` coefficients `R^{E-l} wprev_l / a`, line 547). -/
theorem norm_tensT_wPoly_le (g : ℕ) (w : EuclideanSpace ℝ (Mon gr base (pG cs r jp))) {a : ℝ}
    (ha : 0 < a) (hw : ‖w‖ ≤ 2 * a) {s : ℕ} (hR : 0 < rR (pE cs r))
    (hsR : 16 * (s : ℝ) ≤ rR (pE cs r)) :
    ‖tensT gr base g (wPoly gr base cs r jp w a) s‖ ≤
      2 * rR (pE cs r) ^ pE cs r * (16 * s / rR (pE cs r)) ^ s := by
  set R := rR (pE cs r) with hRdef
  set E := pE cs r with hEdef
  set x := 16 * (s : ℝ) / R with hxdef
  set M := monSet gr base (pG cs r jp) with hMdef
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hxdef, div_le_one hR]; exact hsR
  set wext : (τ → ℕ) → ℝ := fun ν => if h : ν ∈ M then w ⟨ν, h⟩ else 0 with hwext
  have hsq := norm_sq_tensT_le gr base g (wPoly gr base cs r jp w a) M
    (wPoly_support gr base cs r jp w a) s
  have hterm : ∀ ν ∈ M.filter (fun ν => s ≤ mdeg ν),
      wPoly gr base cs r jp w a ν ^ 2 * ((16 : ℝ) * s) ^ (2 * mdeg ν) ≤
        (R ^ E * x ^ s / a) ^ 2 * wext ν ^ 2 := by
    intro ν hν
    obtain ⟨hM, hs⟩ := mem_filter.1 hν
    have e2 : wext ν = w ⟨ν, hM⟩ := by simp [hwext, hM]
    rw [wPoly_of_mem gr base cs r jp w a hM, e2]
    have e3 : R ^ ((E : ℤ) - mdeg ν) * ((16 : ℝ) * s) ^ mdeg ν = R ^ E * x ^ mdeg ν := by
      rw [zpow_sub₀ hR.ne', zpow_natCast, zpow_natCast, hxdef, div_pow]
      field_simp
    have hxl : x ^ mdeg ν ≤ x ^ s := pow_le_pow_of_le_one hx0 hx1 hs
    calc (R ^ ((E : ℤ) - mdeg ν) * w ⟨ν, hM⟩ / a) ^ 2 * ((16 : ℝ) * s) ^ (2 * mdeg ν)
        = (R ^ ((E : ℤ) - mdeg ν) * ((16 : ℝ) * s) ^ mdeg ν) ^ 2 * (w ⟨ν, hM⟩ / a) ^ 2 := by
          ring
      _ = (R ^ E * x ^ mdeg ν) ^ 2 * (w ⟨ν, hM⟩ / a) ^ 2 := by rw [e3]
      _ ≤ (R ^ E * x ^ s) ^ 2 * (w ⟨ν, hM⟩ / a) ^ 2 := by
          gcongr
      _ = (R ^ E * x ^ s / a) ^ 2 * w ⟨ν, hM⟩ ^ 2 := by ring
  have hsumw : ∑ ν ∈ M, wext ν ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_coe_sort M]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp [hwext, ν.2]
  have hbound : ‖tensT gr base g (wPoly gr base cs r jp w a) s‖ ^ 2 ≤
      (2 * R ^ E * x ^ s) ^ 2 := by
    calc _ ≤ _ := hsq
      _ ≤ ∑ ν ∈ M.filter (fun ν => s ≤ mdeg ν), (R ^ E * x ^ s / a) ^ 2 * wext ν ^ 2 :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ ν ∈ M, (R ^ E * x ^ s / a) ^ 2 * wext ν ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = (R ^ E * x ^ s / a) ^ 2 * ‖w‖ ^ 2 := by rw [← Finset.mul_sum, hsumw]
      _ ≤ (R ^ E * x ^ s / a) ^ 2 * (2 * a) ^ 2 := by gcongr
      _ = (2 * R ^ E * x ^ s) ^ 2 := by field_simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hbound

end Poly

end CommunicationComplexity.SubpolyRank.Construct.Tensor
