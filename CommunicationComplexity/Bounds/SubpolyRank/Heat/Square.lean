import CommunicationComplexity.Bounds.SubpolyRank.Heat.SquareSlot
import CommunicationComplexity.Bounds.SubpolyRank.Heat.SquareCalculus

/-!
# (3.6): `Ẋ = -A X + 𝓑^* C`

The step `SquareStep` of `Heat/Pins.lean` (Luo, §3.3, lines 338–344 of the source): in the
normalized coordinates of `Heat/FockModel.lean`, the curve `X(t) = f(t)²` has derivative
`-𝓑^*(𝓑 X) + 𝓑^* C` at every `t`, where `𝓑^*` is the Euclidean adjoint of `bH` and
`C = 𝓑 X - 2 W`. The only hypothesis is that the `Φ_u` intertwine slot permutations
(`Intertwines`); `E ≥ 1`, symmetry of the `T_s` and conditions (i)–(iv) are not used.

The proof follows the paper. By `bH_xH` (the first equality of (3.6), `𝓑 X = 2 W + C`, proved
in `Heat/Common.lean`), the
claim is `Ẋ = -2 𝓑^* W`. `Ẋ = ḟ f + f ḟ` (`Heat/SquareCalculus.lean`), so it suffices that
`⟨f ḟ, q⟩ = -∑_u ⟨W_u, 𝓑_u q⟩` for every polynomial `q` (`fock_fFock_mul_fDot`). This
combines three facts:

* `M_f^* = f(∂)` (`fock_mul_dop`, `Heat/ProductRule.lean`): `⟨f ḟ, q⟩ = ⟨ḟ, f(∂) q⟩`;
* `ḟ = -A f` in Fock form, from the slot identity `fock_ev_heatOp` of `Heat/SquareSlot.lean`
  (on order `s`, `A = 𝓑^*𝓑` acts as `A_s`; this is where intertwining is used);
* `f(∂)` commutes with `𝓑_u` (`bOp_dop`), and `⟨𝓑_u f, f(∂) 𝓑_u q⟩ = ⟨f 𝓑_u f, 𝓑_u q⟩ =
  ⟨W_u, 𝓑_u q⟩`.

The paper phrases the last step as "(3.adj) commutes with scalar multiplication in the
indicated degree range"; here the commutation is that of `f(∂)` with `𝓑_u` on the dual side.
The Euclidean inner products of `H` and `G` are the Fock forms on polynomials of the relevant
degrees (`inner_embH`, and `inner_embG` of `Heat/Common.lean`; every `W_u` has degree at most
`2D - u`, `totalDegree_wFock` of `Heat/Common.lean`), and every vector of `H` is `embH` of a
polynomial of degree at most `2D` (`embH_unembH`).

Main result: `squareStep : SquareStep`.
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Square

open MvPolynomial Finset
open scoped InnerProductSpace

variable {n : ℕ}

/-! ### Normalized coordinates -/

/-- The monomials of degree at most `d`, as a finite set of exponent vectors. -/
def monoEmb (n d : ℕ) : Mono n d ↪ (Fin n →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩

theorem support_subset_mono {d : ℕ} {p : Pol n} (h : p.totalDegree ≤ d) :
    p.support ⊆ univ.map (monoEmb n d) := by
  intro α hα
  exact mem_map.mpr ⟨⟨α, (le_totalDegree hα).trans h⟩, mem_univ _, rfl⟩

/-- On polynomials of degree at most `d`, the coordinate sum is the Fock form. -/
theorem sum_mono_eq_fock {d : ℕ} {p : Pol n} (h : p.totalDegree ≤ d) (q : Pol n) :
    ∑ α : Mono n d, (√(mfact α.1 : ℝ) * p.coeff α.1) * (√(mfact α.1 : ℝ) * q.coeff α.1) =
      fock p q := by
  rw [fock_eq_left (support_subset_mono h), sum_map]
  refine sum_congr rfl fun α _ => ?_
  change _ = (mfact α.1 : ℝ) * p.coeff α.1 * q.coeff α.1
  have := Real.mul_self_sqrt (mfact_pos α.1).le
  calc (√(mfact α.1 : ℝ) * p.coeff α.1) * (√(mfact α.1 : ℝ) * q.coeff α.1)
      = (√(mfact α.1 : ℝ) * √(mfact α.1 : ℝ)) * p.coeff α.1 * q.coeff α.1 := by ring
    _ = _ := by rw [this]

/-- The inner product of `H` is the Fock form, if one factor has degree at most `2D`. -/
theorem inner_embH (E : ℕ) {p : Pol n} (h : p.totalDegree ≤ 2 * dD E) (q : Pol n) :
    ⟪embH E p, embH E q⟫_ℝ = fock p q := by
  rw [PiLp.inner_apply, ← sum_mono_eq_fock h q]
  refine sum_congr rfl fun α _ => ?_
  simp only [embH, RCLike.inner_apply', conj_trivial]

/-- Every vector of `H` is the coordinate vector of a polynomial. -/
theorem embH_unembH (E : ℕ) (v : EuclideanSpace ℝ (HIdx E n)) : embH E (unembH E v) = v := by
  classical
  ext α
  simp only [embH, unembH, coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single α]
  · rw [ite_eq_left rfl]
    have := (Real.sqrt_pos.mpr (mfact_pos α.1)).ne'
    field_simp
  · intro β _ hβ
    rw [ite_eq_right (fun h => hβ (Subtype.ext h))]
  · simp

/-! ### Degrees -/

section Model

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)] (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
  (T : ∀ s, VT n s) (t : ℝ)

theorem totalDegree_fDot : (fDot E Φ T t).totalDegree ≤ dD E :=
  totalDegree_finsetSum_le fun _ hs =>
    (totalDegree_smul_le _ _).trans ((totalDegree_ev _).trans (mem_Icc.mp hs).2)

/-! ### The identity behind (3.6) -/

/-- `𝓑_u f = ∑_s ζ^{s/2}/s! 𝓑_u ⟨Z_s, g^{⊗s}⟩`. -/
theorem bOp_fFock (u : ℕ) (c : CodIdx n μ u) :
    bOp E Φ u (fFock E Φ T t) c = ∑ s ∈ Icc 1 (dD E),
      ((dD E : ℝ) ^ (20 * s) / s.factorial) • bOp E Φ u (ev (heatZ E Φ T s t)) c := by
  rw [fFock, bOp_sum, Finset.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  rw [bOp_smul, Pi.smul_apply]

/-- **`⟨f ḟ, q⟩ = -∑_u ⟨W_u, 𝓑_u q⟩`**, i.e. `f ḟ = -𝓑^* W` against every polynomial `q`: the
slot identity (`ḟ = -A f`), `M_f^* = f(∂)`, and the commutation of `f(∂)` with `𝓑_u`. -/
theorem fock_fFock_mul_fDot (hint : Intertwines E Φ) (q : Pol n) :
    fock (fFock E Φ T t * fDot E Φ T t) q =
      -∑ u ∈ Icc 1 (2 * dD E), ∑ c, fock (wFock E Φ T u t c) (bOp E Φ u q c) := by
  rw [fock_mul_dop, fDot, fock_sum_left]
  have h1 : ∀ s ∈ Icc 1 (dD E),
      fock (((dD E : ℝ) ^ (20 * s) / s.factorial) • ev (-(heatOp E Φ s (heatZ E Φ T s t))))
        (dop (fFock E Φ T t) q) =
      -∑ u ∈ Icc 1 (2 * dD E), ∑ c, ((dD E : ℝ) ^ (20 * s) / s.factorial) *
        fock (bOp E Φ u (ev (heatZ E Φ T s t)) c) (bOp E Φ u (dop (fFock E Φ T t) q) c) := by
    intro s hs
    have hs' : s ≤ 2 * dD E := by have := (mem_Icc.1 hs).2; omega
    rw [fock_smul_left, ← evL_apply, map_neg, evL_apply, fock_neg_left,
      fock_ev_heatOp E Φ hint hs', mul_neg, Finset.mul_sum]
    simp only [Finset.mul_sum]
  rw [sum_congr rfl h1, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [wFock, fock_mul_dop, ← bOp_dop, bOp_fFock, fock_sum_left]
  simp only [fock_smul_left]

end Model

/-- **(3.6)** for one choice of data: `Ẋ = -A X + 𝓑^* C` in the coordinates of `H` and `G`. -/
theorem hasDerivAt_xH_eq {μ : ℕ → Type} [∀ u, Fintype (μ u)] (E : ℕ)
    (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (hint : Intertwines E Φ) (T : ∀ s, VT n s) (t : ℝ) :
    HasDerivAt (xH E Φ T)
      (-(ContinuousLinearMap.adjoint (bH E Φ) (bH E Φ (xH E Φ T t))) +
        ContinuousLinearMap.adjoint (bH E Φ) (cH E Φ T t)) t := by
  convert hasDerivAt_xH E Φ T t using 1
  apply ext_inner_right ℝ
  intro v
  have hv : v = embH E (unembH E v) := (embH_unembH E v).symm
  have hdeg : (fDot E Φ T t * fFock E Φ T t + fFock E Φ T t * fDot E Φ T t).totalDegree ≤
      2 * dD E := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    refine (totalDegree_mul _ _).trans ?_ <;>
    linarith [totalDegree_fDot E Φ T t, totalDegree_fFock E Φ T t]
  have hW : ⟪wH E Φ T t, bH E Φ v⟫_ℝ = ∑ i : Fin (2 * dD E), ∑ c,
      fock (wFock E Φ T (i.val + 1) t c) (bOp E Φ (i.val + 1) (unembH E v) c) := by
    rw [wH, bH_apply]
    exact inner_embG E _ _ (fun u c => totalDegree_wFock E Φ T t (u.val + 1) c)
  have hR : ⟪embH E (fDot E Φ T t * fFock E Φ T t + fFock E Φ T t * fDot E Φ T t), v⟫_ℝ =
      -(2 * ∑ i : Fin (2 * dD E), ∑ c,
        fock (wFock E Φ T (i.val + 1) t c) (bOp E Φ (i.val + 1) (unembH E v) c)) := by
    conv_lhs => rw [hv]
    rw [inner_embH E hdeg, fock_add_left, mul_comm (fDot E Φ T t),
      fock_fFock_mul_fDot E Φ T t hint,
      ← sum_fin_succ_eq_Icc (2 * dD E) (fun u => ∑ c, fock (wFock E Φ T u t c)
        (bOp E Φ u (unembH E v) c))]
    ring
  rw [hR, inner_add_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, bH_xH, inner_add_left, real_inner_smul_left, hW]
  ring

end CommunicationComplexity.SubpolyRank.Heat.Square

namespace CommunicationComplexity.SubpolyRank.Heat

/-- **(3.6)** (Luo, lines 340–344): `Ẋ = -A X + 𝓑^* C` for all `t`, assuming only that the `Φ_u`
intertwine slot permutations. -/
theorem squareStep : SquareStep := by
  intro E _ n μ _ Φ hint T t
  exact Square.hasDerivAt_xH_eq E Φ hint T t

end CommunicationComplexity.SubpolyRank.Heat
