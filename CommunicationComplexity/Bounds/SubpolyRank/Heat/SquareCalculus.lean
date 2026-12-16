import CommunicationComplexity.Bounds.SubpolyRank.Heat.FockModel
import CommunicationComplexity.Bounds.SubpolyRank.Heat.ProductRule
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The time derivative of `X = f²`

The calculus behind (3.6) (Luo, §3.3, lines 336–344 of the source): `Z_s(t) = e^{-tA_s} T_s` has
`Ż_s = -A_s Z_s` (`hasDerivAt_heatZ`, from Mathlib's `hasDerivAt_exp_smul_const'`), so
`f(t) = ∑_{s=1}^{D} ζ^{s/2}/s! ⟨Z_s(t), g^{⊗s}⟩` has derivative
`ḟ = ∑_s ζ^{s/2}/s! ⟨-A_s Z_s(t), g^{⊗s}⟩` (`fDot`, `hasPolDeriv_fFock`), and `X = f²` has
derivative `ḟ f + f ḟ` (`hasPolDeriv_xFock`). Polynomials carry no topology here, so derivatives
of polynomial-valued curves are taken coefficient by coefficient (`HasPolDeriv`); in the
normalized coordinates of `Heat/FockModel.lean` this is an ordinary derivative
(`hasDerivAt_embH`, `hasDerivAt_xH`). Nothing here uses the hypotheses of Proposition 3.1.
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Square

open MvPolynomial Finset

variable {n : ℕ}

/-- A polynomial-valued curve `F` has derivative `F'` at `t`, coefficient by coefficient. -/
def HasPolDeriv (F : ℝ → Pol n) (F' : Pol n) (t : ℝ) : Prop :=
  ∀ α, HasDerivAt (fun x => (F x).coeff α) (F'.coeff α) t

/-- Constant multiples. -/
theorem HasPolDeriv.const_smul {F : ℝ → Pol n} {F' : Pol n} {t : ℝ} (c : ℝ)
    (hF : HasPolDeriv F F' t) : HasPolDeriv (fun x => c • F x) (c • F') t := fun α => by
  simpa [coeff_smul] using (hF α).const_mul c

/-- Finite sums. -/
theorem HasPolDeriv.sum {ι : Type*} (S : Finset ι) {F : ι → ℝ → Pol n} {F' : ι → Pol n}
    {t : ℝ} (h : ∀ i ∈ S, HasPolDeriv (F i) (F' i) t) :
    HasPolDeriv (fun x => ∑ i ∈ S, F i x) (∑ i ∈ S, F' i) t := fun α => by
  simp only [coeff_sum]
  exact HasDerivAt.fun_sum fun i hi => h i hi α

/-- The product rule, coefficientwise. -/
theorem HasPolDeriv.mul {F G : ℝ → Pol n} {F' G' : Pol n} {t : ℝ} (hF : HasPolDeriv F F' t)
    (hG : HasPolDeriv G G' t) :
    HasPolDeriv (fun x => F x * G x) (F' * G t + F t * G') t := fun α => by
  classical
  have e : (F' * G t + F t * G').coeff α =
      ∑ p ∈ antidiagonal α, (F'.coeff p.1 * (G t).coeff p.2 + (F t).coeff p.1 * G'.coeff p.2) := by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_mul,
      Finset.sum_add_distrib]
  simp only [coeff_mul]
  rw [e]
  exact HasDerivAt.fun_sum fun p _ => (hF p.1).mul (hG p.2)

/-- `ev` is linear, so it carries derivatives of tensor curves to polynomial curves. -/
theorem hasPolDeriv_ev {s : ℕ} {Z : ℝ → VT n s} {Z' : VT n s} {t : ℝ} (h : HasDerivAt Z Z' t) :
    HasPolDeriv (fun x => ev (Z x)) (ev Z') t := fun α => by
  simp only [ev, coeff_sum, coeff_smul, smul_eq_mul]
  refine HasDerivAt.fun_sum fun ι _ => ?_
  have hι : HasDerivAt (fun x => Z x ι) (Z' ι) t := by
    exact (EuclideanSpace.proj ι : VT n s →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h
  exact hι.mul_const _

section Flow

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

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

/-- `ḟ = ∑_s ζ^{s/2}/s! ⟨-A_s Z_s, g^{⊗s}⟩`. -/
noncomputable def fDot (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (t : ℝ) : Pol n :=
  ∑ s ∈ Icc 1 (dD E), ((dD E : ℝ) ^ (20 * s) / s.factorial) •
    ev (-(heatOp E Φ s (heatZ E Φ T s t)))

/-- `f` has derivative `ḟ`. -/
theorem hasPolDeriv_fFock (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (t : ℝ) : HasPolDeriv (fFock E Φ T) (fDot E Φ T t) t :=
  HasPolDeriv.sum _ fun s _ => (hasPolDeriv_ev (hasDerivAt_heatZ E Φ T s t)).const_smul _

/-- `X = f²` has derivative `ḟ f + f ḟ`. -/
theorem hasPolDeriv_xFock (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (t : ℝ) : HasPolDeriv (xFock E Φ T)
      (fDot E Φ T t * fFock E Φ T t + fFock E Φ T t * fDot E Φ T t) t := by
  have h : xFock E Φ T = fun x => fFock E Φ T x * fFock E Φ T x := funext fun x => sq _
  rw [h]
  exact (hasPolDeriv_fFock E Φ T t).mul (hasPolDeriv_fFock E Φ T t)

end Flow

/-- A coefficientwise derivative is a derivative in the normalized coordinates `embH`. -/
theorem hasDerivAt_embH (E : ℕ) {F : ℝ → Pol n} {F' : Pol n} {t : ℝ} (h : HasPolDeriv F F' t) :
    HasDerivAt (fun x => embH E (F x)) (embH E F') t := by
  have h1 : HasDerivAt (fun x => (WithLp.ofLp (embH E (F x)) : HIdx E n → ℝ))
      (WithLp.ofLp (embH E F')) t := by
    rw [hasDerivAt_pi]
    intro α
    simpa [embH] using (h α.1).const_mul (√(mfact α.1 : ℝ))
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : HIdx E n => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    t h1

/-- `Ẋ = embH(ḟ f + f ḟ)` in the coordinates of `H`. -/
theorem hasDerivAt_xH {μ : ℕ → Type} [∀ u, Fintype (μ u)] (E : ℕ)
    (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s) (t : ℝ) :
    HasDerivAt (xH E Φ T)
      (embH E (fDot E Φ T t * fFock E Φ T t + fFock E Φ T t * fDot E Φ T t)) t :=
  hasDerivAt_embH E (hasPolDeriv_xFock E Φ T t)

end CommunicationComplexity.SubpolyRank.Heat.Square
