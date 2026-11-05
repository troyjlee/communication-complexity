import CommunicationComplexity.Probability.Uniform

/-!
# Averaging over a uniform index against an arbitrary distribution

`Uniform.lean` averages over a uniform pair `(I, ω) ∈ ι × Ω`. The weighted Lemma 4.6 needs the
same facts when `ω` is drawn from an arbitrary distribution `μ` and the index `I` is uniform and
independent of `ω`, that is, under the product `(unif ι).prod μ`. It also needs to move a
distribution supported in a finset `s` to the subtype `{ω // ω ∈ s}`.

## Main definitions and results

* `FinDist.restrictFinset`: a distribution supported in `s`, as a distribution on
  `{ω // ω ∈ s}`. Its law under the inclusion is the original distribution
  (`law_val_restrictFinset`), so it has the same entropy (`entropy_restrictFinset`) and the same
  expectations (`sum_restrictFinset_mul`);
* `FinDist.law_comp_equiv_of_prob_comp`: relabeling outcomes by a bijection that preserves point
  probabilities does not change a law;
* `FinDist.law_unif_comp_equiv_prod`: a bijection of `ι × Ω` that does not change the `Ω`
  coordinate preserves `(unif ι).prod μ`, and hence laws. This is the analogue of
  `law_unif_comp_equiv`;
* `FinDist.law_unif_prod_prob_prod`: the law of `X I ω` under `(unif ι).prod μ` is the average
  of the laws of the `X i` under `μ`;
* `FinDist.sum_entropy_le_card_mul_entropy_prod`: `∑ᵢ H[X i] ≤ |ι| · H[X_I]`, the analogue of
  `sum_entropy_le_card_mul_entropy` (concavity of entropy, `sum_mul_shannon_le`).
-/

namespace CommunicationComplexity

namespace FinDist

open Real

variable {Ω β ι : Type*} [Fintype Ω] [Fintype β] [Fintype ι] [DecidableEq β] [DecidableEq ι]

/-! ### Distributions supported in a finset -/

/-- A distribution `μ` supported in the finset `s`, as a distribution on the subtype
`{ω // ω ∈ s}`. -/
noncomputable def restrictFinset (μ : FinDist Ω) (s : Finset Ω)
    (hs : ∀ ω, μ.prob ω ≠ 0 → ω ∈ s) : FinDist {ω // ω ∈ s} where
  prob ω := μ.prob ω.1
  nonneg ω := μ.nonneg ω.1
  sum_eq_one := by
    rw [Finset.sum_coe_sort s μ.prob, ← μ.sum_eq_one]
    refine Finset.sum_subset (Finset.subset_univ s) fun ω _ hω => ?_
    by_contra h
    exact hω (hs ω h)

/-- The definition of `restrictFinset`, stated as a theorem so that its text is protected. -/
theorem restrictFinset_prob (μ : FinDist Ω) (s : Finset Ω) (hs : ∀ ω, μ.prob ω ≠ 0 → ω ∈ s)
    (ω : {ω // ω ∈ s}) : (μ.restrictFinset s hs).prob ω = μ.prob ω.1 :=
  rfl

/-- Pushing the restriction forward along the inclusion gives back `μ`. -/
theorem law_val_restrictFinset [DecidableEq Ω] (μ : FinDist Ω) (s : Finset Ω)
    (hs : ∀ ω, μ.prob ω ≠ 0 → ω ∈ s) : (μ.restrictFinset s hs).law Subtype.val = μ := by
  refine ext (funext fun ω => ?_)
  rw [law_prob]
  by_cases hω : ω ∈ s
  · rw [Fintype.sum_eq_single ⟨ω, hω⟩ fun ω' hω' => ite_eq_right fun h =>
      absurd (Subtype.ext h) hω', ite_eq_left rfl, restrictFinset_prob]
  · have h0 : μ.prob ω = 0 := by
      by_contra h
      exact hω (hs ω h)
    rw [h0]
    exact Finset.sum_eq_zero fun ω' _ => ite_eq_right fun h => absurd (h ▸ ω'.2) hω

/-- The restriction to a finset containing the support has the same entropy. -/
theorem entropy_restrictFinset (μ : FinDist Ω) (s : Finset Ω)
    (hs : ∀ ω, μ.prob ω ≠ 0 → ω ∈ s) : (μ.restrictFinset s hs).entropy = μ.entropy := by
  classical
  have h := entropy_law_comp_of_injective (μ.restrictFinset s hs) id Subtype.val_injective
  rw [law_id] at h
  rw [← h]
  exact congrArg entropy (law_val_restrictFinset μ s hs)

/-- The restriction to a finset containing the support has the same expectations. -/
theorem sum_restrictFinset_mul (μ : FinDist Ω) (s : Finset Ω)
    (hs : ∀ ω, μ.prob ω ≠ 0 → ω ∈ s) (g : Ω → ℝ) :
    ∑ ω : {ω // ω ∈ s}, (μ.restrictFinset s hs).prob ω * g ω.1 = ∑ ω, μ.prob ω * g ω := by
  classical
  have h := sum_law_mul (μ.restrictFinset s hs) Subtype.val g
  rw [law_val_restrictFinset] at h
  exact h.symm

/-! ### A uniform index against an arbitrary distribution -/

/-- Relabeling outcomes by a bijection that preserves point probabilities does not change a
law. -/
theorem law_comp_equiv_of_prob_comp (μ : FinDist Ω) (Y : Ω → β) (σ : Ω ≃ Ω)
    (hσ : ∀ ω, μ.prob (σ ω) = μ.prob ω) : μ.law (Y ∘ σ) = μ.law Y :=
  ext (funext fun b => by
    simp only [law_prob, Function.comp_apply]
    calc ∑ ω, (if Y (σ ω) = b then μ.prob ω else 0)
        = ∑ ω, (if Y (σ ω) = b then μ.prob (σ ω) else 0) := by simp only [hσ]
      _ = ∑ ω, if Y ω = b then μ.prob ω else 0 :=
          Equiv.sum_comp σ fun ω => if Y ω = b then μ.prob ω else 0)

variable [Nonempty ι]

/-- **Relabeling within fibers.** A bijection of `ι × Ω` that does not change the `Ω`
coordinate preserves `(unif ι).prod μ`, so it does not change laws. -/
theorem law_unif_comp_equiv_prod (μ : FinDist Ω) (Y : ι × Ω → β) (σ : ι × Ω ≃ ι × Ω)
    (hσ : ∀ p, (σ p).2 = p.2) : ((unif ι).prod μ).law (Y ∘ σ) = ((unif ι).prod μ).law Y :=
  law_comp_equiv_of_prob_comp _ Y σ fun p => by
    rw [prod_prob, prod_prob, unif_prob, unif_prob, hσ]

/-- The law of `X I ω`, for a uniform index `I` independent of `ω ∼ μ`, is the average of the
laws of the `X i`. -/
theorem law_unif_prod_prob_prod (μ : FinDist Ω) (X : ι → Ω → β) (b : β) :
    (((unif ι).prod μ).law fun p => X p.1 p.2).prob b =
      ∑ i, (Fintype.card ι : ℝ)⁻¹ * (μ.law (X i)).prob b := by
  simp only [law_prob, prod_prob, unif_prob, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp

/-- **Averaging entropies against `μ`** (concavity). If `I` is a uniform index independent of
`ω ∼ μ`, then `∑ᵢ H[X i] ≤ |ι| · H[X_I]`. -/
theorem sum_entropy_le_card_mul_entropy_prod (μ : FinDist Ω) (X : ι → Ω → β) :
    ∑ i, (μ.law (X i)).entropy ≤
      Fintype.card ι * (((unif ι).prod μ).law fun p => X p.1 p.2).entropy := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hconc := sum_mul_shannon_le (Finset.univ : Finset ι) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (fun _ _ => inv_nonneg.2 hc.le) (by simp [hc.ne'])
    (p := fun i => (μ.law (X i)).prob) fun i _ b => (FinDist.nonneg _ _)
  have hmix : (fun b => ∑ i, (Fintype.card ι : ℝ)⁻¹ * (μ.law (X i)).prob b) =
      (((unif ι).prod μ).law fun p => X p.1 p.2).prob :=
    funext fun b => (law_unif_prod_prob_prod μ X b).symm
  rw [hmix, ← Finset.mul_sum] at hconc
  calc ∑ i, (μ.law (X i)).entropy
      = Fintype.card ι * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, (μ.law (X i)).entropy) := by
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    _ ≤ Fintype.card ι * (((unif ι).prod μ).law fun p => X p.1 p.2).entropy :=
        mul_le_mul_of_nonneg_left hconc hc.le

end FinDist

end CommunicationComplexity
