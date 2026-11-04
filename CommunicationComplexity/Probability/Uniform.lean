import CommunicationComplexity.Probability.Subadditivity

/-!
# Uniform distributions on finite types

`FinDist.unif Ω` is the uniform distribution on a nonempty finite type. This file collects the
facts the proof of Lemma 4.6 uses about it:

* `entropy_law_unif_of_injective`: an injective random variable has entropy `log₂ |Ω|`;
* `law_unif_comp_equiv`: relabeling outcomes by a bijection does not change a law;
* `sum_entropy_le_card_mul_entropy`: the entropies of a family `X i` sum to at most
  `|ι| · H[X_I]`, where `I` is a uniform index (concavity of entropy);
* `entropy_law_sigma_le`: a colour `⟨i, j⟩` with `i < G` and `j < t i` has entropy at most
  `log₂ G + E log₂ t_I` (chain rule and fiber bound).
-/

namespace CommunicationComplexity

namespace FinDist

open Real

variable {Ω α β ι : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype ι]
  [DecidableEq Ω] [DecidableEq α] [DecidableEq β] [DecidableEq ι]

/-- The uniform distribution on a nonempty finite type. -/
noncomputable def unif (Ω : Type*) [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] : FinDist Ω :=
  uniform Finset.univ Finset.univ_nonempty

variable [Nonempty Ω]

theorem unif_prob (ω : Ω) : (unif Ω).prob ω = (Fintype.card Ω : ℝ)⁻¹ := by
  simp [unif, uniform_prob]

theorem entropy_unif : (unif Ω).entropy = logb 2 (Fintype.card Ω) := by
  rw [unif, entropy_uniform, Finset.card_univ]

omit [Nonempty Ω] in
/-- The law of the identity is the distribution itself. -/
theorem law_id (μ : FinDist Ω) : μ.law id = μ :=
  ext (funext fun a => by simp [law_prob])

/-- **An injective random variable under the uniform distribution has entropy `log₂ |Ω|`.** -/
theorem entropy_law_unif_of_injective {Y : Ω → β} (hY : Function.Injective Y) :
    ((unif Ω).law Y).entropy = logb 2 (Fintype.card Ω) := by
  have := entropy_law_comp_of_injective (unif Ω) id hY
  rw [law_id] at this
  rw [← entropy_unif, ← this]
  rfl

/-- Relabeling outcomes by a bijection does not change a law under the uniform
distribution. -/
theorem law_unif_comp_equiv (Y : Ω → β) (σ : Ω ≃ Ω) : (unif Ω).law (Y ∘ σ) = (unif Ω).law Y :=
  ext (funext fun b => by
    simp only [law_prob, unif_prob, Function.comp_apply]
    exact Equiv.sum_comp σ fun ω => if Y ω = b then (Fintype.card Ω : ℝ)⁻¹ else 0)

/-- The law of `X I ω` for a uniform pair `(I, ω)` is the average of the laws of the `X i`. -/
theorem law_unif_prod_prob [Nonempty ι] (X : ι → Ω → β) (b : β) :
    ((unif (ι × Ω)).law fun p => X p.1 p.2).prob b =
      ∑ i, (Fintype.card ι : ℝ)⁻¹ * ((unif Ω).law (X i)).prob b := by
  simp only [law_prob, unif_prob, Fintype.card_prod, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ω _ => ?_
  split_ifs
  · push_cast
    rw [mul_inv]
  · simp

/-- **Averaging entropies** (concavity). If `I` is a uniform index independent of a uniform `ω`,
then `∑ᵢ H[X i] ≤ |ι| · H[X_I]`. -/
theorem sum_entropy_le_card_mul_entropy [Nonempty ι] (X : ι → Ω → β) :
    ∑ i, ((unif Ω).law (X i)).entropy ≤
      Fintype.card ι * ((unif (ι × Ω)).law fun p => X p.1 p.2).entropy := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hconc := sum_mul_shannon_le (Finset.univ : Finset ι) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (fun _ _ => inv_nonneg.2 hc.le) (by simp [hc.ne'])
    (p := fun i => ((unif Ω).law (X i)).prob) fun i _ b => (FinDist.nonneg _ _)
  have hmix : (fun b => ∑ i, (Fintype.card ι : ℝ)⁻¹ * ((unif Ω).law (X i)).prob b) =
      ((unif (ι × Ω)).law fun p => X p.1 p.2).prob :=
    funext fun b => (law_unif_prod_prob X b).symm
  rw [hmix, ← Finset.mul_sum] at hconc
  calc ∑ i, ((unif Ω).law (X i)).entropy
      = Fintype.card ι * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ((unif Ω).law (X i)).entropy) := by
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    _ ≤ Fintype.card ι * ((unif (ι × Ω)).law fun p => X p.1 p.2).entropy :=
        mul_le_mul_of_nonneg_left hconc hc.le

end FinDist

open FinDist Real

/-- The colours `⟨i, j⟩` with first component `i` are exactly `t i` many. -/
theorem card_filter_sigma_fst {G : ℕ} {t : Fin G → ℕ} (i : Fin G) :
    (Finset.univ.filter fun x : (Σ i : Fin G, Fin (t i)) => x.1 = i).card = t i := by
  have : (Finset.univ.filter fun x : (Σ i : Fin G, Fin (t i)) => x.1 = i) =
      ({i} : Finset (Fin G)).sigma fun j => (Finset.univ : Finset (Fin (t j))) := by
    ext ⟨j, k⟩
    simp
  rw [this, Finset.card_sigma, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin]

/-- **Entropy of a two-level colour.** A random colour `⟨i, j⟩` with `i < G` and `j < t i` has
entropy at most `log₂ G + E log₂ t_i`. -/
theorem FinDist.entropy_law_sigma_le {Ω : Type*} [Fintype Ω] {G : ℕ} {t : Fin G → ℕ}
    (μ : FinDist Ω) (X : Ω → Σ i : Fin G, Fin (t i)) :
    (μ.law X).entropy ≤ logb 2 G + ∑ ω, μ.prob ω * logb 2 (t (X ω).1) := by
  have hchain := chain_rule μ X (Sigma.fst ∘ X)
  have hinj : (μ.law fun ω => (X ω, (Sigma.fst ∘ X) ω)).entropy = (μ.law X).entropy :=
    entropy_law_comp_of_injective μ X (f := fun x => (x, x.1)) fun _ _ h => congrArg Prod.fst h
  have hfst : (μ.law (Sigma.fst ∘ X)).entropy ≤ logb 2 G := by
    have := (μ.law (Sigma.fst ∘ X)).entropy_le_logb_card (s := Finset.univ)
      fun _ _ => Finset.mem_univ _
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hfiber := condEntropy_le_fiber μ X Sigma.fst
  have hterm : ∀ ω, μ.prob ω *
      logb 2 (Finset.univ.filter fun x => (μ.law X).prob x ≠ 0 ∧ x.1 = (X ω).1).card ≤
        μ.prob ω * logb 2 (t (X ω).1) := by
    intro ω
    by_cases hω : μ.prob ω = 0
    · simp [hω]
    refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg ω)
    have hmem : X ω ∈ Finset.univ.filter fun x => (μ.law X).prob x ≠ 0 ∧ x.1 = (X ω).1 := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, rfl⟩
      have : μ.prob ω ≤ (μ.law X).prob (X ω) := by
        rw [law_prob]
        exact Finset.single_le_sum (f := fun ω' => if X ω' = X ω then μ.prob ω' else 0)
          (fun ω' _ => by split_ifs; exacts [μ.nonneg ω', le_rfl]) (Finset.mem_univ ω) |>.trans_eq'
            (by simp)
      exact (lt_of_lt_of_le (lt_of_le_of_ne (μ.nonneg ω) (Ne.symm hω)) this).ne'
    have hsub : (Finset.univ.filter fun x => (μ.law X).prob x ≠ 0 ∧ x.1 = (X ω).1) ⊆
        Finset.univ.filter fun x : (Σ i : Fin G, Fin (t i)) => x.1 = (X ω).1 :=
      Finset.monotone_filter_right _ fun x _ h => h.2
    have hle := (Finset.card_le_card hsub).trans_eq (card_filter_sigma_fst (X ω).1)
    exact logb_le_logb_of_le one_lt_two (by exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩)
      (by exact_mod_cast hle)
  rw [hinj] at hchain
  rw [hchain]
  exact add_le_add hfst (hfiber.trans (Finset.sum_le_sum fun ω _ => hterm ω))

end CommunicationComplexity
