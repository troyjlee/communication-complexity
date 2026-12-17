import CommunicationComplexity.ArthurMerlin.Transcript
import CommunicationComplexity.Probability.Uniform

/-!
# A sufficient condition for transcript privacy

For a fixed set of probes, couple the random tapes on two promised inputs by a
permutation. When the inputs agree on the charged data bits, the probes agree
under the coupling. This gives the bounded simulator required by `Rows.Private`,
including an extension to data outside the promise.
-/

namespace CommunicationComplexity.ArthurMerlin.Rows

open NOF

variable {m k l s q D : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]

/-- A deterministic transcript generator fed a uniform random tape. -/
noncomputable def encode (run : Data m k → Ω → Fin l → Bool) : Encoder m k l :=
  fun u => (FinDist.unif Ω).law (run u)

/-- Pointwise correctness of the generator suffices for honesty of its law. -/
theorem honest_of_run {L : Layout (Fin l) m k s q} {run : Data m k → Ω → Fin l → Bool}
    (hr : ∀ u, promise u → ∀ r, L.bad (run u r) = false ∧ L.data (run u r) = u) :
    L.Honest (encode run) := by
  intro u hu z hz
  obtain ⟨r, rfl, _⟩ := (FinDist.unif Ω).exists_of_law_prob_ne_zero (run u) hz
  exact hr u hu r

/-- Each probe set has a fixed set of charged data positions. For any two promised
inputs that agree there, a permutation of the tapes aligns the observed bits. -/
def Couples (run : Data m k → Ω → Fin l → Bool) (D : ℕ) : Prop :=
  ∀ T : Finset (Fin l), T.card ≤ D → ∃ S : Finset (Fin m × Fin k), S.card ≤ D ∧
    ∀ u v, promise u → promise v → (∀ p ∈ S, u p.1 p.2 = v p.1 p.2) →
      ∃ e : Ω ≃ Ω, ∀ r, ∀ i ∈ T, run u r i = run v (e r) i

/-- A coupling gives a bounded simulator. Choose one promised representative
for each possible observation of the charged bits, with a default value for
observations that have no promised representative. -/
theorem Couples.private {run : Data m k → Ω → Fin l → Bool} (h : Couples run D) :
    Private (encode run) D := by
  classical
  intro T hT
  obtain ⟨S, hS, hs⟩ := h T hT
  let view := fun (u : Data m k) (i : S) => u i.val.1 i.val.2
  let possible := fun y => ∃ u, promise u ∧ view u = y
  let rep := fun y => if hy : possible y then Classical.choose hy else fun _ _ => false
  let mean := fun u => ∑ z, (encode run u).prob z * chi T z
  refine ⟨S, fun u => mean (rep (view u)), hS, ?_, ?_, ?_⟩
  · intro u v huv
    have eq : view u = view v := funext fun i => huv i i.property
    exact congrArg (mean ∘ rep) eq
  · intro u
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul, Walsh.abs_chi, mul_one, abs_of_nonneg ((encode run _).nonneg _),
      FinDist.sum_eq_one, le_refl]
  · intro u hu
    have hy : possible (view u) := ⟨u, hu, rfl⟩
    have hv : promise (rep (view u)) ∧ view (rep (view u)) = view u := by
      simp only [rep, dite_eq_left hy]
      exact Classical.choose_spec hy
    obtain ⟨e, he⟩ := hs u (rep (view u)) hu hv.1
      (fun i hi => congrFun hv.2.symm ⟨i, hi⟩)
    change mean u = mean (rep (view u))
    unfold mean encode
    rw [FinDist.sum_law_mul, FinDist.sum_law_mul]
    refine Fintype.sum_equiv e _ _ fun r => ?_
    rw [FinDist.unif_prob, FinDist.unif_prob, Walsh.chi_eq_prod_sg, Walsh.chi_eq_prod_sg]
    exact congrArg _ (Finset.prod_congr rfl fun i hi => congrArg Walsh.sg (he r i hi))

end CommunicationComplexity.ArthurMerlin.Rows
