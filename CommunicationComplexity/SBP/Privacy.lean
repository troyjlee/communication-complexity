import CommunicationComplexity.SBP.Witness
import CommunicationComplexity.Probability.Uniform

/-!
# Transport a two-copy SBP witness through a private encoding

The input distribution may charge only the promise. A different tape
permutation can be used for every pair of promised inputs and probe set.
The acceptance comparison loses no factor and has no additive slack.
-/

namespace CommunicationComplexity.SBP

variable {ι κ Ω : Type*} {P : QueryProblem ι} {Q : QueryProblem κ}
    {d t : ℕ} {run : Bits ι → Ω → Bits κ}

/-- Every tape gives an extension with the correct answer on promised inputs. -/
def Honest (P : QueryProblem ι) (Q : QueryProblem κ) (run : Bits ι → Ω → Bits κ) : Prop :=
  ∀ u ∈ P.domain, ∀ r, run u r ∈ Q.domain ∧ Q.value (run u r) = P.value u

/-- Given at most `t` observed positions, some fixed `d` input bits suffice
to couple all observed values on promised inputs by relabeling the tape. -/
def Private (P : QueryProblem ι) (run : Bits ι → Ω → Bits κ) (t d : ℕ) : Prop :=
  ∀ A : Finset κ, A.card ≤ t → ∃ S : Finset ι, S.card ≤ d ∧
    ∀ u v, u ∈ P.domain → v ∈ P.domain → (∀ i ∈ S, u i = v i) →
      ∃ e : Equiv.Perm Ω, ∀ r, ∀ i ∈ A, run u r i = run v (e r) i

namespace Encoding

def pair (run : Bits ι → Ω → Bits κ) (x : Pair ι) (r : Ω × Ω) : Pair κ :=
  (run x.1 r.1, run x.2 r.2)

/-- Replace an input by a promised representative with the same observed
bits whenever one exists. The representative depends only on those bits. -/
theorem representative (P : QueryProblem ι) (s : Finset ι) :
    ∃ f : Bits ι → Bits ι,
      (∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) ∧
      ∀ x ∈ P.domain, f x ∈ P.domain ∧ ∀ i ∈ s, x i = f x i := by
  classical
  let v (x : Bits ι) := fun i : s => x i.val
  let ok (a : s → Bool) := ∃ x ∈ P.domain, v x = a
  let pick (a : s → Bool) := if h : ok a then Classical.choose h else fun _ => false
  refine ⟨pick ∘ v, fun x y h => congrArg pick (funext fun i => h i i.property), fun x hx => ?_⟩
  have h : ok (v x) := ⟨x, hx, rfl⟩
  have hp : pick (v x) ∈ P.domain ∧ v (pick (v x)) = v x := by
    simp only [pick, dite_eq_left h]
    exact Classical.choose_spec h
  exact ⟨hp.1, fun i hi => congrFun hp.2.symm ⟨i, hi⟩⟩

variable [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

/-- On promised inputs, the average of a local test on two independently
encoded strings is a local nonnegative function of the raw pair. -/
theorem simulate (hp : Private P run t d)
    (g : Pair κ → ℝ) (hg : ∀ x, 0 ≤ g x) (hl : Local t g) :
    ∃ f : Pair ι → ℝ, (∀ x, 0 ≤ f x) ∧ Local d f ∧
      ∀ x : Pair ι, join x ∈ (both P).domain →
        mean (FinDist.unif (Ω × Ω)) (fun r => g (pair run x r)) = f x := by
  obtain ⟨A, B, ha, hb, he⟩ := hl
  obtain ⟨s, hs, h₁⟩ := hp A ha
  obtain ⟨u, hu, h₂⟩ := hp B hb
  obtain ⟨a, ha', has⟩ := representative P s
  obtain ⟨b, hb', hbu⟩ := representative P u
  let V (x : Pair ι) := mean (FinDist.unif (Ω × Ω)) (fun r => g (pair run x r))
  refine ⟨fun x => V (a x.1, b x.2), fun x => ?_, ⟨s, u, hs, hu, ?_⟩, fun x hx => ?_⟩
  · exact Finset.sum_nonneg fun _ _ => mul_nonneg (FinDist.nonneg _ _) (hg _)
  · intro x y h₃ h₄
    exact congrArg V (Prod.ext (ha' _ _ h₃) (hb' _ _ h₄))
  · obtain ⟨hax, hxa⟩ := has x.1 hx.1
    obtain ⟨hbx, hxb⟩ := hbu x.2 hx.2
    obtain ⟨e, he₁⟩ := h₁ _ _ hx.1 hax hxa
    obtain ⟨f, he₂⟩ := h₂ _ _ hx.2 hbx hxb
    refine Fintype.sum_equiv (e.prodCongr f) _ _ fun r => ?_
    rw [FinDist.unif_prob, FinDist.unif_prob]
    exact congrArg (fun v => _ * v) (he _ _ (he₁ r.1) (he₂ r.2))

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Sample a pair, then use independent uniform encoding tapes. -/
noncomputable def lift (run : Bits ι → Ω → Bits κ) (μ : FinDist (Pair ι)) :
    FinDist (Pair κ) :=
  (μ.prod (FinDist.unif (Ω × Ω))).law fun v => pair run v.1 v.2

theorem support (hh : Honest P Q run) {μ : FinDist (Pair ι)} {b : Bool}
    (h : ∀ x, μ.prob x ≠ 0 → join x ∈ (both P).domain ∧ (both P).value (join x) = b)
    (y : Pair κ) (hy : (lift run μ).prob y ≠ 0) :
    join y ∈ (both Q).domain ∧ (both Q).value (join y) = b := by
  obtain ⟨⟨x, r⟩, rfl, hx⟩ := FinDist.exists_of_law_prob_ne_zero _ _ hy
  have hx' := (mul_ne_zero_iff.mp (show μ.prob x * _ ≠ 0 from hx)).1
  obtain ⟨hd, he⟩ := h x hx'
  obtain ⟨h₁, he₁⟩ := hh x.1 hd.1 r.1
  obtain ⟨h₂, he₂⟩ := hh x.2 hd.2 r.2
  refine ⟨⟨h₁, h₂⟩, ?_⟩
  change (Q.value (run x.1 r.1) && Q.value (run x.2 r.2)) = b
  rw [he₁, he₂]
  exact he

private theorem lift_mean {μ : FinDist (Pair ι)}
    (hd : ∀ x, μ.prob x ≠ 0 → join x ∈ (both P).domain)
    {g : Pair κ → ℝ} {f : Pair ι → ℝ}
    (he : ∀ x : Pair ι, join x ∈ (both P).domain →
      mean (FinDist.unif (Ω × Ω)) (fun r => g (pair run x r)) = f x) :
    mean (lift run μ) g = mean μ f := by
  rw [mean, lift, FinDist.sum_law_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : μ.prob x = 0
  · simp [FinDist.prod_prob, hx]
  rw [← he x (hd x hx)]
  simp only [mean, Finset.mul_sum, FinDist.prod_prob, mul_assoc]

end Encoding

open Encoding

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {C : ℝ}

/-- Private encodings preserve the full two-copy witness, including
the relative comparison for all nonnegative local tests. -/
noncomputable def Witness.encode (W : Witness P d C)
    (hh : Honest P Q run) (hp : Private P run t d) : Witness Q t C where
  yes := lift run W.yes
  no := lift run W.no
  onYes := support hh W.onYes
  onNo := support hh W.onNo
  compare g hg hl := by
    obtain ⟨f, hf, hloc, he⟩ := simulate hp g hg hl
    rw [lift_mean (fun x hx => (W.onYes x hx).1) he, lift_mean (fun x hx => (W.onNo x hx).1) he]
    exact W.compare f hf hloc

end CommunicationComplexity.SBP
