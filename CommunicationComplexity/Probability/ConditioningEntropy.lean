import CommunicationComplexity.Probability.Subadditivity
import CommunicationComplexity.Probability.Conditioning
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Conditional entropy through conditioned distributions

`FinDist.condEntropy μ X Y` is defined with the conditional weights
`x ↦ P(X = x, Y = y) / P(Y = y)`. This file expresses it through the conditioned distributions
`μ.cond {Y = y}` of `Probability/Conditioning.lean`, which only condition on events of positive
mass, and derives the generic conditional-entropy facts of `RANDOMIZED_CONNECTIVITY_PLAN.md`,
Stage 2. Below, `H[X | Y]` is `condEntropy μ X Y` and `μ | E` is `μ.cond E _`.

## Main results

* `FinDist.condEntropy_eq_sum_cond`:
  `H[X | Y] = ∑_{y : P(Y = y) > 0} P(Y = y) · H[(μ | Y = y).law X]`, the sum running over the
  values of positive probability (`condEntropy_eq_sum_dite` writes the same sum over all values,
  with a `dite`). Its relative `condEntropy_pair_eq_sum_cond` is
  `H[X | (Y, W)] = ∑_{w : P(W = w) > 0} P(W = w) · H_{μ | W = w}[X | Y]`.
* `FinDist.chain_rule_condEntropy`: `H[(X, Z) | Y] = H[Z | Y] + H[X | (Y, Z)]`.
* `FinDist.condEntropy_le_condEntropy_comp` (coarsening): `H[X | Y] ≤ H[X | g ∘ Y]`, with the
  special case `condEntropy_pair_le`: `H[X | (Y, Z)] ≤ H[X | Z]`.
* `FinDist.condEntropy_le_of_support` (fiber bound with a supplied fiber): if `X ω ∈ S (Y ω)` for
  every outcome of positive probability, then `H[X | Y] ≤ E log₂ |S (Y)|`. Hence
  `condEntropy_le_logb_card`.
* `FinDist.condEntropy_le_split`: for an event `E` with `0 < μ(E)` and `0 < μ(Eᶜ)`,
  `H[X | Y] ≤ 1 + μ(E) · H_{μ | E}[X | Y] + μ(Eᶜ) · H_{μ | Eᶜ}[X | Y]`. In the degenerate case
  `μ(Eᶜ) = 0`, `μ | E = μ` (`cond_eq_self_of_compl_eq_zero`).
* `FinDist.entropy_prod`: `H(μ ⊗ ν) = H(μ) + H(ν)`, and `FinDist.condEntropy_prod_fst`:
  `H_{μ ⊗ ν}[A | B] = H(μ)` for the coordinates `A`, `B`.
* `FinDist.eventMass_lt_le_div` (Markov): `μ{f > t} ≤ E f / t` for `f ≥ 0` and `t > 0`.
* `sum_mul_sqrt_le_sqrt_sum_mul` (Jensen for `√`): `∑ w_i √x_i ≤ √(∑ w_i x_i)` for probability
  weights `w` and `x ≥ 0`.

Smaller facts: `condEntropy_nonneg`, `condEntropy_eq_sub`, `condEntropy_const`,
`condEntropy_comp_of_injective`, `condEntropy_comp_le` (`H[f ∘ X | Y] ≤ H[X | Y]`),
`entropy_law_comp_le` (`H[f ∘ X] ≤ H[X]`), `entropy_law_const`, `entropy_le_one_of_bool`, the
marginals `law_prod_fst` and `law_prod_snd` of a product, and `eventMass_fiber`
(`μ{Y = y} = P(Y = y)`).

## Proof ideas

* `condEntropy_eq_sum_cond`: given `Y = y`, the law of `X` is `x ↦ P(X = x, Y = y) / P(Y = y)`
  (`law_cond_fiber_prob`). A value with `P(Y = y) = 0` has weight `0` in `condEntropy`, so
  dropping it only uses `0 · a = 0`; the conditional weights are evaluated only where
  `P(Y = y) > 0`.
* The chain rule, in the form `H[X | Y] = H[(X, Y)] - H[Y]`, turns identities between
  conditional entropies into identities between entropies of injectively relabelled laws
  (`entropy_law_comp_of_injective`). This gives the conditional chain rule. The pair form of
  `condEntropy_eq_sum_cond` is `H[(X, Y) | W] - H[Y | W]`, computed value by value with
  `condEntropy_eq_sum_cond` and the chain rule under each `μ | W = w`.
* Coarsening: `H[X | Y] = H[X | (Y, g ∘ Y)] = ∑_z P(g Y = z) · H_{μ | g Y = z}[X | Y]`, and each
  term is at most `P(g Y = z) · H_{μ | g Y = z}[X]` by `condEntropy_le_entropy`.
* Splitting: with the indicator `I` of `E`,
  `H[X | Y] ≤ H[(X, I) | Y] = H[I | Y] + H[X | (Y, I)]`, `H[I | Y] ≤ H[I] ≤ 1`, and the pair
  form of `condEntropy_eq_sum_cond` evaluates `H[X | (Y, I)]` on the two values of `I`.
* Jensen for `√` is mathlib's `ConcaveOn.le_map_sum` for `Real.strictConcaveOn_sqrt`.
-/

namespace CommunicationComplexity

/-! ### Sums over the values of positive weight -/

/-- A sum over the attached filter `{i | p i}` is the sum over all `i` of a `dite` that is `0`
outside `p`. -/
theorem sum_attach_filter_eq_sum_dite {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ∀ i, p i → ℝ) :
    ∑ i ∈ (Finset.univ.filter p).attach, f i.1 (Finset.mem_filter.1 i.2).2 =
      ∑ i, if h : p i then f i h else 0 := by
  set g : ι → ℝ := fun i => if h : p i then f i h else 0
  calc ∑ i ∈ (Finset.univ.filter p).attach, f i.1 (Finset.mem_filter.1 i.2).2
      = ∑ i ∈ (Finset.univ.filter p).attach, g i.1 :=
        Finset.sum_congr rfl fun i _ => (dite_eq_left (Finset.mem_filter.1 i.2).2).symm
    _ = ∑ i ∈ Finset.univ.filter p, g i := Finset.sum_attach _ g
    _ = ∑ i, g i := Finset.sum_filter_of_ne fun i _ hne => by
        by_contra hp
        exact hne (dite_eq_right hp)

/-- A weighted sum with nonnegative weights `w` only sees the indices of positive weight. -/
theorem sum_attach_filter_pos_mul {ι : Type*} [Fintype ι] (w g : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ (Finset.univ.filter fun i => 0 < w i).attach, w i.1 * g i.1 = ∑ i, w i * g i :=
  (Finset.sum_attach (Finset.univ.filter fun i => 0 < w i) fun i => w i * g i).trans
    (Finset.sum_filter_of_ne fun i _ hne =>
      lt_of_le_of_ne (hw i) (Ne.symm (left_ne_zero_of_mul hne)))

namespace FinDist

open Real

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-! ### Conditioning on a value of a random variable -/

/-- The event `{Y = y}` has the probability that the law of `Y` gives to `y`. -/
theorem eventMass_fiber (μ : FinDist Ω) (Y : Ω → β) (y : β) :
    μ.eventMass {ω | Y ω = y} = (μ.law Y).prob y := by
  classical
  rw [eventMass_eq_sum_ite, law_prob]
  rfl

/-- A value of positive probability gives an event of positive mass, on which `FinDist.cond`
can condition. -/
theorem eventMass_fiber_pos {μ : FinDist Ω} {Y : Ω → β} {y : β} (h : 0 < (μ.law Y).prob y) :
    0 < μ.eventMass {ω | Y ω = y} :=
  (eventMass_fiber μ Y y).symm ▸ h

/-- Conditioning on equal events gives the same distribution. -/
theorem cond_congr_set (μ : FinDist Ω) {E F : Set Ω} (h : E = F) (hE : 0 < μ.eventMass E)
    (hF : 0 < μ.eventMass F) : μ.cond E hE = μ.cond F hF := by
  subst h
  rfl

/-- **Conditional law.** Given `Y = y`, the law of `X` is `x ↦ P(X = x, Y = y) / P(Y = y)`. -/
theorem law_cond_fiber_prob (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) {y : β}
    (hy : 0 < μ.eventMass {ω | Y ω = y}) (x : α) :
    ((μ.cond {ω | Y ω = y} hy).law X).prob x =
      (μ.law fun ω => (X ω, Y ω)).prob (x, y) / (μ.law Y).prob y := by
  -- Every division below is by `μ{Y = y}`, which is positive by `hy`.
  rw [← eventMass_fiber μ Y y, law_prob, law_prob, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hyω : Y ω = y
  · rw [cond_prob_of_mem μ hy (show ω ∈ {ω | Y ω = y} from hyω)]
    by_cases hx : X ω = x
    · rw [ite_eq_left hx, ite_eq_left (Prod.ext hx hyω)]
    · rw [ite_eq_right hx, ite_eq_right fun h => hx (congrArg Prod.fst h), zero_div]
  · rw [cond_prob_of_notMem μ hy (show ω ∉ {ω | Y ω = y} from hyω),
      ite_eq_right fun h => hyω (congrArg Prod.snd h), zero_div, ite_self]

/-- The entropy of the conditional law of `X` given `Y = y` is the Shannon entropy of the
conditional weights in the definition of `condEntropy`. -/
theorem entropy_law_cond_fiber (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) {y : β}
    (hy : 0 < μ.eventMass {ω | Y ω = y}) :
    ((μ.cond {ω | Y ω = y} hy).law X).entropy =
      shannon fun x => (μ.law fun ω => (X ω, Y ω)).prob (x, y) / (μ.law Y).prob y :=
  congrArg shannon (funext fun x => law_cond_fiber_prob μ X Y hy x)

/-! ### Conditional entropy as an average of entropies of conditioned laws -/

/-- **Conditional entropy through `FinDist.cond`.**
`H[X | Y] = ∑_{y : P(Y = y) > 0} P(Y = y) · H[(μ | Y = y).law X]`. Only values of positive
probability appear, so no conditioning is on a null event. -/
theorem condEntropy_eq_sum_cond (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropy μ X Y =
      ∑ y ∈ (Finset.univ.filter fun y => 0 < (μ.law Y).prob y).attach,
        (μ.law Y).prob y.1 *
          ((μ.cond {ω | Y ω = y.1} (eventMass_fiber_pos (Finset.mem_filter.1 y.2).2)).law
            X).entropy := by
  rw [condEntropy, ← sum_attach_filter_pos_mul _ _ (μ.law Y).nonneg]
  exact Finset.sum_congr rfl fun y _ => by rw [entropy_law_cond_fiber]

/-- `condEntropy_eq_sum_cond` as a sum over all values, with a `dite` that is `0` on values of
probability `0`. -/
theorem condEntropy_eq_sum_dite (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropy μ X Y =
      ∑ y, if h : 0 < (μ.law Y).prob y then
        (μ.law Y).prob y * ((μ.cond {ω | Y ω = y} (eventMass_fiber_pos h)).law X).entropy
      else 0 :=
  (condEntropy_eq_sum_cond μ X Y).trans (sum_attach_filter_eq_sum_dite _ fun y h =>
    (μ.law Y).prob y * ((μ.cond {ω | Y ω = y} (eventMass_fiber_pos h)).law X).entropy)

/-- Conditional entropy is nonnegative. -/
theorem condEntropy_nonneg (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) : 0 ≤ condEntropy μ X Y := by
  rw [condEntropy_eq_sum_cond]
  exact Finset.sum_nonneg fun y _ => mul_nonneg ((μ.law Y).nonneg _) (entropy_nonneg _)

/-- The chain rule, solved for the conditional entropy: `H[X | Y] = H[(X, Y)] - H[Y]`. -/
theorem condEntropy_eq_sub (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropy μ X Y = (μ.law fun ω => (X ω, Y ω)).entropy - (μ.law Y).entropy := by
  rw [chain_rule]
  ring

/-- Entropy does not increase under a map: `H[f ∘ X] ≤ H[X]`. -/
theorem entropy_law_comp_le (μ : FinDist Ω) (X : Ω → α) (f : α → β) :
    (μ.law (f ∘ X)).entropy ≤ (μ.law X).entropy := by
  have h := chain_rule μ X (f ∘ X)
  have hinj : (μ.law fun ω => (X ω, (f ∘ X) ω)).entropy = (μ.law X).entropy :=
    entropy_law_comp_of_injective μ X (f := fun x => (x, f x)) fun _ _ h => congrArg Prod.fst h
  linarith [condEntropy_nonneg μ X (f ∘ X)]

/-- A constant random variable has entropy `0`. -/
theorem entropy_law_const (μ : FinDist Ω) (c : β) : (μ.law fun _ => c).entropy = 0 := by
  have hprob : ∀ b, (μ.law fun _ : Ω => c).prob b = if c = b then 1 else 0 := by
    intro b
    rw [law_prob]
    by_cases h : c = b <;> simp [h, μ.sum_eq_one]
  -- Each term is `negMulLog p / log 2` with `p ∈ {0, 1}`, and `log 2 > 0`.
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [hprob]
  by_cases h : c = b
  · rw [ite_eq_left h, negMulLog_one, zero_div]
  · rw [ite_eq_right h, negMulLog_zero, zero_div]

/-- Conditioning on a constant does nothing: `H[X | c] = H[X]`. -/
theorem condEntropy_const (μ : FinDist Ω) (X : Ω → α) (c : β) :
    condEntropy μ X (fun _ => c) = (μ.law X).entropy := by
  rw [condEntropy_eq_sub, entropy_law_const, sub_zero]
  exact entropy_law_comp_of_injective μ X (f := fun x => (x, c)) fun _ _ h => congrArg Prod.fst h

/-- Relabeling the conditioning variable injectively does not change the conditional entropy. -/
theorem condEntropy_comp_of_injective (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) {f : β → γ}
    (hf : Function.Injective f) : condEntropy μ X (f ∘ Y) = condEntropy μ X Y := by
  have h : (μ.law fun ω => (X ω, (f ∘ Y) ω)).entropy = (μ.law fun ω => (X ω, Y ω)).entropy :=
    entropy_law_comp_of_injective μ (fun ω => (X ω, Y ω)) (f := Prod.map id f)
      (Function.injective_id.prodMap hf)
  rw [condEntropy_eq_sub, condEntropy_eq_sub, entropy_law_comp_of_injective μ Y hf, h]

/-- A function of `X` has at most the conditional entropy of `X`: `H[f ∘ X | Y] ≤ H[X | Y]`. -/
theorem condEntropy_comp_le (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (f : α → γ) :
    condEntropy μ (f ∘ X) Y ≤ condEntropy μ X Y := by
  rw [condEntropy_eq_sub, condEntropy_eq_sub]
  exact sub_le_sub_right (entropy_law_comp_le μ (fun ω => (X ω, Y ω)) (Prod.map f id)) _

/-- **Conditional chain rule.** `H[(X, Z) | Y] = H[Z | Y] + H[X | (Y, Z)]`. -/
theorem chain_rule_condEntropy (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEntropy μ (fun ω => (X ω, Z ω)) Y =
      condEntropy μ Z Y + condEntropy μ X (fun ω => (Y ω, Z ω)) := by
  rw [condEntropy_eq_sub, condEntropy_eq_sub, condEntropy_eq_sub]
  have h1 : (μ.law fun ω => ((X ω, Z ω), Y ω)).entropy =
      (μ.law fun ω => (X ω, (Y ω, Z ω))).entropy :=
    entropy_law_comp_of_injective μ (fun ω => (X ω, (Y ω, Z ω)))
      (f := fun p => ((p.1, p.2.2), p.2.1)) fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2)
  have h2 : (μ.law fun ω => (Z ω, Y ω)).entropy = (μ.law fun ω => (Y ω, Z ω)).entropy :=
    entropy_law_comp_of_injective μ (fun ω => (Y ω, Z ω)) (f := Prod.swap) Prod.swap_injective
  rw [h1, h2]
  ring

/-- **Conditioning on a second variable, value by value.**
`H[X | (Y, W)] = ∑_{w : P(W = w) > 0} P(W = w) · H_{μ | W = w}[X | Y]`. -/
theorem condEntropy_pair_eq_sum_cond (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (W : Ω → γ) :
    condEntropy μ X (fun ω => (Y ω, W ω)) =
      ∑ w ∈ (Finset.univ.filter fun w => 0 < (μ.law W).prob w).attach,
        (μ.law W).prob w.1 *
          condEntropy (μ.cond {ω | W ω = w.1} (eventMass_fiber_pos (Finset.mem_filter.1 w.2).2))
            X Y := by
  have hchain := chain_rule_condEntropy μ X W Y
  have hswap : condEntropy μ X (fun ω => (W ω, Y ω)) = condEntropy μ X (fun ω => (Y ω, W ω)) :=
    condEntropy_comp_of_injective μ X (fun ω => (Y ω, W ω)) (f := Prod.swap)
      Prod.swap_injective
  have hsub : condEntropy μ X (fun ω => (Y ω, W ω)) =
      condEntropy μ (fun ω => (X ω, Y ω)) W - condEntropy μ Y W := by
    linarith
  rw [hsub, condEntropy_eq_sum_cond μ (fun ω => (X ω, Y ω)) W, condEntropy_eq_sum_cond μ Y W,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_sub, chain_rule]
  ring

/-- `condEntropy_pair_eq_sum_cond` as a sum over all values, with a `dite` that is `0` on values
of probability `0`. -/
theorem condEntropy_pair_eq_sum_dite (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (W : Ω → γ) :
    condEntropy μ X (fun ω => (Y ω, W ω)) =
      ∑ w, if h : 0 < (μ.law W).prob w then
        (μ.law W).prob w * condEntropy (μ.cond {ω | W ω = w} (eventMass_fiber_pos h)) X Y
      else 0 :=
  (condEntropy_pair_eq_sum_cond μ X Y W).trans (sum_attach_filter_eq_sum_dite _ fun w h =>
    (μ.law W).prob w * condEntropy (μ.cond {ω | W ω = w} (eventMass_fiber_pos h)) X Y)

/-! ### Coarsening and fiber bounds -/

/-- **Coarsening the conditioning.** Conditioning on a function of `Y` gives at least the
conditional entropy given `Y`: `H[X | Y] ≤ H[X | g ∘ Y]`. -/
theorem condEntropy_le_condEntropy_comp (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (g : β → γ) :
    condEntropy μ X Y ≤ condEntropy μ X (g ∘ Y) := by
  have hinj : condEntropy μ X (fun ω => (Y ω, (g ∘ Y) ω)) = condEntropy μ X Y :=
    condEntropy_comp_of_injective μ X Y (f := fun y => (y, g y)) fun _ _ h => congrArg Prod.fst h
  rw [← hinj, condEntropy_pair_eq_sum_cond, condEntropy_eq_sum_cond μ X (g ∘ Y)]
  exact Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (condEntropy_le_entropy _ _ _) ((μ.law _).nonneg _)

/-- Conditioning on more reduces conditional entropy: `H[X | (Y, Z)] ≤ H[X | Z]`. -/
theorem condEntropy_pair_le (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEntropy μ X (fun ω => (Y ω, Z ω)) ≤ condEntropy μ X Z :=
  condEntropy_le_condEntropy_comp μ X (fun ω => (Y ω, Z ω)) Prod.snd

/-- **Fiber bound with a supplied fiber.** If every outcome of positive probability has
`X ω ∈ S (Y ω)`, then `H[X | Y] ≤ E log₂ |S (Y)|`. -/
theorem condEntropy_le_of_support (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (S : β → Finset α)
    (h : ∀ ω, μ.prob ω ≠ 0 → X ω ∈ S (Y ω)) :
    condEntropy μ X Y ≤ ∑ ω, μ.prob ω * logb 2 (S (Y ω)).card := by
  refine (condEntropy_eq_sum_cond μ X Y).trans_le ((Finset.sum_le_sum fun y _ => ?_).trans_eq
    ((sum_attach_filter_pos_mul _ (fun y => logb 2 (S y).card) (μ.law Y).nonneg).trans
      (sum_law_mul μ Y fun y => logb 2 (S y).card)))
  refine mul_le_mul_of_nonneg_left (entropy_le_logb_card _ fun x hx => ?_) ((μ.law Y).nonneg _)
  obtain ⟨ω, hωx, hω⟩ := exists_of_law_prob_ne_zero _ X hx
  have hmem := mem_of_cond_prob_ne_zero μ _ hω
  rw [cond_prob_of_mem μ _ hmem] at hω
  rw [← hωx, ← (show Y ω = y.1 from hmem)]
  exact h ω (div_ne_zero_iff.1 hω).1

/-- A random variable supported in `s` has conditional entropy at most `log₂ |s|`. -/
theorem condEntropy_le_logb_card (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (s : Finset α)
    (hs : ∀ ω, μ.prob ω ≠ 0 → X ω ∈ s) : condEntropy μ X Y ≤ logb 2 s.card := by
  have := condEntropy_le_of_support μ X Y (fun _ => s) hs
  rwa [← Finset.sum_mul, μ.sum_eq_one, one_mul] at this

/-- A distribution on `Bool` has entropy at most one bit. -/
theorem entropy_le_one_of_bool (ν : FinDist Bool) : ν.entropy ≤ 1 := by
  have := ν.entropy_le_logb_card (s := Finset.univ) fun _ _ => Finset.mem_univ _
  rwa [Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat, logb_self_eq_one one_lt_two] at this

/-! ### Splitting on an event -/

omit [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
/-- If the complement of `E` is a null event, conditioning on `E` changes nothing. -/
theorem cond_eq_self_of_compl_eq_zero (μ : FinDist Ω) {E : Set Ω} (hE : 0 < μ.eventMass E)
    (h : μ.eventMass Eᶜ = 0) : μ.cond E hE = μ := by
  refine ext (funext fun ω => cond_prob_of_support μ hE (fun ω' hω' => ?_) ω)
  by_contra hnot
  have : 0 < μ.eventMass Eᶜ :=
    (μ.eventMass_pos_iff Eᶜ).2 ⟨ω', hnot, lt_of_le_of_ne (μ.nonneg ω') (Ne.symm hω')⟩
  linarith

/-- **Splitting on an event.** For an event `E` with `0 < μ(E)` and `0 < μ(Eᶜ)`,
`H[X | Y] ≤ 1 + μ(E) · H_{μ | E}[X | Y] + μ(Eᶜ) · H_{μ | Eᶜ}[X | Y]`. The extra bit pays for
the indicator of `E`. -/
theorem condEntropy_le_split (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (E : Set Ω)
    (hE : 0 < μ.eventMass E) (hEc : 0 < μ.eventMass Eᶜ) :
    condEntropy μ X Y ≤ 1 + μ.eventMass E * condEntropy (μ.cond E hE) X Y +
      μ.eventMass Eᶜ * condEntropy (μ.cond Eᶜ hEc) X Y := by
  classical
  set I : Ω → Bool := fun ω => decide (ω ∈ E) with hI
  have hsetT : {ω | I ω = true} = E := Set.ext fun ω => by simp [hI]
  have hsetF : {ω | I ω = false} = Eᶜ := Set.ext fun ω => by simp [hI]
  have hT : (μ.law I).prob true = μ.eventMass E := by rw [← eventMass_fiber, hsetT]
  have hF : (μ.law I).prob false = μ.eventMass Eᶜ := by rw [← eventMass_fiber, hsetF]
  -- `H[X | Y] ≤ H[(X, I) | Y] = H[I | Y] + H[X | (Y, I)]`.
  have h1 : condEntropy μ X Y ≤ condEntropy μ (fun ω => (X ω, I ω)) Y :=
    condEntropy_comp_le μ (fun ω => (X ω, I ω)) Y Prod.fst
  have h2 := chain_rule_condEntropy μ X Y I
  -- `H[I | Y] ≤ H[I] ≤ 1`.
  have h3 : condEntropy μ I Y ≤ 1 :=
    (condEntropy_le_entropy μ I Y).trans (entropy_le_one_of_bool _)
  -- `H[X | (Y, I)]` splits over the two values of `I`.
  have h4 : condEntropy μ X (fun ω => (Y ω, I ω)) =
      μ.eventMass E * condEntropy (μ.cond E hE) X Y +
        μ.eventMass Eᶜ * condEntropy (μ.cond Eᶜ hEc) X Y := by
    rw [condEntropy_pair_eq_sum_dite, Fintype.sum_bool,
      dite_eq_left (show 0 < (μ.law I).prob true from hT ▸ hE),
      dite_eq_left (show 0 < (μ.law I).prob false from hF ▸ hEc),
      cond_congr_set μ hsetT _ hE, cond_congr_set μ hsetF _ hEc, hT, hF]
  linarith

/-! ### Independence -/

omit [Fintype γ] [DecidableEq γ] in
/-- The pair of coordinates under a product distribution has the product law. -/
theorem law_prod_pair (μ : FinDist α) (ν : FinDist β) :
    (μ.prod ν).law (fun p => (p.1, p.2)) = μ.prod ν :=
  ext (funext fun p => by simp [law_prob])

omit [Fintype γ] [DecidableEq α] [DecidableEq γ] in
/-- The second coordinate of a product distribution has law `ν`. -/
theorem law_prod_snd (μ : FinDist α) (ν : FinDist β) : (μ.prod ν).law (fun p => p.2) = ν :=
  ext (funext fun b => by
    simp [law_prob, prod_prob, Fintype.sum_prod_type, ← Finset.sum_mul, μ.sum_eq_one])

omit [Fintype γ] [DecidableEq β] [DecidableEq γ] in
/-- The first coordinate of a product distribution has law `μ`. -/
theorem law_prod_fst (μ : FinDist α) (ν : FinDist β) : (μ.prod ν).law (fun p => p.1) = μ :=
  ext (funext fun a => by
    simp [law_prob, prod_prob, Fintype.sum_prod_type, ← Finset.mul_sum, ν.sum_eq_one])

omit [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
/-- **Entropy of a product.** Independent draws have additive entropy:
`H(μ ⊗ ν) = H(μ) + H(ν)`. -/
theorem entropy_prod (μ : FinDist α) (ν : FinDist β) :
    (μ.prod ν).entropy = μ.entropy + ν.entropy := by
  simp only [entropy, shannon, prod_prob, Fintype.sum_prod_type, negMulLog_mul, add_div,
    Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul, ν.sum_eq_one, one_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul, μ.sum_eq_one, one_mul]

omit [Fintype γ] [DecidableEq γ] in
/-- **Independence.** Under a product distribution the first coordinate keeps all its entropy
given the second: `H_{μ ⊗ ν}[A | B] = H(μ)`. -/
theorem condEntropy_prod_fst (μ : FinDist α) (ν : FinDist β) :
    condEntropy (μ.prod ν) (fun p => p.1) (fun p => p.2) = μ.entropy := by
  have h := chain_rule (μ.prod ν) (fun p => p.1) (fun p => p.2)
  rw [law_prod_pair, law_prod_snd, entropy_prod] at h
  linarith

/-! ### Markov's inequality -/

omit [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
/-- **Markov's inequality.** For `f ≥ 0` and `t > 0`, `μ{f > t} ≤ E f / t`. -/
theorem eventMass_lt_le_div (μ : FinDist Ω) (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) {t : ℝ}
    (ht : 0 < t) : μ.eventMass {ω | t < f ω} ≤ (∑ ω, μ.prob ω * f ω) / t := by
  classical
  rw [le_div_iff₀ ht, eventMass_eq_sum_ite, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : t < f ω
  · rw [ite_eq_left (show ω ∈ {ω | t < f ω} from h)]
    exact mul_le_mul_of_nonneg_left h.le (μ.nonneg ω)
  · rw [ite_eq_right (show ω ∉ {ω | t < f ω} from h), zero_mul]
    exact mul_nonneg (μ.nonneg ω) (hf ω)

end FinDist

/-! ### Jensen's inequality for the square root -/

/-- **Jensen for `√`.** For probability weights `w` and `x ≥ 0` on `s`,
`∑ w_i √x_i ≤ √(∑ w_i x_i)`. -/
theorem sum_mul_sqrt_le_sqrt_sum_mul {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, w i * Real.sqrt (x i) ≤ Real.sqrt (∑ i ∈ s, w i * x i) := by
  have := Real.strictConcaveOn_sqrt.concaveOn.le_map_sum hw hsum (p := x)
    fun i hi => Set.mem_Ici.2 (hx i hi)
  simpa only [smul_eq_mul] using this

end CommunicationComplexity
