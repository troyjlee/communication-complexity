import CommunicationComplexity.Information.Interfaces
import CommunicationComplexity.Probability.Independent

/-!
# Mutual information

This file develops the mutual information `I(X; Y) = H(X) − H(X | Y)` and the conditional mutual
information `I(X; Y | Z) = H(X | Z) − H(X | (Y, Z))` of `Information/Interfaces.lean`
(`FinDist.mutualInfo`, `FinDist.condMutualInfo`), for random variables on a finite probability
space `μ : FinDist Ω`. It is Stage 2a of `INFORMATION_COMPLEXITY_PLAN.md`. Below, `H(X)` is
`(μ.law X).entropy`, `H(X | Y)` is `condEntropy μ X Y`, and `μ | E` is `μ.cond E _`. All
quantities are in bits.

## Main results

* Basic facts: `mutualInfo_nonneg`, `mutualInfo_comm`, `mutualInfo_eq_entropy_add_sub`
  (`I(X; Y) = H(X) + H(Y) − H(X, Y)`), `mutualInfo_le_entropy_right` (`I(X; Y) ≤ H(Y)`), and
  data processing `mutualInfo_comp_le` (`I(X; f ∘ Y) ≤ I(X; Y)`).
* Conditional mutual information: `condMutualInfo_nonneg`, `condMutualInfo_comm`,
  `condMutualInfo_le_condEntropy` (`I(X; Y | Z) ≤ H(Y | Z)`), the chain rule
  `condMutualInfo_pair` (`I(X; (Y, W) | Z) = I(X; W | Z) + I(X; Y | (W, Z))`), and the average
  form `condMutualInfo_eq_sum_cond`
  (`I(X; Y | Z) = ∑_{z : P(Z = z) > 0} P(Z = z) · I_{μ | Z = z}(X; Y)`), also written over all
  values with a `dite` (`condMutualInfo_eq_sum_dite`).
* Independence: `mutualInfo_eq_zero_of_indep` (the law of `(X, Y)` is the product of the laws
  of `X` and `Y`) and `condMutualInfo_eq_zero_of_indep` (the same for every conditional law
  given `Z = z` with `P(Z = z) > 0`).
* Entropy bounds: conditional subadditivity `condEntropy_pi_le` (`H(X | M) ≤ ∑ᵢ H(Xᵢ | M)`) and
  the binary Fano inequality `condEntropy_le_binEntropyBits`
  (`H(X | Y) ≤ h(P(g(Y) ≠ X))` for a bit `X` and any guess `g`).
* Superadditivity `condMutualInfo_pi_ge_sum`: for `ω = (s, x) ∼ ν ⊗ κⁿ`, `D = (f(xⱼ))ⱼ`,
  `Z = (g(xⱼ))ⱼ` and any `T`, `∑ᵢ I(Zᵢ; T | D) ≤ I(Z; T | D)`.

Helpers: invariance of entropy, conditional entropy and conditional mutual information under
replacing a variable by an equivalent one, that is, one that is a function of it and of which it
is a function (`entropy_law_eq_of_comp`, `condEntropy_eq_of_comp_left`,
`condEntropy_eq_of_comp_right`, `condMutualInfo_congr_left`, `condMutualInfo_congr_mid`,
`condMutualInfo_congr_right`); `condMutualInfo_eq_entropy_form`; `mutualInfo_self`
(`I(X; X) = H(X)`); `condMutualInfo_const_right` (`I(X; Y | c) = I(X; Y)`); the chain rule
over coordinates `condMutualInfo_pi_eq_sum`; and its consequence
`sum_condMutualInfo_le_of_indep`, the general form of superadditivity.

## Proof ideas

* Most identities reduce, through the chain rule `H(X | Y) = H(X, Y) − H(Y)`, to identities
  between entropies of laws of tuples. Tuples that are functions of each other have the same
  entropy, because `H(f ∘ V) ≤ H(V)` (`entropy_law_comp_le`) holds in both directions.
  Conditional entropy is treated in the same way, using coarsening
  (`condEntropy_le_condEntropy_comp`) and `condEntropy_comp_le`.
* Nonnegativity and the upper bounds are "conditioning reduces entropy"
  (`condEntropy_le_entropy`, `condEntropy_pair_le`) and `condEntropy_nonneg`.
* The average form subtracts `condEntropy_pair_eq_sum_cond` from `condEntropy_eq_sum_cond`;
  both sum over the same values of positive probability. The conditional independence
  criterion and conditional subadditivity then apply the unconditional facts (`entropy_prod`,
  `entropy_law_pi_le`) to each conditioned distribution.
* Fano: coarsen `Y` to the guess `G = g ∘ Y`. The pairs `(X, G)` and `(X ⊕ G, G)` determine
  each other, so `H(X | G) = H(X ⊕ G | G) ≤ H(X ⊕ G) = h(P(X ⊕ G = true))`, where
  `P(X ⊕ G = true)` is the error probability (`entropy_bool`). No hypothesis on the error
  probability is needed.
* Superadditivity: the chain rule over coordinates writes `I(T; Z | D)` as
  `∑ᵢ I(T; Zᵢ | (Z_{<i}, D))`, where `Z_{<i}` is `Z` restricted to the coordinates `j < i`.
  Two applications of the chain rule give `I(Zᵢ; T | D) ≤ I(Zᵢ; T | (Z_{<i}, D))` whenever
  `I(Zᵢ; Z_{<i} | D) = 0` (`condMutualInfo_le_of_condMutualInfo_eq_zero`). Under `ν ⊗ κⁿ`,
  coordinate `i` and the pair (seed, other coordinates) have a product law; the relabeling is
  a bijection, so `law_prob_eq_of_inverse` computes the joint law. For a variable `W = (W₁, W₂)`
  with a product law, `I(a(W₁); b(W₂) | (c(W₁), e(W₂))) = 0`
  (`condMutualInfo_eq_zero_of_law_eq_prod`), since every entropy in the entropy form splits
  into a `W₁` part and a `W₂` part. Here `D` is equivalent to `(f(xᵢ), (f(xⱼ))_{j ≠ i})`.

Nothing in this file divides by a quantity that may vanish: conditioning is only on fibers of
positive probability, through `condEntropy_eq_sum_cond` and `condEntropy_pair_eq_sum_cond`.
-/

namespace CommunicationComplexity

namespace FinDist

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-! ### Laws and entropies of equivalent random variables -/

/-- The law of a composite: `law (F ∘ W) = (law W).law F`. -/
theorem law_comp_eq_law_law (μ : FinDist Ω) (W : Ω → α) (F : α → β) :
    μ.law (F ∘ W) = (μ.law W).law F :=
  ext (funext fun b => by
    have h := sum_law_mul μ W fun a => if F a = b then (1 : ℝ) else 0
    simp only [mul_boole] at h
    rw [law_prob, law_prob, h]
    rfl)

/-- Random variables that are functions of each other have the same entropy. -/
theorem entropy_law_eq_of_comp (μ : FinDist Ω) {V₁ : Ω → α} {V₂ : Ω → β} (F : β → α)
    (G : α → β) (h₁ : ∀ ω, V₁ ω = F (V₂ ω)) (h₂ : ∀ ω, V₂ ω = G (V₁ ω)) :
    (μ.law V₁).entropy = (μ.law V₂).entropy := by
  have e₁ : V₁ = F ∘ V₂ := funext h₁
  have e₂ : V₂ = G ∘ V₁ := funext h₂
  refine le_antisymm ?_ ?_
  · rw [e₁]
    exact entropy_law_comp_le μ V₂ F
  · rw [e₂]
    exact entropy_law_comp_le μ V₁ G

/-- Conditioning on random variables that are functions of each other gives the same
conditional entropy. -/
theorem condEntropy_eq_of_comp_right (μ : FinDist Ω) (X : Ω → α) {Y₁ : Ω → β} {Y₂ : Ω → γ}
    (F : γ → β) (G : β → γ) (h₁ : ∀ ω, Y₁ ω = F (Y₂ ω)) (h₂ : ∀ ω, Y₂ ω = G (Y₁ ω)) :
    condEntropy μ X Y₁ = condEntropy μ X Y₂ := by
  have e₁ : Y₁ = F ∘ Y₂ := funext h₁
  have e₂ : Y₂ = G ∘ Y₁ := funext h₂
  refine le_antisymm ?_ ?_
  · rw [e₂]
    exact condEntropy_le_condEntropy_comp μ X Y₁ G
  · rw [e₁]
    exact condEntropy_le_condEntropy_comp μ X Y₂ F

/-- Random variables that are functions of each other have the same conditional entropy. -/
theorem condEntropy_eq_of_comp_left (μ : FinDist Ω) {X₁ : Ω → α} {X₂ : Ω → β} (Y : Ω → γ)
    (F : β → α) (G : α → β) (h₁ : ∀ ω, X₁ ω = F (X₂ ω)) (h₂ : ∀ ω, X₂ ω = G (X₁ ω)) :
    condEntropy μ X₁ Y = condEntropy μ X₂ Y := by
  have e₁ : X₁ = F ∘ X₂ := funext h₁
  have e₂ : X₂ = G ∘ X₁ := funext h₂
  refine le_antisymm ?_ ?_
  · rw [e₁]
    exact condEntropy_comp_le μ X₂ Y F
  · rw [e₂]
    exact condEntropy_comp_le μ X₁ Y G

/-- `H(X | X) = 0`. -/
theorem condEntropy_self (μ : FinDist Ω) (X : Ω → α) : condEntropy μ X X = 0 := by
  rw [condEntropy_eq_sub, entropy_law_eq_of_comp μ (V₁ := fun ω => (X ω, X ω)) (V₂ := X)
    (fun x => (x, x)) Prod.fst (fun _ => rfl) (fun _ => rfl), sub_self]

/-! ### Mutual information -/

/-- `I(X; Y) = H(X) + H(Y) − H(X, Y)`. -/
theorem mutualInfo_eq_entropy_add_sub (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfo μ X Y = (μ.law X).entropy + (μ.law Y).entropy -
      (μ.law fun ω => (X ω, Y ω)).entropy := by
  rw [mutualInfo_eq, condEntropy_eq_sub]
  ring

/-- **Symmetry.** `I(X; Y) = I(Y; X)`. -/
theorem mutualInfo_comm (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfo μ X Y = mutualInfo μ Y X := by
  rw [mutualInfo_eq_entropy_add_sub, mutualInfo_eq_entropy_add_sub,
    entropy_law_eq_of_comp μ Prod.swap Prod.swap (V₁ := fun ω => (X ω, Y ω))
      (V₂ := fun ω => (Y ω, X ω)) (fun _ => rfl) (fun _ => rfl)]
  ring

/-- `I(X; Y) = H(Y) − H(Y | X)`. -/
theorem mutualInfo_eq_sub_condEntropy_right (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfo μ X Y = (μ.law Y).entropy - condEntropy μ Y X := by
  rw [mutualInfo_comm, mutualInfo_eq]

/-- **Nonnegativity.** `0 ≤ I(X; Y)`, since conditioning reduces entropy. -/
theorem mutualInfo_nonneg (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) : 0 ≤ mutualInfo μ X Y := by
  rw [mutualInfo_eq]
  linarith [condEntropy_le_entropy μ X Y]

/-- `I(X; Y) ≤ H(X)`. -/
theorem mutualInfo_le_entropy_left (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfo μ X Y ≤ (μ.law X).entropy := by
  rw [mutualInfo_eq]
  linarith [condEntropy_nonneg μ X Y]

/-- `I(X; Y) ≤ H(Y)`. -/
theorem mutualInfo_le_entropy_right (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfo μ X Y ≤ (μ.law Y).entropy := by
  rw [mutualInfo_eq_sub_condEntropy_right]
  linarith [condEntropy_nonneg μ Y X]

/-- `I(X; X) = H(X)`. -/
theorem mutualInfo_self (μ : FinDist Ω) (X : Ω → α) : mutualInfo μ X X = (μ.law X).entropy := by
  rw [mutualInfo_eq, condEntropy_self, sub_zero]

/-- **Data processing.** Processing `Y` cannot increase its information about `X`:
`I(X; f ∘ Y) ≤ I(X; Y)`. -/
theorem mutualInfo_comp_le (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (f : β → γ) :
    mutualInfo μ X (f ∘ Y) ≤ mutualInfo μ X Y := by
  rw [mutualInfo_eq, mutualInfo_eq]
  linarith [condEntropy_le_condEntropy_comp μ X Y f]

/-! ### Conditional mutual information -/

/-- **Nonnegativity.** `0 ≤ I(X; Y | Z)`, since `H(X | (Y, Z)) ≤ H(X | Z)`. -/
theorem condMutualInfo_nonneg (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    0 ≤ condMutualInfo μ X Y Z := by
  rw [condMutualInfo_eq]
  linarith [condEntropy_pair_le μ X Y Z]

/-- `I(X; Y | Z) = H(X, Z) + H(Y, Z) − H(X, Y, Z) − H(Z)`. -/
theorem condMutualInfo_eq_entropy_form (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo μ X Y Z = (μ.law fun ω => (X ω, Z ω)).entropy +
      (μ.law fun ω => (Y ω, Z ω)).entropy - (μ.law fun ω => (X ω, (Y ω, Z ω))).entropy -
        (μ.law Z).entropy := by
  rw [condMutualInfo_eq, condEntropy_eq_sub, condEntropy_eq_sub]
  ring

/-- **Symmetry.** `I(X; Y | Z) = I(Y; X | Z)`. -/
theorem condMutualInfo_comm (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo μ X Y Z = condMutualInfo μ Y X Z := by
  rw [condMutualInfo_eq_entropy_form, condMutualInfo_eq_entropy_form,
    entropy_law_eq_of_comp μ (V₁ := fun ω => (X ω, (Y ω, Z ω)))
      (V₂ := fun ω => (Y ω, (X ω, Z ω))) (fun p => (p.2.1, (p.1, p.2.2)))
      (fun p => (p.2.1, (p.1, p.2.2))) (fun _ => rfl) (fun _ => rfl)]
  ring

/-- `I(X; Y | Z) = H(Y | Z) − H(Y | (X, Z))`. -/
theorem condMutualInfo_eq_sub_condEntropy_left (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) :
    condMutualInfo μ X Y Z = condEntropy μ Y Z - condEntropy μ Y (fun ω => (X ω, Z ω)) := by
  rw [condMutualInfo_comm, condMutualInfo_eq]

/-- `I(X; Y | Z) ≤ H(Y | Z)`. -/
theorem condMutualInfo_le_condEntropy (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo μ X Y Z ≤ condEntropy μ Y Z := by
  rw [condMutualInfo_eq_sub_condEntropy_left]
  linarith [condEntropy_nonneg μ Y (fun ω => (X ω, Z ω))]

/-- **Chain rule.** `I(X; (Y, W) | Z) = I(X; W | Z) + I(X; Y | (W, Z))`. -/
theorem condMutualInfo_pair (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (W : Ω → δ) (Z : Ω → γ) :
    condMutualInfo μ X (fun ω => (Y ω, W ω)) Z =
      condMutualInfo μ X W Z + condMutualInfo μ X Y (fun ω => (W ω, Z ω)) := by
  rw [condMutualInfo_eq, condMutualInfo_eq, condMutualInfo_eq,
    condEntropy_eq_of_comp_right μ X (Y₁ := fun ω => ((Y ω, W ω), Z ω))
      (Y₂ := fun ω => (Y ω, (W ω, Z ω))) (fun p => ((p.1, p.2.1), p.2.2))
      (fun p => (p.1.1, (p.1.2, p.2))) (fun _ => rfl) (fun _ => rfl)]
  ring

/-- Replacing the first variable by an equivalent one (each a function of the other) does not
change conditional mutual information. -/
theorem condMutualInfo_congr_left (μ : FinDist Ω) {X₁ : Ω → α} {X₂ : Ω → δ} (Y : Ω → β)
    (Z : Ω → γ) (F : δ → α) (G : α → δ) (h₁ : ∀ ω, X₁ ω = F (X₂ ω))
    (h₂ : ∀ ω, X₂ ω = G (X₁ ω)) : condMutualInfo μ X₁ Y Z = condMutualInfo μ X₂ Y Z := by
  rw [condMutualInfo_eq, condMutualInfo_eq, condEntropy_eq_of_comp_left μ Z F G h₁ h₂,
    condEntropy_eq_of_comp_left μ (fun ω => (Y ω, Z ω)) F G h₁ h₂]

/-- Replacing the second variable by an equivalent one does not change conditional mutual
information. -/
theorem condMutualInfo_congr_mid (μ : FinDist Ω) (X : Ω → α) {Y₁ : Ω → β} {Y₂ : Ω → δ}
    (Z : Ω → γ) (F : δ → β) (G : β → δ) (h₁ : ∀ ω, Y₁ ω = F (Y₂ ω))
    (h₂ : ∀ ω, Y₂ ω = G (Y₁ ω)) : condMutualInfo μ X Y₁ Z = condMutualInfo μ X Y₂ Z := by
  rw [condMutualInfo_eq, condMutualInfo_eq,
    condEntropy_eq_of_comp_right μ X (Y₁ := fun ω => (Y₁ ω, Z ω)) (Y₂ := fun ω => (Y₂ ω, Z ω))
      (Prod.map F id) (Prod.map G id) (fun ω => Prod.ext (h₁ ω) rfl)
      (fun ω => Prod.ext (h₂ ω) rfl)]

/-- Replacing the conditioning variable by an equivalent one does not change conditional mutual
information. -/
theorem condMutualInfo_congr_right (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) {Z₁ : Ω → γ}
    {Z₂ : Ω → δ} (F : δ → γ) (G : γ → δ) (h₁ : ∀ ω, Z₁ ω = F (Z₂ ω))
    (h₂ : ∀ ω, Z₂ ω = G (Z₁ ω)) : condMutualInfo μ X Y Z₁ = condMutualInfo μ X Y Z₂ := by
  rw [condMutualInfo_eq, condMutualInfo_eq, condEntropy_eq_of_comp_right μ X F G h₁ h₂,
    condEntropy_eq_of_comp_right μ X (Y₁ := fun ω => (Y ω, Z₁ ω)) (Y₂ := fun ω => (Y ω, Z₂ ω))
      (Prod.map id F) (Prod.map id G) (fun ω => Prod.ext rfl (h₁ ω))
      (fun ω => Prod.ext rfl (h₂ ω))]

/-- A constant second variable carries no information: `I(X; c | Z) = 0`. -/
theorem condMutualInfo_const_mid (μ : FinDist Ω) (X : Ω → α) (c : β) (Z : Ω → γ) :
    condMutualInfo μ X (fun _ => c) Z = 0 := by
  rw [condMutualInfo_eq, condEntropy_eq_of_comp_right μ X (Y₁ := Z)
    (Y₂ := fun ω => (c, Z ω)) Prod.snd (fun z => (c, z)) (fun _ => rfl) (fun _ => rfl), sub_self]

/-- A constant conditioning variable gives the unconditional quantity:
`I(X; Y | c) = I(X; Y)`. -/
theorem condMutualInfo_const_right (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (c : γ) :
    condMutualInfo μ X Y (fun _ => c) = mutualInfo μ X Y := by
  rw [condMutualInfo_eq, mutualInfo_eq, condEntropy_const,
    condEntropy_eq_of_comp_right μ X (Y₁ := fun ω => (Y ω, c)) (Y₂ := Y) (fun y => (y, c))
      Prod.fst (fun _ => rfl) (fun _ => rfl)]

/-- **Average form.** `I(X; Y | Z) = ∑_{z : P(Z = z) > 0} P(Z = z) · I_{μ | Z = z}(X; Y)`. Only
values of positive probability appear, so no conditioning is on a null event. -/
theorem condMutualInfo_eq_sum_cond (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo μ X Y Z =
      ∑ z ∈ (Finset.univ.filter fun z => 0 < (μ.law Z).prob z).attach,
        (μ.law Z).prob z.1 *
          mutualInfo (μ.cond {ω | Z ω = z.1} (eventMass_fiber_pos (Finset.mem_filter.1 z.2).2))
            X Y := by
  rw [condMutualInfo_eq, condEntropy_eq_sum_cond μ X Z, condEntropy_pair_eq_sum_cond μ X Y Z,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by rw [mutualInfo_eq, mul_sub]

/-- `condMutualInfo_eq_sum_cond` as a sum over all values, with a `dite` that is `0` on values
of probability `0`. -/
theorem condMutualInfo_eq_sum_dite (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfo μ X Y Z =
      ∑ z, if h : 0 < (μ.law Z).prob z then
        (μ.law Z).prob z * mutualInfo (μ.cond {ω | Z ω = z} (eventMass_fiber_pos h)) X Y
      else 0 :=
  (condMutualInfo_eq_sum_cond μ X Y Z).trans (sum_attach_filter_eq_sum_dite _ fun z h =>
    (μ.law Z).prob z * mutualInfo (μ.cond {ω | Z ω = z} (eventMass_fiber_pos h)) X Y)

/-! ### Independence -/

/-- If the law of `(X, Y)` is pointwise the product of the laws of `X` and `Y`, it is the
product distribution. -/
theorem law_pair_eq_prod_of_indep (μ : FinDist Ω) {X : Ω → α} {Y : Ω → β}
    (h : ∀ x y, (μ.law fun ω => (X ω, Y ω)).prob (x, y) = (μ.law X).prob x * (μ.law Y).prob y) :
    (μ.law fun ω => (X ω, Y ω)) = (μ.law X).prod (μ.law Y) :=
  ext (funext fun p => h p.1 p.2)

/-- **Independence.** If the law of `(X, Y)` is the product of the laws of `X` and `Y`, then
`I(X; Y) = 0`. -/
theorem mutualInfo_eq_zero_of_indep (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ x y, (μ.law fun ω => (X ω, Y ω)).prob (x, y) = (μ.law X).prob x * (μ.law Y).prob y) :
    mutualInfo μ X Y = 0 := by
  rw [mutualInfo_eq_entropy_add_sub, law_pair_eq_prod_of_indep μ h, entropy_prod]
  ring

/-- **Conditional independence.** If, for every value `z` with `P(Z = z) > 0`, the law of
`(X, Y)` given `Z = z` is the product of the laws of `X` and of `Y` given `Z = z`, then
`I(X; Y | Z) = 0`. -/
theorem condMutualInfo_eq_zero_of_indep (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (h : ∀ z (hz : 0 < (μ.law Z).prob z) x y,
      ((μ.cond {ω | Z ω = z} (eventMass_fiber_pos hz)).law fun ω => (X ω, Y ω)).prob (x, y) =
        ((μ.cond {ω | Z ω = z} (eventMass_fiber_pos hz)).law X).prob x *
          ((μ.cond {ω | Z ω = z} (eventMass_fiber_pos hz)).law Y).prob y) :
    condMutualInfo μ X Y Z = 0 := by
  rw [condMutualInfo_eq_sum_cond]
  exact Finset.sum_eq_zero fun z _ => by
    rw [mutualInfo_eq_zero_of_indep _ X Y (h z.1 (Finset.mem_filter.1 z.2).2), mul_zero]

/-! ### Entropy bounds -/

/-- **Conditional subadditivity.** `H(X | M) ≤ ∑ᵢ H(Xᵢ | M)` for a finite tuple `X`. -/
theorem condEntropy_pi_le {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : FinDist Ω) (X : Ω → ι → α)
    (M : Ω → β) : condEntropy μ X M ≤ ∑ i, condEntropy μ (fun ω => X ω i) M := by
  simp only [condEntropy_eq_sum_cond μ _ M]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (entropy_law_pi_le _ X) ((μ.law M).nonneg _)

/-- **Binary Fano inequality.** If `g ∘ Y` guesses the bit `X` with error probability `p`, then
`H(X | Y) ≤ h(p)`, where `h` is the binary entropy in bits. There is no hypothesis on `p`. -/
theorem condEntropy_le_binEntropyBits (μ : FinDist Ω) (X : Ω → Bool) (Y : Ω → β)
    (g : β → Bool) : condEntropy μ X Y ≤ binEntropyBits (μ.eventMass {ω | g (Y ω) ≠ X ω}) := by
  set G : Ω → Bool := g ∘ Y with hG
  set E : Ω → Bool := fun ω => xor (X ω) (G ω) with hE
  have h1 : condEntropy μ X Y ≤ condEntropy μ X G := condEntropy_le_condEntropy_comp μ X Y g
  -- `(X, G)` and `(E, G)` determine each other.
  have h2 : condEntropy μ X G = condEntropy μ E G := by
    rw [condEntropy_eq_sub, condEntropy_eq_sub,
      entropy_law_eq_of_comp μ (V₁ := fun ω => (X ω, G ω)) (V₂ := fun ω => (E ω, G ω))
        (fun p => (xor p.1 p.2, p.2)) (fun p => (xor p.1 p.2, p.2)) (fun ω => by simp [hE])
        (fun ω => by simp [hE])]
  have h3 : condEntropy μ E G ≤ (μ.law E).entropy := condEntropy_le_entropy μ E G
  have h4 : (μ.law E).prob true = μ.eventMass {ω | g (Y ω) ≠ X ω} := by
    rw [← eventMass_fiber]
    congr 1
    ext ω
    change xor (X ω) (g (Y ω)) = true ↔ g (Y ω) ≠ X ω
    cases X ω <;> cases g (Y ω) <;> simp
  rw [entropy_bool, h4] at h3
  linarith

/-! ### The chain rule over coordinates -/

/-- If `I(X; W | Z) = 0`, conditioning additionally on `W` cannot decrease the information
`X` has about `Y`: `I(X; Y | Z) ≤ I(X; Y | (W, Z))`. -/
theorem condMutualInfo_le_of_condMutualInfo_eq_zero (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β)
    (W : Ω → δ) (Z : Ω → γ) (h : condMutualInfo μ X W Z = 0) :
    condMutualInfo μ X Y Z ≤ condMutualInfo μ X Y (fun ω => (W ω, Z ω)) := by
  have h1 := condMutualInfo_pair μ X Y W Z
  have h2 := condMutualInfo_pair μ X W Y Z
  have h3 : condMutualInfo μ X (fun ω => (Y ω, W ω)) Z =
      condMutualInfo μ X (fun ω => (W ω, Y ω)) Z :=
    condMutualInfo_congr_mid μ X Z Prod.swap Prod.swap (fun _ => rfl) (fun _ => rfl)
  have h4 := condMutualInfo_nonneg μ X W (fun ω => (Y ω, Z ω))
  linarith

/-- **Chain rule over coordinates.** For a tuple `X = (X₀, …, X_{n-1})`,
`I(T; X | D) = ∑ᵢ I(T; Xᵢ | (X_{<i}, D))`, where `X_{<i}` is the restriction of `X` to the
coordinates `j < i`. -/
theorem condMutualInfo_pi_eq_sum (μ : FinDist Ω) (T : Ω → β) {n : ℕ} (X : Ω → Fin n → α)
    (D : Ω → γ) :
    condMutualInfo μ T X D = ∑ i : Fin n, condMutualInfo μ T (fun ω => X ω i)
      (fun ω => ((fun j : {j : Fin n // j.val < i.val} => X ω j.1), D ω)) := by
  have key : ∀ k (hk : k ≤ n),
      condMutualInfo μ T (fun ω (j : {j : Fin n // j.val < k}) => X ω j.1) D =
        ∑ i : Fin k, condMutualInfo μ T (fun ω => X ω (Fin.castLE hk i))
          (fun ω => ((fun j : {j : Fin n // j.val < i.val} => X ω j.1), D ω)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [Finset.univ_eq_empty, Finset.sum_empty,
        condMutualInfo_congr_mid μ T D (Y₂ := fun _ => ())
          (fun _ j => absurd j.2 (Nat.not_lt_zero _)) (fun _ => ())
          (fun _ => funext fun j => absurd j.2 (Nat.not_lt_zero _)) (fun _ => rfl),
        condMutualInfo_const_mid]
    | succ k ih =>
      intro hk
      have hk' : k < n := hk
      rw [Fin.sum_univ_castSucc]
      refine Eq.trans ?_ (congrArg (· + condMutualInfo μ T (fun ω => X ω ⟨k, hk'⟩)
        (fun ω => ((fun j : {j : Fin n // j.val < k} => X ω j.1), D ω))) (ih hk'.le))
      rw [condMutualInfo_congr_mid μ T D (Y₂ := fun ω => (X ω ⟨k, hk'⟩,
            fun j : {j : Fin n // j.val < k} => X ω j.1))
          (fun p j => if h : j.1.val < k then p.2 ⟨j.1, h⟩ else p.1)
          (fun q => (q ⟨⟨k, hk'⟩, Nat.lt_succ_self k⟩, fun j => q ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
          (fun ω => funext fun j => ?_) (fun _ => rfl),
        condMutualInfo_pair]
      dsimp only
      split_ifs with h
      · rfl
      · congr 1
        ext
        have := j.2
        simp only at this ⊢
        omega
  rw [condMutualInfo_congr_mid μ T D (Y₂ := fun ω (j : {j : Fin n // j.val < n}) => X ω j.1)
    (fun q j => q ⟨j, j.isLt⟩) (fun x j => x j.1) (fun _ => rfl) (fun _ => rfl), key n le_rfl]
  rfl

/-- **Superadditivity, general form.** If each coordinate `Xᵢ` is conditionally independent of
the earlier coordinates given `D`, in the sense `I(Xᵢ; X_{<i} | D) = 0`, then
`∑ᵢ I(Xᵢ; T | D) ≤ I(X; T | D)`. -/
theorem sum_condMutualInfo_le_of_indep (μ : FinDist Ω) {n : ℕ} (X : Ω → Fin n → α)
    (T : Ω → β) (D : Ω → γ)
    (h : ∀ i : Fin n, condMutualInfo μ (fun ω => X ω i)
      (fun ω (j : {j : Fin n // j.val < i.val}) => X ω j.1) D = 0) :
    ∑ i, condMutualInfo μ (fun ω => X ω i) T D ≤ condMutualInfo μ X T D := by
  rw [condMutualInfo_comm μ X T D, condMutualInfo_pi_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [condMutualInfo_comm μ T]
  exact condMutualInfo_le_of_condMutualInfo_eq_zero μ _ T _ D (h i)

/-! ### Independent blocks -/

/-- The law of a random variable with a two-sided inverse `V` gives `a` the probability of the
outcome `V a`. -/
theorem law_prob_eq_of_inverse (μ : FinDist Ω) {W : Ω → α} (V : α → Ω)
    (h₁ : ∀ ω, V (W ω) = ω) (h₂ : ∀ a, W (V a) = a) (a : α) :
    (μ.law W).prob a = μ.prob (V a) := by
  rw [law_prob, Fintype.sum_eq_single (V a) fun ω hω =>
    ite_eq_right fun h => hω (by rw [← h, h₁]), ite_eq_left (h₂ a)]

/-- Under a product distribution, functions of the two coordinates have the product law. -/
theorem law_prod_map_eq_prod {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂] (p : FinDist U₁)
    (q : FinDist U₂) (φ : U₁ → α) (ψ : U₂ → δ) :
    (p.prod q).law (Prod.map φ ψ) = (p.law φ).prod (q.law ψ) :=
  ext (funext fun x => by
    rw [law_prob, prod_prob, law_prob, law_prob, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [ite_zero_mul_ite_zero, prod_prob]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl)

/-- If `W = (W₁, W₂)` has a product law `p ⊗ q`, then `H(φ(W₁), ψ(W₂)) = H(φ_* p) + H(ψ_* q)`. -/
theorem entropy_law_pair_of_law_eq_prod {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    [DecidableEq U₁] [DecidableEq U₂] (μ : FinDist Ω) (W : Ω → U₁ × U₂) {p : FinDist U₁}
    {q : FinDist U₂} (hW : μ.law W = p.prod q) (φ : U₁ → α) (ψ : U₂ → δ) :
    (μ.law fun ω => (φ (W ω).1, ψ (W ω).2)).entropy = (p.law φ).entropy + (q.law ψ).entropy := by
  have h : (μ.law fun ω => (φ (W ω).1, ψ (W ω).2)) = (p.law φ).prod (q.law ψ) :=
    (law_comp_eq_law_law μ W (Prod.map φ ψ)).trans (by rw [hW, law_prod_map_eq_prod])
  rw [h, entropy_prod]

/-- **Independent blocks.** If `W = (W₁, W₂)` has a product law, then
`I(a(W₁); b(W₂) | (c(W₁), e(W₂))) = 0`. -/
theorem condMutualInfo_eq_zero_of_law_eq_prod {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    [DecidableEq U₁] [DecidableEq U₂] (μ : FinDist Ω) (W : Ω → U₁ × U₂) {p : FinDist U₁}
    {q : FinDist U₂} (hW : μ.law W = p.prod q) (a : U₁ → α) (b : U₂ → β) (c : U₁ → γ)
    (e : U₂ → δ) :
    condMutualInfo μ (fun ω => a (W ω).1) (fun ω => b (W ω).2)
      (fun ω => (c (W ω).1, e (W ω).2)) = 0 := by
  have hZ := entropy_law_pair_of_law_eq_prod μ W hW c e
  have hXZ : (μ.law fun ω => (a (W ω).1, (c (W ω).1, e (W ω).2))).entropy =
      (p.law fun u => (a u, c u)).entropy + (q.law e).entropy := by
    rw [← entropy_law_pair_of_law_eq_prod μ W hW (fun u => (a u, c u)) e]
    exact entropy_law_eq_of_comp μ (fun y => (y.1.1, (y.1.2, y.2)))
      (fun x => ((x.1, x.2.1), x.2.2)) (fun _ => rfl) (fun _ => rfl)
  have hYZ : (μ.law fun ω => (b (W ω).2, (c (W ω).1, e (W ω).2))).entropy =
      (p.law c).entropy + (q.law fun v => (b v, e v)).entropy := by
    rw [← entropy_law_pair_of_law_eq_prod μ W hW c (fun v => (b v, e v))]
    exact entropy_law_eq_of_comp μ (fun y => (y.2.1, (y.1, y.2.2)))
      (fun x => (x.2.1, (x.1, x.2.2))) (fun _ => rfl) (fun _ => rfl)
  have hXYZ : (μ.law fun ω => (a (W ω).1, (b (W ω).2, (c (W ω).1, e (W ω).2)))).entropy =
      (p.law fun u => (a u, c u)).entropy + (q.law fun v => (b v, e v)).entropy := by
    rw [← entropy_law_pair_of_law_eq_prod μ W hW (fun u => (a u, c u)) (fun v => (b v, e v))]
    exact entropy_law_eq_of_comp μ (fun y => (y.1.1, (y.2.1, (y.1.2, y.2.2))))
      (fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2))) (fun _ => rfl) (fun _ => rfl)
  rw [condMutualInfo_eq_entropy_form, hXZ, hYZ, hXYZ, hZ]
  ring

/-! ### Superadditivity over independent coordinates -/

/-- **Superadditivity of information over independent coordinates.** Let
`ω = (s, x) ∼ ν ⊗ κⁿ`, `D = (f(xⱼ))ⱼ`, `Z = (g(xⱼ))ⱼ`, and let `T` be any random variable.
Then `∑ᵢ I(Zᵢ; T | D) ≤ I(Z; T | D)`. Given `D`, the coordinates `Zᵢ` are independent, so the
chain rule over the coordinates applies (`sum_condMutualInfo_le_of_indep`). -/
theorem condMutualInfo_pi_ge_sum {S A D G τ : Type*} [Fintype S] [Fintype A] [Fintype D]
    [Fintype G] [Fintype τ] [DecidableEq D] [DecidableEq G] [DecidableEq τ] (ν : FinDist S)
    (κ : FinDist A) (n : ℕ) (f : A → D) (g : A → G) (T : S × (Fin n → A) → τ) :
    ∑ i, condMutualInfo (ν.prod (κ.pi n)) (fun ω => g (ω.2 i)) T (fun ω j => f (ω.2 j)) ≤
      condMutualInfo (ν.prod (κ.pi n)) (fun ω j => g (ω.2 j)) T (fun ω j => f (ω.2 j)) := by
  classical
  refine sum_condMutualInfo_le_of_indep (ν.prod (κ.pi n)) (fun ω j => g (ω.2 j)) T
    (fun ω j => f (ω.2 j)) fun i => ?_
  -- Split `ω` into coordinate `i` and the rest.
  let W : S × (Fin n → A) → A × (S × ({j : Fin n // j ≠ i} → A)) :=
    fun ω => (ω.2 i, (ω.1, fun j => ω.2 j.1))
  let V : A × (S × ({j : Fin n // j ≠ i} → A)) → S × (Fin n → A) :=
    fun w => (w.2.1, fun j => if h : j = i then w.1 else w.2.2 ⟨j, h⟩)
  have hVi : ∀ w, (V w).2 i = w.1 := fun w => dite_eq_left rfl
  have hVj : ∀ w (j : {j : Fin n // j ≠ i}), (V w).2 j.1 = w.2.2 j := fun w j => dite_eq_right j.2
  have hVW : ∀ ω, V (W ω) = ω := fun ω => Prod.ext rfl (funext fun j => by
    by_cases h : j = i
    · subst h
      exact hVi (W ω)
    · exact hVj (W ω) ⟨j, h⟩)
  have hWV : ∀ w, W (V w) = w := fun w =>
    Prod.ext (hVi w) (Prod.ext rfl (funext fun j => hVj w j))
  -- The two parts are independent.
  have hprob : ∀ a r, ((ν.prod (κ.pi n)).law W).prob (a, r) =
      κ.prob a * (ν.prob r.1 * ∏ j : {j : Fin n // j ≠ i}, κ.prob (r.2 j)) := by
    intro a r
    rw [law_prob_eq_of_inverse _ V hVW hWV, prod_prob, pi_prob,
      Fintype.prod_eq_mul_prod_subtype_ne _ i, hVi]
    simp only [hVj]
    ring
  have hsnd : ∀ r, ((ν.prod (κ.pi n)).law fun ω => (W ω).2).prob r =
      ν.prob r.1 * ∏ j : {j : Fin n // j ≠ i}, κ.prob (r.2 j) := by
    intro r
    rw [law_snd _ (fun ω => (W ω).1) (fun ω => (W ω).2) r]
    exact (Finset.sum_congr rfl fun a _ => hprob a r).trans
      (by rw [← Finset.sum_mul, κ.sum_eq_one, one_mul])
  have hW : (ν.prod (κ.pi n)).law W = κ.prod ((ν.prod (κ.pi n)).law fun ω => (W ω).2) :=
    ext (funext fun w => by
      obtain ⟨a, r⟩ := w
      rw [prod_prob, hsnd, hprob])
  rw [← condMutualInfo_eq_zero_of_law_eq_prod _ W hW g
    (fun r (j : {j : Fin n // j.val < i.val}) =>
      g (r.2 ⟨j.1, fun h => (ne_of_lt j.2) (congrArg Fin.val h)⟩)) f
    (fun r (j : {j : Fin n // j ≠ i}) => f (r.2 j))]
  refine condMutualInfo_congr_right _ _ _ (fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩)
    (fun d => (d i, fun j => d j.1)) (fun ω => funext fun j => ?_) (fun _ => rfl)
  by_cases h : j = i
  · subst h
    rw [dite_eq_left rfl]
  · rw [dite_eq_right h]

end FinDist

end CommunicationComplexity
