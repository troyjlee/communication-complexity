import CommunicationComplexity

/-!
# Sanity checks for mutual information

These examples test `Probability/MutualInformation.lean` on concrete and generic inputs:

* `I(X; X) = H(X)`, so a uniform bit carries one bit of information about itself;
* the two coordinates of a product of uniform bits have mutual information `0`, and given the
  third coordinate of a product of three uniform bits, the first two have conditional mutual
  information `0`;
* a constant conditioning variable gives the unconditional mutual information;
* binary Fano on a concrete distribution: for two uniform bits `(a, b)`, the guess `a && b` for
  `a` errs with probability `1/4`, so `H(a | a && b) ≤ h(1/4) < 1`;
* Fano and conditional subadditivity combine as in the INDEX lower bound:
  `H(X | M) ≤ ∑ᵢ h(P(gᵢ(M) ≠ Xᵢ))`;
* superadditivity, instantiated with the shape of the hard distribution for Disjointness
  (coordinates in `Bool × Bool × Bool`, `D` the first component and `Z` the other two), and
  with a constant `D`, where it becomes `∑ᵢ I(Zᵢ; T) ≤ I(Z; T)`.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity Real

/-! ### Mutual information of a variable with itself -/

example {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] (μ : FinDist Ω) (X : Ω → α) :
    FinDist.mutualInfo μ X X = (μ.law X).entropy :=
  FinDist.mutualInfo_self μ X

/-- A uniform bit carries one bit of information about itself. -/
example : FinDist.mutualInfo (FinDist.unif Bool) id id = 1 := by
  rw [FinDist.mutualInfo_self, FinDist.law_id, FinDist.entropy_unif, Fintype.card_bool,
    Nat.cast_ofNat, logb_self_eq_one one_lt_two]

/-! ### Independence -/

/-- Independent uniform bits carry no information about each other. -/
example : FinDist.mutualInfo ((FinDist.unif Bool).prod (FinDist.unif Bool)) (fun p => p.1)
    (fun p => p.2) = 0 :=
  FinDist.mutualInfo_eq_zero_of_indep _ _ _ fun x y => by
    rw [FinDist.law_prod_pair, FinDist.law_prod_fst, FinDist.law_prod_snd]
    rfl

/-- Given the third of three independent uniform bits, the first two carry no information about
each other. -/
example : FinDist.condMutualInfo ((FinDist.unif Bool).prod
      ((FinDist.unif Bool).prod (FinDist.unif Bool))) (fun p => p.1) (fun p => p.2.1)
      (fun p => ((), p.2.2)) = 0 := by
  set μ := (FinDist.unif Bool).prod ((FinDist.unif Bool).prod (FinDist.unif Bool))
  have hW : μ.law (fun p => (p.1, p.2)) = (FinDist.unif Bool).prod ((FinDist.unif Bool).prod
      (FinDist.unif Bool)) :=
    FinDist.law_prod_pair _ _
  exact FinDist.condMutualInfo_eq_zero_of_law_eq_prod μ (fun p => (p.1, p.2)) hW id
    Prod.fst (fun _ => ()) Prod.snd

/-- Conditioning on a constant changes nothing. -/
example {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (μ : FinDist Ω) (X : Ω → α) (Y : Ω → β) :
    FinDist.condMutualInfo μ X Y (fun _ => ()) = FinDist.mutualInfo μ X Y :=
  FinDist.condMutualInfo_const_right μ X Y ()

/-! ### Fano's inequality -/

/-- For two uniform bits `(a, b)`, the guess `a && b` for `a` is wrong exactly on
`(true, false)`, with probability `1/4`. Fano gives `H(a | a && b) ≤ h(1/4)`. -/
example : FinDist.condEntropy (FinDist.unif (Bool × Bool)) (fun ω => ω.1)
    (fun ω => ω.1 && ω.2) ≤ binEntropyBits (1 / 4) := by
  have h := FinDist.condEntropy_le_binEntropyBits (FinDist.unif (Bool × Bool)) (fun ω => ω.1)
    (fun ω => ω.1 && ω.2) id
  have hmass : (FinDist.unif (Bool × Bool)).eventMass
      {ω | id (ω.1 && ω.2) ≠ ω.1} = 1 / 4 := by
    classical
    rw [FinDist.eventMass_eq_sum_ite]
    simp [FinDist.unif_prob, Fintype.sum_prod_type]
  rwa [hmass] at h

/-- The Fano bound above is nontrivial: `h(1/4) < 1`. -/
example : binEntropyBits (1 / 4) < 1 := by
  have := entropyGap_pos
  rw [entropyGap] at this
  linarith

/-- **Fano and conditional subadditivity, as in the INDEX lower bound.** If `gᵢ(M)` guesses the
bit `Xᵢ`, then `H(X | M) ≤ ∑ᵢ h(P(gᵢ(M) ≠ Xᵢ))`. -/
example {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β] (μ : FinDist Ω) (n : ℕ)
    (X : Ω → Fin n → Bool) (M : Ω → β) (g : Fin n → β → Bool) :
    FinDist.condEntropy μ X M ≤ ∑ i, binEntropyBits (μ.eventMass {ω | g i (M ω) ≠ X ω i}) :=
  (FinDist.condEntropy_pi_le μ X M).trans
    (Finset.sum_le_sum fun i _ => FinDist.condEntropy_le_binEntropyBits μ _ M (g i))

/-! ### Superadditivity -/

/-- Superadditivity with the shape of the hard distribution for Disjointness: each coordinate is
a triple `(dᵢ, xᵢ, yᵢ)`, `D = (dᵢ)ᵢ`, `Z = ((xᵢ, yᵢ))ᵢ`, and `T` is any function of the seed and
the inputs. -/
example (n : ℕ) (κ : FinDist (Bool × Bool × Bool)) (σ : FinDist (Fin 3))
    (T : Fin 3 × (Fin n → Bool × Bool × Bool) → Bool × Fin 5) :
    ∑ i, FinDist.condMutualInfo (σ.prod (κ.pi n)) (fun ω => (ω.2 i).2) T
        (fun ω j => (ω.2 j).1) ≤
      FinDist.condMutualInfo (σ.prod (κ.pi n)) (fun ω j => (ω.2 j).2) T
        (fun ω j => (ω.2 j).1) :=
  FinDist.condMutualInfo_pi_ge_sum σ κ n Prod.fst Prod.snd T

/-- With a constant `D`, superadditivity is unconditional: for independent coordinates `Zᵢ`
and any `T`, `∑ᵢ I(Zᵢ; T) ≤ I(Z; T)`. -/
example (n : ℕ) (κ : FinDist Bool) (T : Unit × (Fin n → Bool) → Fin 4) :
    ∑ i, FinDist.mutualInfo ((FinDist.unif Unit).prod (κ.pi n)) (fun ω => ω.2 i) T ≤
      FinDist.mutualInfo ((FinDist.unif Unit).prod (κ.pi n)) (fun ω j => ω.2 j) T := by
  have h := FinDist.condMutualInfo_pi_ge_sum (FinDist.unif Unit) κ n (fun _ => ()) id T
  simpa only [FinDist.condMutualInfo_const_right, id] using h

end CommunicationComplexityChecks
