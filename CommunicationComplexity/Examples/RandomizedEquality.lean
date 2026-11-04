import CommunicationComplexity.Examples.Equality
import CommunicationComplexity.Randomized.Basic
import CommunicationComplexity.Probability.Uniform
import Mathlib.Data.ZMod.Defs

/-!
# Randomized equality: random parity tests

The public seed is `t` random strings `s₀, …, s_{t-1} ∈ {0,1}^m`. Alice sends the `t` parities
`⟨x, s_j⟩ mod 2`, and Bob announces whether they all match his own. The cost is `t + 1` bits.

* On equal inputs every seed answers correctly.
* On unequal inputs a single test passes for exactly half of all strings
  (`two_mul_card_dot_eq`). Flipping one coordinate where `x` and `y` differ swaps the two halves.
  So all `t` independent tests pass with probability exactly `(1/2)^t`.

`equality_hasOneSidedPublicCoin` records this. For example, `t = 2` gives error `1/4` with three
bits, while `equality_le_detComplexity` shows that every deterministic protocol needs at least
`m` bits. Public random bits are free here, whereas certificate bits are charged in the
nondeterministic models.
-/

namespace CommunicationComplexity.Examples

open CommunicationComplexity Protocol

variable {m : ℕ}

/-- One term of the inner product mod 2. -/
def dotTerm (x : Fin m → Bool) (j : Fin m) (c : Bool) : ZMod 2 :=
  if (x j && c) = true then 1 else 0

/-- The inner product of two bit strings, mod 2. -/
def dot (x r : Fin m → Bool) : ZMod 2 :=
  ∑ j, dotTerm x j (r j)

/-- Flipping the coordinate `r i` where `x i ≠ y i` toggles whether `⟨x, r⟩ = ⟨y, r⟩`. -/
theorem dot_flip_key : ∀ (xi yi ri : Bool) (a b : ZMod 2), xi ≠ yi →
    (((if (xi && !ri) = true then (1 : ZMod 2) else 0) + a =
        (if (yi && !ri) = true then 1 else 0) + b) ↔
      ¬ ((if (xi && ri) = true then (1 : ZMod 2) else 0) + a =
        (if (yi && ri) = true then 1 else 0) + b)) := by
  decide

/-- **Half of all strings pass one test.** For `x ≠ y`,
`2 · |{r : ⟨x, r⟩ = ⟨y, r⟩}| = 2^m`. -/
theorem two_mul_card_dot_eq {x y : Fin m → Bool} (hxy : x ≠ y) :
    2 * (Finset.univ.filter fun r : Fin m → Bool => dot x r = dot y r).card = 2 ^ m := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  let τ : (Fin m → Bool) → (Fin m → Bool) := fun r => Function.update r i (!r i)
  have hτ : ∀ r, τ (τ r) = r := fun r => by
    funext j
    by_cases hj : j = i
    · subst hj
      simp [τ]
    · simp [τ, Function.update_of_ne hj]
  have hsplit : ∀ z r, dot z r =
      dotTerm z i (r i) + ∑ j ∈ Finset.univ.erase i, dotTerm z j (r j) := fun z r =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hrest : ∀ z r, ∑ j ∈ Finset.univ.erase i, dotTerm z j (τ r j) =
      ∑ j ∈ Finset.univ.erase i, dotTerm z j (r j) := fun z r =>
    Finset.sum_congr rfl fun j hj => by
      simp only [τ, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hflip : ∀ r, (dot x (τ r) = dot y (τ r)) ↔ ¬ (dot x r = dot y r) := by
    intro r
    rw [hsplit x (τ r), hsplit y (τ r), hrest x r, hrest y r, hsplit x r, hsplit y r]
    have hτi : τ r i = !r i := by simp [τ]
    rw [hτi]
    exact dot_flip_key (x i) (y i) (r i) _ _ hi
  have hcompl : (Finset.univ.filter fun r : Fin m → Bool => ¬ (dot x r = dot y r)).card =
      (Finset.univ.filter fun r : Fin m → Bool => dot x r = dot y r).card := by
    refine Finset.card_nbij' τ τ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
      exact (hflip r).2 hr
    · intro r hr
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
      exact fun h => (hflip r).1 h hr
    · intro r _
      exact hτ r
    · intro r _
      exact hτ r
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → Bool)))
    (p := fun r => dot x r = dot y r)
  rw [hcompl, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
  omega

theorem zmod_two_eq_one_iff_iff : ∀ a b : ZMod 2, ((a = 1 ↔ b = 1) ↔ a = b) := by
  decide

/-- The parity-test protocol for a fixed seed `s`. -/
def parityProtocol (t : ℕ) (s : Fin t → Fin m → Bool) :
    Protocol (Fin m → Bool) (Fin m → Bool) Bool :=
  aliceSends t (fun x j => decide (dot x (s j) = 1)) fun w =>
    bob (fun y => decide (∀ j, w j = decide (dot y (s j) = 1))) fun β => output β

theorem run_parityProtocol (t : ℕ) (s : Fin t → Fin m → Bool) (x y : Fin m → Bool) :
    (parityProtocol t s).run x y = decide (∀ j, dot x (s j) = dot y (s j)) := by
  simp only [parityProtocol, run_aliceSends, run]
  congr 1
  apply propext
  refine forall_congr' fun j => ?_
  rw [decide_eq_decide, zmod_two_eq_one_iff_iff]

theorem depth_parityProtocol (t : ℕ) (s : Fin t → Fin m → Bool) :
    (parityProtocol t s).depth ≤ t + 1 :=
  depth_aliceSends_le t _ _ fun w => by simp [depth]

/-- **Randomized equality.** Equality on `m`-bit strings has a public-coin protocol of cost
`t + 1` that is always right on equal inputs and errs with probability `≤ (1/2)^t` on unequal
inputs. -/
theorem equality_hasOneSidedPublicCoin (m t : ℕ) :
    HasOneSidedPublicCoinProtocol (equality m) false ((1 / 2) ^ t) (t + 1) := by
  classical
  let Seed := Fin t → Fin m → Bool
  let e : Seed ≃ Fin (Fintype.card Seed) := Fintype.equivFin Seed
  have : Nonempty (Fin (Fintype.card Seed)) := ⟨e (fun _ _ => false)⟩
  refine ⟨Fintype.card Seed, FinDist.unif _, fun r => parityProtocol t (e.symm r),
    fun r _ => depth_parityProtocol t _, fun x y _ hxy r _ => ?_, fun x y _ hxy => ?_⟩
  · -- Equal inputs: every seed accepts.
    have hxy' : x = y := by simpa using hxy
    subst hxy'
    simp [run_parityProtocol]
  · -- Unequal inputs: the error is the fraction of seeds passing all `t` tests.
    have hne : x ≠ y := by simpa using hxy
    set S := Finset.univ.filter fun r : Fin m → Bool => dot x r = dot y r with hS
    have hS2 := two_mul_card_dot_eq hne
    have hwrong : ∀ s : Seed, wrong (equality m) ((parityProtocol t s).run x y) x y =
        if (∀ j, s j ∈ S) then 1 else 0 := by
      intro s
      have key : (∀ j, s j ∈ S) ↔ ∀ j, dot x (s j) = dot y (s j) := by simp [hS]
      by_cases h : ∀ j, dot x (s j) = dot y (s j)
      · simp [wrong, run_parityProtocol, hne, h, key.2 h]
      · have h' : ¬ ∀ j, s j ∈ S := fun h'' => h (key.1 h'')
        simp only [wrong, run_parityProtocol, equality_value, ite_eq_right h', decide_eq_decide]
        simp [h, hne]
    have hcount : (Finset.univ.filter fun s : Seed => ∀ j, s j ∈ S).card = S.card ^ t := by
      have : (Finset.univ.filter fun s : Seed => ∀ j, s j ∈ S) = Fintype.piFinset fun _ => S := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fintype.mem_piFinset.symm
      rw [this, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcardSeed : Fintype.card Seed = (2 ^ m) ^ t := by
      simp [Seed]
    have herr : errProb (equality m) (FinDist.unif _) (fun r => parityProtocol t (e.symm r)) x y =
        (S.card : ℝ) ^ t / ((2 : ℝ) ^ m) ^ t := by
      unfold errProb
      simp only [FinDist.unif_prob, Fintype.card_fin, ← Finset.mul_sum]
      rw [Equiv.sum_comp e.symm (fun s => wrong (equality m) ((parityProtocol t s).run x y) x y)]
      simp only [hwrong, Finset.sum_boole, hcount, hcardSeed]
      push_cast
      field_simp
    rw [herr, ← div_pow]
    have hhalf : (S.card : ℝ) / (2 : ℝ) ^ m = 1 / 2 := by
      have : (2 : ℝ) * S.card = 2 ^ m := by exact_mod_cast hS2
      field_simp
      linarith
    rw [hhalf]

/-- Two-sided form: error `≤ (1/2)^t` with `t + 1` bits. -/
theorem equality_hasPublicCoin (m t : ℕ) :
    HasPublicCoinProtocol (equality m) ((1 / 2) ^ t) (t + 1) :=
  (equality_hasOneSidedPublicCoin m t).hasPublicCoin (by positivity)

end CommunicationComplexity.Examples
