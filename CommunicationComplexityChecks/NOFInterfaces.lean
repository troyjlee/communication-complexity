import CommunicationComplexity

/-!
# Sanity checks for the number-on-the-forehead targets

These examples test the definitions and targets of Stage 1 of `NOF_PLAN.md` (`NOF/Basic.lean`,
`ApproxDegree/Basic.lean`, `NOF/Interfaces.lean`):

* a one-player protocol computes a constant: the only player sees nothing;
* blindness and cylinders on small examples; `∅` and `univ` are cylinder intersections when
  there is a player, and with no players every cylinder intersection is everything (regression
  check for `NofPartitionBound`, which says "at most `2^c`" pieces);
* a fair coin is a public-coin protocol of cost `0` and error `1/2`, so the error convention is
  the usual one;
* `gip 2 n`, read as a two-party problem, is inner product mod 2 (`Examples.innerProduct`);
* the two-bit equality protocol for three players;
* `exactN` at `N = 0` and `N = 1`; `select` and `patternOR` on a small pattern tensor;
* the ceiling in `GipUpperBound`;
* a degree-`0` dual witness for `ORf` exists for every `m ≥ 1` and `ε < 1/2`, so `DualWitness` is
  satisfiable;
* the right side of `CubeBound` for the `2 × 2` Hadamard sign matrix is `1/2`, so the bound is not
  trivially satisfied.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.NOF Finset
open scoped BigOperators

/-! ### Protocols and cylinders -/

/-- **One player sees nothing**, so a one-player protocol computes a constant. -/
example {X : Unit → Type} {O : Type} (π : NOFProtocol X O) (x y : ∀ i, X i) :
    π.run x = π.run y := by
  induction π with
  | output o => rfl
  | speak i f hf next ih =>
    have : f x = f y := hf x y fun j hj => absurd (Subsingleton.elim j i) hj
    simp only [NOFProtocol.run_speak, this]
    exact ih _

/-- A function of `x 1` is blind to player `0`. -/
example : Blind (X := fun _ : Fin 2 => Bool) 0 fun x => x 1 :=
  fun x y h => h 1 (by decide)

/-- A function of `x 0` is not blind to player `0`. -/
example : ¬ Blind (X := fun _ : Fin 2 => Bool) 0 fun x => x 0 := by
  intro h
  have := h ![true, false] ![false, false] fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · rfl
  simp at this

/-- `{x | x 1 = true}` is a cylinder in direction `0` but not in direction `1`. -/
example : IsCylinder (X := fun _ : Fin 2 => Bool) 0 {x | x 1 = true} ∧
    ¬ IsCylinder (X := fun _ : Fin 2 => Bool) 1 {x | x 1 = true} := by
  refine ⟨fun x y h => by simp [h 1 (by decide)], fun h => ?_⟩
  have := h ![false, true] ![false, false] fun j hj => by
    fin_cases j
    · rfl
    · exact absurd rfl hj
  simp at this

example {ι : Type} {X : ι → Type} : IsCylIntersection (Set.univ : Set (∀ i, X i)) :=
  ⟨fun _ => Set.univ, fun _ _ _ _ => Iff.rfl, by simp⟩

example {ι : Type} [Nonempty ι] {X : ι → Type} : IsCylIntersection (∅ : Set (∀ i, X i)) :=
  ⟨fun _ => ∅, fun _ _ _ _ => Iff.rfl, (Set.iInter_const _).symm⟩

/-- **No players** (regression check for `NofPartitionBound`): the input space has one point,
and every cylinder intersection is the intersection of an empty family, so it is everything.
Hence `∅` is not a cylinder intersection, and a partition into cylinder intersections has at
most one piece. -/
example (C : Set (Empty → Unit)) (h : IsCylIntersection C) : C = Set.univ := by
  obtain ⟨S, -, rfl⟩ := h
  simp

/-- With no players, the conclusion of `NofPartitionBound` is met with one piece: a constant
problem, cost bound `1`, and `r = 1 ≤ 2^1`. -/
example : ∃ (r : ℕ) (C : Fin r → Set (Empty → Unit)), r ≤ 2 ^ 1 ∧
    (∀ t, IsCylIntersection (C t)) ∧ Pairwise (Function.onFun Disjoint C) ∧
      (⋃ t, C t) = Set.univ ∧
        ∀ t, ∃ b : Bool, ∀ x ∈ C t,
          x ∈ (NOFProblem.total fun _ => true : NOFProblem (fun _ : Empty => Unit)).domain →
            (NOFProblem.total fun _ => true : NOFProblem (fun _ : Empty => Unit)).value x = b :=
  ⟨1, fun _ => Set.univ, by norm_num, fun _ => ⟨fun _ => Set.univ, fun _ _ _ _ => Iff.rfl,
    by simp⟩, fun a b hab => absurd (Subsingleton.elim a b) hab, Set.iUnion_const _,
    fun _ => ⟨true, fun _ _ _ => rfl⟩⟩

/-- **A fair coin**: cost `0` and error `1/2` on every input of every problem. -/
example {ι : Type} {X : ι → Type} (P : NOFProblem X) : HasNOFPublicCoinProtocol P (1 / 2) 0 := by
  classical
  refine ⟨2, FinDist.uniform univ univ_nonempty, fun r => .output (decide (r = 1)),
    fun r _ => le_rfl, fun x _ => ?_⟩
  simp only [nofErrProb, nofWrong, NOFProtocol.run_output, FinDist.uniform, mem_univ,
    card_univ, Fintype.card_fin, Fin.sum_univ_two]
  cases P.value x <;> norm_num

/-! ### The problems -/

/-- **`gip 2 n` is inner product mod 2.** -/
example (n : ℕ) (a b : Fin n → Bool) :
    (gip 2 n).toTwoParty.value a b = (Examples.innerProduct n).value a b := by
  rw [NOFProblem.toTwoParty_value, gip_value]
  simp only [Examples.innerProduct, Problem.total_value, Examples.dot, Examples.dotTerm]
  have hcols : (univ.filter fun j =>
      ∀ i : Fin 2, (piFinTwoEquiv fun _ : Fin 2 => Fin n → Bool).symm (a, b) i j = true) =
      univ.filter fun j => (a j && b j) = true := by
    ext j
    simp [Fin.forall_fin_two]
  rw [hcols]
  refine decide_eq_decide.mpr ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_one_iff_odd]

/-- **Equality for three players in two bits**: player `0` checks `x 1 = x 2`, player `1`
checks `x 0 = x 2`, and the output is the AND. -/
example (n : ℕ) : HasNOFProtocol (nofEq 3 n) 2 := by
  refine ⟨.speak 0 (fun x => decide (x 1 = x 2))
      (fun x y h => by simp only [h 1 (by decide), h 2 (by decide)])
      fun b₀ => .speak 1 (fun x => decide (x 0 = x 2))
        (fun x y h => by simp only [h 0 (by decide), h 2 (by decide)])
        fun b₁ => .output (b₀ && b₁), by simp [NOFProtocol.depth], fun x _ => ?_⟩
  show (decide (x 1 = x 2) && decide (x 0 = x 2)) = decide (∀ i j, x i = x j)
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h₁, h₀⟩ i j
    fin_cases i <;> fin_cases j <;> simp [h₀, h₁]
  · intro h
    exact ⟨h 1 2, h 0 2⟩

example : (exactN 0).value ![0, 0, 0] = true := by decide
example : (exactN 1).value ![0, 0, 1] = true := by decide
example : (exactN 1).value ![1, 1, 0] = false := by decide
example : (exactN 1).value ![0, 0, 0] = false := by decide

/-- A pattern tensor with one pointer player, `m = 2` and `M = 2`: the table is `1` only at row
`0`, column `1`, and the pointers are `(1, 0)`. Entry `0` is the table at `(0, 1)`, which is
`1`; entry `1` is the table at `(1, 0)`, which is `0`. -/
def patW : ∀ i, PatIn 1 2 2 i
  | none => fun t s => decide (t = 0 ∧ s 0 = 1)
  | some _ => ![1, 0]

example : select patW 0 = true ∧ select patW 1 = false := by decide
example : (patternOR 1 2 2).value patW = true := by decide

/-- The ceiling in `GipUpperBound`: `⌈7/3⌉ = 3` and `⌈6/3⌉ = 2` at `k = 3`, and `n` at `k = 2`. -/
example : (7 + 2 ^ (3 - 1) - 2) / (2 ^ (3 - 1) - 1) = 3 ∧
    (6 + 2 ^ (3 - 1) - 2) / (2 ^ (3 - 1) - 1) = 2 := by norm_num
example (n : ℕ) : (n + 2 ^ (2 - 1) - 2) / (2 ^ (2 - 1) - 1) = n := by simp

/-! ### Dual witnesses -/

open ApproxDegree in
/-- **A degree-`0` dual witness for `OR`**: half the mass on the all-ones point, minus half on the
all-zeros point. It is orthogonal to constants and has correlation `1/2 > ε` with `ORf`. -/
example (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : ε < 1 / 2) :
    Nonempty (DualWitness (ORf : (Fin m → Bool) → ℝ) ε 0) := by
  classical
  set one : Fin m → Bool := fun _ => true
  set zero : Fin m → Bool := fun _ => false
  have hne : one ≠ zero := fun h => by simpa [one, zero] using congr_fun h ⟨0, hm⟩
  let ψ : (Fin m → Bool) → ℝ := fun x => if x = one then 1 / 2 else if x = zero then -1 / 2 else 0
  have hψ1 : ψ one = 1 / 2 := by simp [ψ]
  have hψ0 : ψ zero = -1 / 2 := by simp [ψ, hne.symm]
  have hoff : ∀ x, x ≠ one → x ≠ zero → ψ x = 0 := fun x h1 h0 => by simp [ψ, h1, h0]
  have hsum : ∀ φ : (Fin m → Bool) → ℝ, (∀ x, x ≠ one → x ≠ zero → φ x = 0) →
      ∑ x, φ x = φ one + φ zero := fun φ hφ =>
    Finset.sum_eq_add one zero hne (fun x _ hx => hφ x hx.1 hx.2) (by simp) (by simp)
  refine ⟨⟨ψ, fun q hq => ?_, ?_⟩⟩
  · have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hq)
    have hev : ∀ x, evalB q x = q.coeff 0 := fun x => by
      rw [evalB]
      conv_lhs => rw [hC]
      rw [MvPolynomial.eval_C]
    rw [hsum _ fun x h1 h0 => by rw [hoff x h1 h0, zero_mul], hψ1, hψ0, hev, hev]
    ring
  · have habs : ∑ x, |ψ x| = 1 := by
      rw [hsum _ fun x h1 h0 => by rw [hoff x h1 h0, abs_zero], hψ1, hψ0]
      norm_num
    have hor : ∑ x, ψ x * ORf x = 1 / 2 := by
      rw [hsum _ fun x h1 h0 => by rw [hoff x h1 h0, zero_mul], hψ1, hψ0]
      have h1 : ORf one = 1 := by
        rw [ORf, ite_eq_left_iff]
        exact fun h => absurd ⟨⟨0, hm⟩, rfl⟩ h
      have h0 : ORf zero = 0 := by
        rw [ORf, ite_eq_right_iff]
        rintro ⟨i, hi⟩
        simp [zero] at hi
      rw [h1, h0]
      norm_num
    rw [habs, hor]
    linarith

/-! ### The cube bound -/

/-- The `2 × 2` Hadamard sign matrix on two players with one bit each. -/
noncomputable def hadamard (x : Fin 2 → Bool) : ℝ := if (x 0 && x 1) = true then -1 else 1

theorem expect_fin_two_bool (F : (Fin 2 → Bool) → ℝ) :
    𝔼 a, F a = (F ![false, false] + F ![false, true] + F ![true, false] + F ![true, true]) / 4 := by
  rw [Finset.expect_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have e : ∀ a b : Bool, (piFinTwoEquiv fun _ => Bool).symm (a, b) = ![a, b] := fun a b => by
    ext i; fin_cases i <;> rfl
  simp only [e, NNRat.smul_def]
  push_cast
  ring

/-- The product over the two corners of the cube: `M(z, a 1) M(z, b 1)`. -/
theorem hadamard_corners (a b : Fin 2 → Bool) (z : Bool) :
    ∏ U ∈ (univ.erase (0 : Fin 2)).powerset, hadamard (Function.update (U.piecewise b a) 0 z) =
      hadamard ![z, a 1] * hadamard ![z, b 1] := by
  have hT : (univ.erase (0 : Fin 2)).powerset = {∅, {1}} := by decide
  rw [hT, Finset.prod_insert (by decide), Finset.prod_singleton, Finset.piecewise_empty,
    Finset.piecewise_singleton]
  congr 2 <;> ext i <;> fin_cases i <;> rfl

/-- **The right side of `CubeBound` for the Hadamard matrix is `1/2`**: the product over the two
corners is `M(z, a 1) M(z, b 1)`, whose average over `z` is `1` if `a 1 = b 1` and `0`
otherwise. -/
example : 𝔼 a, 𝔼 b, |𝔼 z, ∏ U ∈ (univ.erase (0 : Fin 2)).powerset,
    hadamard (Function.update (U.piecewise b a) 0 z)| = 1 / 2 := by
  simp only [hadamard_corners, Finset.expect_univ, Fintype.card_bool, Fintype.sum_bool]
  simp only [← Finset.expect_univ, expect_fin_two_bool]
  norm_num [hadamard, NNRat.smul_def]

end CommunicationComplexityChecks
