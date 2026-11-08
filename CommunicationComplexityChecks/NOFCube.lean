import CommunicationComplexityChecks.NOFInterfaces

/-!
# Sanity checks for the cube bound

These examples test `cubeBound` (Stage 3 of `NOF_PLAN.md`, `NOF/CubeBound.lean`):

* **one player** (`ι = Unit`): the exponent is `2^0 = 1`, the only corner is `z` itself, and the
  bound reads `|𝔼ₓ 1_C M| ≤ |𝔼ₓ M|`, with equality at `C = univ`;
* **two players** (`ι = Fin 2`, `i₀ = 0`): the cylinder intersections are exactly the rectangles,
  and the bound reads `|𝔼_{x,y} 1_{A×B} M|² ≤ 𝔼_{y,y'} |𝔼ₓ M(x, y) M(x, y')|`;
* **the `2 × 2` Hadamard sign matrix**: every cylinder intersection has `|𝔼ₓ 1_C H|² ≤ 1/2`, the
  right side being `1/2` (see `NOFInterfaces.lean`); the rectangle `{x 0 = false}` has bias
  `1/2`, so the left side is not trivially `0`;
* the averaging identity `Cube.expect_update` on the Hadamard matrix.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.NOF Finset
open scoped BigOperators

/-! ### One player -/

/-- **One player.** The exponent is `2^(1 − 1) = 1` and the only subset of `univ.erase ()` is
`∅`, so the bound reads `|𝔼ₓ 1_C M| ≤ |𝔼ₓ M|`. -/
example {X : Unit → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (M : (∀ i, X i) → ℝ)
    (C : Set (∀ i, X i)) (hC : IsCylIntersection C) :
    |𝔼 x, C.indicator M x| ≤ |𝔼 x, M x| := by
  have h := cubeBound () M C hC
  have hT : (univ.erase ()).powerset = {∅} := by decide
  have hupd : ∀ (a b : ∀ i, X i) (z : X ()), Function.update a () z = Function.update b () z :=
    fun a b z => by
      funext i
      rcases i
      simp only [Function.update_self]
  have hc : ∀ a : ∀ i, X i, 𝔼 z, M (Function.update a () z) = 𝔼 x, M x := fun a => by
    rw [Cube.expect_update ()]
    simp only [hupd _ a, Fintype.expect_const]
  simp only [hT, prod_singleton, piecewise_empty, hc, Fintype.expect_const, Fintype.card_unit,
    Nat.sub_self, pow_zero, pow_one] at h
  exact h

/-- With one player, `univ` is a cylinder intersection, and there the bound is an equality. -/
example {X : Unit → Type} [∀ i, Fintype (X i)] (M : (∀ i, X i) → ℝ) :
    IsCylIntersection (Set.univ : Set (∀ i, X i)) ∧
      |𝔼 x, (Set.univ : Set (∀ i, X i)).indicator M x| = |𝔼 x, M x| :=
  ⟨⟨fun _ => Set.univ, fun _ _ _ _ => Iff.rfl, by simp⟩, by simp⟩

/-! ### Two players -/

/-- An average over `∀ i : Fin 2, X i` is an average over `X 0`, then `X 1`. -/
private theorem expect_pi_fin_two {X : Fin 2 → Type} [∀ i, Fintype (X i)]
    (F : (∀ i, X i) → ℝ) :
    𝔼 w, F w = 𝔼 u : X 0, 𝔼 v : X 1, F ((piFinTwoEquiv X).symm (u, v)) := by
  rw [Fintype.expect_equiv (piFinTwoEquiv X) F (fun p => F ((piFinTwoEquiv X).symm p))
    (fun w => by rw [Equiv.symm_apply_apply]), ← univ_product_univ, expect_product]

/-- With two players and `i₀ = 0`, the two corners are `update a 0 z` and `update b 0 z`. -/
private theorem prod_corners_fin_two {X : Fin 2 → Type} (F : (∀ i, X i) → ℝ)
    (a b : ∀ i, X i) (z : X 0) :
    ∏ U ∈ (univ.erase (0 : Fin 2)).powerset, F (Function.update (U.piecewise b a) 0 z) =
      F (Function.update a 0 z) * F (Function.update b 0 z) := by
  have hT : (univ.erase (0 : Fin 2)).powerset = {∅, {1}} := by decide
  rw [hT, Finset.prod_insert (by decide), Finset.prod_singleton, Finset.piecewise_empty]
  congr 2
  funext i
  fin_cases i
  · simp
  · simp

/-- **Rectangles are cylinder intersections**: `{w | w 0 ∈ A ∧ w 1 ∈ B}` is the intersection of
the cylinder `{w | w 1 ∈ B}` in direction `0` and the cylinder `{w | w 0 ∈ A}` in direction
`1`. -/
private theorem rect_isCylIntersection {X : Fin 2 → Type} (A : Set (X 0)) (B : Set (X 1)) :
    IsCylIntersection {w : ∀ i, X i | w 0 ∈ A ∧ w 1 ∈ B} := by
  refine ⟨fun i => if i = 0 then {w | w 1 ∈ B} else {w | w 0 ∈ A}, ?_, ?_⟩
  · intro i x y hxy
    fin_cases i
    · simp [hxy 1 (by decide)]
    · simp [hxy 0 (by decide)]
  · ext w
    simp [Set.mem_iInter, Fin.forall_fin_two, and_comm]

/-- **Two players: cylinder intersections are rectangles.** Conversely to
`rect_isCylIntersection`. -/
example {X : Fin 2 → Type} [∀ i, Nonempty (X i)] (C : Set (∀ i, X i))
    (hC : IsCylIntersection C) : ∃ (A : Set (X 0)) (B : Set (X 1)),
      C = {w | w 0 ∈ A ∧ w 1 ∈ B} := by
  obtain ⟨S, hS, rfl⟩ := hC
  obtain ⟨u₀⟩ := ‹∀ i, Nonempty (X i)› 0
  obtain ⟨v₀⟩ := ‹∀ i, Nonempty (X i)› 1
  refine ⟨{u | (piFinTwoEquiv X).symm (u, v₀) ∈ S 1},
    {v | (piFinTwoEquiv X).symm (u₀, v) ∈ S 0}, ?_⟩
  ext w
  have h1 : w ∈ S 1 ↔ (piFinTwoEquiv X).symm (w 0, v₀) ∈ S 1 :=
    hS 1 _ _ fun j hj => by fin_cases j <;> simp_all
  have h0 : w ∈ S 0 ↔ (piFinTwoEquiv X).symm (u₀, w 1) ∈ S 0 :=
    hS 0 _ _ fun j hj => by fin_cases j <;> simp_all
  simp only [Set.mem_iInter, Fin.forall_fin_two, h0, h1]
  exact and_comm

/-- **Two players.** For a rectangle `A × B` and a real matrix `M`, the cube bound with `i₀ = 0`
reads `|𝔼_{x,y} 1_{A×B} M|² ≤ 𝔼_{y,y'} |𝔼ₓ M(x, y) M(x, y')|`. -/
example {X : Fin 2 → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (M : X 0 → X 1 → ℝ)
    (A : Set (X 0)) (B : Set (X 1)) :
    |𝔼 x, 𝔼 y, (A ×ˢ B).indicator (fun p => M p.1 p.2) (x, y)| ^ 2 ≤
      𝔼 y, 𝔼 y', |𝔼 x, M x y * M x y'| := by
  have h := cubeBound 0 (fun w : ∀ i, X i => M (w 0) (w 1)) _ (rect_isCylIntersection A B)
  have hL : 𝔼 w, {w : ∀ i, X i | w 0 ∈ A ∧ w 1 ∈ B}.indicator (fun w => M (w 0) (w 1)) w =
      𝔼 x, 𝔼 y, (A ×ˢ B).indicator (fun p => M p.1 p.2) (x, y) := by
    rw [expect_pi_fin_two]
    exact expect_congr rfl fun x _ => expect_congr rfl fun y _ => rfl
  have hc : ∀ (a b : ∀ i, X i) (z : X 0), ∏ U ∈ (univ.erase (0 : Fin 2)).powerset,
      M (Function.update (U.piecewise b a) 0 z 0) (Function.update (U.piecewise b a) 0 z 1) =
      M z (a 1) * M z (b 1) := fun a b z => by
    simpa using prod_corners_fin_two (fun w : ∀ i, X i => M (w 0) (w 1)) a b z
  have hR : 𝔼 a : ∀ i, X i, 𝔼 b : ∀ i, X i, |𝔼 z, M z (a 1) * M z (b 1)| =
      𝔼 y, 𝔼 y', |𝔼 x, M x y * M x y'| :=
    (expect_congr rfl fun a _ =>
      Cube.expect_comp_eval 1 fun y' => |𝔼 x, M x (a 1) * M x y'|).trans
      (Cube.expect_comp_eval 1 fun y => 𝔼 y', |𝔼 x, M x y * M x y'|)
  simp only [hc] at h
  rw [hL, hR, Fintype.card_fin] at h
  exact h

/-! ### The Hadamard matrix -/

/-- **The `2 × 2` Hadamard matrix.** Every cylinder intersection has squared bias at most `1/2`,
by the cube bound and the value `1/2` of its right side. -/
example (C : Set (Fin 2 → Bool)) (hC : IsCylIntersection C) :
    |𝔼 x, C.indicator hadamard x| ^ 2 ≤ 1 / 2 := by
  have h := cubeBound (X := fun _ => Bool) 0 hadamard C hC
  have hR : 𝔼 a, 𝔼 b, |𝔼 z, ∏ U ∈ (univ.erase (0 : Fin 2)).powerset,
      hadamard (Function.update (U.piecewise b a) 0 z)| = 1 / 2 := by
    simp only [hadamard_corners, Finset.expect_univ, Fintype.card_bool, Fintype.sum_bool]
    simp only [← Finset.expect_univ, expect_fin_two_bool]
    norm_num [hadamard, NNRat.smul_def]
  rw [hR, Fintype.card_fin] at h
  exact h

/-- The rectangle `{x | x 0 = false}` is a cylinder intersection with bias `1/2` against the
Hadamard matrix, so the left side of the cube bound (`1/4`) is not trivially `0`. -/
example : IsCylIntersection {x : Fin 2 → Bool | x 0 = false} ∧
    𝔼 x, {x : Fin 2 → Bool | x 0 = false}.indicator hadamard x = 1 / 2 := by
  refine ⟨⟨fun i => if i = 0 then Set.univ else {x | x 0 = false}, ?_, ?_⟩, ?_⟩
  · intro i x y hxy
    fin_cases i
    · simp
    · simp [hxy 0 (by decide)]
  · ext x
    simp [Set.mem_iInter, Fin.forall_fin_two]
  · rw [expect_fin_two_bool]
    norm_num [hadamard, Set.indicator_apply]

/-! ### The averaging identity -/

/-- `Cube.expect_update` on the Hadamard matrix: resampling coordinate `1` keeps the average
`1/2`. -/
example : 𝔼 x : Fin 2 → Bool, 𝔼 z : Bool, hadamard (Function.update x 1 z) = 1 / 2 := by
  rw [← Cube.expect_update (X := fun _ => Bool) 1 hadamard, expect_fin_two_bool]
  norm_num [hadamard]

end CommunicationComplexityChecks
