import CommunicationComplexity.NOF.Interfaces
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# The cube bound

Proves `cubeBound : CubeBound` ([LS09] Theorem 8.6: the Babai–Nisan–Szegedy bound in the form of
Chattopadhyay [Cha07]) by the route of `NOF_PLAN.md` §2.2. For a player `i₀`, a real function `M`
and a cylinder intersection `C`, under uniform averages,
`|𝔼ₓ 1_C M|^{2^{k−1}} ≤ 𝔼_{a,b} |𝔼_z ∏_{U ⊆ univ.erase i₀} M(update (U.piecewise b a) i₀ z)|`.

## Route

All averages are over full tuples `x, a, b : ∀ i, X i`, so the ambient type never changes.

* Write `C = ⋂ᵢ Sᵢ` and `1_C = ∏ᵢ φᵢ` (`Cube.indicator_iInter_eq`), where `φᵢ = Cube.ind S i` is
  the indicator of the cylinder `Sᵢ`: blind to `i` (`Cube.ind_update`), with values in `{0, 1}`.
* For `T : Finset ι`, `Cube.mix T x a b U` takes `b` on `U`, `a` on `T \ U` and `x` elsewhere;
  `Cube.F S M T = M · ∏_{i ∉ T} φᵢ`; and
  `Cube.R S M T = 𝔼_{a,b} 𝔼ₓ ∏_{U ⊆ T} F_T(mix_T(x, a, b, U))`.
* **Claim(T)** (`Cube.claim`): `|𝔼ₓ 1_C M|^{2^{|T|}} ≤ |R(T)|`, by induction on `T`.
  - Base, `T = ∅`: `R(∅) = 𝔼ₓ 1_C M` (`Cube.R_empty`).
  - Step, `j ∉ T` (`Cube.R_sq_le`, `R(T)² ≤ R(T ∪ {j})`): `F_T = φⱼ · F_{T∪{j}}`
    (`Cube.F_insert`). The factor `∏_U φⱼ(mix_T(x, a, b, U))` (`Cube.stepPhi`) lies in `[0, 1]`
    and is blind to `x j`, because `mix_T` leaves coordinate `j` alone (`Cube.mix_update_x`).
    Resampling `x j` (`Cube.expect_update`) and Cauchy–Schwarz over `(a, b, x)`
    (`Cube.sq_expect_le`, once per average) give `R(T)² ≤ 𝔼_{a,b,x} (𝔼_z G(update x j z))²`,
    with `G = Cube.stepG`. Expanding the square and renaming `z, z'` as `a j, b j`
    (`Cube.expect_expect_rename`, which applies because `G` ignores `a j` and `b j`) gives
    `R(T ∪ {j})`, by `Cube.mix_insert` (`j ∉ U`) and `Cube.mix_insert_insert` (`j ∈ U`).
  - The step never uses `j ≠ i₀`, so the claim holds for every `T`; only the end needs
    `T = univ.erase i₀`.
* **End** (`Cube.abs_R_erase_le`), `T = univ.erase i₀`: every mixed tuple is the corner
  `update (U.piecewise b a) i₀ (x i₀)` (`Cube.mix_erase`) and `F_T = M φ_{i₀}` (`Cube.F_erase`).
  The factor `∏_U φ_{i₀}(corner U)` lies in `[0, 1]` and does not depend on `x`, so
  `|R(T)| ≤ 𝔼_{a,b} |𝔼_z ∏_U M(update (U.piecewise b a) i₀ z)|`.
* The exponent: `|univ.erase i₀| = |ι| − 1`, exactly, since `i₀ ∈ univ`.

Every average is over a nonempty type, since every `X i` is nonempty.

## Reusable averaging lemmas

`Cube.expect_update` (`𝔼ₓ F x = 𝔼ₓ 𝔼_z F (update x j z)`), `Cube.expect_apply_eval`,
`Cube.expect_comp_eval` and `Cube.expect_expect_rename` hold for dependent tuples with values in
any `ℚ≥0`-module; with `Cube.expect_rotate` and `Cube.sq_expect_le` they are meant for reuse in
Stage 9 (pattern tensors).
-/

namespace CommunicationComplexity.NOF

open Finset
open scoped BigOperators

namespace Cube

/-! ### Averaging identities -/

section Averaging

/-- The map `(x, z) ↦ (update x j z, x j)`, an involution of `(∀ i, X i) × X j`. -/
private def swapAt {ι : Type*} [DecidableEq ι] {X : ι → Type*} (j : ι)
    (p : (∀ i, X i) × X j) : (∀ i, X i) × X j :=
  (Function.update p.1 j p.2, p.1 j)

private theorem swapAt_involutive {ι : Type*} [DecidableEq ι] {X : ι → Type*} (j : ι) :
    Function.Involutive (swapAt (X := X) j) := by
  rintro ⟨x, z⟩
  simp [swapAt]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, Nonempty (X i)] {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]

/-- **Resampling one coordinate.** Averaging `F` over `x` is the same as averaging it over `x`
with coordinate `j` replaced by an independent uniform `z`. The proof is the change of variables
`(x, z) ↦ (update x j z, x j)`, an involution of `(∀ i, X i) × X j`. -/
theorem expect_update (j : ι) (F : (∀ i, X i) → M) :
    𝔼 x, F x = 𝔼 x, 𝔼 z, F (Function.update x j z) := by
  symm
  calc 𝔼 x, 𝔼 z, F (Function.update x j z)
      = 𝔼 p : (∀ i, X i) × X j, F (swapAt j p).1 := by
        rw [← Finset.univ_product_univ, Finset.expect_product]
        rfl
    _ = 𝔼 p : (∀ i, X i) × X j, F p.1 :=
        Fintype.expect_equiv (swapAt_involutive j).toPerm _ _ fun _ => rfl
    _ = 𝔼 x, F x := by
        rw [← Finset.univ_product_univ, Finset.expect_product]
        exact expect_congr rfl fun x _ => Fintype.expect_const (F x)

/-- If `f x z` does not depend on `x j`, then plugging in `z = x j` is the same as averaging over
an independent `z`. -/
theorem expect_apply_eval (j : ι) (f : (∀ i, X i) → X j → M)
    (hf : ∀ x w z, f (Function.update x j w) z = f x z) :
    𝔼 x, f x (x j) = 𝔼 x, 𝔼 z, f x z := by
  calc 𝔼 x, f x (x j)
      = 𝔼 x, 𝔼 z, f (Function.update x j z) (Function.update x j z j) :=
        expect_update j fun x => f x (x j)
    _ = 𝔼 x, 𝔼 z, f x z := by simp only [Function.update_self, hf]

/-- The average of a function of one coordinate is its average over that coordinate. -/
theorem expect_comp_eval (j : ι) (g : X j → M) : 𝔼 x : (∀ i, X i), g (x j) = 𝔼 z, g z :=
  (expect_apply_eval j (fun _ z => g z) fun _ _ _ => rfl).trans (Fintype.expect_const _)

/-- **Renaming.** If `f a b z z'` ignores `a j` and `b j`, then plugging in `z = a j` and
`z' = b j` is the same as averaging over independent `z, z'`. -/
theorem expect_expect_rename (j : ι) (f : (∀ i, X i) → (∀ i, X i) → X j → X j → M)
    (ha : ∀ a b w z z', f (Function.update a j w) b z z' = f a b z z')
    (hb : ∀ a b w z z', f a (Function.update b j w) z z' = f a b z z') :
    𝔼 a, 𝔼 b, f a b (a j) (b j) = 𝔼 a, 𝔼 b, 𝔼 z, 𝔼 z', f a b z z' := by
  calc 𝔼 a, 𝔼 b, f a b (a j) (b j) = 𝔼 a, 𝔼 b, 𝔼 z', f a b (a j) z' :=
        expect_congr rfl fun a _ =>
          expect_apply_eval j (fun b z' => f a b (a j) z') fun b w z' => hb a b w _ z'
    _ = 𝔼 a, 𝔼 z, 𝔼 b, 𝔼 z', f a b z z' :=
        expect_apply_eval j (fun a z => 𝔼 b, 𝔼 z', f a b z z') fun a w z => by simp only [ha]
    _ = 𝔼 a, 𝔼 b, 𝔼 z, 𝔼 z', f a b z z' :=
        expect_congr rfl fun a _ => Finset.expect_comm _ _ _

end Averaging

/-- Three nested averages, the innermost moved to the outside. -/
theorem expect_rotate {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    [Module ℚ≥0 M] (g : α → β → γ → M) :
    𝔼 a, 𝔼 b, 𝔼 c, g a b c = 𝔼 c, 𝔼 a, 𝔼 b, g a b c :=
  (expect_congr rfl fun _ _ => Finset.expect_comm _ _ _).trans (Finset.expect_comm _ _ _)

/-- `(𝔼 f)² ≤ 𝔼 f²`, Cauchy–Schwarz against the constant `1`. -/
theorem sq_expect_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (𝔼 i, f i) ^ 2 ≤ 𝔼 i, f i ^ 2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq (univ : Finset α) f fun _ => 1
  simpa [Fintype.expect_const] using h

/-! ### Mixed tuples -/

section Mix

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*}

/-- `mix T x a b U` takes `b` on `U`, `a` on `T \ U` and `x` elsewhere. -/
def mix (T : Finset ι) (x a b : ∀ i, X i) (U : Finset ι) : ∀ i, X i :=
  U.piecewise b (T.piecewise a x)

/-- With `T = U = ∅` the mixed tuple is `x`. -/
theorem mix_empty (x a b : ∀ i, X i) : mix ∅ x a b ∅ = x := by
  simp [mix]

/-- **Renaming, `j ∉ U`.** `mix_{T∪{j}}(x, a, b, U) = mix_T(update x j (a j), a, b, U)`. -/
theorem mix_insert (j : ι) (T U : Finset ι) (x a b : ∀ i, X i) :
    mix (insert j T) x a b U = mix T (Function.update x j (a j)) a b U := by
  funext i
  rcases eq_or_ne i j with rfl | hi
  · by_cases hU : i ∈ U
    · simp [mix, hU]
    · by_cases hT : i ∈ T <;> simp [mix, hU, hT]
  · by_cases hU : i ∈ U
    · simp [mix, hU]
    · by_cases hT : i ∈ T <;> simp [mix, hU, hT, hi]

/-- **Renaming, `j ∈ U`.** For `j ∉ T`,
`mix_{T∪{j}}(x, a, b, U ∪ {j}) = mix_T(update x j (b j), a, b, U)`. -/
theorem mix_insert_insert {j : ι} {T : Finset ι} (hj : j ∉ T) (U : Finset ι)
    (x a b : ∀ i, X i) :
    mix (insert j T) x a b (insert j U) = mix T (Function.update x j (b j)) a b U := by
  funext i
  rcases eq_or_ne i j with rfl | hi
  · by_cases hU : i ∈ U
    · simp [mix, hU]
    · simp [mix, hU, hj]
  · by_cases hU : i ∈ U
    · simp [mix, hU]
    · by_cases hT : i ∈ T <;> simp [mix, hU, hT, hi]

/-- `mix_T` leaves coordinate `j ∉ T ∪ U` alone: it is copied from `x`. -/
theorem mix_update_x {j : ι} {T U : Finset ι} (hjT : j ∉ T) (hjU : j ∉ U) (x a b : ∀ i, X i)
    (z : X j) : mix T (Function.update x j z) a b U = Function.update (mix T x a b U) j z := by
  funext i
  rcases eq_or_ne i j with rfl | hi
  · simp [mix, hjU, hjT]
  · by_cases hU : i ∈ U
    · simp [mix, hU, hi]
    · by_cases hT : i ∈ T <;> simp [mix, hU, hT, hi]

/-- `mix_T` ignores `a j` for `j ∉ T ∪ U`. -/
theorem mix_update_a {j : ι} {T U : Finset ι} (hjT : j ∉ T) (hjU : j ∉ U) (x a b : ∀ i, X i)
    (w : X j) : mix T x (Function.update a j w) b U = mix T x a b U := by
  funext i
  rcases eq_or_ne i j with rfl | hi
  · simp [mix, hjU, hjT]
  · by_cases hU : i ∈ U
    · simp [mix, hU]
    · by_cases hT : i ∈ T <;> simp [mix, hU, hT, hi]

/-- `mix_T` ignores `b j` for `j ∉ U`. -/
theorem mix_update_b {j : ι} {T U : Finset ι} (hjU : j ∉ U) (x a b : ∀ i, X i)
    (w : X j) : mix T x a (Function.update b j w) U = mix T x a b U := by
  funext i
  rcases eq_or_ne i j with rfl | hi
  · simp [mix, hjU]
  · by_cases hU : i ∈ U
    · simp [mix, hU, hi]
    · simp [mix, hU]

/-- With `T = univ.erase i₀`, a mixed tuple is a corner of the cube. -/
theorem mix_erase [Fintype ι] (i₀ : ι) {U : Finset ι} (hU : U ⊆ univ.erase i₀)
    (x a b : ∀ i, X i) :
    mix (univ.erase i₀) x a b U = Function.update (U.piecewise b a) i₀ (x i₀) := by
  funext i
  rcases eq_or_ne i i₀ with rfl | hi
  · have : i ∉ U := fun h => by simpa using hU h
    simp [mix, this]
  · by_cases h : i ∈ U <;> simp [mix, h, hi]

end Mix

/-! ### The cylinder factors -/

section Cylinders

variable {ι : Type*} {X : ι → Type*}

/-- `φᵢ`: the indicator of the cylinder `S i`, as a real function. -/
noncomputable def ind (S : ι → Set (∀ i, X i)) (i : ι) (y : ∀ i, X i) : ℝ :=
  (S i).indicator 1 y

theorem ind_nonneg (S : ι → Set (∀ i, X i)) (i : ι) (y : ∀ i, X i) : 0 ≤ ind S i y := by
  unfold ind
  by_cases h : y ∈ S i <;> simp [h]

theorem ind_le_one (S : ι → Set (∀ i, X i)) (i : ι) (y : ∀ i, X i) : ind S i y ≤ 1 := by
  unfold ind
  by_cases h : y ∈ S i <;> simp [h]

/-- `φᵢ` is blind to coordinate `i`. -/
theorem ind_update [DecidableEq ι] {S : ι → Set (∀ i, X i)} {i : ι} (hS : IsCylinder i (S i))
    (y : ∀ i, X i) (z : X i) : ind S i (Function.update y i z) = ind S i y := by
  have h : Function.update y i z ∈ S i ↔ y ∈ S i :=
    hS _ _ fun k hk => Function.update_of_ne hk z y
  unfold ind
  by_cases hy : y ∈ S i
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (h.2 hy)]
    rfl
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt h.1 hy)]

/-- `1_C = ∏ᵢ φᵢ` for `C = ⋂ᵢ Sᵢ`. -/
theorem indicator_iInter_eq [Fintype ι] (S : ι → Set (∀ i, X i)) (M : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) : (⋂ i, S i).indicator M x = M x * ∏ i, ind S i x := by
  by_cases hx : x ∈ ⋂ i, S i
  · rw [Set.indicator_of_mem hx, Finset.prod_eq_one, mul_one]
    intro i _
    simp [ind, Set.mem_iInter.1 hx i]
  · rw [Set.indicator_of_notMem hx]
    obtain ⟨i, hi⟩ : ∃ i, x ∉ S i := by simpa [Set.mem_iInter] using hx
    rw [Finset.prod_eq_zero (mem_univ i) (by simp [ind, hi]), mul_zero]

end Cylinders

/-! ### The induction -/

section Induction

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  (S : ι → Set (∀ i, X i)) (M : (∀ i, X i) → ℝ)

/-- `F_T = M · ∏_{i ∉ T} φᵢ`. -/
noncomputable def F (T : Finset ι) (y : ∀ i, X i) : ℝ :=
  M y * ∏ i ∈ Tᶜ, ind S i y

/-- `F_∅ = 1_C M`. -/
theorem F_empty (x : ∀ i, X i) : F S M ∅ x = (⋂ i, S i).indicator M x := by
  rw [F, compl_empty, indicator_iInter_eq]

/-- `F_T = φⱼ · F_{T∪{j}}` for `j ∉ T`. -/
theorem F_insert {j : ι} {T : Finset ι} (hj : j ∉ T) (y : ∀ i, X i) :
    F S M T y = ind S j y * F S M (insert j T) y := by
  unfold F
  rw [compl_insert, ← mul_prod_erase Tᶜ (fun i => ind S i y) (mem_compl.2 hj)]
  ring

/-- `F_{univ.erase i₀} = M · φ_{i₀}`. -/
theorem F_erase (i₀ : ι) (y : ∀ i, X i) : F S M (univ.erase i₀) y = M y * ind S i₀ y := by
  rw [F, compl_erase, compl_univ, insert_empty, prod_singleton]

/-- The factor of `∏_{U ⊆ T} F_T(mix_T(y, a, b, U))` that the step drops:
`∏_{U ⊆ T} φⱼ(mix_T(y, a, b, U))`. -/
noncomputable def stepPhi (T : Finset ι) (j : ι) (y a b : ∀ i, X i) : ℝ :=
  ∏ U ∈ T.powerset, ind S j (mix T y a b U)

/-- The factor of `∏_{U ⊆ T} F_T(mix_T(y, a, b, U))` that the step keeps:
`∏_{U ⊆ T} F_{T ∪ {j}}(mix_T(y, a, b, U))`. -/
noncomputable def stepG (T : Finset ι) (j : ι) (y a b : ∀ i, X i) : ℝ :=
  ∏ U ∈ T.powerset, F S M (insert j T) (mix T y a b U)

theorem prod_F_eq {j : ι} {T : Finset ι} (hj : j ∉ T) (x a b : ∀ i, X i) :
    ∏ U ∈ T.powerset, F S M T (mix T x a b U) = stepPhi S T j x a b * stepG S M T j x a b := by
  rw [stepPhi, stepG, ← prod_mul_distrib]
  exact prod_congr rfl fun U _ => F_insert S M hj _

omit [Fintype ι] in
theorem stepPhi_update (hS : ∀ i, IsCylinder i (S i)) {j : ι} {T : Finset ι} (hj : j ∉ T)
    (x a b : ∀ i, X i) (z : X j) :
    stepPhi S T j (Function.update x j z) a b = stepPhi S T j x a b := by
  refine prod_congr rfl fun U hU => ?_
  have hjU : j ∉ U := fun h => hj (mem_powerset.1 hU h)
  rw [mix_update_x hj hjU, ind_update (hS j)]

omit [Fintype ι] in
theorem stepPhi_nonneg (T : Finset ι) (j : ι) (x a b : ∀ i, X i) : 0 ≤ stepPhi S T j x a b :=
  prod_nonneg fun _ _ => ind_nonneg _ _ _

omit [Fintype ι] in
theorem stepPhi_le_one (T : Finset ι) (j : ι) (x a b : ∀ i, X i) : stepPhi S T j x a b ≤ 1 :=
  prod_le_one₀ (fun _ _ => ind_nonneg _ _ _) fun _ _ => ind_le_one _ _ _

/-- The product over the subsets of `T ∪ {j}` splits into the subsets without `j`, where the
mixed tuple has `a j` at `j`, and those with `j`, where it has `b j` at `j`. -/
theorem prod_insert_eq {j : ι} {T : Finset ι} (hj : j ∉ T) (x a b : ∀ i, X i) :
    ∏ U ∈ (insert j T).powerset, F S M (insert j T) (mix (insert j T) x a b U) =
      stepG S M T j (Function.update x j (a j)) a b *
        stepG S M T j (Function.update x j (b j)) a b := by
  rw [prod_powerset_insert hj, stepG, stepG]
  congr 1
  · exact prod_congr rfl fun U _ => by rw [mix_insert]
  · exact prod_congr rfl fun U _ => by rw [mix_insert_insert hj]

theorem stepG_update_a {j : ι} {T : Finset ι} (hj : j ∉ T) (y a b : ∀ i, X i) (w : X j) :
    stepG S M T j y (Function.update a j w) b = stepG S M T j y a b :=
  prod_congr rfl fun U hU => by rw [mix_update_a hj fun h => hj (mem_powerset.1 hU h)]

theorem stepG_update_b {j : ι} {T : Finset ι} (hj : j ∉ T) (y a b : ∀ i, X i) (w : X j) :
    stepG S M T j y a (Function.update b j w) = stepG S M T j y a b :=
  prod_congr rfl fun U hU => by rw [mix_update_b fun h => hj (mem_powerset.1 hU h)]

variable [∀ i, Fintype (X i)]

/-- `R(T) = 𝔼_{a,b} 𝔼ₓ ∏_{U ⊆ T} F_T(mix_T(x, a, b, U))`. -/
noncomputable def R (T : Finset ι) : ℝ :=
  𝔼 a, 𝔼 b, 𝔼 x, ∏ U ∈ T.powerset, F S M T (mix T x a b U)

/-- **Base.** `R(∅) = 𝔼ₓ 1_C M`. -/
theorem R_empty [∀ i, Nonempty (X i)] : R S M ∅ = 𝔼 x, (⋂ i, S i).indicator M x := by
  simp only [R, powerset_empty, prod_singleton, mix_empty, F_empty, Fintype.expect_const]

/-- **The step.** One Cauchy–Schwarz step adds the player `j` to `T`. -/
theorem R_sq_le [∀ i, Nonempty (X i)] (hS : ∀ i, IsCylinder i (S i)) {j : ι} {T : Finset ι}
    (hj : j ∉ T) : R S M T ^ 2 ≤ R S M (insert j T) := by
  have h1 : R S M T = 𝔼 a, 𝔼 b, 𝔼 x,
      stepPhi S T j x a b * 𝔼 z, stepG S M T j (Function.update x j z) a b := by
    refine expect_congr rfl fun a _ => expect_congr rfl fun b _ => ?_
    calc 𝔼 x, ∏ U ∈ T.powerset, F S M T (mix T x a b U)
        = 𝔼 x, stepPhi S T j x a b * stepG S M T j x a b :=
          expect_congr rfl fun x _ => prod_F_eq S M hj x a b
      _ = 𝔼 x, 𝔼 z, stepPhi S T j (Function.update x j z) a b *
            stepG S M T j (Function.update x j z) a b :=
          expect_update j fun x => stepPhi S T j x a b * stepG S M T j x a b
      _ = 𝔼 x, stepPhi S T j x a b * 𝔼 z, stepG S M T j (Function.update x j z) a b := by
          refine expect_congr rfl fun x _ => ?_
          rw [mul_expect]
          exact expect_congr rfl fun z _ => by rw [stepPhi_update S hS hj]
  have h2 : R S M T ^ 2 ≤ 𝔼 a, 𝔼 b, 𝔼 x,
      (𝔼 z, stepG S M T j (Function.update x j z) a b) ^ 2 := by
    rw [h1]
    refine (sq_expect_le _).trans (expect_le_expect fun a _ => ?_)
    refine (sq_expect_le _).trans (expect_le_expect fun b _ => ?_)
    refine (sq_expect_le _).trans (expect_le_expect fun x _ => ?_)
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (stepPhi_nonneg S T j x a b) (stepPhi_le_one S T j x a b))
  have h3 : 𝔼 a, 𝔼 b, 𝔼 x, (𝔼 z, stepG S M T j (Function.update x j z) a b) ^ 2 =
      R S M (insert j T) := by
    calc 𝔼 a, 𝔼 b, 𝔼 x, (𝔼 z, stepG S M T j (Function.update x j z) a b) ^ 2
        = 𝔼 a, 𝔼 b, 𝔼 x, 𝔼 z, 𝔼 z', stepG S M T j (Function.update x j z) a b *
            stepG S M T j (Function.update x j z') a b := by
          refine expect_congr rfl fun a _ => expect_congr rfl fun b _ =>
            expect_congr rfl fun x _ => ?_
          rw [sq, Fintype.expect_mul_expect]
      _ = 𝔼 x, 𝔼 a, 𝔼 b, 𝔼 z, 𝔼 z', stepG S M T j (Function.update x j z) a b *
            stepG S M T j (Function.update x j z') a b := expect_rotate _
      _ = 𝔼 x, 𝔼 a, 𝔼 b, stepG S M T j (Function.update x j (a j)) a b *
            stepG S M T j (Function.update x j (b j)) a b := by
          refine expect_congr rfl fun x _ => (expect_expect_rename j
            (fun a b z z' => stepG S M T j (Function.update x j z) a b *
              stepG S M T j (Function.update x j z') a b) ?_ ?_).symm
          · intro a b w z z'
            simp only [stepG_update_a S M hj]
          · intro a b w z z'
            simp only [stepG_update_b S M hj]
      _ = 𝔼 a, 𝔼 b, 𝔼 x, stepG S M T j (Function.update x j (a j)) a b *
            stepG S M T j (Function.update x j (b j)) a b := (expect_rotate _).symm
      _ = R S M (insert j T) := by
          refine expect_congr rfl fun a _ => expect_congr rfl fun b _ =>
            expect_congr rfl fun x _ => ?_
          rw [prod_insert_eq S M hj]
  exact h2.trans h3.le

/-- **Claim(T).** `|𝔼ₓ 1_C M|^{2^{|T|}} ≤ |R(T)|`, for every `T`. -/
theorem claim [∀ i, Nonempty (X i)] (hS : ∀ i, IsCylinder i (S i)) (T : Finset ι) :
    |𝔼 x, (⋂ i, S i).indicator M x| ^ 2 ^ T.card ≤ |R S M T| := by
  induction T using Finset.induction_on with
  | empty => rw [card_empty, pow_zero, pow_one, R_empty]
  | insert j T hj ih =>
    rw [card_insert_of_notMem hj, pow_succ, pow_mul]
    calc (|𝔼 x, (⋂ i, S i).indicator M x| ^ 2 ^ T.card) ^ 2 ≤ |R S M T| ^ 2 :=
          pow_le_pow_left₀ (by positivity) ih 2
      _ = R S M T ^ 2 := sq_abs _
      _ ≤ R S M (insert j T) := R_sq_le S M hS hj
      _ ≤ |R S M (insert j T)| := le_abs_self _

/-- **The end of the induction.** At `T = univ.erase i₀` every mixed tuple is a corner of the
cube, and the cylinder factor `∏_U φ_{i₀}(corner U)` lies in `[0, 1]` and does not depend on
`x`. -/
theorem abs_R_erase_le [∀ i, Nonempty (X i)] (hS : ∀ i, IsCylinder i (S i)) (i₀ : ι) :
    |R S M (univ.erase i₀)| ≤ 𝔼 a, 𝔼 b, |𝔼 z, ∏ U ∈ (univ.erase i₀).powerset,
      M (Function.update (U.piecewise b a) i₀ z)| := by
  have key : ∀ a b : ∀ i, X i, 𝔼 x, ∏ U ∈ (univ.erase i₀).powerset,
      F S M (univ.erase i₀) (mix (univ.erase i₀) x a b U) =
      (∏ U ∈ (univ.erase i₀).powerset, ind S i₀ (U.piecewise b a)) *
        𝔼 z, ∏ U ∈ (univ.erase i₀).powerset, M (Function.update (U.piecewise b a) i₀ z) := by
    intro a b
    rw [← expect_comp_eval i₀ (fun z => ∏ U ∈ (univ.erase i₀).powerset,
      M (Function.update (U.piecewise b a) i₀ z)), mul_expect]
    refine expect_congr rfl fun x _ => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun U hU => ?_
    rw [mix_erase i₀ (mem_powerset.1 hU), F_erase, ind_update (hS i₀), mul_comm]
  have hR : R S M (univ.erase i₀) = 𝔼 a, 𝔼 b,
      (∏ U ∈ (univ.erase i₀).powerset, ind S i₀ (U.piecewise b a)) *
        𝔼 z, ∏ U ∈ (univ.erase i₀).powerset, M (Function.update (U.piecewise b a) i₀ z) :=
    expect_congr rfl fun a _ => expect_congr rfl fun b _ => key a b
  rw [hR]
  refine (abs_expect_le _ _).trans (expect_le_expect fun a _ => ?_)
  refine (abs_expect_le _ _).trans (expect_le_expect fun b _ => ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  rw [abs_of_nonneg (prod_nonneg fun _ _ => ind_nonneg _ _ _)]
  exact prod_le_one₀ (fun _ _ => ind_nonneg _ _ _) fun _ _ => ind_le_one _ _ _

end Induction

end Cube

/-- **The cube bound** ([LS09] Theorem 8.6, after Babai–Nisan–Szegedy and Chattopadhyay):
`|𝔼ₓ 1_C M|^{2^{k−1}} ≤ 𝔼_{a,b} |𝔼_z ∏_{U ⊆ univ.erase i₀} M(update (U.piecewise b a) i₀ z)|`
for every cylinder intersection `C`. `Cube.claim` at `T = univ.erase i₀`, followed by
`Cube.abs_R_erase_le`; the exponent `2^{k−1}` is `2^{|univ.erase i₀|}`. -/
theorem cubeBound : CubeBound := by
  intro ι _ _ X _ _ i₀ M C hC
  obtain ⟨S, hS, rfl⟩ := hC
  have hcard : (univ.erase i₀).card = Fintype.card ι - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
  rw [← hcard]
  exact (Cube.claim S M hS _).trans (Cube.abs_R_erase_le S M hS i₀)

end CommunicationComplexity.NOF
