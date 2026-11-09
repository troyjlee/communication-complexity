import CommunicationComplexity.NOF.Interfaces

/-!
# Walsh expansion on `{0,1}^m`

Fourier facts on the Boolean cube for the pattern-tensor bound (Stage 9 of `NOF_PLAN.md`, §2.8;
[LS09] Lemma 8.2). Nothing here mentions communication. The characters are `chi T` of
`NOF/Interfaces.lean`, `z ↦ ∏_{t ∈ T} (−1)^{z t}`, written with the sign `Walsh.sg b = (−1)^b`.

* `Walsh.coeff v T = 2^{−m} ∑_z v(z) chi_T(z)`, the Walsh coefficient `v̂_T`.
* `Walsh.sum_chi_mul_chi`: `∑_T chi_T(z) chi_T(y) = 2^m [z = y]`, because the sum is
  `∏_t (1 + (−1)^{z t} (−1)^{y t})` (`Finset.prod_one_add`).
* `Walsh.expansion`: `v = ∑_T v̂_T chi_T`, from the previous item.
* `Walsh.abs_coeff_le`: `|v̂_T| ≤ 2^{−m} ∑ |v|`; `Walsh.coeff_eq_zero`: `v̂_T = 0` when `v` is
  orthogonal to `chi_T`. Hence `Walsh.sum_powerset_abs_coeff_le`
  (`∑_{T ⊆ D} |v̂_T| ≤ 2^{|D|} 2^{−m} ∑ |v|`) and `Walsh.sum_powerset_abs_coeff_eq_zero` (the
  sum vanishes when `|D| ≤ d` and `v` is orthogonal to the characters of degree `≤ d`).
* `Walsh.expect_prod_sg_eq_zero` (**the odd-variable identity**): for a uniform `z : E → Bool`
  over any finite type of entries `E`, a product `∏_{k ∈ s} (−1)^{z (ent k)}` in which some entry
  occurs exactly once averages to `0`. Flipping that entry (`Walsh.flipAt`, a measure-preserving
  involution of `z`) negates the product.
* `Walsh.abs_expect_prod_le` (**products of copies of `v` reading a table**): let `ι` index
  copies of `v`, copy `c` reading entry `(t, e c t)` of a uniform table `z : Fin m → β → Bool`
  at index `t`, and let `D` contain every index `t` at which two copies read the same entry
  (`c ↦ e c t` is injective off `D`). Then
  `|𝔼_z ∏_c v(t ↦ z t (e c t))| ≤ (∑_{T ⊆ D} |v̂_T|)^{|ι|}`.
  Expand each copy as `∑_T v̂_T chi_T` (`Fintype.prod_sum`): a term `(T_c)_c` with some
  `T_c ⊄ D` contains an index `t ∉ D`, whose entry `(t, e c t)` occurs exactly once, so it
  averages to `0`; the other terms are at most `∏_c |v̂_{T_c}|`, since `|chi| = 1`.

The plan's even-multiplicity identity is not needed: the odd-variable identity suffices.
-/

namespace CommunicationComplexity.NOF

open Finset
open scoped BigOperators

namespace Walsh

/-! ### Signs and characters -/

/-- The sign `(−1)^b` of a bit. -/
def sg (b : Bool) : ℝ := if b then -1 else 1

theorem chi_eq_prod_sg {m : ℕ} (T : Finset (Fin m)) (z : Fin m → Bool) :
    chi T z = ∏ t ∈ T, sg (z t) :=
  rfl

theorem sg_not (b : Bool) : sg (!b) = -sg b := by
  cases b <;> norm_num [sg]

theorem sg_mul_self (b : Bool) : sg b * sg b = 1 := by
  cases b <;> norm_num [sg]

theorem abs_sg (b : Bool) : |sg b| = 1 := by
  cases b <;> norm_num [sg]

theorem abs_chi {m : ℕ} (T : Finset (Fin m)) (z : Fin m → Bool) : |chi T z| = 1 := by
  rw [chi_eq_prod_sg, Finset.abs_prod]
  exact Finset.prod_eq_one fun t _ => abs_sg _

/-- **Orthogonality, summed over the characters**: `∑_T chi_T(z) chi_T(y)` is `2^m` if `z = y`
and `0` otherwise. -/
theorem sum_chi_mul_chi {m : ℕ} (z y : Fin m → Bool) :
    ∑ T : Finset (Fin m), chi T z * chi T y = if z = y then (2 : ℝ) ^ m else 0 := by
  have h : ∀ T : Finset (Fin m), chi T z * chi T y = ∏ t ∈ T, sg (z t) * sg (y t) := fun T => by
    rw [chi_eq_prod_sg, chi_eq_prod_sg, Finset.prod_mul_distrib]
  simp_rw [h]
  rw [← (Finset.powerset_univ : (univ : Finset (Fin m)).powerset = univ), ← Finset.prod_one_add]
  split_ifs with hzy
  · subst hzy
    simp only [sg_mul_self, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp hzy
    refine Finset.prod_eq_zero (mem_univ t) ?_
    cases hz : z t <;> cases hy : y t <;> simp_all [sg]

/-! ### Walsh coefficients -/

/-- The Walsh coefficient `v̂_T = 2^{−m} ∑_z v(z) chi_T(z)`. -/
noncomputable def coeff {m : ℕ} (v : (Fin m → Bool) → ℝ) (T : Finset (Fin m)) : ℝ :=
  ((2 : ℝ) ^ m)⁻¹ * ∑ z, v z * chi T z

theorem coeff_def {m : ℕ} (v : (Fin m → Bool) → ℝ) (T : Finset (Fin m)) :
    coeff v T = ((2 : ℝ) ^ m)⁻¹ * ∑ z, v z * chi T z :=
  rfl

/-- **The Walsh expansion** `v = ∑_T v̂_T chi_T`. -/
theorem expansion {m : ℕ} (v : (Fin m → Bool) → ℝ) (y : Fin m → Bool) :
    v y = ∑ T, coeff v T * chi T y := by
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  calc v y = ((2 : ℝ) ^ m)⁻¹ * ∑ z, v z * (if z = y then (2 : ℝ) ^ m else 0) := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
        field_simp
    _ = ((2 : ℝ) ^ m)⁻¹ * ∑ z, v z * ∑ T, chi T z * chi T y := by
        simp_rw [sum_chi_mul_chi]
    _ = ∑ T, coeff v T * chi T y := by
        simp_rw [coeff, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun T _ => sum_congr rfl fun z _ => by ring

/-- `|v̂_T| ≤ 2^{−m} ∑_z |v(z)|`. -/
theorem abs_coeff_le {m : ℕ} (v : (Fin m → Bool) → ℝ) (T : Finset (Fin m)) :
    |coeff v T| ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ z, |v z| := by
  rw [coeff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹)]
  gcongr
  calc |∑ z, v z * chi T z| ≤ ∑ z, |v z * chi T z| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z, |v z| := by simp only [abs_mul, abs_chi, mul_one]

/-- If `v` is orthogonal to `chi_T`, then `v̂_T = 0`. -/
theorem coeff_eq_zero {m : ℕ} (v : (Fin m → Bool) → ℝ) (T : Finset (Fin m))
    (h : ∑ z, v z * chi T z = 0) : coeff v T = 0 := by
  rw [coeff, h, mul_zero]

/-- The coefficients inside `D`: `∑_{T ⊆ D} |v̂_T| ≤ 2^{|D|} 2^{−m} ∑ |v|`. -/
theorem sum_powerset_abs_coeff_le {m : ℕ} (v : (Fin m → Bool) → ℝ) (D : Finset (Fin m)) :
    ∑ T ∈ D.powerset, |coeff v T| ≤ 2 ^ D.card * (((2 : ℝ) ^ m)⁻¹ * ∑ z, |v z|) := by
  calc ∑ T ∈ D.powerset, |coeff v T| ≤ ∑ _T ∈ D.powerset, ((2 : ℝ) ^ m)⁻¹ * ∑ z, |v z| :=
        sum_le_sum fun T _ => abs_coeff_le v T
    _ = 2 ^ D.card * (((2 : ℝ) ^ m)⁻¹ * ∑ z, |v z|) := by
        rw [sum_const, card_powerset, nsmul_eq_mul]
        push_cast
        ring

/-- If `v` is orthogonal to every character of degree at most `d` and `|D| ≤ d`, every
coefficient inside `D` vanishes. -/
theorem sum_powerset_abs_coeff_eq_zero {m d : ℕ} (v : (Fin m → Bool) → ℝ)
    (horth : ∀ T : Finset (Fin m), T.card ≤ d → ∑ z, v z * chi T z = 0) {D : Finset (Fin m)}
    (hD : D.card ≤ d) : ∑ T ∈ D.powerset, |coeff v T| = 0 :=
  sum_eq_zero fun T hT => by
    rw [coeff_eq_zero v T (horth T ((card_le_card (mem_powerset.mp hT)).trans hD)), abs_zero]

/-! ### The odd-variable identity -/

/-- Flip the bit of `z` at the entry `e₀`. -/
def flipAt {E : Type*} [DecidableEq E] (e₀ : E) (z : E → Bool) : E → Bool :=
  Function.update z e₀ (!z e₀)

theorem flipAt_involutive {E : Type*} [DecidableEq E] (e₀ : E) :
    Function.Involutive (flipAt e₀) := by
  intro z
  funext x
  by_cases hx : x = e₀
  · subst hx
    simp [flipAt]
  · simp [flipAt, Function.update_of_ne hx]

/-- **The odd-variable identity.** For a uniform `z : E → Bool`, a product of signs of entries
`∏_{k ∈ s} (−1)^{z (ent k)}` in which the entry `ent k₀` occurs exactly once averages to `0`:
flipping `z` at `ent k₀` is a measure-preserving involution that negates the product. -/
theorem expect_prod_sg_eq_zero {K E : Type*} [Fintype E] [DecidableEq E] [DecidableEq K]
    (s : Finset K) (ent : K → E) {k₀ : K} (hk₀ : k₀ ∈ s)
    (hone : ∀ k ∈ s, ent k = ent k₀ → k = k₀) :
    𝔼 z : E → Bool, ∏ k ∈ s, sg (z (ent k)) = 0 := by
  set F : (E → Bool) → ℝ := fun z => ∏ k ∈ s, sg (z (ent k)) with hF
  have hflip : ∀ z, F (flipAt (ent k₀) z) = -F z := by
    intro z
    simp only [hF]
    rw [← Finset.mul_prod_erase s _ hk₀, ← Finset.mul_prod_erase s _ hk₀]
    have hrest : ∏ k ∈ s.erase k₀, sg (flipAt (ent k₀) z (ent k)) =
        ∏ k ∈ s.erase k₀, sg (z (ent k)) :=
      prod_congr rfl fun k hk => by
        have hne : ent k ≠ ent k₀ := fun h =>
          (ne_of_mem_erase hk) (hone k (mem_of_mem_erase hk) h)
        simp [flipAt, Function.update_of_ne hne]
    rw [hrest]
    simp [flipAt, sg_not]
  have h := Fintype.expect_equiv (flipAt_involutive (ent k₀)).toPerm
    (fun z => F (flipAt (ent k₀) z)) F fun z => rfl
  simp only [hflip, Finset.expect_neg_distrib] at h
  change 𝔼 z, F z = 0
  linarith

/-! ### Products of copies of `v` reading a table -/

/-- **Products of copies of `v` reading a uniform table.** Copy `c : ι` reads the entry
`(t, e c t)` of the table `z : Fin m → β → Bool` at index `t`. If, off the set `D`, distinct
copies read distinct entries, then `|𝔼_z ∏_c v(t ↦ z t (e c t))| ≤ (∑_{T ⊆ D} |v̂_T|)^{|ι|}`. -/
theorem abs_expect_prod_le {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    [DecidableEq β] {m : ℕ} (v : (Fin m → Bool) → ℝ) (e : ι → Fin m → β) (D : Finset (Fin m))
    (hD : ∀ t ∉ D, Function.Injective fun c => e c t) :
    |𝔼 z : Fin m → β → Bool, ∏ c, v (fun t => z t (e c t))| ≤
      (∑ T ∈ D.powerset, |coeff v T|) ^ Fintype.card ι := by
  -- `B f z`: the product of the characters `chi (f c)` read by the copies
  set B : (ι → Finset (Fin m)) → (Fin m → β → Bool) → ℝ :=
    fun f z => ∏ c, chi (f c) (fun t => z t (e c t)) with hB
  -- a term with some `f c ⊄ D` averages to `0`
  have hvan : ∀ f : ι → Finset (Fin m), ¬ (∀ c, f c ⊆ D) → 𝔼 z, B f z = 0 := by
    intro f hf
    obtain ⟨c₀, hc₀⟩ := not_forall.mp hf
    obtain ⟨t₀, ht₀f, ht₀D⟩ := not_subset.mp hc₀
    have h1 : 𝔼 z : Fin m → β → Bool, B f z =
        𝔼 z : Fin m × β → Bool, ∏ x ∈ univ.sigma f, sg (z (x.2, e x.1 x.2)) := by
      refine Fintype.expect_equiv (Equiv.curry _ _ _).symm _ _ fun z => ?_
      simp only [hB, chi_eq_prod_sg, Finset.prod_sigma]
      rfl
    rw [h1]
    refine expect_prod_sg_eq_zero (K := Σ _ : ι, Fin m) (E := Fin m × β) (univ.sigma f)
      (fun x => (x.2, e x.1 x.2)) (k₀ := ⟨c₀, t₀⟩) (by simp [ht₀f]) ?_
    rintro ⟨c, t⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, h2⟩ := heq
    obtain rfl : c = c₀ := hD t ht₀D h2
    rfl
  -- expand each copy in characters
  have hexp : ∀ z : Fin m → β → Bool, ∏ c, v (fun t => z t (e c t)) =
      ∑ f : ι → Finset (Fin m), (∏ c, coeff v (f c)) * B f z := by
    intro z
    rw [Finset.prod_congr rfl fun c _ => expansion v (fun t => z t (e c t)), Fintype.prod_sum]
    exact sum_congr rfl fun f _ => by rw [hB, Finset.prod_mul_distrib]
  simp_rw [hexp]
  rw [Finset.expect_sum_comm]
  simp_rw [← Finset.mul_expect]
  -- bound each term
  set w : Finset (Fin m) → ℝ := fun T => if T ⊆ D then |coeff v T| else 0 with hw
  have hw0 : ∀ T, 0 ≤ w T := fun T => by
    simp only [hw]
    split_ifs <;> simp
  have hterm : ∀ f, |(∏ c, coeff v (f c)) * 𝔼 z, B f z| ≤ ∏ c, w (f c) := by
    intro f
    by_cases hf : ∀ c, f c ⊆ D
    · have hB1 : |𝔼 z, B f z| ≤ 1 := by
        refine (Finset.abs_expect_le _ _).trans ?_
        have : ∀ z, |B f z| = 1 := fun z => by
          rw [hB, Finset.abs_prod]
          exact Finset.prod_eq_one fun c _ => abs_chi _ _
        simp only [this, Fintype.expect_const, le_refl]
      rw [abs_mul, Finset.abs_prod]
      calc (∏ c, |coeff v (f c)|) * |𝔼 z, B f z| ≤ (∏ c, |coeff v (f c)|) * 1 := by
            gcongr
        _ = ∏ c, w (f c) := by
            rw [mul_one]
            exact prod_congr rfl fun c _ => by simp [hw, hf c]
    · rw [hvan f hf, mul_zero, abs_zero]
      exact prod_nonneg fun c _ => hw0 _
  calc |∑ f : ι → Finset (Fin m), (∏ c, coeff v (f c)) * 𝔼 z, B f z|
      ≤ ∑ f : ι → Finset (Fin m), |(∏ c, coeff v (f c)) * 𝔼 z, B f z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ f : ι → Finset (Fin m), ∏ c, w (f c) := sum_le_sum fun f _ => hterm f
    _ = ∏ _c : ι, ∑ T, w T := (Fintype.prod_sum fun _ T => w T).symm
    _ = (∑ T ∈ D.powerset, |coeff v T|) ^ Fintype.card ι := by
        rw [prod_const, card_univ, hw, ← sum_filter]
        congr 2
        ext T
        simp

end Walsh

end CommunicationComplexity.NOF
