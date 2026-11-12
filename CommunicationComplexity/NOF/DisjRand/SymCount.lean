import CommunicationComplexity.NOF.DisjRand.Interfaces
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Counting for the symmetrization of [RY15]

Finite counting used by `NOF/DisjRand/Symmetrize.lean` (Stage 3 of `NOF_DISJ_RAND_PLAN.md`,
§2.3.1–2): the symmetry of the distribution `γ` of [RY15] Figure 2 ([She13]'s `π_{k,t}`, §4.3).
Everything lives in the helper namespace `CommunicationComplexity.NOF.DisjRand.Sym`.

## Re-randomization by a uniform permutation

For maps `f g : α → β` between finite types, `fib f b` is the size of the fiber of `f` over `b`.

* `fib_comp_perm`: precomposing with a permutation keeps the fiber sizes.
* `exists_perm_of_fib_eq`: two maps with the same fiber sizes differ by a permutation of `α`
  (through `Equiv.ofFiberEquiv`).
* `card_perm_comp_mul_card`: `#{σ | f ∘ σ = g} · #{g' | fib g' = fib f}` is `|α|!` if `g` has the
  fiber sizes of `f`, and `0` otherwise. The count `#{σ | f ∘ σ = g}` is the same for every `g`
  in the class of `f` (a coset of the stabilizer), and the counts over all `g` add up to `|α|!`.
* `sum_perm_comp_eq`: the same as an average, `𝔼_σ 1[f ∘ σ = g] = 1 / #(class of f)` on the
  class of `f`: a uniformly permuted `f` is uniform on its class.

## Blocks

A block is a player-major matrix `F : Fin k → Fin ℓ → Bool`; `colPerm F σ` permutes its columns.
Its transpose `Function.swap F : Fin ℓ → Col k` has fiber sizes `hist F`, so `sum_colPerm` is the
block form of `sum_perm_comp_eq`: a block with uniformly permuted columns is uniform among the
blocks with the same column histogram ([RY15] §2.2: "the symmetric structure of `γ`").

## The classes of `γ`

* `exists_hist_eq`: every histogram with `ℓ` columns in total has an arrangement.
* `card_parity_class`: for `k ≥ 1` each parity class of columns has `2^{k−1}` elements.
* `sum_gammaHist`: for `k ≥ 1`, `gammaHist k t b` has `gammaLen k t` columns, so
  `nArr_pos`: both classes of `γ` have an arrangement.

## `γ` on its classes

* `gammaHist_inj`, `gamma_of_hist`, `gamma_eq_zero`: the two classes are distinct, `γ` is
  `1 / (2 · nArr k t b)` on the class `b` and `0` off the classes.
* `isDisj y`: the block has no all-ones column; `isDisj_of_hist`: on the class `b` it is `!b`.
* `sum_gamma_class`, `sum_gamma_isDisj`: for `k ≥ 1` each class has mass `1/2`, so the
  disjointness bit of `γ` is a fair coin ([RY15] proof of Lemma 9).
* `sum_colPerm_class`: permuting the columns of a block of a class uniformly gives `γ`
  conditioned on its disjointness bit: `∑_σ 1[colPerm F σ = G] = ℓ! · 2γ(G) · 1[same bit]`.

Finally `card_boolVec_eq_choose`: `#{c : Fin m → Bool | #{i | c i} = s} = C(m, s)`.
-/

namespace CommunicationComplexity.NOF.DisjRand.Sym

open Finset

/-! ### Re-randomization by a uniform permutation -/

section Generic

variable {α β : Type*} [Fintype α] [DecidableEq β]

/-- The fiber sizes of a map: `fib f b = #{a | f a = b}`. -/
def fib (f : α → β) (b : β) : ℕ :=
  (univ.filter fun a => f a = b).card

theorem fib_def (f : α → β) (b : β) : fib f b = (univ.filter fun a => f a = b).card :=
  rfl

/-- Precomposing with a permutation keeps the fiber sizes. -/
theorem fib_comp_perm (f : α → β) (σ : Equiv.Perm α) : fib (f ∘ σ) = fib f := by
  funext b
  simp only [fib, Finset.card_filter, Function.comp_apply]
  exact Equiv.sum_comp σ (fun a => if f a = b then 1 else 0)

/-- Two maps with the same fiber sizes differ by a permutation of the domain. -/
theorem exists_perm_of_fib_eq {f g : α → β} (h : fib g = fib f) :
    ∃ τ : Equiv.Perm α, g = f ∘ τ := by
  have e : ∀ b, {a // g a = b} ≃ {a // f a = b} := fun b =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact congrFun h b)
  exact ⟨Equiv.ofFiberEquiv e, funext fun a => (Equiv.ofFiberEquiv_map e a).symm⟩

variable [DecidableEq α]

/-- On the class of `f`, the number of permutations carrying `f` to `g` does not depend on `g`. -/
theorem card_perm_comp_eq {f g : α → β} (h : fib g = fib f) :
    (univ.filter fun σ : Equiv.Perm α => f ∘ σ = g).card =
      (univ.filter fun σ : Equiv.Perm α => f ∘ σ = f).card := by
  obtain ⟨τ, rfl⟩ := exists_perm_of_fib_eq h
  refine Finset.card_nbij' (fun σ => σ * τ⁻¹) (fun σ => σ * τ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [coe_filter, mem_univ, true_and] at hσ ⊢
    funext a
    have := congrFun hσ (τ⁻¹ a)
    simpa using this
  · intro σ hσ
    simp only [coe_filter, mem_univ, true_and] at hσ ⊢
    funext a
    have := congrFun hσ (τ a)
    simpa using this
  · intro σ _
    simp
  · intro σ _
    simp

variable [Fintype β]

/-- **Re-randomization, counted.** `#{σ | f ∘ σ = g} · #{g' | fib g' = fib f}` is `|α|!` when `g`
has the fiber sizes of `f`, and `0` otherwise. -/
theorem card_perm_comp_mul_card (f g : α → β) :
    (univ.filter fun σ : Equiv.Perm α => f ∘ σ = g).card *
        (univ.filter fun g' : α → β => fib g' = fib f).card =
      if fib g = fib f then (Fintype.card α).factorial else 0 := by
  split_ifs with h
  · rw [card_perm_comp_eq h]
    have hsum : (Fintype.card α).factorial = ∑ g' : α → β,
        (univ.filter fun σ : Equiv.Perm α => f ∘ σ = g').card := by
      rw [← Fintype.card_perm, ← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm α => f ∘ σ)
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [hsum, ← Finset.sum_filter_add_sum_filter_not univ (fun g' : α → β => fib g' = fib f)]
    have h0 : ∑ g' ∈ univ.filter (fun g' : α → β => ¬ fib g' = fib f),
        (univ.filter fun σ : Equiv.Perm α => f ∘ σ = g').card = 0 := by
      refine Finset.sum_eq_zero fun g' hg' => ?_
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _ hσ
      simp only [mem_filter, mem_univ, true_and] at hg'
      exact hg' (hσ ▸ fib_comp_perm f σ)
    rw [h0, add_zero, Finset.sum_congr rfl fun g' hg' =>
      card_perm_comp_eq (f := f) (g := g') (by simpa using hg'), Finset.sum_const, smul_eq_mul,
      mul_comm]
  · rw [Finset.card_eq_zero.mpr, zero_mul]
    rw [Finset.filter_eq_empty_iff]
    intro σ _ hσ
    exact h (hσ ▸ fib_comp_perm f σ)

/-- The class of `f` is nonempty. -/
theorem card_class_pos (f : α → β) : 0 < (univ.filter fun g' : α → β => fib g' = fib f).card :=
  Finset.card_pos.mpr ⟨f, by simp⟩

/-- **Re-randomization.** `∑_σ 1[f ∘ σ = g] = |α|! / #(class of f)` if `g` is in the class of `f`
and `0` otherwise: precomposing `f` with a uniform permutation gives a uniform element of its
class. -/
theorem sum_perm_comp_eq (f g : α → β) :
    (∑ σ : Equiv.Perm α, if f ∘ σ = g then (1 : ℝ) else 0) =
      if fib g = fib f then
        ((Fintype.card α).factorial : ℝ) /
          (univ.filter fun g' : α → β => fib g' = fib f).card
      else 0 := by
  have hc := card_perm_comp_mul_card f g
  have hpos : (0 : ℝ) < (univ.filter fun g' : α → β => fib g' = fib f).card := by
    exact_mod_cast card_class_pos f
  rw [Finset.sum_boole]
  split_ifs with h
  · simp only [h, ↓reduceIte] at hc
    rw [eq_div_iff hpos.ne']
    exact_mod_cast hc
  · simp only [h, ↓reduceIte, Nat.mul_eq_zero] at hc
    rcases hc with hc | hc
    · simp [hc]
    · exact absurd hc (card_class_pos f).ne'

end Generic

/-! ### Blocks -/

section Blocks

variable {k ℓ : ℕ}

/-- Permute the columns of a block: column `u` of `colPerm F σ` is column `σ u` of `F`. -/
def colPerm (F : Fin k → Fin ℓ → Bool) (σ : Equiv.Perm (Fin ℓ)) : Fin k → Fin ℓ → Bool :=
  fun p u => F p (σ u)

theorem colPerm_def (F : Fin k → Fin ℓ → Bool) (σ : Equiv.Perm (Fin ℓ)) :
    colPerm F σ = fun p u => F p (σ u) :=
  rfl

/-- The column histogram is the fiber-size function of the transpose. -/
theorem hist_eq_fib (F : Fin k → Fin ℓ → Bool) : hist F = fib (Function.swap F) :=
  rfl

theorem colPerm_eq_iff (F G : Fin k → Fin ℓ → Bool) (σ : Equiv.Perm (Fin ℓ)) :
    colPerm F σ = G ↔ Function.swap F ∘ σ = Function.swap G := by
  constructor
  · rintro rfl
    rfl
  · intro h
    funext p u
    exact congrFun (congrFun h u) p

/-- Permuting the columns keeps the histogram. -/
theorem hist_colPerm (F : Fin k → Fin ℓ → Bool) (σ : Equiv.Perm (Fin ℓ)) :
    hist (colPerm F σ) = hist F :=
  fib_comp_perm (Function.swap F) σ

theorem card_hist_class (F : Fin k → Fin ℓ → Bool) :
    (univ.filter fun G : Fin k → Fin ℓ → Bool => hist G = hist F).card =
      (univ.filter fun g : Fin ℓ → Col k => fib g = fib (Function.swap F)).card := by
  refine Finset.card_nbij' Function.swap Function.swap ?_ ?_ ?_ ?_
  · intro G hG
    simp only [coe_filter, mem_univ, true_and] at hG ⊢
    exact hG
  · intro g hg
    simp only [coe_filter, mem_univ, true_and] at hg ⊢
    exact hg
  · intro G _
    rfl
  · intro g _
    rfl

/-- **Re-randomization of a block** ([RY15] §2.2): permuting the columns of `F` uniformly gives
a uniform block with the histogram of `F`:
`∑_σ 1[colPerm F σ = G] = ℓ! / #{G' | hist G' = hist F}` if `hist G = hist F`, else `0`. -/
theorem sum_colPerm (F G : Fin k → Fin ℓ → Bool) :
    (∑ σ : Equiv.Perm (Fin ℓ), if colPerm F σ = G then (1 : ℝ) else 0) =
      if hist G = hist F then
        (ℓ.factorial : ℝ) / (univ.filter fun G' : Fin k → Fin ℓ → Bool => hist G' = hist F).card
      else 0 := by
  have h := sum_perm_comp_eq (Function.swap F) (Function.swap G)
  rw [Fintype.card_fin] at h
  simp only [colPerm_eq_iff]
  rw [h, card_hist_class, hist_eq_fib G, hist_eq_fib F]

end Blocks

/-! ### The classes of `γ` -/

section Classes

variable {k : ℕ}

/-- Every histogram with `ℓ` columns in total has an arrangement. -/
theorem exists_hist_eq {ℓ : ℕ} (h : Col k → ℕ) (hsum : ∑ v, h v = ℓ) :
    ∃ F : Fin k → Fin ℓ → Bool, hist F = h := by
  have hc : Fintype.card (Σ v : Col k, Fin (h v)) = ℓ := by
    rw [Fintype.card_sigma]
    simpa using hsum
  let e : Fin ℓ ≃ Σ v : Col k, Fin (h v) := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun p u => (e u).1 p, funext fun v => ?_⟩
  rw [hist, Finset.card_filter, Equiv.sum_comp e (fun x => if x.1 = v then 1 else 0),
    Fintype.sum_sigma]
  show ∑ x, ∑ _y : Fin (h x), (if x = v then 1 else 0) = h v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

/-- The number of `true` entries of `Fin.cons c v`. -/
theorem card_true_cons {n : ℕ} (c : Bool) (v : Fin n → Bool) :
    (univ.filter fun p => (Fin.cons c v : Fin (n + 1) → Bool) p = true).card =
      (if c = true then 1 else 0) + (univ.filter fun p => v p = true).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp

/-- For `k ≥ 1`, each parity class of columns has `2^{k−1}` elements. -/
theorem card_parity_class {n a : ℕ} (ha : a < 2) (b : Bool) :
    (univ.filter fun v : Col (n + 1) =>
      decide ((univ.filter fun p => v p = true).card % 2 = a) = b).card = 2 ^ n := by
  rw [Finset.card_filter,
    ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) => Bool), Fintype.sum_prod_type,
    Fintype.sum_bool]
  show (∑ y : Fin n → Bool, if decide ((univ.filter fun p =>
      (Fin.cons true y : Fin (n + 1) → Bool) p = true).card % 2 = a) = b then 1 else 0) +
    (∑ y : Fin n → Bool, if decide ((univ.filter fun p =>
      (Fin.cons false y : Fin (n + 1) → Bool) p = true).card % 2 = a) = b then 1 else 0) = 2 ^ n
  simp only [card_true_cons, Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [← Finset.sum_add_distrib]
  have h1 : ∀ P : ℕ, ((if decide ((1 + P) % 2 = a) = b then 1 else 0) +
      if decide (P % 2 = a) = b then 1 else 0) = 1 := by
    intro P
    have hP : (1 + P) % 2 = a ↔ ¬ P % 2 = a := by omega
    by_cases h : P % 2 = a <;> cases b <;> simp_all
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, smul_eq_mul, mul_one]

/-- For `k ≥ 1`, the class `b` of `γ` has `gammaLen k t = 2^{k−1} + t (2^k − 1)` columns. -/
theorem sum_gammaHist {t : ℕ} (hk : 1 ≤ k) (b : Bool) :
    ∑ v, gammaHist k t b v = gammaLen k t := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simp only [gammaHist, Finset.sum_add_distrib]
  rw [Finset.sum_boole, Nat.cast_id, card_parity_class (Nat.mod_lt _ two_pos)]
  have hone : (fun _ => true : Col (n + 1)) ∈ (univ : Finset (Col (n + 1))) := mem_univ _
  rw [← Finset.add_sum_erase _ _ hone, ite_eq_left rfl, zero_add,
    Finset.sum_congr rfl fun v hv => ite_eq_right (Finset.ne_of_mem_erase hv), Finset.sum_const,
    Finset.card_erase_of_mem hone, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, smul_eq_mul, gammaLen, Nat.add_sub_cancel, mul_comm]

/-- The number of arrangements of the class `b` of `γ`, the normalization in `gamma`. -/
def nArr (k t : ℕ) (b : Bool) : ℕ :=
  (univ.filter fun x : Fin k → Fin (gammaLen k t) → Bool => hist x = gammaHist k t b).card

theorem nArr_def (k t : ℕ) (b : Bool) : nArr k t b =
    (univ.filter fun x : Fin k → Fin (gammaLen k t) → Bool => hist x = gammaHist k t b).card :=
  rfl

/-- For `k ≥ 1`, both classes of `γ` have an arrangement. -/
theorem nArr_pos {t : ℕ} (hk : 1 ≤ k) (b : Bool) : 0 < nArr k t b := by
  obtain ⟨F, hF⟩ := exists_hist_eq (gammaHist k t b) (sum_gammaHist hk b)
  exact Finset.card_pos.mpr ⟨F, by simp [hF]⟩

end Classes

/-! ### `γ` on its classes -/

section Gamma

variable {k t ℓ : ℕ}

theorem gamma_eq_nArr (x : Fin k → Fin (gammaLen k t) → Bool) :
    gamma k t x = ∑ b : Bool, if hist x = gammaHist k t b then 1 / (2 * (nArr k t b : ℝ)) else 0 :=
  rfl

/-- The all-ones column appears once in the class `b = true` and not at all in the other. -/
theorem gammaHist_allOnes (k t : ℕ) (b : Bool) :
    gammaHist k t b (fun _ => true) = if b then 1 else 0 := by
  cases b <;> simp [gammaHist]

/-- The two classes of `γ` have different histograms. -/
theorem gammaHist_inj {b b' : Bool} (h : gammaHist k t b = gammaHist k t b') : b = b' := by
  have h1 := congrFun h fun _ => true
  rw [gammaHist_allOnes, gammaHist_allOnes] at h1
  cases b <;> cases b' <;> simp_all

/-- **`γ` given its bit** ([RY15] Figure 2): on the class `b`, `γ` is uniform with weight
`1 / (2 · #arrangements)`. -/
theorem gamma_of_hist {x : Fin k → Fin (gammaLen k t) → Bool} {b : Bool}
    (hx : hist x = gammaHist k t b) : gamma k t x = 1 / (2 * (nArr k t b : ℝ)) := by
  rw [gamma_eq_nArr, Fintype.sum_bool]
  have hne : ¬ hist x = gammaHist k t (!b) := fun h => by
    have := gammaHist_inj (hx.symm.trans h)
    cases b <;> simp at this
  cases b
  · simp only [Bool.not_false] at hne
    rw [ite_eq_right hne, ite_eq_left hx, zero_add]
  · simp only [Bool.not_true] at hne
    rw [ite_eq_left hx, ite_eq_right hne, add_zero]

/-- `γ` vanishes off its two classes. -/
theorem gamma_eq_zero {x : Fin k → Fin (gammaLen k t) → Bool}
    (hx : ∀ b, hist x ≠ gammaHist k t b) : gamma k t x = 0 := by
  rw [gamma_eq_nArr, Fintype.sum_bool, ite_eq_right (hx true), ite_eq_right (hx false), add_zero]

theorem gamma_nonneg (x : Fin k → Fin (gammaLen k t) → Bool) : 0 ≤ gamma k t x :=
  Finset.sum_nonneg fun b _ => by split_ifs <;> positivity

theorem exists_hist_of_gamma_ne_zero {x : Fin k → Fin (gammaLen k t) → Bool}
    (hx : gamma k t x ≠ 0) : ∃ b, hist x = gammaHist k t b := by
  by_contra h
  push Not at h
  exact hx (gamma_eq_zero h)

/-- `true` if the `k` sets of the block are disjoint, i.e. there is no all-ones column. -/
def isDisj (y : Fin k → Fin ℓ → Bool) : Bool :=
  decide (¬ ∃ u, ∀ p, y p u = true)

theorem isDisj_def (y : Fin k → Fin ℓ → Bool) : isDisj y = decide (¬ ∃ u, ∀ p, y p u = true) :=
  rfl

/-- A block of the class `b` is disjoint exactly when `b = false`. -/
theorem isDisj_of_hist {y : Fin k → Fin ℓ → Bool} {b : Bool} (hy : hist y = gammaHist k t b) :
    isDisj y = !b := by
  have h1 := congrFun hy fun _ => true
  rw [gammaHist_allOnes, hist] at h1
  have hc : (∃ u, ∀ p, y p u = true) ↔
      0 < (univ.filter fun u => (fun p => y p u) = fun _ => true).card := by
    rw [Finset.card_pos]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, by simp only [mem_filter, mem_univ, true_and]; exact funext hu⟩
    · rintro ⟨u, hu⟩
      simp only [mem_filter, mem_univ, true_and] at hu
      exact ⟨u, fun p => congrFun hu p⟩
  rw [h1] at hc
  cases b <;> simp_all [isDisj]

/-- **The class sums of `γ`.** For `k ≥ 1` each class has `γ`-mass `1/2`. -/
theorem sum_gamma_class (hk : 1 ≤ k) (b : Bool) :
    ∑ x : Fin k → Fin (gammaLen k t) → Bool,
      (if hist x = gammaHist k t b then gamma k t x else 0) = 1 / 2 := by
  have h : ∀ x : Fin k → Fin (gammaLen k t) → Bool,
      (if hist x = gammaHist k t b then gamma k t x else 0) =
        if hist x = gammaHist k t b then 1 / (2 * (nArr k t b : ℝ)) else 0 := fun x => by
    split_ifs with hx
    · exact gamma_of_hist hx
    · rfl
  rw [Finset.sum_congr rfl fun x _ => h x, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← nArr_def]
  have hpos : (0 : ℝ) < nArr k t b := by exact_mod_cast nArr_pos hk b
  field_simp

/-- **The disjointness bit of `γ` is a fair coin** ([RY15] proof of Lemma 9): for `k ≥ 1`,
`Pr_γ[isDisj = c] = 1/2`. -/
theorem sum_gamma_isDisj (hk : 1 ≤ k) (c : Bool) :
    ∑ x : Fin k → Fin (gammaLen k t) → Bool,
      (if isDisj x = c then gamma k t x else 0) = 1 / 2 := by
  rw [← sum_gamma_class hk (!c)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : ∃ b, hist x = gammaHist k t b
  · obtain ⟨b, hb⟩ := hx
    rw [isDisj_of_hist hb, hb]
    by_cases hbc : b = !c
    · subst hbc
      simp
    · have h1 : ¬ (!b) = c := fun h => hbc (by rw [← h, Bool.not_not])
      have h2 : ¬ gammaHist k t b = gammaHist k t (!c) := fun h => hbc (gammaHist_inj h)
      rw [ite_eq_right h1, ite_eq_right h2]
  · push Not at hx
    rw [gamma_eq_zero hx]
    simp

/-- **Re-randomization within a class of `γ`.** If `F` is in a class, then
`∑_σ 1[colPerm F σ = G] = ℓ! · 2γ(G) · 1[isDisj G = isDisj F]`: permuting the columns of `F`
uniformly gives `γ` conditioned on the disjointness bit of `F`. -/
theorem sum_colPerm_class (hk : 1 ≤ k) {F : Fin k → Fin (gammaLen k t) → Bool} {b : Bool}
    (hF : hist F = gammaHist k t b) (G : Fin k → Fin (gammaLen k t) → Bool) :
    (∑ σ : Equiv.Perm (Fin (gammaLen k t)), if colPerm F σ = G then (1 : ℝ) else 0) =
      (gammaLen k t).factorial * (2 * gamma k t G) * if isDisj G = isDisj F then 1 else 0 := by
  rw [sum_colPerm, hF, ← nArr_def, isDisj_of_hist hF]
  have hpos : (0 : ℝ) < nArr k t b := by exact_mod_cast nArr_pos hk b
  by_cases hG : hist G = gammaHist k t b
  · rw [ite_eq_left hG, gamma_of_hist hG, isDisj_of_hist hG, ite_eq_left rfl]
    field_simp
  · rw [ite_eq_right hG]
    by_cases hG' : ∃ b', hist G = gammaHist k t b'
    · obtain ⟨b', hb'⟩ := hG'
      have hbb : ¬ (!b') = !b := fun h => hG (by rw [hb', show b' = b by simpa using h])
      rw [isDisj_of_hist hb', ite_eq_right hbb, mul_zero]
    · push Not at hG'
      rw [gamma_eq_zero hG']
      simp

end Gamma

/-- `#{c : Fin m → Bool | #{i | c i = true} = s} = C(m, s)`. -/
theorem card_boolVec_eq_choose (m s : ℕ) :
    (univ.filter fun c : Fin m → Bool => (univ.filter fun i => c i = true).card = s).card =
      m.choose s := by
  have h : (univ.filter fun S : Finset (Fin m) => S.card = s).card = m.choose s := by
    rw [Finset.univ_filter_card_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← h]
  refine Finset.card_nbij' (fun c => univ.filter fun i => c i = true) (fun S i => decide (i ∈ S))
    ?_ ?_ ?_ ?_
  · intro c hc
    simp only [coe_filter, mem_univ, true_and] at hc ⊢
    exact hc
  · intro S hS
    simp only [coe_filter, mem_univ, true_and] at hS ⊢
    simpa using hS
  · intro c _
    funext i
    simp
  · intro S _
    ext i
    simp

end CommunicationComplexity.NOF.DisjRand.Sym
