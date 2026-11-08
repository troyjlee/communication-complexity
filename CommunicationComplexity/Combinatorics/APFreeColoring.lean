import CommunicationComplexity.Probability.HittingSet
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# Colorings without monochromatic 3-term progressions

This is Stage 5 of `NOF_PLAN.md` (route in §2.4). For `L ≥ 1` we color the naturals with
`K` colors so that no color class within `{0, …, L - 1}` contains a nontrivial 3-term arithmetic
progression, with

  `K ≤ ((2L − 1) / r(L)) (ln L + 1) + 1`,   where `r = rothNumberNat`

(`exists_threeAPFree_coloring`). Behrend's bound `r(L) ≥ L e^{−4√(ln L)}`
(`Behrend.roth_lower_bound`) then gives `K ≤ 2 e^{4√(ln L)} (ln L + 1) + 1`
(`exists_threeAPFree_coloring_behrend`). Stage 7 (the Exact-`N` protocol, §2.6) uses the second
bound. This file is pure additive combinatorics and does not mention communication.

**Route** (`NOF_PLAN.md` §2.4):
1. `rothNumberNat_spec` gives a progression-free `A ⊆ range L` with `|A| = r(L) ≥ 1`.
2. Write `L = n + 1`. The translates of `A` are indexed by shifts `u ∈ Fin (2n + 1)`, standing for
   the integer translation `u − n`. The point `z < L` lies in the translate indexed by `u` iff
   `u + a = z + n` for some `a ∈ A`; these `u` form `shifts A n z`, of size at least `|A|`. The
   relation is stated additively, so no truncated subtraction enters the definitions.
3. `exists_hitting_tuple` (`Probability/HittingSet.lean`) gives a tuple `w` of
   `t = ⌈((2n + 1) / |A|)(ln L + 1)⌉₊` shifts meeting every `shifts A n z`, `z < L`.
4. Color `z` by the first `j` with `w j ∈ shifts A n z` (`Fin.find`), and by `0` when no
   selected shift covers `z`. Points `z ≥ L` may be covered too, so their colors are
   unconstrained, and the theorems say nothing about them. Within `range L`, the class of `j`
   lies in the translate `{z | ∃ a ∈ A, z + n = w j + a}`, which is progression-free because
   `x + z = 2y` is translation invariant (`APColoring.threeAPFree_shift`).
-/

namespace CommunicationComplexity

open Finset Real

namespace APColoring

/-- **Translates of progression-free sets are progression-free.** The set
`{z | ∃ a ∈ A, z + n = c + a}` is the translate `A + (c − n)` (in `ℤ`) intersected with `ℕ`,
written without subtraction. -/
theorem threeAPFree_shift {A : Set ℕ} (hA : ThreeAPFree A) (c n : ℕ) :
    ThreeAPFree {z : ℕ | ∃ a ∈ A, z + n = c + a} := by
  rintro x ⟨a₁, ha₁, hx⟩ y ⟨a₂, ha₂, hy⟩ z ⟨a₃, ha₃, hz⟩ hxyz
  have h : a₁ + a₃ = a₂ + a₂ := by omega
  have := hA ha₁ ha₂ ha₃ h
  omega

/-- The shifts `u ∈ Fin (2n + 1)` whose translate of `A` contains `z`: those with `u + a = z + n`
for some `a ∈ A`. The shift `u` stands for the integer translation `u − n`. -/
def shifts (A : Finset ℕ) (n z : ℕ) : Finset (Fin (2 * n + 1)) :=
  univ.filter fun u => ∃ a ∈ A, (u : ℕ) + a = z + n

theorem mem_shifts {A : Finset ℕ} {n z : ℕ} {u : Fin (2 * n + 1)} :
    u ∈ shifts A n z ↔ ∃ a ∈ A, (u : ℕ) + a = z + n := by
  simp [shifts]

/-- For `A ⊆ range (n + 1)` and `z ≤ n`, every `a ∈ A` gives the shift `z + n − a`, an exact
subtraction since `a ≤ n`. So `z` lies in at least `|A|` translates. -/
theorem card_le_card_shifts {A : Finset ℕ} {n z : ℕ} (hA : A ⊆ range (n + 1))
    (hz : z < n + 1) : #A ≤ #(shifts A n z) := by
  refine card_le_card_of_surjOn (fun u : Fin (2 * n + 1) => z + n - (u : ℕ)) ?_
  intro a ha
  have ha' : a < n + 1 := mem_range.1 (hA ha)
  refine ⟨⟨z + n - a, by omega⟩, mem_shifts.2 ⟨a, ha, ?_⟩, ?_⟩
  · simp only
    omega
  · simp only
    omega

end APColoring

open APColoring

/-- **Colorings without monochromatic 3-term progressions.** For `L ≥ 1` there is a coloring
`χ : ℕ → Fin K` with `K ≤ ((2L − 1) / r(L)) (ln L + 1) + 1`, `r = rothNumberNat`, such that every
color class within `{0, …, L − 1}` is free of nontrivial 3-term progressions. -/
theorem exists_threeAPFree_coloring (L : ℕ) (hL : 1 ≤ L) :
    ∃ (K : ℕ) (χ : ℕ → Fin K),
      (K : ℝ) ≤ (2 * (L : ℝ) - 1) / (rothNumberNat L : ℝ) * (Real.log L + 1) + 1 ∧
        ∀ j : Fin K, ThreeAPFree {z : ℕ | z < L ∧ χ z = j} := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  obtain ⟨A, hAL, hAcard, hA⟩ := rothNumberNat_spec (n + 1)
  -- A singleton is progression-free, so `r(L) ≥ 1`.
  have hr : 0 < rothNumberNat (n + 1) :=
    ThreeAPFree.le_rothNumberNat {0} (by rw [coe_singleton]; exact threeAPFree_singleton 0)
      (by simp) rfl
  have hk : 0 < #A := hAcard ▸ hr
  have hlog : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
  set x : ℝ := ((2 * n + 1 : ℕ) : ℝ) / #A * (Real.log ((n + 1 : ℕ) : ℝ) + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  -- A tuple of `⌈x⌉₊` shifts meets every `shifts A n z`, `z < L`.
  obtain ⟨w, hw⟩ := exists_hitting_tuple (N := 2 * n + 1) (t := ⌈x⌉₊) (m := n + 1) (k := #A)
    (Nat.succ_pos _) ((range (n + 1)).image (shifts A n))
    (card_image_le.trans (card_range _).le) hk
    (by
      rintro S hS
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hS
      exact card_le_card_shifts hAL (mem_range.1 hz))
    (Nat.le_ceil x)
  have hcov : ∀ z < n + 1, ∃ j, w j ∈ shifts A n z := fun z hz =>
    hw _ (mem_image_of_mem _ (mem_range.2 hz))
  have ht : 0 < ⌈x⌉₊ := by
    obtain ⟨j, -⟩ := hcov 0 (Nat.succ_pos n)
    exact j.pos
  -- Color `z` by the first index whose shift covers it, and by `0` if no selected shift covers
  -- it. Every `z < L` is covered; points `z ≥ L` may be covered too.
  let χ : ℕ → Fin ⌈x⌉₊ := fun z =>
    if h : ∃ j, w j ∈ shifts A n z then Fin.find _ h else ⟨0, ht⟩
  have hχ : ∀ z < n + 1, w (χ z) ∈ shifts A n z := by
    intro z hz
    have h := hcov z hz
    simp only [χ, h, dite_true]
    exact Fin.find_spec h
  refine ⟨⌈x⌉₊, χ, ?_, ?_⟩
  · have hceil : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
    have hxe : x = (2 * ((n + 1 : ℕ) : ℝ) - 1) / (rothNumberNat (n + 1) : ℝ) *
        (Real.log ((n + 1 : ℕ) : ℝ) + 1) := by
      rw [hx, hAcard]
      push_cast
      ring
    rw [← hxe]
    exact hceil.le
  · intro j
    refine (threeAPFree_shift (A := (A : Set ℕ)) hA (w j) n).mono ?_
    rintro z ⟨hz, hzj⟩
    obtain ⟨a, ha, hua⟩ := mem_shifts.1 (hzj ▸ hχ z hz)
    exact ⟨a, ha, hua.symm⟩

/-- **Behrend form of the coloring.** For `L ≥ 1` there is a coloring `χ : ℕ → Fin K` with
`K ≤ 2 e^{4√(ln L)} (ln L + 1) + 1` such that every color class within `{0, …, L − 1}` is free of
nontrivial 3-term progressions. From `exists_threeAPFree_coloring` and
`Behrend.roth_lower_bound`: `(2L − 1) / r(L) ≤ 2L / (L e^{−4√(ln L)}) = 2 e^{4√(ln L)}`. -/
theorem exists_threeAPFree_coloring_behrend (L : ℕ) (hL : 1 ≤ L) :
    ∃ (K : ℕ) (χ : ℕ → Fin K),
      (K : ℝ) ≤ 2 * Real.exp (4 * Real.sqrt (Real.log L)) * (Real.log L + 1) + 1 ∧
        ∀ j : Fin K, ThreeAPFree {z : ℕ | z < L ∧ χ z = j} := by
  obtain ⟨K, χ, hK, hχ⟩ := exists_threeAPFree_coloring L hL
  refine ⟨K, χ, hK.trans ?_, hχ⟩
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hLr
  set s := Real.sqrt (Real.log L)
  have hroth : (L : ℝ) * exp (-4 * s) ≤ rothNumberNat L := Behrend.roth_lower_bound
  have hrpos : (0 : ℝ) < rothNumberNat L := lt_of_lt_of_le (by positivity) hroth
  have hexp : exp (4 * s) * exp (-4 * s) = 1 := by
    rw [← Real.exp_add]
    simp
  have key : (2 * (L : ℝ) - 1) / rothNumberNat L ≤ 2 * exp (4 * s) := by
    rw [div_le_iff₀ hrpos]
    calc 2 * (L : ℝ) - 1 ≤ 2 * L * (exp (4 * s) * exp (-4 * s)) := by
          rw [hexp]
          linarith
      _ = 2 * exp (4 * s) * (L * exp (-4 * s)) := by ring
      _ ≤ 2 * exp (4 * s) * rothNumberNat L := by gcongr
  gcongr

end CommunicationComplexity
