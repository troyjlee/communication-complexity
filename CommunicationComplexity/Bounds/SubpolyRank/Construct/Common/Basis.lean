import CommunicationComplexity.Bounds.SubpolyRank.Construct.Common.Monomial
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Cycle

/-!
# Common facts about the coordinates of `V⁺` (§4.3)

The coordinates of `V = ℝⁿ` are the positive-degree base monomials of grade at most `g₀`
(`bmon`, Luo §4.3, lines 584–585), and `omon` extends them by the unit `none ↦ 0`
(`Construct/Maps.lean`). These facts are shared by the files of the construction; each was proved
more than once before the consolidation pass of milestone 6.

* `bmon_mem`, `bmon_injective`, `mdeg_bmon_pos`, `bmon_ne_zero`;
* `omon_none`, `omon_some`, `omon_injective`, `omon_eq_zero_off` (the coordinates are supported
  on the base), `mgrade_omon_le` (their grades are at most `g₀`);
* `dc_ideal`: `V` is an ideal, `e_i e_j` has no unit component;
* `wPoly_support`: the polynomial `W` of `Construct/Cycle.lean` is supported on the monomials of
  the preceding fit.
-/

namespace CommunicationComplexity.SubpolyRank.Construct

variable {τ : Type} [Fintype τ] [DecidableEq τ]

section Base

variable (gr : τ → ℕ) (base : Finset τ) (g : ℕ)

theorem bmon_mem (i : Fin (nB gr base g)) : bmon gr base g i ∈ monSet gr base g :=
  ((Fintype.equivFin (Mon gr base g)).symm i).2

theorem bmon_injective : Function.Injective (bmon gr base g) := fun _ _ h =>
  (Fintype.equivFin (Mon gr base g)).symm.injective (Subtype.ext h)

theorem mdeg_bmon_pos (i : Fin (nB gr base g)) : 0 < mdeg (bmon gr base g i) :=
  mdeg_pos_of_mem (bmon_mem gr base g i)

theorem bmon_ne_zero (i : Fin (nB gr base g)) : bmon gr base g i ≠ 0 := fun h => by
  have := mdeg_bmon_pos gr base g i
  rw [h, mdeg_zero] at this
  exact lt_irrefl _ this

@[simp] theorem omon_none : omon gr base g none = 0 := rfl

@[simp] theorem omon_some (i : Fin (nB gr base g)) : omon gr base g (some i) = bmon gr base g i :=
  rfl

theorem omon_injective : Function.Injective (omon gr base g) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j => exact absurd h.symm (bmon_ne_zero gr base g j)
  | some i =>
    cases b with
    | none => exact absurd h (bmon_ne_zero gr base g i)
    | some j => rw [bmon_injective gr base g h]

/-- The coordinate monomials are supported on the base. -/
theorem omon_eq_zero_off (o : Option (Fin (nB gr base g))) {v : τ} (hv : v ∉ base) :
    omon gr base g o v = 0 := by
  cases o with
  | none => rfl
  | some i =>
    have h := Fintype.mem_piFinset.1 (Finset.mem_filter.1 (bmon_mem gr base g i)).1 v
    rw [ite_eq_right hv, Finset.mem_singleton] at h
    exact h

/-- The coordinate monomials have grade at most `g`. -/
theorem mgrade_omon_le (o : Option (Fin (nB gr base g))) : mgrade gr (omon gr base g o) ≤ g := by
  cases o with
  | none => simp [omon, mgrade]
  | some i => exact (Finset.mem_filter.1 (bmon_mem gr base g i)).2.2

/-- `V` is an ideal: the product of two coordinates of `V` has no unit component. -/
theorem dc_ideal (i : Fin (nB gr base g)) (j : Option (Fin (nB gr base g))) :
    dc gr base g (some i) j none = 0 := by
  cases j with
  | none => simp [dc]
  | some j => rfl

end Base

section Cycle

variable (gr : τ → ℕ) (base : Finset τ) (cs : ℝ) (r jp : ℕ)

/-- `W` is supported on the monomials of the preceding fit. -/
theorem wPoly_support (w : EuclideanSpace ℝ (Mon gr base (pG cs r jp))) (a : ℝ) (ν : τ → ℕ)
    (hν : wPoly gr base cs r jp w a ν ≠ 0) : ν ∈ monSet gr base (pG cs r jp) := by
  by_contra h
  exact hν (by simp [wPoly, h])

end Cycle

end CommunicationComplexity.SubpolyRank.Construct
