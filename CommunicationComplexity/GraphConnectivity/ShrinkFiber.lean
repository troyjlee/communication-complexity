import CommunicationComplexity.GraphConnectivity.RandomizedInterfaces

/-!
# Equation (5): fibers of `shrink`

This file proves the target statement `ShrinkFiberBound` of `RandomizedInterfaces.lean`, which
is equation (5) of Zhang, Section 5.1: for all `u, v` and `b`, at most `n + 1` permutations
`b'` of `Fin (n + 1)` have `shrink u v b' = shrink u v b`. Unlike Lemma 4.5
(`card_shrink_fiber_le`) there is no rectangle, and `b u = v` is allowed.

## Main results

* `eq_of_shrink_eq_of_apply_eq`: `shrink u v b'` together with the value `b' u` determines `b'`;
* `shrinkFiberBound`: equation (5).

## Proof outline

`shrink u v b'` determines the splice `spliceOut b' u v` (`spliceOut_eq_of_shrink_eq`). Let
`b'` and `b''` have the same splice and `b' u = b'' u`, and let `x ≠ u`. The splice sends `x` to
`b' x` unless `b' x = v`, in which case it sends `x` to `b' u`. If exactly one of `b' x`, `b'' x`
equals `v`, say `b' x = v`, then the splices give `b'' x = b' u = b'' u`, so `x = u`, which is
impossible. Otherwise the splices give `b' x = b'' x` directly. Hence `b' ↦ b' u` is injective on
each fiber, and a fiber has at most `|Fin (n + 1)| = n + 1` elements.
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv

variable {n : ℕ}

/-- `shrink u v b'` and the value `b' u` together determine `b'`. -/
theorem eq_of_shrink_eq_of_apply_eq {u v : Fin (n + 1)} {p q : Perm (Fin (n + 1))}
    (h : shrink u v p = shrink u v q) (hu : p u = q u) : p = q := by
  have hs := spliceOut_eq_of_shrink_eq h
  refine Equiv.ext fun x => ?_
  by_cases hx : x = u
  · rw [hx, hu]
  have hpt : (if p x = v then p u else p x) = (if q x = v then q u else q x) := by
    simpa [spliceOut_apply] using congrArg Subtype.val (Equiv.congr_fun hs ⟨x, hx⟩)
  by_cases hp : p x = v
  · by_cases hq : q x = v
    · rw [hp, hq]
    · rw [ite_eq_left hp, ite_eq_right hq, hu] at hpt
      exact absurd (q.injective hpt).symm hx
  · by_cases hq : q x = v
    · rw [ite_eq_right hp, ite_eq_left hq, ← hu] at hpt
      exact absurd (p.injective hpt) hx
    · rwa [ite_eq_right hp, ite_eq_right hq] at hpt

/-- **Equation (5)**, the target statement of `RandomizedInterfaces.lean`. Every fiber of
`shrink u v` on `Perm (Fin (n + 1))` has at most `n + 1` elements, for all `u`, `v`, including
fibers through permutations `b` with `b u = v`. -/
theorem shrinkFiberBound : ShrinkFiberBound := by
  intro n u v b
  calc (Finset.univ.filter fun b' : Perm (Fin (n + 1)) => shrink u v b' = shrink u v b).card
      ≤ (Finset.univ : Finset (Fin (n + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun b' => b' u) (fun _ _ => Finset.mem_univ _) ?_
        intro p hp q hq hpq
        have hp' := (Finset.mem_filter.1 hp).2
        have hq' := (Finset.mem_filter.1 hq).2
        exact eq_of_shrink_eq_of_apply_eq (hp'.trans hq'.symm) hpq
    _ = n + 1 := by rw [Finset.card_univ, Fintype.card_fin]

end CommunicationComplexity.GraphConnectivity
