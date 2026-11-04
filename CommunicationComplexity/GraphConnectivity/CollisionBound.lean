import CommunicationComplexity.GraphConnectivity.ShrinkRectangle
import CommunicationComplexity.Combinatorics.CycleSurgery

/-!
# Collision multiplicities: Lemma 4.5

Let `A × B` be a 1-rectangle of `BConn (n + 1)`, let `a u = v` for some `a ∈ A`, and let `b ∈ B`.
Lemma 4.5 bounds how many `b' ∈ B` share `b`'s shortcut:
`|{b' ∈ B | b'_{(u,v)} = b_{(u,v)}}| ≤ |𝒲_{(u, b⁻¹ v)}(b)| + 1`.

Put `z = b⁻¹ v`. By `spliceOut_eq_cases`, such a `b'` is either `b` itself, or
`b * (swap u z * swap u w)` with `w = b'⁻¹ v ≠ z`. In the second case `b'` determines `w`. The
pair `(a, b')` is accepted for every `a ∈ A`, so three-cycle surgery
(`inCyclicOrder_of_isFullCycle_threeCycle`) gives `(w u z)` along `b⁻¹ a` for every `a ∈ A`. That
is, `w ∈ 𝒲_{(u,z)}(b)`. For `n = 0` there is only one permutation, and the bound is trivial.
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv

variable {n : ℕ}

/-- **Lemma 4.5.** Let `A × B` be a 1-rectangle of `BConn (n + 1)`, let `a u = v` for some
`a ∈ A`, and let `b ∈ B`. Then at most `|𝒲_{(u, b⁻¹ v)}(b)| + 1` elements of `B` share `b`'s
shrunk image. -/
theorem card_shrink_fiber_le {A B : Finset (Perm (Fin (n + 1)))}
    (hR : IsMonoRect (BConn (n + 1)) true (A : Set (Perm (Fin (n + 1))))
      (B : Set (Perm (Fin (n + 1)))))
    {u v : Fin (n + 1)} (hv : ∃ a ∈ A, a u = v) {b : Perm (Fin (n + 1))} (hb : b ∈ B) :
    (B.filter fun b' => shrink u v b' = shrink u v b).card ≤
      (compatibleSet A b u (b⁻¹ v)).ncard + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · calc _ ≤ 1 := Finset.card_le_one.2 fun x _ y _ => Equiv.ext fun i => Fin.subsingleton_one.elim (x i) (y i)
      _ ≤ _ := Nat.le_add_left 1 _
  obtain ⟨a₀, ha₀, ha₀u⟩ := hv
  have hne : ∀ {b'}, b' ∈ B → b' u ≠ v := fun hb' =>
    ha₀u ▸ apply_ne_of_isMonoRect hn hR (Finset.mem_coe.2 ha₀) (Finset.mem_coe.2 hb') u
  set z := b⁻¹ v with hz
  have hzu : z ≠ u := fun h => hne hb (by rw [← h, hz]; simp)
  set W := compatibleSet A b u z with hW
  have hsub : ((B.filter fun b' => shrink u v b' = shrink u v b : Finset _) :
      Set (Perm (Fin (n + 1)))) ⊆ insert b ((fun w => b * (swap u z * swap u w)) '' W) := by
    intro b' hb'
    obtain ⟨hb'B, hshr⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb')
    rcases spliceOut_eq_cases (hne hb) (hne hb'B) (spliceOut_eq_of_shrink_eq hshr).symm with
      h | ⟨hwz, heq⟩
    · rw [h]
      exact Set.mem_insert _ _
    · have hwu : b'⁻¹ v ≠ u := fun h => hne hb'B (by rw [← h]; simp)
      refine Set.mem_insert_of_mem _ ⟨b'⁻¹ v, ⟨hwu, hwz, fun a ha => ?_⟩, heq.symm⟩
      have hfull : IsFullCycle (b⁻¹ * a) :=
        (bconn_value_eq_true_iff a b).1 (hR a (Finset.mem_coe.2 ha) b (Finset.mem_coe.2 hb)
          (Set.mem_univ _))
      have hfull' : IsFullCycle (b'⁻¹ * a) :=
        (bconn_value_eq_true_iff a b').1 (hR a (Finset.mem_coe.2 ha) b' (Finset.mem_coe.2 hb'B)
          (Set.mem_univ _))
      rw [heq, mul_inv_rev, mul_assoc] at hfull'
      exact inCyclicOrder_of_isFullCycle_threeCycle hfull (Ne.symm hwu) (Ne.symm hzu) hwz hfull'
  calc (B.filter fun b' => shrink u v b' = shrink u v b).card
      = ((B.filter fun b' => shrink u v b' = shrink u v b : Finset _) :
          Set (Perm (Fin (n + 1)))).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ (insert b ((fun w => b * (swap u z * swap u w)) '' W)).ncard := Set.ncard_le_ncard hsub
    _ ≤ ((fun w => b * (swap u z * swap u w)) '' W).ncard + 1 := Set.ncard_insert_le _ _
    _ ≤ W.ncard + 1 := Nat.add_le_add_right (Set.ncard_image_le (Set.toFinite W)) 1

end CommunicationComplexity.GraphConnectivity
