import CommunicationComplexity.Combinatorics.FullCycle

/-!
# Deleting a vertex from a bijection

`spliceOut e u v : {x // x ≠ u} ≃ {y // y ≠ v}` deletes `u` from the domain and `v` from the
codomain of `e : α ≃ β`. It sends `x` to `e x`, except that the point sent to `v` is sent to
`e u` instead. No hypothesis is needed. If `e x = v` with `x ≠ u`, then `e u ≠ v`, since
otherwise `e u = e x`.

This covers both operations of Lemma 4.4 (Zhang, Section 4.1). If `a u = v`, then `spliceOut a u v`
is the restriction `a_{(u,v)}`. For any `b`, `spliceOut b u v` is the shortcut `b_{(u,v)}`, which
redirects `b⁻¹ v` to `b u`.

## Main results

* `spliceOut_trans_symm`: if `a u = v`, the relative map `b_{(u,v)}⁻¹ ∘ a_{(u,v)}` is the
  splice of `b⁻¹ * a` at `u`;
* `IsFullCycle.spliceOut`: deleting a vertex from a full cycle leaves a full cycle.
-/

namespace CommunicationComplexity

open Equiv

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Delete `u` from the domain and `v` from the codomain of `e`. The point `x` goes to `e x`,
except that the point sent to `v` goes to `e u` instead. -/
def spliceOut (e : α ≃ β) (u : α) (v : β) : {x // x ≠ u} ≃ {y // y ≠ v} where
  toFun x := ⟨if e x = v then e u else e x, by
    split_ifs with h
    · intro h'
      exact x.2 (e.injective (h'.trans h.symm)).symm
    · exact h⟩
  invFun y := ⟨if e.symm y = u then e.symm v else e.symm y, by
    split_ifs with h
    · intro h'
      exact y.2 (e.symm.injective (h.trans h'.symm))
    · exact h⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    by_cases h : e x = v
    · simp [h, Equiv.symm_apply_eq]
    · simp [h, x.2]
  right_inv y := by
    apply Subtype.ext
    dsimp only
    by_cases h : e.symm y = u
    · have hy : (y : β) = e u := by rw [← h, Equiv.apply_symm_apply]
      simp [hy]
    · simp [h, y.2]

theorem spliceOut_apply (e : α ≃ β) (u : α) (v : β) (x : {x // x ≠ u}) :
    (spliceOut e u v x : β) = if e x = v then e u else e x := rfl

theorem spliceOut_symm_apply (e : α ≃ β) (u : α) (v : β) (y : {y // y ≠ v}) :
    ((spliceOut e u v).symm y : α) = if e.symm y = u then e.symm v else e.symm y := rfl

/-- If `e u = v`, splicing is restriction. -/
theorem spliceOut_apply_of_apply_eq {e : α ≃ β} {u : α} {v : β} (he : e u = v)
    (x : {x // x ≠ u}) : (spliceOut e u v x : β) = e x := by
  rw [spliceOut_apply, ite_eq_right]
  intro h
  exact x.2 (e.injective (h.trans he.symm))

/-- **The relative map of Lemma 4.4.** If `a u = v`, then `b_{(u,v)}⁻¹ ∘ a_{(u,v)}` is the
splice of `b⁻¹ ∘ a` at `u`: the cycle `b⁻¹ a` with `u` deleted. -/
theorem spliceOut_trans_symm {a b : α ≃ β} {u : α} {v : β} (ha : a u = v) :
    (spliceOut a u v).trans (spliceOut b u v).symm = spliceOut (a.trans b.symm) u u := by
  ext x
  rw [Equiv.trans_apply, spliceOut_symm_apply, spliceOut_apply_of_apply_eq ha, spliceOut_apply]
  simp only [Equiv.trans_apply, ha]

/-- **Deleting a vertex from a full cycle leaves a full cycle.** Starting from `c u`, the
spliced map walks `c u, c² u, …, c^{n-1} u` and then returns to `c u`. -/
theorem IsFullCycle.spliceOut [Fintype α] {c : Perm α} (hc : IsFullCycle c) (u : α) :
    IsFullCycle (CommunicationComplexity.spliceOut c u u) := by
  set c' : Perm {x // x ≠ u} := CommunicationComplexity.spliceOut c u u
  rw [isFullCycle_iff_forall_sameCycle]
  intro x y
  have hcard : 1 < Fintype.card α := by
    rw [Fintype.one_lt_card_iff]
    exact ⟨x, u, x.2⟩
  have hcu : c u ≠ u := hc.apply_ne hcard u
  -- The orbit of `c u` under `c'` runs through `c^(m + 1) u` for `m + 1 < card α`.
  have walk : ∀ m : ℕ, m + 1 < Fintype.card α → ((c' ^ m) ⟨c u, hcu⟩ : α) = (c ^ (m + 1)) u := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [pow_succ', Perm.mul_apply, spliceOut_apply, ih (by omega)]
      have hne : c ((c ^ (m + 1)) u) ≠ u := by
        intro h
        have : (c ^ (m + 2)) u = (c ^ 0) u := by
          rw [pow_zero, Perm.one_apply, show m + 2 = (m + 1) + 1 from rfl, pow_succ',
            Perm.mul_apply]
          exact h
        exact absurd (hc.pow_apply_inj u hm (by omega) this) (by omega)
      rw [ite_eq_right hne, ← Perm.mul_apply, ← pow_succ']
  -- Every point other than `u` lies on that orbit.
  have reach : ∀ p : {x // x ≠ u}, c'.SameCycle ⟨c u, hcu⟩ p := by
    intro p
    obtain ⟨k, hk, hkp⟩ := hc.exists_pow_eq u p
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact p.2 (by simpa using hkp.symm)
    refine ⟨((k - 1 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast]
    apply Subtype.ext
    rw [walk (k - 1) (by omega), Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk0), hkp]
  exact (reach x).symm.trans (reach y)

/-- **Shortcut collisions** (Lemma 4.5). Let `b u ≠ v` and `b' u ≠ v`, and suppose `b` and `b'`
have the same shortcut at `(u, v)`. Put `z = b⁻¹ v` and `w = b'⁻¹ v`. Then either `b' = b`, or
`w ≠ z` and `b' = b * τ`, where `τ = swap u z * swap u w` is the 3-cycle `u ↦ w ↦ z ↦ u`. -/
theorem spliceOut_eq_cases {b b' : Perm α} {u v : α} (hbu : b u ≠ v) (hb'u : b' u ≠ v)
    (h : spliceOut b u v = spliceOut b' u v) :
    b' = b ∨ (b'⁻¹ v ≠ b⁻¹ v ∧ b' = b * (swap u (b⁻¹ v) * swap u (b'⁻¹ v))) := by
  set z := b⁻¹ v with hz
  set w := b'⁻¹ v with hw
  have hbz : b z = v := by simp [hz]
  have hb'w : b' w = v := by simp [hw]
  have hzu : z ≠ u := fun h' => hbu (h' ▸ hbz)
  have hwu : w ≠ u := fun h' => hb'u (h' ▸ hb'w)
  have hbv : ∀ x, b x = v ↔ x = z := fun x => ⟨fun h' => b.injective (h'.trans hbz.symm),
    fun h' => h' ▸ hbz⟩
  have hb'v : ∀ x, b' x = v ↔ x = w := fun x => ⟨fun h' => b'.injective (h'.trans hb'w.symm),
    fun h' => h' ▸ hb'w⟩
  have hpt : ∀ x (hx : x ≠ u),
      (if b x = v then b u else b x) = (if b' x = v then b' u else b' x) := fun x hx => by
    simpa [spliceOut_apply] using congrArg Subtype.val (Equiv.congr_fun h ⟨x, hx⟩)
  by_cases hwz : w = z
  · left
    have hu : b' u = b u := by
      have := hpt z hzu
      rwa [ite_eq_left hbz, ite_eq_left ((hb'v z).2 hwz.symm), eq_comm] at this
    ext x
    by_cases hxu : x = u
    · rw [hxu, hu]
    by_cases hxz : x = z
    · rw [hxz, hbz, (hb'v z).2 hwz.symm]
    have := hpt x hxu
    rwa [ite_eq_right (mt (hbv x).1 hxz), ite_eq_right (mt (hb'v x).1 (hwz ▸ hxz)),
      eq_comm] at this
  · right
    refine ⟨hwz, ?_⟩
    ext x
    rw [Perm.mul_apply, Perm.mul_apply]
    by_cases hxu : x = u
    · subst hxu
      rw [swap_apply_left, swap_apply_of_ne_of_ne hwu hwz]
      have := hpt w hwu
      rwa [ite_eq_right (mt (hbv w).1 hwz), ite_eq_left hb'w, eq_comm] at this
    by_cases hxw : x = w
    · subst hxw
      rw [swap_apply_right, swap_apply_left, hb'w, hbz]
    by_cases hxz : x = z
    · subst hxz
      rw [swap_apply_of_ne_of_ne hzu (Ne.symm hwz), swap_apply_right]
      have := hpt z hzu
      rwa [ite_eq_left hbz, ite_eq_right (mt (hb'v z).1 (Ne.symm hwz)), eq_comm] at this
    rw [swap_apply_of_ne_of_ne hxu hxw, swap_apply_of_ne_of_ne hxu hxz]
    have := hpt x hxu
    rwa [ite_eq_right (mt (hbv x).1 hxz), ite_eq_right (mt (hb'v x).1 hxw), eq_comm] at this

end CommunicationComplexity
