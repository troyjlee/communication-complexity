import CommunicationComplexity.Combinatorics.CyclicOrder

/-!
# Three-cycle surgery

This is used in Lemma 4.5 (Zhang, Section 4.1). Let `c` be a full cycle and `u, w, z` distinct.
Let `τ = swap u z * swap u w` be the 3-cycle `u ↦ w ↦ z ↦ u`, so that `τ⁻¹` is `u ↦ z ↦ w ↦ u`.
If `u, w, z` follow the order `(u w z)` along `c`, then `τ⁻¹ * c` is not a full cycle: the orbit
of `u` closes up before it reaches `z`. So if `τ⁻¹ * c` is a full cycle, the order must be the
other one, `(u z w)`, which is the same as `(w u z)`.

Only this direction is needed for the inequality of Lemma 4.5. The converse, that the
compatible order keeps a single cycle, is the paper's remark that the bound is attained. It is
not formalized here, but `CommunicationComplexityChecks` checks it on an example.
-/

namespace CommunicationComplexity

open Equiv

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Three-cycle surgery.** Let `c` be a full cycle and `u, w, z` distinct. If
`(swap u z * swap u w)⁻¹ * c` is still a full cycle, then `(w u z)` is in cyclic order along
`c`. -/
theorem inCyclicOrder_of_isFullCycle_threeCycle {c : Perm α} (hc : IsFullCycle c) {u w z : α}
    (huw : u ≠ w) (huz : u ≠ z) (hwz : w ≠ z)
    (h : IsFullCycle ((swap u z * swap u w)⁻¹ * c)) : InCyclicOrder c w u z := by
  rcases inCyclicOrder_total hc huw huz hwz with h1 | h1
  · exfalso
    obtain ⟨-, -, -, i, j, hij, hi, hj⟩ := h1
    set c' := (swap u z * swap u w)⁻¹ * c with hc'
    have hτ : ∀ y, ((swap u z * swap u w)⁻¹ : Perm α) y = swap u w (swap u z y) := by
      intro y
      rw [mul_inv_rev, swap_inv, swap_inv, Perm.mul_apply]
    have hij' : (i : ℕ) < j := hij
    have hjn := j.isLt
    have hi0 : (i : ℕ) ≠ 0 := by
      intro h0
      apply huw
      rw [← hi, h0, pow_zero, Perm.one_apply]
    -- The `c'`-orbit of `u` stays among `c^k u` with `k < i`.
    have stay : ∀ m : ℕ, ∃ k < (i : ℕ), (c' ^ m) u = (c ^ k) u := by
      intro m
      induction m with
      | zero => exact ⟨0, Nat.pos_of_ne_zero hi0, by simp⟩
      | succ m ih =>
        obtain ⟨k, hk, hkeq⟩ := ih
        have hstep : (c' ^ (m + 1)) u = swap u w (swap u z ((c ^ (k + 1)) u)) := by
          rw [pow_succ', Perm.mul_apply, hkeq, hc', Perm.mul_apply, hτ, pow_succ' c k,
            Perm.mul_apply]
        rw [hstep]
        by_cases hk1 : k + 1 = i
        · refine ⟨0, Nat.pos_of_ne_zero hi0, ?_⟩
          rw [hk1, hi, swap_apply_of_ne_of_ne huw.symm hwz, swap_apply_right, pow_zero,
            Perm.one_apply]
        · have hne : ∀ l < Fintype.card α, l ≠ k + 1 → (c ^ (k + 1)) u ≠ (c ^ l) u := by
            intro l hl hlk heq
            exact hlk (hc.pow_apply_inj u hl (by omega) heq.symm)
          have hu' : (c ^ (k + 1)) u ≠ u := by
            simpa using hne 0 (by omega) (by omega)
          have hw' : (c ^ (k + 1)) u ≠ w := hi ▸ hne i i.isLt (Ne.symm hk1)
          have hz' : (c ^ (k + 1)) u ≠ z := hj ▸ hne j hjn (by omega)
          refine ⟨k + 1, by omega, ?_⟩
          rw [swap_apply_of_ne_of_ne hu' hz', swap_apply_of_ne_of_ne hu' hw']
    obtain ⟨m, hm⟩ := ((isFullCycle_iff_forall_sameCycle.1 h) u z).exists_nat_pow_eq
    obtain ⟨k, hk, hkeq⟩ := stay m
    have := hc.pow_apply_inj u (by omega) hjn (hkeq.symm.trans (hm.trans hj.symm))
    omega
  · exact (h1.rotate hc).rotate hc

end CommunicationComplexity
