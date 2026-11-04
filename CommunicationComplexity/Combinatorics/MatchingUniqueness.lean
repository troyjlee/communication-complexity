import CommunicationComplexity.Combinatorics.FullCycle
import CommunicationComplexity.Combinatorics.CyclicOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Uniqueness of forward matchings

This is the combinatorial core of the reconstruction step in the proof of Lemma 4.6 (Zhang,
Section 4.1; plan §4.D, part 3). The paper cuts the cycle `C` just before a witness `w`, giving
a linear order of the vertices. The edges `(u, C u)` of one colour class then go forward by
exactly one step, while every edge of that colour goes forward. Hence the cycle's edges are the
only perfect matching between their endpoint sets that uses edges of that colour.

* `matching_eqOn_of_rank` is the abstract form, with an injective integer rank. Rank differences
  are integers, so subtraction is never truncated. The forward matching has differences summing
  to `|U|`. Any other forward matching between the same sets has the same sum with every
  difference at least `1`, so all differences equal `1`.
* `matching_eqOn_of_cyclicOrder` is the cycle form. A potential edge `(u, v)` is compatible with
  the witness `w` along `C` (`EdgeCompatible`) when `u ≠ v` and either `w = u` or `(w u v)` is in
  cyclic order along `C`. This is what the paper's condition `w ∈ 𝒲_{(u,v)}(b) ∪ {u}` gives for
  the cycle `C = b⁻¹ a`. The wraparound is handled by `not_edgeCompatible_right_self`: an edge
  entering `w` is never compatible.
-/

namespace CommunicationComplexity

open Equiv

/-- **Forward matchings are unique (rank form).** Let `rank` be injective, and let `σ` and `τ`
both map `U` bijectively onto `V`. If `σ` raises the rank by exactly one on `U` and `τ` raises it
on `U`, then `τ = σ` on `U`. -/
theorem matching_eqOn_of_rank {α : Type*} (rank : α → ℤ) (hrank : Function.Injective rank)
    {U V : Finset α} {σ τ : α → α} (hσ : Set.BijOn σ U V) (hτ : Set.BijOn τ U V)
    (hσr : ∀ u ∈ U, rank (σ u) = rank u + 1) (hτr : ∀ u ∈ U, rank u < rank (τ u)) :
    ∀ u ∈ U, τ u = σ u := by
  have hτsum : ∑ u ∈ U, rank (τ u) = ∑ v ∈ V, rank v :=
    Finset.sum_nbij τ (fun _ ha => hτ.mapsTo ha) hτ.injOn hτ.surjOn fun _ _ => rfl
  have hσsum : ∑ u ∈ U, rank (σ u) = ∑ v ∈ V, rank v :=
    Finset.sum_nbij σ (fun _ ha => hσ.mapsTo ha) hσ.injOn hσ.surjOn fun _ _ => rfl
  have hzero : ∑ u ∈ U, (rank (τ u) - (rank u + 1)) = 0 := by
    rw [Finset.sum_sub_distrib, hτsum, ← hσsum, Finset.sum_congr rfl hσr, sub_self]
  have hnonneg : ∀ u ∈ U, 0 ≤ rank (τ u) - (rank u + 1) := fun u hu => by
    have := hτr u hu
    omega
  intro u hu
  have h := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hzero u hu
  exact hrank (by rw [hσr u hu]; omega)

variable {α : Type*} [Fintype α]

/-- A potential edge `(u, v)` is compatible with the witness `w` along `C` when `u ≠ v` and
either `w = u` or `w, u, v` follow the cyclic order `(w u v)` along `C`. Use it only for a full
cycle `C`. -/
def EdgeCompatible (C : Perm α) (w u v : α) : Prop :=
  u ≠ v ∧ (w = u ∨ InCyclicOrder C w u v)

instance [DecidableEq α] (C : Perm α) (w u v : α) : Decidable (EdgeCompatible C w u v) := by
  unfold EdgeCompatible
  infer_instance

/-- **Wraparound.** An edge entering the witness is never compatible with it. -/
theorem not_edgeCompatible_right_self (C : Perm α) (w u : α) : ¬ EdgeCompatible C w u w := by
  rintro ⟨hne, rfl | h⟩
  · exact hne rfl
  · exact h.2.1 rfl

/-- **Forward matchings are unique (cycle form).** Let `C` be a full cycle and `w` a witness.
Suppose `C` maps `U` bijectively onto `V` and every edge `(u, C u)`, `u ∈ U`, is compatible with
`w`. Then every `τ` that maps `U` bijectively onto `V` with compatible edges agrees with `C` on
`U`. -/
theorem matching_eqOn_of_cyclicOrder {C : Perm α} (hC : IsFullCycle C) (w : α)
    {U V : Finset α} (hCUV : Set.BijOn C U V) (hCc : ∀ u ∈ U, EdgeCompatible C w u (C u))
    {τ : α → α} (hτ : Set.BijOn τ U V) (hτc : ∀ u ∈ U, EdgeCompatible C w u (τ u)) :
    ∀ u ∈ U, τ u = C u := by
  -- The position of each point after `w`, which is unique below `Fintype.card α`.
  choose pos hpos_lt hpos using hC.exists_pow_eq w
  have pos_unique : ∀ {k : ℕ} {x : α}, k < Fintype.card α → (C ^ k) w = x → pos x = k :=
    fun hk hx => hC.pow_apply_inj w (hpos_lt _) hk ((hpos _).trans hx.symm)
  have hrank : Function.Injective fun x => (pos x : ℤ) := by
    intro x y hxy
    have : pos x = pos y := by exact_mod_cast (show (pos x : ℤ) = pos y from hxy)
    rw [← hpos x, ← hpos y, this]
  -- Compatible edges go forward.
  have forward : ∀ {u v : α}, EdgeCompatible C w u v → pos u < pos v := by
    rintro u v ⟨hne, rfl | ⟨-, -, -, i, j, hij, hi, hj⟩⟩
    · -- Here `u` is the witness `w` itself, at position `0`.
      have h0 : pos w = 0 := pos_unique (Fintype.card_pos_iff.2 ⟨w⟩) (by simp)
      rw [h0, Nat.pos_iff_ne_zero]
      intro hv
      exact hne (by rw [← hpos v, hv]; simp)
    · rw [pos_unique i.isLt hi, pos_unique j.isLt hj]
      exact hij
  -- The cycle's own compatible edges go forward by exactly one step.
  have step : ∀ u ∈ U, pos (C u) = pos u + 1 := by
    intro u hu
    have hCw : C u ≠ w := fun h => not_edgeCompatible_right_self C w u (h ▸ hCc u hu)
    have happly : (C ^ (pos u + 1)) w = C u := by
      rw [pow_succ', Perm.mul_apply, hpos]
    have hlt : pos u + 1 < Fintype.card α := by
      rcases Nat.lt_or_ge (pos u + 1) (Fintype.card α) with h | h
      · exact h
      · have : pos u + 1 = Fintype.card α := le_antisymm (hpos_lt u) h
        exact absurd (by rw [← happly, this, hC.pow_card_apply]) hCw
    exact pos_unique hlt happly
  exact matching_eqOn_of_rank (fun x => (pos x : ℤ)) hrank hCUV hτ
    (fun u hu => by simp [step u hu]) (fun u hu => by exact_mod_cast forward (hτc u hu))

end CommunicationComplexity
