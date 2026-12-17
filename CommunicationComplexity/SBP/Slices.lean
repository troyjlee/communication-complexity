import CommunicationComplexity.SBP.Marginals

/-!
# Sampling without replacement

The uniform law on each Hamming slice is exchangeable. For an assignment
on `s` and a fresh index, sum the possible extensions over all coordinates.
At most `s.card` copies of the old event come from the fixed positions.
This gives bounds without dividing by a possibly zero event probability.
-/

namespace CommunicationComplexity.SBP.Counting

open Finset
variable {m k : ℕ}

/-- Hamming weight of a Boolean string. -/
def weight (x : Bits (Fin m)) : ℕ := (univ.filter fun i => x i = true).card

theorem weight_permute (x : Bits (Fin m)) (σ : Equiv.Perm (Fin m)) :
    weight (x ∘ σ) = weight x := by
  simp only [weight, card_filter, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => if x i = true then (1 : ℕ) else 0)

private theorem slice_nonempty (hk : k ≤ m) :
    (univ.filter (fun x : Bits (Fin m) => weight x = k)).Nonempty := by
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (by simpa using hk)
  refine ⟨fun i => decide (i ∈ s), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  simpa [weight] using hs

noncomputable def slice (hk : k ≤ m) : FinDist (Bits (Fin m)) :=
  FinDist.uniform _ (slice_nonempty hk)

theorem slice_support {hk : k ≤ m} {x : Bits (Fin m)} (hx : (slice hk).prob x ≠ 0) :
    weight x = k :=
  (mem_filter.mp (FinDist.mem_of_uniform_prob_ne_zero hx)).2

private theorem slice_permute (hk : k ≤ m) (x : Bits (Fin m)) (σ : Equiv.Perm (Fin m)) :
    (slice hk).prob (x ∘ σ) = (slice hk).prob x := by
  simp only [slice, FinDist.uniform_prob, mem_filter, mem_univ, weight_permute]

/-- The number of coordinates equal to `b` on the weight-`k` slice. -/
noncomputable def count (m k : ℕ) (b : Bool) : ℝ :=
  if b then (k : ℝ) else (m : ℝ) - k

private theorem count_eq {x : Bits (Fin m)} (hx : weight x = k) (b : Bool) :
    ((univ.filter (fun i => x i = b)).card : ℝ) = count m k b := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => x i = true)
  unfold weight at hx
  simp only [hx, Bool.not_eq_true, card_fin] at h
  cases b
  · simp only [count, Bool.false_eq_true, ite_false]
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, add_comm]
    exact_mod_cast h
  · simpa [count] using congrArg (fun v : ℕ => (v : ℝ)) hx

private noncomputable def hit (hk : k ≤ m) (s : Finset (Fin m)) (a : Bits (Fin m))
    (b : Bool) (i : Fin m) : ℝ :=
  (slice hk).eventMass {x | (∀ j ∈ s, x j = a j) ∧ x i = b}

private theorem sum_hits (hk : k ≤ m) (s : Finset (Fin m)) (a : Bits (Fin m)) (b : Bool) :
    ∑ i, hit hk s a b i = count m k b * mass (slice hk) s a := by
  simp only [hit, mass, FinDist.eventMass_eq_sum_ite, Set.mem_ofPred_eq, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : (slice hk).prob x = 0
  · simp [hx]
  by_cases h : ∀ j ∈ s, x j = a j
  · simp only [ite_and, ite_eq_left h, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
      count_eq (slice_support hx)]
  · simp [h]

private theorem hit_fresh (hk : k ≤ m) (s : Finset (Fin m)) (a : Bits (Fin m))
    {i j : Fin m} (hi : i ∉ s) (hj : j ∉ s) :
    hit hk s a (a i) j = mass (slice hk) (insert i s) a := by
  let σ := Equiv.swap i j
  let e : Equiv.Perm (Bits (Fin m)) :=
    ⟨fun x => x ∘ σ, fun x => x ∘ σ, fun x => by funext t; simp [σ],
      fun x => by funext t; simp [σ]⟩
  rw [hit, mass, FinDist.eventMass_eq_sum_ite, FinDist.eventMass_eq_sum_ite]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have fixed (t) (ht : t ∈ s) : (x ∘ σ) t = x t := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
      (show t ≠ i from fun h => hi (h ▸ ht)) (show t ≠ j from fun h => hj (h ▸ ht))]
  have he : (∀ t ∈ s, (x ∘ σ) t = a t) ↔ ∀ t ∈ s, x t = a t :=
    ⟨fun h t ht => (fixed t ht).symm.trans (h t ht),
      fun h t ht => (fixed t ht).trans (h t ht)⟩
  have hxi : (x ∘ σ) i = x j := congrArg x (Equiv.swap_apply_left i j)
  change (if (∀ t ∈ s, x t = a t) ∧ x j = a i then (slice hk).prob x else 0) =
    if ∀ t ∈ insert i s, (x ∘ σ) t = a t then (slice hk).prob (x ∘ σ) else 0
  simp only [forall_mem_insert, hxi, he, slice_permute, and_comm]

/-- Bounds on the mass of a one-coordinate extension, multiplied by
the number of unused coordinates. -/
theorem extend_bounds (hk : k ≤ m) (s : Finset (Fin m)) (a : Bits (Fin m))
    {i : Fin m} (hi : i ∉ s) :
    (count m k (a i) - s.card) * mass (slice hk) s a ≤
        (sᶜ.card : ℝ) * mass (slice hk) (insert i s) a ∧
      (sᶜ.card : ℝ) * mass (slice hk) (insert i s) a ≤
        count m k (a i) * mass (slice hk) s a := by
  have hu : ∑ j ∈ sᶜ, hit hk s a (a i) j =
      (sᶜ.card : ℝ) * mass (slice hk) (insert i s) a := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun _ hj => hit_fresh hk s a hi (mem_compl.mp hj)
  have hsum := sum_add_sum_compl s (hit hk s a (a i))
  rw [hu, sum_hits] at hsum
  have hlo : 0 ≤ ∑ j ∈ s, hit hk s a (a i) j :=
    sum_nonneg fun _ _ => (slice hk).eventMass_nonneg _
  have hhi : ∑ j ∈ s, hit hk s a (a i) j ≤ (s.card : ℝ) * mass (slice hk) s a := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun _ _ => (slice hk).eventMass_mono fun _ hx => hx.1
  constructor <;> linarith

end CommunicationComplexity.SBP.Counting
