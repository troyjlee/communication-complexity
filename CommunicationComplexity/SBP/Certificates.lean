import CommunicationComplexity.SBP.Counting

/-!
# Queries from positive certificates

Uniformly guessing a yes input and checking a certificate for it has
positive acceptance on every yes input and no false positives. The cost
is the certificate width. For two copies of approximate counting one
can certify `ℓ` ones in each block.
-/

namespace CommunicationComplexity.SBP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- SBP can guess certificates of bounded width even if the best threshold
coming from this strategy is exponentially small. -/
theorem of_certificates {P : QueryProblem ι} {d : ℕ}
    (h : ∀ x ∈ P.domain, P.value x = true → ∃ s : Finset ι, s.card ≤ d ∧
      ∀ y ∈ P.domain, (∀ i ∈ s, y i = x i) → P.value y = true) :
    HasSBPQuery P d := by
  classical
  have aux (x : Bits ι) : ∃ T : DTree ι Bool Bool, T.depth ≤ d ∧
      (x ∈ P.domain → P.value x = true → T.eval x = true) ∧
      ∀ y ∈ P.domain, P.value y = false → T.eval y = false := by
    by_cases hx : x ∈ P.domain ∧ P.value x = true
    · obtain ⟨s, hs, he⟩ := h x hx.1 hx.2
      let f := fun z : Bits ι => decide (∀ i ∈ s, z i = x i)
      refine ⟨DTree.queryAll f s.toList x,
        (DTree.depth_queryAll_le _ _ _).trans (by simpa), ?_, ?_⟩
      · intro _ _
        simp [DTree.eval_queryAll, f]
      · intro y hy hn
        rw [DTree.eval_queryAll]
        apply decide_eq_false
        intro hagree
        apply Bool.false_ne_true
        exact hn.symm.trans (he y hy fun i hi => by simpa [hi] using hagree i hi)
    · exact ⟨.leaf false, Nat.zero_le _, fun hx' hv => (hx ⟨hx', hv⟩).elim,
        fun _ _ _ => rfl⟩
  choose T ht hy hn using aux
  let n := Fintype.card (Bits ι)
  let e : Bits ι ≃ Fin n := Fintype.equivFin _
  have hp : 0 < n := Fintype.card_pos
  have hu : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  let μ := FinDist.uniform _ hu
  have hα : 0 < (n : ℝ)⁻¹ := by positivity
  refine ⟨_, hα, n, μ, fun r => T (e.symm r), fun r _ => ht _, fun x hx => ?_⟩
  cases hv : P.value x with
  | false =>
    simp only [gap, Bool.false_eq_true, ite_false, hn _ x hx hv, bit, mean_const]
    positivity
  | true =>
    simp only [gap, ite_true]
    have hle := Finset.single_le_sum
      (f := fun r => μ.prob r * bit ((T (e.symm r)).eval x))
      (fun r _ => mul_nonneg (μ.nonneg r) (by unfold bit; split <;> norm_num))
      (Finset.mem_univ (e x))
    simpa [mean, μ, FinDist.uniform_prob, hy x hx hv, bit] using hle

namespace Counting

private theorem ones {m ℓ : ℕ} {x : Bits (Fin m)} (h : ℓ ≤ weight x) :
    ∃ s : Finset (Fin m), s.card = ℓ ∧
      ∀ y : Bits (Fin m), (∀ i ∈ s, y i = x i) → ℓ ≤ weight y := by
  obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq (s :=
    Finset.univ.filter fun i => x i = true) h
  refine ⟨s, hc, fun y hy => hc ▸ ?_⟩
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hy i hi).trans (Finset.mem_filter.mp (hs hi)).2⟩

/-- Check `ℓ` positive literals in each block. -/
theorem two_copy_upper (ℓ : ℕ) : HasSBPQuery (both (problem ℓ)) (2 * ℓ) := by
  apply of_certificates
  intro x _ hx
  obtain ⟨hx₁, hx₂⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨s, hs, h₁⟩ := ones (x := x ∘ Sum.inl) (of_decide_eq_true hx₁)
  obtain ⟨t, ht, h₂⟩ := ones (x := x ∘ Sum.inr) (of_decide_eq_true hx₂)
  let u := s.image (Sum.inl (β := Fin (ℓ ^ 2))) ∪ t.image (Sum.inr (α := Fin (ℓ ^ 2)))
  refine ⟨u, ?_, fun y _ hy => Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
  · exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by omega))
  · exact decide_eq_true (h₁ (y ∘ Sum.inl) fun i hi =>
      hy _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)))
  · exact decide_eq_true (h₂ (y ∘ Sum.inr) fun i hi =>
      hy _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))

/-- On `m = ℓ²` bits one query suffices, while intersecting two copies
has SBP query complexity of order `√m`. -/
theorem query_separation {ℓ : ℕ} (hℓ : 8 ≤ ℓ) :
    HasSBPQueryAt (problem ℓ) (1 / ℓ) 1 ∧
    ¬ HasSBPQuery (both (problem ℓ)) (ℓ / 32) ∧
    HasSBPQuery (both (problem ℓ)) (2 * ℓ) :=
  ⟨one_query (by omega), two_copy_lower hℓ, two_copy_upper ℓ⟩

end Counting
end CommunicationComplexity.SBP
