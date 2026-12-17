import CommunicationComplexity.SBP.Counting
import CommunicationComplexity.ArthurMerlin.Rows

/-!
# An SBP algorithm for a locally certified promise

An input is accepted if a check fails or its raw weight is high. Sample
uniformly among all raw positions and `ℓ` copies of each test. Each
failed test then contributes enough accepting seeds by itself.
-/

namespace CommunicationComplexity.SBP
open ArthurMerlin.Rows

/-- Convenient counting form of the query upper bound. -/
theorem of_seed_count {I R : Type*} [Fintype R] [Nonempty R] {P : QueryProblem I} {d k : ℕ}
    (T : R → DTree I Bool Bool) (hk : 0 < k) (ht : ∀ r, (T r).depth ≤ d)
    (hy : ∀ z ∈ P.domain, P.value z = true → (k : ℝ) ≤ ∑ r, bit ((T r).eval z))
    (hn : ∀ z ∈ P.domain, P.value z = false → ∑ r, bit ((T r).eval z) ≤ (k : ℝ) / 2) :
    HasSBPQueryAt P ((k : ℝ) / Fintype.card R) d := by
  let n := Fintype.card R
  let e : R ≃ Fin n := Fintype.equivFin _
  have hpos : 0 < n := Fintype.card_pos
  have hN : (0 : ℝ) < n := by exact_mod_cast hpos
  have hu : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  let μ := FinDist.uniform _ hu
  refine ⟨div_pos (by positivity) hN, n, μ, fun r => T (e.symm r), fun r _ => ht _, fun z hz => ?_⟩
  have he : mean μ (fun r => bit ((T (e.symm r)).eval z)) =
      (∑ r, bit ((T r).eval z)) / n := by
    simp only [mean, μ, FinDist.uniform_prob, Finset.mem_univ, ite_true, Finset.card_fin,
      ← Finset.mul_sum, div_eq_inv_mul]
    rw [Equiv.sum_comp e.symm (fun r => bit ((T r).eval z))]
  rw [he]
  cases hv : P.value z with
  | true => exact div_le_div_of_nonneg_right (hy z hz hv) hN.le
  | false =>
    change _ ≤ (k : ℝ) / n / 2
    rw [div_right_comm (k : ℝ)]
    exact div_le_div_of_nonneg_right (hn z hz hv) hN.le

namespace Counting
variable {I : Type} [DecidableEq I] {ℓ s : ℕ} (L : Layout I (ℓ ^ 2) 1 s 4)

/-- Recover the raw string from the layout with a single column. -/
def raw (z : Bits I) : Bits (Fin (ℓ ^ 2)) := fun i => L.data z i 0

/-- Invalid transcripts are yes inputs by definition. -/
def complete (z : Bits I) : Bool := L.bad z || (problem ℓ).value (raw L z)

abbrev Seed (ℓ s : ℕ) := Fin (ℓ ^ 2) ⊕ Fin s × Fin ℓ

private def checkTree : Seed ℓ s → DTree I Bool Bool
  | .inl i => .query (L.cell i 0) (fun b => .leaf b)
  | .inr (j, _) => DTree.queryAll (fun z => L.fails j (z ∘ L.read j))
      (List.ofFn (L.read j)) (fun _ => false)

private theorem checkTree_depth (r : Seed ℓ s) : (checkTree L r).depth ≤ 4 := by
  rcases r with i | ⟨j, _⟩
  · apply DTree.depth_query_le (d := 3)
    intro b
    simp
  · exact (DTree.depth_queryAll_le _ _ _).trans (by simp)

private theorem checkTree_eval (z : Bits I) (j : Fin s) (i : Fin ℓ) :
    (checkTree L (.inr (j,i))).eval z = L.fails j (z ∘ L.read j) := by
  rw [checkTree, DTree.eval_queryAll]
  apply congrArg (L.fails j)
  funext t
  have he : L.read j t ∈ List.ofFn (L.read j) := List.mem_ofFn.mpr ⟨t, rfl⟩
  simp only [Function.comp_apply, ite_eq_left he]

private theorem seed_count (z : Bits I) :
    ∑ r, bit ((checkTree L r).eval z) =
      (weight (raw L z) : ℝ) + ℓ * ∑ j, bit (L.fails j (z ∘ L.read j)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · exact Finset.sum_boole (fun i => raw L z i = true) Finset.univ
  · simp only [checkTree_eval, Finset.sum_const, nsmul_eq_mul, Finset.card_fin, Finset.mul_sum]

/-- The upper bound also controls the threshold for later communication
lifting. There are `ℓ² + sℓ` seeds, of which every yes input accepts at
least `ℓ` and every no input accepts at most `ℓ/2`. -/
theorem complete_upper (hℓ : 0 < ℓ)
    (hsound : ∀ z, L.bad z = false → raw L z ∈ (problem ℓ).domain) :
    HasSBPQueryAt (total (complete L)) ((ℓ : ℝ) / Fintype.card (Seed ℓ s)) 4 := by
  have hu : 0 < ℓ ^ 2 := by positivity
  let : Nonempty (Seed ℓ s) := ⟨.inl ⟨0, hu⟩⟩
  apply of_seed_count (checkTree L) hℓ (checkTree_depth L)
  · intro z _ hz
    rw [seed_count]
    have hnonneg (j) : 0 ≤ bit (L.fails j (z ∘ L.read j)) := by
      unfold bit
      split <;> norm_num
    change complete L z = true at hz
    cases hb : L.bad z with
    | false =>
      have hw : ℓ ≤ weight (raw L z) := by simpa [complete, hb, problem] using hz
      exact le_add_of_le_of_nonneg (by exact_mod_cast hw)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hnonneg j))
    | true =>
      obtain ⟨j, hj⟩ := of_decide_eq_true hb
      have h1 : 1 ≤ ∑ j, bit (L.fails j (z ∘ L.read j)) := by
        simpa only [hj, bit, ite_true] using
          (Finset.single_le_sum (f := fun i => bit (L.fails i (z ∘ L.read i)))
            (fun i _ => hnonneg i) (Finset.mem_univ j))
      exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right (by positivity) h1)
  · intro z _ hz
    rw [seed_count]
    have hn : L.bad z = false ∧ ¬ℓ ≤ weight (raw L z) := by
      simpa [total, complete, problem] using hz
    have hnone : ∀ j, L.fails j (z ∘ L.read j) = false := by
      simpa [Layout.bad] using hn.1
    have hw : weight (raw L z) ≤ ℓ / 2 := Or.resolve_left (hsound z hn.1) hn.2
    simp only [hnone, bit, Bool.false_eq_true, ite_false, Finset.sum_const_zero, mul_zero, add_zero]
    exact (Nat.cast_le.mpr hw).trans Nat.cast_div_le

end Counting
end CommunicationComplexity.SBP
