import CommunicationComplexity.ArthurMerlin.Transcript
import CommunicationComplexity.NOF.OrWitness
import CommunicationComplexity.ApproxDegree.CubeReduction

/-!
# Matching row distributions from the dual witness for OR

Split a real dual witness into its positive and negative parts. The all-zero row
receives no positive mass and at least 255/256 of the normalized negative mass.
An assignment to a set of coordinates has an indicator polynomial of degree at
most the size of the set. Dual orthogonality therefore gives equal marginals.
-/

namespace CommunicationComplexity.ArthurMerlin.Rows

open MvPolynomial ApproxDegree

variable {m k D : ℕ}

/-- A row containing no one. -/
def blank (k : ℕ) : Fin k → Bool := fun _ => false

theorem row_nonempty_iff (z : Fin k → Bool) : (∃ i, z i = true) ↔ z ≠ blank k := by
  constructor
  · rintro ⟨i, hi⟩ rfl
    contradiction
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact ⟨i, by simpa [blank] using hi⟩

/-- Restriction of one row to an arbitrary set of columns. -/
def observe (S : Finset (Fin k)) (z : Fin k → Bool) : S → Bool := fun i => z i

private noncomputable def assignment {S : Finset (Fin k)} (y : S → Bool) :
    MvPolynomial (Fin k) ℝ :=
  ∏ i : S, if y i then X (i : Fin k) else 1 - X (i : Fin k)

private theorem assignment_degree {S : Finset (Fin k)} (y : S → Bool) :
    (assignment y).totalDegree ≤ S.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _i : S, (1 : ℕ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · exact (totalDegree_X _).le
      · exact (totalDegree_sub _ _).trans
          (max_le (by rw [totalDegree_one]; omega) (totalDegree_X _).le)
    _ = S.card := by simp

private theorem assignment_eval {S : Finset (Fin k)} (y : S → Bool) (z : Fin k → Bool) :
    evalB (assignment y) z = if observe S z = y then 1 else 0 := by
  rw [evalB, assignment, map_prod]
  have h (i : S) :
      eval (toReal z) (if y i then X (i : Fin k) else 1 - X (i : Fin k)) =
        if observe S z i = y i then 1 else 0 := by
    cases hy : y i <;> cases hz : z i <;> simp [toReal, observe, hz]
  simp_rw [h]
  simp only [Fintype.prod_boole, funext_iff]

/-- Two laws agreeing on all observations of at most `D` columns, with almost
all the no probability and none of the yes probability on the blank row. -/
structure RowLaws (k D : ℕ) where
  /-- A nonempty row. -/
  yes : FinDist (Fin k → Bool)
  /-- A row that is blank with high probability. -/
  no : FinDist (Fin k → Bool)
  /-- The yes row is always hit. -/
  yes_blank : yes.prob (blank k) = 0
  /-- The no row is rarely hit. -/
  no_blank : 255 / 256 ≤ no.prob (blank k)
  /-- Small marginal distributions coincide. -/
  same : ∀ S : Finset (Fin k), S.card ≤ D → ∀ y,
    (yes.law (observe S)).prob y = (no.law (observe S)).prob y

private theorem rowLaws_of_dual {d : ℕ} (hd : D ≤ d)
    (W : DualWitness (ORf : (Fin k → Bool) → ℝ) (255 / 512) d) :
    Nonempty (RowLaws k D) := by
  let n := ∑ z, |W.ψ z|
  have hsum := NOF.OrWit.sum_psi_eq_zero W
  have hc : 255 / 512 * n < -W.ψ (blank k) := by
    apply W.wellCorrelated.trans_eq
    calc
      _ = ∑ z, (W.ψ z - if z = blank k then W.ψ z else 0) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : z = blank k <;> simp [ORf, row_nonempty_iff, hz]
      _ = _ := by simp [Finset.sum_sub_distrib, hsum]
  have hn : 0 ≤ n := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hneg : W.ψ (blank k) < 0 := by linarith
  have hn' : 0 < n := (abs_pos.mpr hneg.ne).trans_le
    (Finset.single_le_sum (f := fun z => |W.ψ z|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (blank k)))
  let yes : FinDist (Fin k → Bool) :=
    { prob := fun z => (|W.ψ z| + W.ψ z) / n
      nonneg := fun z => div_nonneg (by linarith [neg_le_abs (W.ψ z)]) hn
      sum_eq_one := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hsum, add_zero]
        exact div_self hn'.ne' }
  let no : FinDist (Fin k → Bool) :=
    { prob := fun z => (|W.ψ z| - W.ψ z) / n
      nonneg := fun z => div_nonneg (sub_nonneg.mpr (le_abs_self _)) hn
      sum_eq_one := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum, sub_zero]
        exact div_self hn'.ne' }
  refine ⟨⟨yes, no, ?_, ?_, ?_⟩⟩
  · simp [yes, abs_of_neg hneg]
  · simp only [no, abs_of_neg hneg]
    rw [le_div_iff₀ hn']
    linarith
  · intro S hS y
    have ho := W.orth (assignment y) ((assignment_degree y).trans (hS.trans hd))
    rw [← sub_eq_zero, FinDist.law_prob, FinDist.law_prob, ← Finset.sum_sub_distrib]
    calc
      _ = (2 / n) * ∑ z, W.ψ z * evalB (assignment y) z := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [assignment_eval]
        by_cases hz : observe S z = y <;> simp [hz, yes, no]
        ring
      _ = 0 := by rw [ho, mul_zero]

/-- A quadratic row width suffices for exact matching on `D` positions: the dual witness
of `exists_dualWitness_OR_sqrt` at error `255/512` has degree `⌊√(k/512)⌋`. -/
theorem exists_rowLaws (hk : 1 ≤ k) (hwidth : 512 * D ^ 2 ≤ k) :
    Nonempty (RowLaws k D) := by
  obtain ⟨W⟩ := exists_dualWitness_OR_sqrt k hk (255 / 512) (by norm_num) (by norm_num)
  refine rowLaws_of_dual ?_ W
  apply Nat.le_floor
  have hc : (1 - 2 * (255 / 512 : ℝ)) / 2 = 1 / 512 := by norm_num
  have h : (512 : ℝ) * (D : ℝ) ^ 2 ≤ k := by exact_mod_cast hwidth
  rw [hc, ← Real.sqrt_mul (by norm_num), Real.le_sqrt (by positivity) (by positivity)]
  linarith

end CommunicationComplexity.ArthurMerlin.Rows
