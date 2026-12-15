import CommunicationComplexity

/-!
# Sanity checks for the assembled preparation lemma

These examples test `CommunicationComplexity.Bounds.CubeRootRank.RegularMarginal`:

* a matrix with two columns has two columns that span all columns;
* every sign matrix with three rows and two columns satisfies the rank hypothesis, so for
  every probability law on its rows and `N = 1000`, `V = 5` a regular marginal law exists; the
  same for the transposed matrix (the other margin);
* a regular marginal law is a probability law dominated by the prior, so where the prior is a
  point mass it is that point mass;
* **a concrete instance**: the `1 × 1` sign matrix `(1)`, `π = 1`, `N = 1000`, `V = 1`. The
  law is the point mass, `C = (1)` gives `E_lam[e e^T] = (1)`, and Part (b) reads
  `1 ≤ N^{20}`. With `C = (2)` the normalization fails, and so does the conclusion of Part
  (d) at `ρ = lam`, `Π = 1`: the hypothesis `E_lam[e e^T] = I` cannot be dropped.
-/

namespace CommunicationComplexityChecks.CubeRootRankRegularMarginal

open Matrix CommunicationComplexity.CubeRootRank

example (S : Fin 3 → Fin 2 → ℤ) :
    ∃ (d : ℕ) (g : Fin d → Fin 2) (D : Matrix (Fin d) (Fin 2) ℝ), d ≤ 2 ∧
      ∀ x y, (S x y : ℝ) = ∑ a, D a y * (S x (g a) : ℝ) :=
  exists_spanning_columns S (by simpa using Matrix.rank_le_width _)

example (S : Fin 3 → Fin 2 → ℤ) (hS : ∀ x y, |S x y| ≤ 1) {π : Fin 3 → ℝ} (hπ : IsLaw π) :
    ∃ lam, IsRegularMarginal S π 5 1000 lam :=
  exists_isRegularMarginal le_rfl hS
    ((Matrix.rank_le_width _).trans (by simp)) hπ (by norm_num) (by norm_num)

/-- The other margin: the same statement for the transposed matrix. -/
example (S : Fin 3 → Fin 2 → ℤ) (hS : ∀ x y, |S x y| ≤ 1) {ν : Fin 2 → ℝ} (hν : IsLaw ν) :
    ∃ lam, IsRegularMarginal (fun y x => S x y) ν 5 1000 lam :=
  exists_isRegularMarginal le_rfl (fun y x => hS x y)
    ((Matrix.rank_le_width _).trans (by simp)) hν (by norm_num) (by norm_num)

/-- A regular marginal law for a point-mass prior is that point mass. -/
example (S : Fin 3 → Fin 2 → ℤ) {V : ℝ} {N : ℕ} {lam : Fin 3 → ℝ}
    (h : IsRegularMarginal S (Pi.single 0 1) V N lam) : lam = Pi.single 0 1 := by
  have h1 : lam 1 = 0 := h.eq_zero 1 (by simp)
  have h2 : lam 2 = 0 := h.eq_zero 2 (by simp)
  have hs := h.isLaw.2
  rw [Fin.sum_univ_three, h1, h2] at hs
  have h0 : lam 0 = 1 := by linarith
  funext i
  fin_cases i <;> simp [h0, h1, h2]

/-! ### A concrete instance -/

/-- The `1 × 1` matrix `(1)`. -/
def S1 : Unit → Unit → ℤ := fun _ _ => 1

/-- The `1 × 1` coefficient matrix `(c)`. -/
def Cc (c : ℝ) : Matrix Unit (Fin 1) ℝ := Matrix.of fun _ _ => c

theorem moment_S1 {lam : Unit → ℝ} (hlam : IsLaw lam) (c : ℝ) :
    moment lam (spanEval S1 (Cc c)) = (c ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hl : lam () = 1 := by simpa using hlam.2
  ext a b
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst ha hb
  simp [moment_def, hl, spanEval_apply, vecMulVec_apply, S1, Cc, sq]

/-- A regular marginal law exists, the normalization holds for `C = (1)`, and Part (b) gives
`‖e‖² ≤ N^{20}`. -/
example :
    ∃ lam, IsRegularMarginal S1 (fun _ => 1) 1 1000 lam ∧
      moment lam (spanEval S1 (Cc 1)) = 1 ∧
      spanEval S1 (Cc 1) () ⬝ᵥ spanEval S1 (Cc 1) () ≤ ((1000 : ℕ) : ℝ) ^ 20 := by
  have hr : (Matrix.of fun x y : Unit => (S1 x y : ℝ)).rank ≤ 1000 + 1 :=
    (Matrix.rank_le_card_width _).trans (by simp)
  obtain ⟨lam, h⟩ := exists_isRegularMarginal (N := 1000) le_rfl (S := S1)
    (fun _ _ => by simp [S1]) hr
    (π := fun _ => (1 : ℝ)) ⟨fun _ => zero_le_one, by simp⟩ (V := 1) le_rfl (by norm_num)
  have hl : lam () = 1 := by simpa using h.isLaw.2
  have hC : moment lam (spanEval S1 (Cc 1)) = 1 := by
    rw [moment_S1 h.isLaw 1]; simp
  exact ⟨lam, h, hC, h.eval_le 1 (Cc 1) hC () (by rw [hl]; exact one_pos)⟩

/-- With `C = (2)` the second moment is `(4)`, not the identity, and the inequality of Part
(d) at `ρ = lam`, `Π = 1` would read `2 ≤ 0`. -/
example {lam : Unit → ℝ} (hlam : IsLaw lam) :
    ¬ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *
        (moment lam (spanEval S1 (Cc 2)) -
          (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).trace ≤ 10 * 1 * klSum lam lam := by
  have hl : lam () = 1 := by simpa using hlam.2
  rw [moment_S1 hlam 2]
  simp [klSum_def, hl]
  norm_num

end CommunicationComplexityChecks.CubeRootRankRegularMarginal
