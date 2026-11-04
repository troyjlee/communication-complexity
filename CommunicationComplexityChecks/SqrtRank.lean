import CommunicationComplexity

/-!
# Sanity checks for the square-root-rank interfaces (Stage 1)

These examples test the conventions behind `signMatrix`, `FinDist.cond`, `DiscAtLeast` and the
target statements in `CommunicationComplexity.Bounds.SqrtRankInterfaces` (plan §9):

* **empty input types:** the sign matrix has rank `0`, there is no input distribution (so
  `DiscAtLeast` holds for every parameter), and the rectangle and protocol conclusions hold at
  cost `0`;
* **constant matrices:** rank exactly `1`, hereditary discrepancy exactly `1`; the `0/1` matrix of
  the constant `false` has rank `0`, so `rank A ≤ rank B + 1` is tight;
* **a nonconstant rank-one sign matrix:** equality on `Fin 2`. Its `0/1` matrix is the identity,
  of rank `2`, so `rank B ≤ rank A + 1` is tight. It needs two bits including the public output
  bit, so `√r log₂ r` (which is `0` at `r = 1`) cannot be the all-ranks bound, and the shifted
  form is necessary. It also shows that the constant exponent `0` is not a rectangle exponent;
* **rectangular matrices:** a `2 × 3` sign matrix of rank `2`, and its `3 × 2` transpose;
* **both Boolean output conventions:** negating the function (Shraibman's choice of which value
  maps to `+1`) preserves rank, discrepancy and protocols;
* conditioning: a uniform distribution conditioned on an event of positive mass, and restricted
  to a submatrix;
* the hypotheses of the interface statements are satisfiable, so they are not vacuous.
-/

namespace CommunicationComplexityChecks.SqrtRank

open CommunicationComplexity CommunicationComplexity.SqrtRank Matrix

/-! ### Empty input types -/

/-- A function with no rows. -/
def emptyRows : Fin 0 → Fin 3 → Bool := fun _ _ => true

example : (signMatrix emptyRows).rank = 0 :=
  (rank_signMatrix_eq_zero_iff _).2 (Or.inl inferInstance)

-- There is no distribution on an empty type.
example : IsEmpty (FinDist (Fin 0 × Fin 3)) :=
  ⟨fun σ => by simpa using σ.sum_eq_one⟩

-- Hence `DiscAtLeast` holds vacuously, for every parameter.
example : DiscAtLeast emptyRows 5 := fun σ => by
  exfalso
  simpa using σ.sum_eq_one

-- The rectangle conclusion holds with the empty rectangle, for every exponent.
example : HasLargeMonoRect emptyRows 0 :=
  ⟨∅, ∅, true, IsMonoRect.empty_left _ _ _, by simp⟩

-- No communication is needed.
example : HasProtocol (Problem.total emptyRows) 0 :=
  ⟨Protocol.output true, le_rfl, fun x => x.elim0⟩

/-! ### Constant matrices -/

example : (signMatrix fun (_ : Fin 2) (_ : Fin 3) => true).rank = 1 := rank_signMatrix_const _
example : (signMatrix fun (_ : Fin 2) (_ : Fin 3) => false).rank = 1 := rank_signMatrix_const _

-- The `0/1` matrix of the constant `false` is zero: `rank A = rank B + 1` here.
example : (boolMatrix ℝ fun (_ : Fin 2) (_ : Fin 3) => false).rank = 0 := by
  have : (boolMatrix ℝ fun (_ : Fin 2) (_ : Fin 3) => false) = 0 := by
    ext x y
    simp [boolMatrix]
  rw [this, rank_zero]

-- A constant function has hereditary discrepancy `1`, and no more.
example : DiscAtLeast (fun (_ : Fin 2) (_ : Fin 3) => true) 1 := discAtLeast_const _
example : ¬ DiscAtLeast (fun (_ : Fin 2) (_ : Fin 3) => true) 2 := fun h => by
  have := h.le_one
  norm_num at this

/-! ### A nonconstant rank-one sign matrix: equality on `Fin 2` -/

/-- Equality on `Fin 2`. -/
def eq2 : Fin 2 → Fin 2 → Bool := fun x y => decide (x = y)

/-- The signs `s 0 = 1`, `s 1 = -1`. -/
def s2 : Fin 2 → ℝ := ![1, -1]

theorem signMatrix_eq2 : signMatrix eq2 = vecMulVec s2 s2 := by
  ext x y
  fin_cases x <;> fin_cases y <;> norm_num [signMatrix, eq2, s2, vecMulVec_apply]

theorem rank_signMatrix_eq2 : (signMatrix eq2).rank = 1 :=
  le_antisymm (signMatrix_eq2 ▸ rank_vecMulVec_le _ _) (one_le_rank_signMatrix _)

-- The function is not constant.
example : eq2 0 0 ≠ eq2 0 1 := by decide

-- Its `0/1` matrix is the identity, of rank `2 = rank A + 1`.
example : (boolMatrix ℝ eq2).rank = 2 := by
  have : boolMatrix ℝ eq2 = 1 := by
    ext x y
    simp [boolMatrix, eq2, Matrix.one_apply]
  rw [this, rank_one, Fintype.card_fin]

/-- A protocol of depth `0` is a leaf, so its output is constant. -/
theorem run_eq_of_depth_eq_zero {X Y O : Type*} (π : Protocol X Y O) (h : π.depth = 0) (x x' : X)
    (y y' : Y) : π.run x y = π.run x' y' := by
  cases π with
  | output o => rfl
  | alice f next => simp [Protocol.depth] at h
  | bob g next => simp [Protocol.depth] at h

-- One bit is not enough: after one bit the output depends on one party's input only. The
-- public output bit is counted.
example : ¬ HasProtocol (Problem.total eq2) 1 := by
  rintro ⟨π, hd, hπ⟩
  have h00 := hπ 0 0 (Set.mem_univ _)
  have h01 := hπ 0 1 (Set.mem_univ _)
  have h10 := hπ 1 0 (Set.mem_univ _)
  cases π with
  | output o =>
    simp only [Protocol.run, Problem.total_value, eq2] at h00 h01
    rw [h00] at h01
    exact absurd h01 (by decide)
  | alice f next =>
    simp only [Protocol.depth] at hd
    have h0 : ∀ β, (next β).depth = 0 := fun β => by cases β <;> omega
    simp only [Protocol.run, Problem.total_value, eq2] at h00 h01
    rw [run_eq_of_depth_eq_zero _ (h0 (f 0)) 0 0 0 1] at h00
    rw [h00] at h01
    exact absurd h01 (by decide)
  | bob g next =>
    simp only [Protocol.depth] at hd
    have h0 : ∀ β, (next β).depth = 0 := fun β => by cases β <;> omega
    simp only [Protocol.run, Problem.total_value, eq2] at h00 h10
    rw [run_eq_of_depth_eq_zero _ (h0 (g 0)) 0 1 0 0] at h00
    rw [h00] at h10
    exact absurd h10 (by decide)

-- Two bits suffice: Alice sends her bit and Bob announces the answer.
example : HasProtocol (Problem.total eq2) 2 :=
  hasProtocol_of_card_le _ (by simp)

-- So `C √r log₂ r` cannot bound all ranks: at `r = 1` it is `0`.
example (C : ℝ) :
    ¬ ∃ c : ℕ, HasProtocol (Problem.total eq2) c ∧
      (c : ℝ) ≤ C * Real.sqrt ((signMatrix eq2).rank : ℝ) *
        Real.logb 2 ((signMatrix eq2).rank : ℝ) := by
  rintro ⟨c, hc, hle⟩
  rw [rank_signMatrix_eq2, Nat.cast_one, Real.logb_one, mul_zero] at hle
  have hc0 : c = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg c)
  subst hc0
  obtain ⟨π, hd, hπ⟩ := hc
  have h00 := hπ 0 0 (Set.mem_univ _)
  have h01 := hπ 0 1 (Set.mem_univ _)
  rw [run_eq_of_depth_eq_zero π (Nat.le_zero.1 hd) 0 0 0 1, h01] at h00
  exact absurd h00 (by decide)

-- The shifted bound of `SqrtRankBound` is positive at `r = 1`.
example : 0 < Real.sqrt ((1 : ℕ) + 1 : ℝ) * Real.logb 2 ((1 : ℕ) + 2 : ℝ) := by
  apply mul_pos
  · exact Real.sqrt_pos.2 (by norm_num)
  · exact Real.logb_pos (by norm_num) (by norm_num)

-- The constant exponent `0` is not a rectangle exponent: `eq2` has rank `1` and no
-- monochromatic rectangle covering all four entries. The hypothesis of the protocol theorem is
-- therefore not trivially satisfiable.
example : ¬ IsMonoRectExponent.{0, 0} fun _ => 0 := by
  intro h
  obtain ⟨A, B, c, hmono, harea⟩ := h (Fin 2) (Fin 2) eq2 1 le_rfl rank_signMatrix_eq2.le
  simp only [Fintype.card_fin, pow_zero, one_mul] at harea
  have hA : A.ncard ≤ 2 := by simpa using Set.ncard_le_card A
  have hB : B.ncard ≤ 2 := by simpa using Set.ncard_le_card B
  have hA2 : A = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ A)
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; nlinarith)
  have hB2 : B = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ B)
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; nlinarith)
  subst hA2 hB2
  have h00 := hmono 0 trivial 0 trivial trivial
  have h01 := hmono 0 trivial 1 trivial trivial
  simp only [Problem.total_value, eq2] at h00 h01
  rw [← h01] at h00
  exact absurd h00 (by decide)

/-! ### Rectangular matrices -/

/-- A `2 × 3` function: `false` only at `(1, 1)`. -/
def rect23 : Fin 2 → Fin 3 → Bool := fun x y => !(decide (x = 1) && decide (y = 1))

theorem rank_signMatrix_rect23 : (signMatrix rect23).rank = 2 := by
  refine le_antisymm ((rank_signMatrix_le_card_left _).trans_eq (Fintype.card_fin 2)) ?_
  -- The first two columns form the `2 × 2` sign matrix `!![1, 1; 1, -1]`, of determinant `-2`.
  have h2 : (signMatrix fun (x : Fin 2) (y : Fin 2) => rect23 x (Fin.castSucc y)).rank = 2 := by
    rw [rank_of_det_ne_zero, Fintype.card_fin]
    rw [det_fin_two]
    norm_num [signMatrix, rect23]
  exact h2.symm.trans_le (rank_signMatrix_comap_le rect23 id Fin.castSucc)

-- The transposed `3 × 2` matrix has the same rank.
example : (signMatrix fun (y : Fin 3) (x : Fin 2) => rect23 x y).rank = 2 := by
  rw [rank_signMatrix_swap, rank_signMatrix_rect23]

-- The rank is at most the smaller dimension.
example : (signMatrix rect23).rank ≤ Fintype.card (Fin 3) := rank_signMatrix_le_card_right _

/-! ### Both Boolean output conventions -/

-- Shraibman's convention maps `false` to `+1`: the sign matrix of the negated function.
example : signMatrix (fun x y => !rect23 x y) = -signMatrix rect23 := signMatrix_not _
example : (signMatrix fun x y => !rect23 x y).rank = 2 := by
  rw [rank_signMatrix_not, rank_signMatrix_rect23]
example (δ : ℝ) : DiscAtLeast (fun x y => !eq2 x y) δ ↔ DiscAtLeast eq2 δ := discAtLeast_not_iff
example (c : ℕ) : HasProtocol (Problem.total eq2).compl c ↔ HasProtocol (Problem.total eq2) c :=
  hasProtocol_compl_iff

/-! ### Conditioning -/

/-- The uniform distribution on `Bool × Bool`. -/
noncomputable def unif4 : FinDist (Bool × Bool) := FinDist.uniform Finset.univ Finset.univ_nonempty

theorem unif4_eventMass (S : Set (Bool × Bool)) [DecidablePred (· ∈ S)] :
    unif4.eventMass S = ((Finset.univ.filter (· ∈ S)).card : ℝ) / 4 := by
  rw [unif4, FinDist.eventMass_uniform]
  rfl

theorem unif4_first : unif4.eventMass {z | z.1 = true} = 1 / 2 := by
  rw [unif4_eventMass]
  have : (Finset.univ.filter (· ∈ {z : Bool × Bool | z.1 = true})).card = 2 := by decide
  rw [this]
  norm_num

theorem unif4_first_pos : 0 < unif4.eventMass {z | z.1 = true} := by
  rw [unif4_first]
  norm_num

-- Conditioned on Alice's bit being `true`, the input `(true, true)` has probability `1/2`.
example : (unif4.cond {z | z.1 = true} unif4_first_pos).eventMass {(true, true)} = 1 / 2 := by
  have hS : ({(true, true)} : Set (Bool × Bool)) ∩ {z | z.1 = true} = {(true, true)} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, rfl⟩
  rw [FinDist.eventMass_cond, unif4_first, hS, unif4_eventMass]
  have : (Finset.univ.filter (· ∈ ({(true, true)} : Set (Bool × Bool)))).card = 1 := by decide
  rw [this]
  norm_num

-- The conditional distribution vanishes off the event.
example : (unif4.cond {z | z.1 = true} unif4_first_pos).prob (false, true) = 0 :=
  FinDist.cond_prob_of_notMem _ _ (by simp)

/-- The rectangle `{true} × Bool` has mass `1/2` under the uniform distribution. -/
theorem unif4_rect : unif4.eventMass (((({true} : Finset Bool)) : Set Bool) ×ˢ
    ((Finset.univ : Finset Bool) : Set Bool)) = 1 / 2 := by
  rw [unif4_eventMass]
  have : (Finset.univ.filter (· ∈ ((({true} : Finset Bool)) : Set Bool) ×ˢ
      ((Finset.univ : Finset Bool) : Set Bool))).card = 2 := by decide
  rw [this]
  norm_num

theorem unif4_rect_pos : 0 < unif4.eventMass (((({true} : Finset Bool)) : Set Bool) ×ˢ
    ((Finset.univ : Finset Bool) : Set Bool)) := by
  rw [unif4_rect]
  norm_num

-- Restricted to the submatrix `{true} × Bool`, each of its two entries has probability `1/2`.
example : (unif4.restrictRect {true} Finset.univ unif4_rect_pos).prob
    (⟨true, Finset.mem_singleton_self _⟩, ⟨false, Finset.mem_univ _⟩) = 1 / 2 := by
  rw [FinDist.restrictRect_prob, unif4_rect, unif4, FinDist.uniform_prob,
    ite_eq_left (Finset.mem_univ _)]
  norm_num [Finset.card_univ]

/-! ### The interface hypotheses are satisfiable -/

/-- The uniform distribution on `Fin 2 × Fin 3`. -/
noncomputable def unif6 : FinDist (Fin 2 × Fin 3) :=
  FinDist.uniform Finset.univ Finset.univ_nonempty

-- (3): a constant function, the uniform distribution, `δ = 1`, `ε = 1/2` and `b = true`
-- satisfy every hypothesis, and the whole rectangle satisfies the conclusion.
example :
    let f : Fin 2 → Fin 3 → Bool := fun _ _ => true
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2 ∧ DiscAtLeast f 1 ∧
      unif6.eventMass {z | f z.1 z.2 ≠ true} ≤ 1 / 2 ∧
      ∃ (A : Set (Fin 2)) (B : Set (Fin 3)),
        1 / 3 * (1 / 2) ^ ⌈3 / (1 : ℝ)⌉₊ ≤ unif6.eventMass (A ×ˢ B) ∧
          unif6.eventMass ((A ×ˢ B) ∩ {z | f z.1 z.2 ≠ true}) ≤
            1 / 2 * unif6.eventMass (A ×ˢ B) := by
  intro f
  have hempty : {z : Fin 2 × Fin 3 | f z.1 z.2 ≠ true} = ∅ := by
    ext z
    simp [f]
  refine ⟨by norm_num, le_rfl, by norm_num, le_rfl, discAtLeast_const _, ?_, Set.univ, Set.univ,
    ?_, ?_⟩
  · rw [hempty, FinDist.eventMass_empty]
    norm_num
  · rw [Set.univ_prod_univ, FinDist.eventMass_univ]
    norm_num
  · rw [hempty, Set.inter_empty, FinDist.eventMass_empty]
    exact mul_nonneg (by norm_num) (FinDist.eventMass_nonneg _ _)

-- (4): nonempty sign matrices satisfy `1 ≤ r`.
example : 1 ≤ (signMatrix rect23).rank := one_le_rank_signMatrix _

-- Cleanup: a constant function with `r = 1` satisfies the hypotheses, and the whole matrix is a
-- monochromatic rectangle.
example :
    let f : Fin 2 → Fin 3 → Bool := fun _ _ => true
    (signMatrix f).rank ≤ 1 ∧
      4 * 1 * {z : Fin 2 × Fin 3 | f z.1 z.2 ≠ true}.ncard ≤
        Fintype.card (Fin 2) * Fintype.card (Fin 3) ∧
      ∃ (A : Set (Fin 2)) (B : Set (Fin 3)) (c : Bool), IsMonoRect (Problem.total f) c A B ∧
        Fintype.card (Fin 2) * Fintype.card (Fin 3) ≤ 8 * (A.ncard * B.ncard) := by
  intro f
  refine ⟨(rank_signMatrix_const _).le, by simp [f], Set.univ, Set.univ, true,
    fun _ _ _ _ _ => rfl, ?_⟩
  simp [Set.ncard_univ]

/-- For a monotone exponent `q`, `D k = k · (2 q(k) + 2 ⌈log₂(k+1)⌉ + 16) + 2` satisfies the
recurrence of `NisanWigdersonBound`, which is therefore not vacuous. -/
theorem recurrence_satisfiable (q : ℕ → ℕ) (hq : Monotone q) :
    let D : ℕ → ℕ := fun k => k * (2 * q k + 2 * Nat.clog 2 (k + 1) + 16) + 2
    2 ≤ D 1 ∧ ∀ k : ℕ, 2 ≤ k → D (3 * k / 4) + 2 * q k + 2 * Nat.clog 2 (k + 1) + 16 ≤ D k := by
  intro D
  refine ⟨by simp [D], fun k hk => ?_⟩
  have hle : 3 * k / 4 ≤ k := by omega
  have hlt : 3 * k / 4 + 1 ≤ k := by omega
  have hT : 2 * q (3 * k / 4) + 2 * Nat.clog 2 (3 * k / 4 + 1) + 16 ≤
      2 * q k + 2 * Nat.clog 2 (k + 1) + 16 := by
    have h1 := hq hle
    have h2 := Nat.clog_mono_right 2 (Nat.add_le_add_right hle 1)
    omega
  simp only [D]
  have := Nat.mul_le_mul (le_refl (3 * k / 4)) hT
  have := Nat.mul_le_mul_right (2 * q k + 2 * Nat.clog 2 (k + 1) + 16) hlt
  nlinarith

end CommunicationComplexityChecks.SqrtRank
