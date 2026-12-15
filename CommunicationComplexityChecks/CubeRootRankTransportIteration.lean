import CommunicationComplexity

/-!
# Sanity checks for the truncation, the choice of the next anchor and the iteration count

These examples test `CommunicationComplexity.Bounds.CubeRootRank.TransportTruncation` and
`CommunicationComplexity.Bounds.CubeRootRank.TransportIteration`:

* the definitions: at one row with `S = (1)`, `E = (1)`, the anchor is kept for the threshold
  `T = 1` and deleted for `T = 1/2`;
* **a concrete instance of `exists_anchor_bounded_ratio`**: two rows with the uniform law, the
  identity coupling `S = diag(√(1/2), √(1/2))`, `E = 1`, `ε = 0`, `T = 1000`, a potential that
  vanishes on the diagonal, `M = F₀ = R = 1`; every hypothesis is proved;
* **the deletion hypothesis cannot be dropped**: at one row with `S = E = (1)`, `T = 1/2`,
  `φ = 0`, `M = F₀ = R = 1` every other hypothesis holds and no anchor has positive remaining
  mass, so the conclusion fails;
* **a concrete instance of `exists_anchor_bounded_ratio_paper`** (and through it of
  `exists_anchor_bounded_ratio_coupling`, `trunc_tail_le` and `trunc_log_ratio_le`): two
  distinct points `0` and `e_1` of `ℝ^1` with the uniform law, `n = 2`, `t = 1`, `c = 1`,
  `C = 2`, `φ = 0`, `M = F₀ = R = 1`; every hypothesis is proved;
* **a concrete instance of `transport_iterations_le`** (one update), and **the floor
  `(log 2) R ≤ F` cannot be dropped**: `F k = -k`, `R k = 1` satisfy the other hypotheses for
  `m = 1000` updates, beyond the bound;
* **concrete instances of `exists_transport_stop` and `exists_transport_stop_logRatio`**: states
  `s ∈ ℕ` running while `s < 3`, with potential `3 - s`, `R = 1`, legal update `s ↦ s + 1` and a
  constant row law; the exported sequence is `0, 1, 2, 3` with `m = 3`;
* **the auditor's three-state system** (`start` running with potential `1`, update to `finish`
  with potential `0`, and a stopped `stray` of potential `2` that no update reaches):
  `exists_transport_stop` applies with every hypothesis proved, and every sequence with the
  exported properties (even without the `step` relation) makes one update and stops at
  `finish`, so the spurious witness `m = 0`, `stray` of the former statement is excluded;
* `transport_logRatio_le` for `ν = (1, 0) ≤ 2 μ`, `μ` uniform, and `A = {0}`;
* `transport_coupling_scale_le` at `t = 1`, `d = 1`, `j = 0` (`L = 2`, `a_0 = 2`,
  `a_1 = 3/2`, `c = 6 ≤ 4 t L = 8`).
-/

namespace CommunicationComplexityChecks.CubeRootRankTransportIteration

open Matrix CommunicationComplexity.CubeRootRank
open scoped MatrixOrder

/-! ### The definitions -/

/-- At one row with `S = E = (1)` and `T = 1` the pair and the anchor are kept. -/
example : truncKept (fun _ : Fin 1 => (1 : ℝ)) 1 1 1 0 0 = 1 := by
  simp [truncKept, truncLoss]

/-- At one row with `S = E = (1)` and `T = 1/2` the anchor is deleted (`E_xx = 1 > T μ_x`). -/
theorem truncMass_half : truncMass (fun _ : Fin 1 => (1 : ℝ)) 1 1 (1 / 2) 0 = 0 := by
  simp [truncMass, truncKept]
  norm_num

/-! ### A concrete instance of the choice of the next state -/

/-- The uniform law on two rows. -/
noncomputable def μ2 : Fin 2 → ℝ := fun _ => 1 / 2

theorem isLaw_μ2 : IsLaw μ2 :=
  ⟨fun _ => by norm_num [μ2], by simp [μ2]⟩

/-- The identity coupling `S = diag(√(1/2), √(1/2))`. -/
noncomputable def S2 : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun _ => √(1 / 2)

theorem S2_sq (i x : Fin 2) : S2 i x ^ 2 = if i = x then 1 / 2 else 0 := by
  by_cases h : i = x
  · subst h
    simp [S2, Real.sq_sqrt]
  · simp [S2, h]

theorem S2_row (i : Fin 2) : ∑ x, S2 i x ^ 2 = μ2 i := by
  simp only [S2_sq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, μ2]

theorem S2_col (x : Fin 2) : ∑ i, S2 i x ^ 2 = μ2 x := by
  simp only [S2_sq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, μ2]

/-- A potential that vanishes on the diagonal. -/
def φ2 : Fin 2 → Fin 2 → ℝ := fun x i => if i = x then 0 else 1

/-- **`exists_anchor_bounded_ratio` with every hypothesis proved.** -/
example : ∃ x, 0 < μ2 x ∧ 0 < truncMass μ2 S2 1 1000 x ∧ IsLaw (truncCond μ2 S2 1 1000 x) ∧
    (∀ i, truncCond μ2 S2 1 1000 x i ≤ 8 * 1000 * μ2 i) ∧
    ∑ i, truncCond μ2 S2 1 1000 x i * φ2 x i ≤ 1 - 1 / 40 := by
  refine exists_anchor_bounded_ratio (ε := 0) (M := 1) isLaw_μ2 S2_row S2_col
    (transpose_one) (Matrix.mul_one 1) ?_ (by norm_num) φ2 ?_ le_rfl one_pos ?_ ?_
  · simp
  · intro x i
    unfold φ2
    split_ifs <;> norm_num
  · have : ∀ i x : Fin 2, S2 i x ^ 2 * φ2 x i = 0 := fun i x => by
      rw [S2_sq]
      unfold φ2
      split_ifs <;> simp_all
    simp only [this, Finset.sum_const_zero]
    norm_num
  · simp [Matrix.trace_one]
    norm_num

/-- **The deletion hypothesis cannot be dropped.** At one row with `S = E = (1)`, `ε = 0`,
`T = 1/2`, `φ = 0` and `M = F₀ = R = 1`, every hypothesis of `exists_anchor_bounded_ratio`
except `80 M (12 ε + tr E / T) ≤ R` holds, that one fails, and so does the conclusion. -/
example : IsLaw (fun _ : Fin 1 => (1 : ℝ)) ∧
    (∀ i, ∑ x, (1 : Matrix (Fin 1) (Fin 1) ℝ) i x ^ 2 = 1) ∧
    (∑ i, ∑ x, ((1 : Matrix (Fin 1) (Fin 1) ℝ) * (1 - 1)) i x ^ 2 ≤ 0) ∧
    (∑ i, ∑ x, (1 : Matrix (Fin 1) (Fin 1) ℝ) i x ^ 2 * (0 : ℝ) ≤ 1 - 1 / 20) ∧
    ¬ (80 * 1 * (12 * 0 + (1 : Matrix (Fin 1) (Fin 1) ℝ).trace / (1 / 2)) ≤ (1 : ℝ)) ∧
    ¬ ∃ x, 0 < (1 : ℝ) ∧
      0 < truncMass (fun _ : Fin 1 => (1 : ℝ)) 1 1 (1 / 2) x := by
  refine ⟨⟨fun _ => zero_le_one, by simp⟩, fun i => by
    rw [Fin.sum_univ_one, Fin.fin_one_eq_zero i, one_apply_eq, one_pow], by simp, by norm_num,
    ?_, ?_⟩
  · simp [Matrix.trace_one]
    norm_num
  · rintro ⟨x, -, hx⟩
    rw [Fin.fin_one_eq_zero x, truncMass_half] at hx
    exact lt_irrefl 0 hx

/-! ### A concrete instance with the paper's parameters -/

/-- Two distinct points `0` and `e_1` of `ℝ^1`. -/
noncomputable def z2 : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun i => if i = 0 then 0 else EuclideanSpace.single 0 1

theorem z2_norm (i : Fin 2) : ‖z2 i‖ ≤ 2 / 2 := by
  unfold z2
  split_ifs <;> simp

theorem scaleL_one : scaleL 1 = 2 := by
  have : (4 : ℕ) = 2 ^ 2 := by norm_num
  simp only [scaleL, mul_one, this, Nat.clog_pow 2 2 (by norm_num)]

/-- **`exists_anchor_bounded_ratio_paper` with every hypothesis proved**: `n = 2`, `d = 1`,
`t = 1`, `c = 1 ≤ 4 t L = 8`, `C = 2`, `φ = 0`, `M = F₀ = R = 1`. -/
example : ∃ E : Matrix (Fin 2) (Fin 2) ℝ, Eᵀ = E ∧ E * E = E ∧
    (vecMulVec (fun i => √(μ2 i)) (fun i => √(μ2 i)) ⊙
      gaussGramLow 1 z2 (truncDeg 2 1 2 + 1)) * (1 - E) = 0 ∧
    E.trace ≤ ((Fintype.card (Fin 1) : ℝ) + 1) ^ truncDeg 2 1 2 ∧
    Real.log (8 * (((Fintype.card (Fin 1) : ℝ) + 1) ^ truncDeg 2 1 2 * ((2 : ℕ) : ℝ) ^ 40)) ≤
      4800 * (1 + 2 ^ 2) * 1 * Real.log (2 * ((2 : ℕ) : ℝ)) ^ 2 ∧
    ∃ x, 0 < μ2 x ∧
      IsLaw (truncCond μ2 (CFC.sqrt (couplingKernel μ2 1 z2)) E
        (((Fintype.card (Fin 1) : ℝ) + 1) ^ truncDeg 2 1 2 * ((2 : ℕ) : ℝ) ^ 40) x) ∧
      (∀ i, truncCond μ2 (CFC.sqrt (couplingKernel μ2 1 z2)) E
        (((Fintype.card (Fin 1) : ℝ) + 1) ^ truncDeg 2 1 2 * ((2 : ℕ) : ℝ) ^ 40) x i ≤
        8 * (((Fintype.card (Fin 1) : ℝ) + 1) ^ truncDeg 2 1 2 * ((2 : ℕ) : ℝ) ^ 40) * μ2 i) ∧
      ∑ i, truncCond μ2 (CFC.sqrt (couplingKernel μ2 1 z2)) E
        (((Fintype.card (Fin 1) : ℝ) + 1) ^ truncDeg 2 1 2 * ((2 : ℕ) : ℝ) ^ 40) x i *
          (fun _ _ => (0 : ℝ)) x i ≤ 1 - 1 / 40 := by
  refine exists_anchor_bounded_ratio_paper isLaw_μ2 (n := 2) (by norm_num) (by simp) le_rfl
    zero_le_one ?_ z2 z2_norm (fun _ _ => (0 : ℝ)) (M := 1) (by simp) le_rfl one_pos
    (by simp; norm_num) (by norm_num)
  simp [scaleL_one]
  norm_num

/-! ### The number of updates -/

/-- **`transport_iterations_le` for one update**: `F = (1, 39/40)`, `R = 1`, `Λ = 1`, `B = 1`. -/
example : ((1 : ℕ) : ℝ) ≤ 1 + 40 * (1 + 2) * Real.log (2 * 1 / Real.log 2) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine transport_iterations_le (F := fun k => 1 - (k : ℝ) / 40) (R := fun _ => 1) (Λ := 1)
    zero_le_one (by norm_num at hl ⊢; linarith) (fun _ _ => by norm_num) (fun k hk => ?_)
    (fun k hk => ?_) (fun k hk => ?_) (by simp)
  · obtain rfl : k = 0 := by omega
    norm_num at hl ⊢
    linarith
  · obtain rfl : k = 0 := by omega
    norm_num
  · obtain rfl : k = 0 := by omega
    norm_num

/-- **The floor `(log 2) R ≤ F` cannot be dropped.** `F k = -k` and `R k = 1` satisfy every other
hypothesis of `transport_iterations_le` with `Λ = 0`, `B = 1` for `m = 1000` updates, the floor
fails, and the bound `1 + 80 log(2 / log 2)` is below `1000`. -/
example : (∀ k : ℕ, k < 1000 → (1 : ℝ) / 2 < 1) ∧
    (∀ k : ℕ, k < 1000 → -(k : ℝ) ≤ 0 * 1 + 1) ∧
    (∀ k : ℕ, k < 1000 → -((k + 1 : ℕ) : ℝ) ≤ -(k : ℝ) - 1 / 40) ∧ (-((0 : ℕ) : ℝ) ≤ 1) ∧
    Real.log 2 ≤ 2 * 1 ∧ ¬ (∀ k : ℕ, k < 1000 → Real.log 2 * 1 ≤ -(k : ℝ)) ∧
    ¬ ((1000 : ℕ) : ℝ) ≤ 1 + 40 * (0 + 2) * Real.log (2 * 1 / Real.log 2) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  norm_num at hl hl'
  refine ⟨fun _ _ => by norm_num, fun k _ => by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith,
    fun k _ => by push_cast; linarith, by simp, by linarith, fun h => ?_, ?_⟩
  · have := h 0 (by norm_num)
    push_cast at this
    linarith
  have h1 : Real.log (2 * 1 / Real.log 2) ≤ 2 * 1 / Real.log 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : 2 * 1 / Real.log 2 ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  push_cast
  linarith

/-- **`exists_transport_stop` with every hypothesis proved**: states `s ∈ ℕ` run while
`s < 3`, potential `3 - s`, `R = 1`, `Λ = 2`, `B = 3`, legal update `s ↦ s + 1`, constant law,
`ρ = 1`. -/
theorem transport_stop_nat : ∃ (m : ℕ) (s : ℕ → ℕ), s 0 = 0 ∧
    (∀ k < m, s k < 3 ∧ s (k + 1) = s k + 1 ∧
      3 - ((s (k + 1) : ℕ) : ℝ) ≤ 3 - ((s k : ℕ) : ℝ) - 1 / 40 ∧
      ∀ i : Unit, (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) (s (k + 1)) i ≤
        1 * (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) (s k) i) ∧
    ¬ s m < 3 ∧ (m : ℝ) ≤ 1 + 40 * (2 + 2) * Real.log (2 * 3 / Real.log 2) ∧
    ∀ i : Unit, (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) (s m) i ≤
      1 ^ m * (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) 0 i := by
  have hl := Real.log_two_lt_d9
  norm_num at hl
  refine exists_transport_stop (fun s : ℕ => s < 3) (fun s s' => s' = s + 1)
    (fun s => 3 - (s : ℝ)) (fun _ => 1) (fun _ _ => (1 : ℝ)) (by norm_num) (by linarith)
    zero_le_one (fun s hs => ?_)
    (fun s _ => ⟨s + 1, rfl, by push_cast; linarith, fun _ => by norm_num⟩) 0 (by simp)
  have : (s : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hs
  have h0 : (0 : ℝ) ≤ s := s.cast_nonneg
  refine ⟨by norm_num, ?_, by linarith⟩
  linarith

/-- **The exported sequence is the iteration**: in `transport_stop_nat` the states are
`0, 1, 2, 3` and the iteration stops after exactly `m = 3` updates, at the state `3`. -/
example : ∃ (m : ℕ) (s : ℕ → ℕ), m = 3 ∧ s m = 3 ∧ ∀ k ≤ m, s k = k := by
  obtain ⟨m, s, h0, hchain, hstop, -, -⟩ := transport_stop_nat
  have hs : ∀ k ≤ m, s k = k := by
    intro k hk
    induction k with
    | zero => exact h0
    | succ k ih => rw [(hchain k (by omega)).2.1, ih (by omega)]
  have hm : m = 3 := by
    rcases Nat.lt_or_ge m 3 with h | h
    · exact absurd (by rw [hs m le_rfl]; exact h) hstop
    · by_contra hne
      have := (hchain 3 (by omega)).1
      rw [hs 3 (by omega)] at this
      exact lt_irrefl 3 this
  exact ⟨m, s, hm, by rw [hs m le_rfl, hm], hs⟩

/-- **`exists_transport_stop_logRatio` with every hypothesis proved**, for the same states and
`ρ = 1`: the stopped state keeps the row mass of every row set. -/
example : ∃ (m : ℕ) (s : ℕ → ℕ), s 0 = 0 ∧ ¬ s m < 3 ∧ ∀ A : Finset Unit,
    0 < ∑ i ∈ A, (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) (s m) i →
      0 < ∑ i ∈ A, (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) 0 i ∧
      -Real.log (∑ i ∈ A, (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) 0 i) ≤
        (1 + 40 * (2 + 2) * Real.log (2 * 3 / Real.log 2)) * Real.log 1 -
          Real.log (∑ i ∈ A, (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) (s m) i) := by
  have hl := Real.log_two_lt_d9
  norm_num at hl
  obtain ⟨m, s, h0, -, hstop, -, -, hmass⟩ := exists_transport_stop_logRatio
    (fun s : ℕ => s < 3) (fun s s' => s' = s + 1) (fun s => 3 - (s : ℝ))
    (fun _ => 1) (fun _ _ => (1 : ℝ)) (Λ := 2) (B := 3) (by norm_num) (by linarith) le_rfl
    (fun s hs => by
      have : (s : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hs
      have h0 : (0 : ℝ) ≤ s := s.cast_nonneg
      refine ⟨by norm_num, ?_, by linarith⟩
      linarith)
    (fun s _ => ⟨s + 1, rfl, by push_cast; linarith, fun _ => by norm_num⟩) 0 (by simp)
  exact ⟨m, s, h0, hstop, hmass⟩

/-! ### The auditor's three-state system -/

/-- Three states: `start` (running, potential `1`), `finish` (stopped, potential `0`) and
`stray` (stopped, potential `2`, reached by no update). -/
inductive Three
  | start
  | finish
  | stray
  deriving DecidableEq

/-- The potential of the three states. -/
def Three.pot : Three → ℝ
  | .start => 1
  | .finish => 0
  | .stray => 2

/-- The update: `start ↦ finish`. -/
def Three.next : Three → Three
  | .start => .finish
  | s => s

/-- **`exists_transport_stop` for the three-state system**, every hypothesis proved: only
`start` runs, `R = 1`, `Λ = 0`, `B = 1`, constant law, `ρ = 1`, legal updates `s ↦ next s`. -/
theorem three_stop : ∃ (m : ℕ) (s : ℕ → Three), s 0 = .start ∧
    (∀ k < m, s k = .start ∧ s (k + 1) = Three.next (s k) ∧
      (s (k + 1)).pot ≤ (s k).pot - 1 / 40 ∧
      ∀ i : Unit, (fun (_ : Three) (_ : Unit) => (1 : ℝ)) (s (k + 1)) i ≤
        1 * (fun (_ : Three) (_ : Unit) => (1 : ℝ)) (s k) i) ∧
    ¬ s m = .start ∧ (m : ℝ) ≤ 1 + 40 * (0 + 2) * Real.log (2 * 1 / Real.log 2) ∧
    ∀ i : Unit, (fun (_ : Three) (_ : Unit) => (1 : ℝ)) (s m) i ≤
      1 ^ m * (fun (_ : Three) (_ : Unit) => (1 : ℝ)) .start i := by
  have hl := Real.log_two_lt_d9
  norm_num at hl
  refine exists_transport_stop (fun s => s = .start) (fun s s' => s' = Three.next s) Three.pot
    (fun _ => 1) (fun _ _ => (1 : ℝ)) (Λ := 0) (B := 1) le_rfl (by linarith) zero_le_one ?_ ?_
    .start
    (by norm_num [Three.pot])
  · rintro s rfl
    exact ⟨by norm_num, by norm_num [Three.pot]; linarith, by norm_num [Three.pot]⟩
  · rintro s rfl
    exact ⟨.finish, rfl, by norm_num [Three.pot], fun _ => by norm_num⟩

/-- **The spurious witness is ruled out.** Every sequence with the exported properties (from
`start`, running states with potential decreasing by `R/40 = 1/40` at every update, a stopped
last state), even without the `step` relation, makes exactly one update and stops at
`finish`. In particular the pair `m = 0`, stopped state `stray` (of higher potential than
`start`), which satisfied the former conclusion of `exists_transport_stop`, does not satisfy the
present one. -/
theorem three_stop_finish (m : ℕ) (s : ℕ → Three) (h0 : s 0 = .start)
    (hchain : ∀ k < m, s k = .start ∧ (s (k + 1)).pot ≤ (s k).pot - 1 / 40)
    (hstop : ¬ s m = .start) : m = 1 ∧ s m = .finish := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hstop h0
  have h1 : s 1 = .finish := by
    have h := (hchain 0 (by omega)).2
    rw [h0] at h
    cases h' : s 1 with
    | start => rw [h'] at h; norm_num [Three.pot] at h
    | finish => rfl
    | stray => rw [h'] at h; norm_num [Three.pot] at h
  have hm1 : m = 1 := by
    by_contra hne
    have := (hchain 1 (by omega)).1
    rw [h1] at this
    exact Three.noConfusion this
  subst hm1
  exact ⟨rfl, h1⟩

/-- The iteration of the three-state system stops at `finish` after one update, never at
`stray`. -/
example : ∃ (m : ℕ) (s : ℕ → Three), m = 1 ∧ s m = .finish ∧ s m ≠ .stray := by
  obtain ⟨m, s, h0, hchain, hstop, -, -⟩ := three_stop
  obtain ⟨hm, hs⟩ := three_stop_finish m s h0
    (fun k hk => ⟨(hchain k hk).1, (hchain k hk).2.2.1⟩) hstop
  exact ⟨m, s, hm, hs, by rw [hs]; exact Three.noConfusion⟩

/-! ### The accumulated likelihood ratio and the coupling scale -/

/-- `ν = (1, 0) ≤ 2 μ` for the uniform `μ`: the row set `{0}` has `-log μ({0}) ≤ log 2`. -/
example : 0 < ∑ i ∈ ({0} : Finset (Fin 2)), μ2 i ∧
    -Real.log (∑ i ∈ ({0} : Finset (Fin 2)), μ2 i) ≤
      ((1 : ℕ) : ℝ) * Real.log 2 -
        Real.log (∑ i ∈ ({0} : Finset (Fin 2)), (![1, 0] : Fin 2 → ℝ) i) :=
  transport_logRatio_le (μ := μ2) two_pos (fun i => by fin_cases i <;> norm_num [μ2]) _
    (by simp)

/-- The coupling scale at `t = 1`, `d = 1`, `j = 0`: `L = 2`, `a_0 = 2`, `a_1 = 3/2`, so
`c = 3 / (1/2) = 6 ≤ 4 t L = 8`. -/
example : scaleA 1 1 0 * scaleA 1 1 (0 + 1) / (scaleA 1 1 0 - scaleA 1 1 (0 + 1)) = 6 ∧
    scaleA 1 1 0 * scaleA 1 1 (0 + 1) / (scaleA 1 1 0 - scaleA 1 1 (0 + 1)) ≤
      4 * 1 * scaleL 1 := by
  refine ⟨?_, transport_coupling_scale_le one_pos (by rw [scaleL_one]; norm_num)⟩
  simp [scaleA, scaleL_one]
  norm_num

end CommunicationComplexityChecks.CubeRootRankTransportIteration
