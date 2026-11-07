import CommunicationComplexity.Probability.BadSteps

/-!
# Greater-than: the noisy binary search walk

The deterministic part of the noisy binary search of `GREATER_THAN_PLAN.md` §2.3 (the random
walk with backtracking of Feige, Raghavan, Peleg and Upfal). Nothing here mentions inputs or
probabilities: the walk searches for an unknown target `j < 2 ^ D` and is driven by answers to
threshold queries "`j ≤ m`?", some of which may be wrong.

## The tree and the walk

* `Search.State`: a node `(lvl, idx)` of the dyadic tree of depth `D`, standing for the interval
  `[idx · 2^(D - lvl), (idx + 1) · 2^(D - lvl))` of candidates, together with a counter `cnt`
  used at the leaves (`lvl = D`). `Search.Valid D σ` records `lvl ≤ D`, `idx < 2 ^ lvl` and
  `cnt = 0` off the leaves.
* `Search.thr D σ`: the three thresholds queried at `σ`: `hi`, `lo - 1` (ignored when `lo = 0`)
  and `mid` (ignored at leaves). `Search.truth D j σ` gives the correct answers
  `decide (j ≤ thr D σ i)`.
* `Search.step D σ a`: one step of the walk given the answers `a : Fin 3 → Bool`. If the answers
  say that the target lies in the interval of `σ` (`consistent`), an inner node moves to the
  child indicated by `mid`, and a leaf increments its counter. Otherwise the walk backtracks: a
  leaf with a positive counter decrements it, and any other node moves to its parent (the root
  stays put).

## The potential

`Search.dist D j ℓ b` is the tree distance from `(ℓ, b)` to the target leaf `(D, j)`, defined
without common ancestors: it is `D - ℓ` on the path to the target, and one more than the distance
of the parent elsewhere. The potential `Search.pot D j σ` is `-cnt` at the target leaf and
`dist + cnt` elsewhere. For `j < 2 ^ D` and valid states:

* `pot_root`: the root has potential `D`;
* `pot_step_truth`: a step with the correct answers lowers the potential by exactly `1`;
* `pot_step_le`: every step raises it by at most `1`;
* `eq_target_of_pot_neg`: negative potential means the walk is at the target leaf with a positive
  counter.

## The analysis

For any answer function `ans`, the walk `FinDist.runSteps (walkStep D ans)` satisfies
`Φ_T + T ≤ Φ_0 + 2 · #bad` (`pot_runSteps_le`), where a step is bad when its answers differ from
the truth (`IsBad`) and `#bad` is `FinDist.badCount`. Hence `runSteps_root_eq_target`: if
`D + 2 · #bad < T`, after `T` steps from the root the walk is at the target leaf with a positive
counter.
-/

namespace CommunicationComplexity.GreaterThan.Search

/-- A state of the walk: the node `(lvl, idx)` and the leaf counter `cnt`. -/
structure State where
  /-- The depth of the node. -/
  lvl : ℕ
  /-- The index of the node among those at depth `lvl`. -/
  idx : ℕ
  /-- The counter, used at the leaves. -/
  cnt : ℕ
  deriving DecidableEq

variable (D : ℕ)

/-- The start of the walk: the root with counter `0`. -/
def root : State :=
  ⟨0, 0, 0⟩

/-- The invariant of the walk: a node of the tree of depth `D`, with counter `0` off the leaves. -/
def Valid (σ : State) : Prop :=
  σ.lvl ≤ D ∧ σ.idx < 2 ^ σ.lvl ∧ (σ.lvl < D → σ.cnt = 0)

theorem valid_root : Valid D root :=
  ⟨Nat.zero_le _, by simp [root], fun _ => rfl⟩

/-- The upper threshold `hi = (idx + 1) · 2^(D - lvl) - 1`: the target is `≤ hi`. -/
def thrHi (σ : State) : ℕ :=
  (σ.idx + 1) * 2 ^ (D - σ.lvl) - 1

/-- The lower threshold `lo - 1 = idx · 2^(D - lvl) - 1`: the target is not `≤ lo - 1`. Its answer
is ignored when `lo = 0`. -/
def thrLo (σ : State) : ℕ :=
  σ.idx * 2 ^ (D - σ.lvl) - 1

/-- The middle threshold `mid = (2 idx + 1) · 2^(D - lvl - 1) - 1`, the last candidate of the left
child. Its answer is ignored at leaves. -/
def thrMid (σ : State) : ℕ :=
  (2 * σ.idx + 1) * 2 ^ (D - σ.lvl - 1) - 1

/-- The three thresholds queried at `σ`. -/
def thr (σ : State) : Fin 3 → ℕ :=
  ![thrHi D σ, thrLo D σ, thrMid D σ]

@[simp] theorem thr_zero (σ : State) : thr D σ 0 = thrHi D σ := rfl
@[simp] theorem thr_one (σ : State) : thr D σ 1 = thrLo D σ := rfl
@[simp] theorem thr_two (σ : State) : thr D σ 2 = thrMid D σ := rfl

/-- The answers say that the target lies in the interval of `σ`: `hi` passes, and `lo - 1` fails
or `lo = 0`. -/
def consistent (σ : State) (a : Fin 3 → Bool) : Bool :=
  a 0 && (decide (σ.idx = 0) || !a 1)

/-- Move to the parent, with counter `0`; the root stays put. -/
def up (σ : State) : State :=
  if σ.lvl = 0 then σ else ⟨σ.lvl - 1, σ.idx / 2, 0⟩

/-- **One step of the walk** with answers `a` to the three threshold queries. -/
def step (σ : State) (a : Fin 3 → Bool) : State :=
  if σ.lvl < D then
    if consistent σ a then
      (if a 2 then ⟨σ.lvl + 1, 2 * σ.idx, 0⟩ else ⟨σ.lvl + 1, 2 * σ.idx + 1, 0⟩)
    else up σ
  else if consistent σ a then ⟨σ.lvl, σ.idx, σ.cnt + 1⟩
  else if σ.cnt = 0 then up σ else ⟨σ.lvl, σ.idx, σ.cnt - 1⟩

/-- The walk accepts its final state when it is a leaf with a positive counter. -/
def Accepts (σ : State) : Prop :=
  σ.lvl = D ∧ 1 ≤ σ.cnt

instance (σ : State) : Decidable (Accepts D σ) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem valid_up {σ : State} (hσ : Valid D σ) : Valid D (up σ) := by
  unfold up
  split_ifs with h0
  · exact hσ
  obtain ⟨h1, h2, -⟩ := hσ
  · refine ⟨by simp only; omega, ?_, fun _ => rfl⟩
    obtain ⟨l, hl⟩ : ∃ l, σ.lvl = l + 1 := ⟨σ.lvl - 1, by omega⟩
    simp only [hl, Nat.add_sub_cancel]
    rw [hl, pow_succ] at h2
    omega

/-- Every step preserves the invariant, whatever the answers. -/
theorem valid_step {σ : State} (hσ : Valid D σ) (a : Fin 3 → Bool) : Valid D (step D σ a) := by
  have hup := valid_up D hσ
  obtain ⟨h1, h2, h3⟩ := hσ
  unfold step
  split_ifs with hl hc ha hc' hk
  · refine ⟨by simp only; omega, ?_, fun _ => rfl⟩
    simp only [pow_succ]
    omega
  · refine ⟨by simp only; omega, ?_, fun _ => rfl⟩
    simp only [pow_succ]
    omega
  · exact hup
  · exact ⟨h1, h2, fun h => absurd h hl⟩
  · exact hup
  · exact ⟨h1, h2, fun h => absurd h hl⟩

/-! ### The target and the potential -/

variable (j : ℕ)

/-- The correct answers to the three threshold queries at `σ`, for the target `j`. -/
def truth (σ : State) : Fin 3 → Bool :=
  fun i => decide (j ≤ thr D σ i)

@[simp] theorem truth_zero (σ : State) : truth D j σ 0 = decide (j ≤ thrHi D σ) := rfl
@[simp] theorem truth_one (σ : State) : truth D j σ 1 = decide (j ≤ thrLo D σ) := rfl
@[simp] theorem truth_two (σ : State) : truth D j σ 2 = decide (j ≤ thrMid D σ) := rfl

/-- The tree distance from the node `(ℓ, b)` to the target leaf `(D, j)`: `D - ℓ` on the path to
the target (`j / 2^(D - ℓ) = b`), and one more than the distance of the parent elsewhere. The
root is always on the path. -/
def dist : ℕ → ℕ → ℕ
  | 0, _ => D
  | ℓ + 1, b => if j / 2 ^ (D - (ℓ + 1)) = b then D - (ℓ + 1) else dist ℓ (b / 2) + 1

/-- The potential: `-cnt` at the target leaf, and the distance plus the counter elsewhere. -/
def pot (σ : State) : ℤ :=
  if σ.lvl = D ∧ σ.idx = j then -(σ.cnt : ℤ) else (dist D j σ.lvl σ.idx : ℤ) + σ.cnt

variable {D j}

theorem dist_of_onPath {ℓ b : ℕ} (h : j / 2 ^ (D - ℓ) = b) : dist D j ℓ b = D - ℓ := by
  cases ℓ with
  | zero => rfl
  | succ ℓ => simp [dist, h]

theorem dist_succ_of_not_onPath {ℓ b : ℕ} (h : j / 2 ^ (D - (ℓ + 1)) ≠ b) :
    dist D j (ℓ + 1) b = dist D j ℓ (b / 2) + 1 := by
  simp [dist, h]

/-- The parent of a node on the path is on the path. -/
theorem onPath_parent {ℓ b : ℕ} (hℓ : ℓ + 1 ≤ D) (h : j / 2 ^ (D - (ℓ + 1)) = b) :
    j / 2 ^ (D - ℓ) = b / 2 := by
  have e : D - ℓ = D - (ℓ + 1) + 1 := by omega
  rw [e, pow_succ, ← Nat.div_div_eq_div_mul, h]

/-- The root is on the path to every target `j < 2 ^ D`. -/
theorem onPath_root (hj : j < 2 ^ D) : j / 2 ^ (D - 0) = 0 := by
  rw [Nat.sub_zero]
  exact Nat.div_eq_of_lt hj

/-- Moving from a child to its parent raises the distance by at most `1`. -/
theorem dist_parent_le {ℓ : ℕ} (hℓ : ℓ + 1 ≤ D) (b : ℕ) :
    dist D j ℓ (b / 2) ≤ dist D j (ℓ + 1) b + 1 := by
  by_cases h : j / 2 ^ (D - (ℓ + 1)) = b
  · rw [dist_of_onPath h, dist_of_onPath (onPath_parent hℓ h)]
    omega
  · rw [dist_succ_of_not_onPath h]
    omega

/-- Moving from a parent to its child raises the distance by at most `1`. -/
theorem dist_child_le {ℓ : ℕ} (hℓ : ℓ + 1 ≤ D) (c : ℕ) :
    dist D j (ℓ + 1) c ≤ dist D j ℓ (c / 2) + 1 := by
  by_cases h : j / 2 ^ (D - (ℓ + 1)) = c
  · rw [dist_of_onPath h, dist_of_onPath (onPath_parent hℓ h)]
    omega
  · rw [dist_succ_of_not_onPath h]

/-- With counter `0`, the potential is the distance. -/
theorem pot_cnt_zero {ℓ b : ℕ} : pot D j ⟨ℓ, b, 0⟩ = dist D j ℓ b := by
  unfold pot
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [dist_of_onPath (by simp)]
    simp
  · simp

theorem pot_root : pot D j root = D := by
  rw [root, pot_cnt_zero]
  rfl

/-- **Negative potential**: the walk is at the target leaf with a positive counter. -/
theorem eq_target_of_pot_neg {σ : State} (h : pot D j σ < 0) :
    σ.lvl = D ∧ σ.idx = j ∧ 1 ≤ σ.cnt := by
  unfold pot at h
  split_ifs at h with ht
  · exact ⟨ht.1, ht.2, by omega⟩
  · omega

/-! ### The correct answers -/

/-- The correct answers are consistent exactly on the path to the target. -/
theorem consistent_truth_iff (σ : State) :
    consistent σ (truth D j σ) = true ↔ j / 2 ^ (D - σ.lvl) = σ.idx := by
  rw [consistent, truth_zero, truth_one]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  unfold thrHi thrLo
  have hP : 0 < 2 ^ (D - σ.lvl) := by positivity
  generalize 2 ^ (D - σ.lvl) = P at hP ⊢
  generalize σ.idx = b
  have hdiv : j / P = b ↔ b * P ≤ j ∧ j < (b + 1) * P := by
    rw [← Nat.le_div_iff_mul_le hP, ← Nat.div_lt_iff_lt_mul hP]
    omega
  rw [hdiv, add_mul, one_mul]
  have hb : b = 0 ↔ b * P = 0 := by
    rw [Nat.mul_eq_zero]
    omega
  rw [hb]
  generalize b * P = A
  omega

/-- On the path, the correct answer to `mid` points to the child on the path. -/
theorem truth_two_iff {σ : State} (hl : σ.lvl < D) (hon : j / 2 ^ (D - σ.lvl) = σ.idx) :
    (truth D j σ 2 = true ↔ j / 2 ^ (D - (σ.lvl + 1)) = 2 * σ.idx) ∧
      (truth D j σ 2 = false ↔ j / 2 ^ (D - (σ.lvl + 1)) = 2 * σ.idx + 1) := by
  rw [truth_two]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  unfold thrMid
  have e : D - σ.lvl = D - (σ.lvl + 1) + 1 := by omega
  have e' : D - σ.lvl - 1 = D - (σ.lvl + 1) := by omega
  rw [e']
  rw [e, pow_succ, ← Nat.div_div_eq_div_mul] at hon
  have hP : 0 < 2 ^ (D - (σ.lvl + 1)) := by positivity
  have hlt : j < (2 * σ.idx + 1) * 2 ^ (D - (σ.lvl + 1)) ↔
      j / 2 ^ (D - (σ.lvl + 1)) < 2 * σ.idx + 1 := (Nat.div_lt_iff_lt_mul hP).symm
  have hpos : 1 ≤ (2 * σ.idx + 1) * 2 ^ (D - (σ.lvl + 1)) :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) hP.ne')
  generalize j / 2 ^ (D - (σ.lvl + 1)) = J at hon hlt
  generalize (2 * σ.idx + 1) * 2 ^ (D - (σ.lvl + 1)) = M at hlt hpos
  have h1 := Nat.div_add_mod J 2
  have h2 := Nat.mod_lt J two_pos
  constructor <;> omega

/-! ### The three potential lemmas -/

/-- **A good step lowers the potential by exactly `1`.** -/
theorem pot_step_truth (hj : j < 2 ^ D) {σ : State} (hσ : Valid D σ) :
    pot D j (step D σ (truth D j σ)) = pot D j σ - 1 := by
  obtain ⟨ℓ, b, k⟩ := σ
  obtain ⟨h1, h2, h3⟩ := hσ
  simp only at h1 h2 h3
  have hcons := consistent_truth_iff (D := D) (j := j) ⟨ℓ, b, k⟩
  simp only at hcons
  by_cases hl : ℓ < D
  · -- An inner node.
    obtain rfl : k = 0 := h3 hl
    by_cases hon : j / 2 ^ (D - ℓ) = b
    · -- On the path: move to the child on the path.
      have hc : consistent ⟨ℓ, b, 0⟩ (truth D j ⟨ℓ, b, 0⟩) = true := hcons.2 hon
      have hmid := truth_two_iff (D := D) (j := j) (σ := ⟨ℓ, b, 0⟩) hl hon
      simp only at hmid
      have key : ∀ c, j / 2 ^ (D - (ℓ + 1)) = c →
          pot D j ⟨ℓ + 1, c, 0⟩ = pot D j ⟨ℓ, b, 0⟩ - 1 := by
        intro c hc'
        rw [pot_cnt_zero, pot_cnt_zero, dist_of_onPath hc', dist_of_onPath hon]
        omega
      unfold step
      simp only [hl, ite_true, hc]
      cases ht : truth D j ⟨ℓ, b, 0⟩ 2
      · exact key _ (hmid.2.1 ht)
      · exact key _ (hmid.1.1 ht)
    · -- Off the path: move to the parent.
      have hc : consistent ⟨ℓ, b, 0⟩ (truth D j ⟨ℓ, b, 0⟩) = false := by
        rw [← Bool.not_eq_true, hcons]
        exact hon
      unfold step
      simp only [hl, ite_true, hc, Bool.false_eq_true, ite_false]
      cases ℓ with
      | zero =>
        exact absurd (by simpa using (onPath_root hj).trans (by omega : 0 = b)) hon
      | succ ℓ =>
        simp only [up, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [pot_cnt_zero, pot_cnt_zero, dist_succ_of_not_onPath hon]
        omega
  · -- A leaf.
    obtain rfl : ℓ = D := by omega
    have hon : j / 2 ^ (ℓ - ℓ) = b ↔ b = j := by simp [eq_comm]
    by_cases hbj : b = j
    · subst hbj
      have hc : consistent ⟨ℓ, b, k⟩ (truth ℓ b ⟨ℓ, b, k⟩) = true := hcons.2 (hon.2 rfl)
      unfold step
      simp only [hl, ite_false, hc, ite_true, pot, and_self]
      push_cast
      ring
    · have hc : consistent ⟨ℓ, b, k⟩ (truth ℓ j ⟨ℓ, b, k⟩) = false := by
        rw [← Bool.not_eq_true, hcons, hon]
        exact hbj
      unfold step
      simp only [hl, ite_false, hc, Bool.false_eq_true]
      by_cases hk : k = 0
      · subst hk
        simp only [ite_true]
        cases ℓ with
        | zero =>
          exact absurd (by omega : b = j) hbj
        | succ ℓ =>
          have hoff : j / 2 ^ (ℓ + 1 - (ℓ + 1)) ≠ b := fun e => hbj (hon.1 e)
          simp only [up, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
          rw [pot_cnt_zero, pot_cnt_zero, dist_succ_of_not_onPath hoff]
          omega
      · simp only [hk, ite_false, pot, hbj, and_false]
        push_cast [Nat.one_le_iff_ne_zero.2 hk]
        ring

/-- **Every step raises the potential by at most `1`.** -/
theorem pot_step_le {σ : State} (hσ : Valid D σ) (a : Fin 3 → Bool) :
    pot D j (step D σ a) ≤ pot D j σ + 1 := by
  obtain ⟨ℓ, b, k⟩ := σ
  obtain ⟨h1, -, h3⟩ := hσ
  simp only at h1 h3
  -- Moving to the parent with counter `0`.
  have hup : ∀ k', (k' = 0 ∨ ℓ = D) → pot D j ⟨ℓ, b, 0⟩ ≤ pot D j ⟨ℓ, b, k'⟩ →
      pot D j (up ⟨ℓ, b, k'⟩) ≤ pot D j ⟨ℓ, b, k'⟩ + 1 := by
    intro k' _ hle
    cases ℓ with
    | zero => simp [up]
    | succ ℓ =>
      simp only [up, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [pot_cnt_zero]
      have := dist_parent_le (j := j) h1 b
      rw [pot_cnt_zero] at hle
      omega
  by_cases hl : ℓ < D
  · obtain rfl : k = 0 := h3 hl
    unfold step
    simp only [hl, ite_true]
    split_ifs
    · rw [pot_cnt_zero, pot_cnt_zero]
      have := dist_child_le (j := j) (by omega : ℓ + 1 ≤ D) (2 * b)
      rw [show 2 * b / 2 = b by omega] at this
      omega
    · rw [pot_cnt_zero, pot_cnt_zero]
      have := dist_child_le (j := j) (by omega : ℓ + 1 ≤ D) (2 * b + 1)
      rw [show (2 * b + 1) / 2 = b by omega] at this
      omega
    · exact hup 0 (Or.inl rfl) le_rfl
  · obtain rfl : ℓ = D := by omega
    unfold step
    simp only [hl, ite_false]
    split_ifs with hc hk
    · unfold pot
      split_ifs <;> push_cast <;> omega
    · subst hk
      exact hup 0 (Or.inl rfl) le_rfl
    · unfold pot
      split_ifs <;> push_cast [Nat.one_le_iff_ne_zero.2 hk] <;> omega

/-! ### The walk driven by an answer function -/

variable (D j)

/-- The transition of the walk when the answers at state `σ` with seed `ω₀` are `ans σ ω₀`. -/
def walkStep {Ω : Type*} (ans : State → Ω → Fin 3 → Bool) (σ : State) (ω₀ : Ω) : State :=
  step D σ (ans σ ω₀)

/-- A step is bad when some of its answers differ from the truth. -/
def IsBad {Ω : Type*} (ans : State → Ω → Fin 3 → Bool) (σ : State) (ω₀ : Ω) : Prop :=
  ans σ ω₀ ≠ truth D j σ

instance {Ω : Type*} (ans : State → Ω → Fin 3 → Bool) (σ : State) (ω₀ : Ω) :
    Decidable (IsBad D j ans σ ω₀) :=
  inferInstanceAs (Decidable (_ ≠ _))

variable {D j}

theorem valid_runSteps {Ω : Type*} (ans : State → Ω → Fin 3 → Bool) (T : ℕ) {σ : State}
    (hσ : Valid D σ) (ω : Fin T → Ω) : Valid D (FinDist.runSteps (walkStep D ans) T σ ω) := by
  induction T generalizing σ with
  | zero => exact hσ
  | succ T ih => exact ih (valid_step D hσ _) _

/-- **The deterministic analysis**: `Φ_T + T ≤ Φ_0 + 2 · #bad`. -/
theorem pot_runSteps_le (hj : j < 2 ^ D) {Ω : Type*} (ans : State → Ω → Fin 3 → Bool) (T : ℕ)
    {σ : State} (hσ : Valid D σ) (ω : Fin T → Ω) :
    pot D j (FinDist.runSteps (walkStep D ans) T σ ω) + T ≤
      pot D j σ + 2 * (FinDist.badCount (walkStep D ans) (IsBad D j ans)
        T σ ω : ℤ) := by
  induction T generalizing σ with
  | zero => simp
  | succ T ih =>
    rw [FinDist.runSteps_succ, FinDist.badCount_succ]
    have hrest := ih (σ := walkStep D ans σ (ω 0)) (valid_step D hσ _) (Fin.tail ω)
    have hone : pot D j (walkStep D ans σ (ω 0)) + 1 ≤
        pot D j σ + 2 * ((if IsBad D j ans σ (ω 0) then 1 else 0 : ℕ) : ℤ) := by
      unfold walkStep
      split_ifs with hb
      · have := pot_step_le (j := j) hσ (ans σ (ω 0))
        push_cast
        omega
      · have he : ans σ (ω 0) = truth D j σ := not_not.1 hb
        rw [he, pot_step_truth hj hσ]
        push_cast
        omega
    push_cast at hrest hone ⊢
    omega

/-- **Few bad steps, correct output.** If `D + 2 · #bad < T`, then after `T` steps from the root
the walk is at the target leaf with a positive counter. -/
theorem runSteps_root_eq_target (hj : j < 2 ^ D) {Ω : Type*} (ans : State → Ω → Fin 3 → Bool)
    (T : ℕ) (ω : Fin T → Ω)
    (hbad : D + 2 * FinDist.badCount (walkStep D ans) (IsBad D j ans)
      T root ω < T) :
    (FinDist.runSteps (walkStep D ans) T root ω).lvl = D ∧
      (FinDist.runSteps (walkStep D ans) T root ω).idx = j ∧
      1 ≤ (FinDist.runSteps (walkStep D ans) T root ω).cnt := by
  refine eq_target_of_pot_neg ?_
  have := pot_runSteps_le hj ans T (valid_root D) ω
  rw [pot_root] at this
  omega

end CommunicationComplexity.GreaterThan.Search
