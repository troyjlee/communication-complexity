import CommunicationComplexity.Partition.Interfaces
import CommunicationComplexity.Protocol.Deterministic

/-!
# The simulation: `D(f ∘ g^N) ≥ (1/2) P^dt(f) log₂ N`, from the Thickness and Projection Lemmas

Stage 6 of `PARTITION_PLAN.md` (§2.5, §4 Stage 6). For a set `ι` of `N` variables and the index
gadget on `m = N^20` values, every protocol for `liftIndex m f` of depth `k ≤ N² − N + 1` yields
a decision tree for `f` with `N^{depth T} ≤ 4^k`; deeper protocols satisfy the bound trivially. So
`(1/2) · P^dt(f) · log₂ N ≤ D(liftIndex m f)`. This is the hard half of Theorem 3 of Göös,
Pitassi and Watson (the Raz–McKenzie simulation, Section 3, Algorithm 1), with `c = 1/2`. The two
lemmas it rests on, `ThicknessLemma` (Lemma 6) and `ProjectionLemma` (Lemma 7), are hypotheses:
they are used only through these pinned `Prop`s (the latter through `ProjAt`, its body at one `N`
and one `ι`, `projectionLemma_iff_projAt`).

## The route (plan §2.5)

Fix a protocol `π` of depth at most `k = D(liftIndex m f)`.

* **Deep protocols.** If `k + N > N² + 1`, then `P^dt(f) log₂ N ≤ N · N ≤ 2k`
  (`half_mul_logb_le_of_deep`).
* **Algorithm 1 as an existence proof.** Otherwise, by strong induction on `depth v + |I|`
  (`exists_tree`), every state `(v, I, A, B, ρ)` satisfying the invariants `Inv`
  * `A`, `B` nonempty and `A_I` thick (`MinDeg ≥ N^17`),
  * `π.run x y = v.run x y` on `A × B`,
  * `ρ i = some (y i (x i))` on `A × B` for `i ∉ I`, and `ρ i = none` for `i ∈ I`,
  * the budget `(2^m)^{|I|} · 2^{depth v + |I|} ≤ 2^{k + N} · |B_I|`,

  has a decision tree `T` that computes `f` on the inputs consistent with `ρ`, with the
  potential `N^{depth T} · |A_I| ≤ 4^{depth v} · m^{|I|}` (`Goal`). The cases:
  * `I = ∅` (`goal_of_empty`): `ρ` determines the input; `T` is a leaf and `|A_∅| = 1`;
  * `v` a leaf (`goal_of_output`): `T` is the same leaf; correctness is the *extended execution*
    (`extended_execution`), which applies the Projection Lemma to every remaining coordinate;
  * a coordinate `i ∈ I` with `AvgDeg_i(A_I) < N^19` (`goal_of_query`): query `i`, and for each
    answer `b` apply the Projection Lemma and recurse on `I ∖ {i}`;
  * otherwise Alice communicates (`goal_of_alice`, through the Thickness Lemma with
    `d = N^19 / 2`) or Bob communicates (`goal_of_bob`).
* **The root** (`inv_root`): `v = π`, `I = ι`, `A`, `B` the full sets, `ρ = none`. The potential
  gives `N^{P^dt(f)} ≤ N^{depth T} ≤ 4^k` (`half_mul_logb_le_of_pow_le`).

The potential and the budget are kept multiplicative in `ℕ`; `logb` appears only in the last
step, at positive arguments. Divisions occur only in `avgDeg` and in the Thickness Lemma's
threshold `d / (2|I|)`, and are cleared with positive denominators (`|A_{I∖{i}}| > 0` since `A` is
nonempty, `|I| ≥ 1` in the communication case). As in Algorithm 1, Bob (like Alice) communicates
only when no coordinate has low average degree. The invariant `ρ i = none` on `I` is maintained
but not needed by the proof. `N₀` is the larger of `4` and the Projection Lemma's threshold.

## Main results

* `Sim.exists_tree`: the induction over states.
* `simulation_lowerBound_of : ThicknessLemma → ProjectionLemma → ∃ N₀, …`: the lower half of
  `SimulationTheorem` with `c = 1/2`.
-/

namespace CommunicationComplexity.Partition

open CommunicationComplexity Protocol
open Real (logb)

namespace Sim

/-! ### Projections -/

section Proj

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- `A_I` is nonempty iff `A` is. -/
theorem proj_nonempty_iff {I : Finset ι} {A : Finset (ι → β)} :
    (proj I A).Nonempty ↔ A.Nonempty :=
  Finset.image_nonempty

/-- A nonempty set has a nonempty projection. -/
theorem card_proj_pos {I : Finset ι} {A : Finset (ι → β)} (hA : A.Nonempty) :
    0 < (proj I A).card :=
  Finset.card_pos.mpr (proj_nonempty_iff.mpr hA)

/-- A set with a nonempty projection is nonempty. -/
theorem nonempty_of_card_proj_pos {I : Finset ι} {A : Finset (ι → β)}
    (h : 0 < (proj I A).card) : A.Nonempty :=
  proj_nonempty_iff.mp (Finset.card_pos.mp h)

/-- Projection is monotone. -/
theorem card_proj_le_of_subset {I : Finset ι} {A A' : Finset (ι → β)} (h : A ⊆ A') :
    (proj I A).card ≤ (proj I A').card :=
  Finset.card_le_card (Finset.image_subset_image h)

/-- Splitting `A` by one bit `g`, one of the two halves keeps at least half of `A_I`. -/
theorem exists_card_proj_le_two_mul_filter (I : Finset ι) (A : Finset (ι → β))
    (g : (ι → β) → Bool) :
    ∃ b : Bool, (proj I A).card ≤ 2 * (proj I (A.filter fun x => g x = b)).card := by
  have hsub : proj I A ⊆
      proj I (A.filter fun x => g x = false) ∪ proj I (A.filter fun x => g x = true) := by
    intro p hp
    rw [proj_def, Finset.mem_image] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    cases hg : g x
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hg⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hg⟩))
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  by_cases h : (proj I (A.filter fun x => g x = true)).card ≤
      (proj I (A.filter fun x => g x = false)).card
  · exact ⟨false, by omega⟩
  · exact ⟨true, by omega⟩

/-- The projection of a nonempty set onto no coordinates is a single point. -/
theorem card_proj_empty {A : Finset (ι → β)} (hA : A.Nonempty) : (proj ∅ A).card = 1 := by
  have h : (restrictTo (∅ : Finset ι) : (ι → β) → ι → Option β) = fun _ _ => none := by
    funext x i
    simp [restrictTo]
  rw [proj_def, h, Finset.image_const hA, Finset.card_singleton]

/-- `|A_I| ≤ |β|^{|I|}`. -/
theorem card_proj_le_pow [Fintype β] (I : Finset ι) (A : Finset (ι → β)) :
    (proj I A).card ≤ Fintype.card β ^ I.card := by
  let e : (I → β) → ι → Option β := fun g i => if h : i ∈ I then some (g ⟨i, h⟩) else none
  have hsub : proj I A ⊆ (Finset.univ : Finset (I → β)).image e := by
    intro p hp
    rw [proj_def, Finset.mem_image] at hp
    obtain ⟨x, -, rfl⟩ := hp
    refine Finset.mem_image.mpr ⟨fun j => x j, Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : i ∈ I <;> simp [e, restrictTo, hi]
  calc (proj I A).card ≤ ((Finset.univ : Finset (I → β)).image e).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (I → β)).card := Finset.card_image_le
    _ = Fintype.card β ^ I.card := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]

/-- The full set projects onto all coordinates bijectively. -/
theorem card_proj_univ [Fintype β] :
    (proj Finset.univ (Finset.univ : Finset (ι → β))).card =
      Fintype.card β ^ Fintype.card ι := by
  rw [proj_def, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fun]
  intro x x' h
  funext i
  simpa [restrictTo] using congrFun h i

/-- Thickness is monotone in the threshold. -/
theorem isThick_mono {τ τ' : ℝ} (h : τ' ≤ τ) {I : Finset ι} {A : Finset (ι → β)}
    (hA : IsThick τ I A) : IsThick τ' I A :=
  fun i hi x hx => h.trans (hA i hi x hx)

/-- The full set is `|β|`-thick on all coordinates. -/
theorem isThick_univ [Fintype β] :
    IsThick (Fintype.card β : ℝ) Finset.univ (Finset.univ : Finset (ι → β)) := by
  intro i _ x _
  have hsub : (Finset.univ : Finset β) ⊆ fiberVals Finset.univ i Finset.univ x := by
    intro a _
    rw [mem_fiberVals]
    refine ⟨Function.update x i a, Finset.mem_univ _, ?_, Function.update_self _ _ _⟩
    funext j
    by_cases hj : j = i
    · subst hj
      simp [restrictTo]
    · simp [restrictTo, Function.update_of_ne hj]
  have := Finset.card_le_card hsub
  rw [Finset.card_univ] at this
  exact_mod_cast this

end Proj

/-! ### Arithmetic of the budget and of the last step -/

/-- The budget hypothesis of the Projection Lemma, `(2^m)^{|I|} ≤ 2^{N²} |B_I|`, from a budget
with an extra factor `2^e ≥ 2`. -/
theorem budget_proj {P c e K X : ℕ} (he : 1 ≤ e) (h : P ^ c * 2 ^ e ≤ 2 ^ (K + 1) * X) :
    P ^ c ≤ 2 ^ K * X := by
  have h2 : 2 ≤ 2 ^ e :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have : 2 * P ^ c ≤ 2 * (2 ^ K * X) :=
    calc 2 * P ^ c = P ^ c * 2 := by ring
      _ ≤ P ^ c * 2 ^ e := Nat.mul_le_mul_left _ h2
      _ ≤ 2 ^ (K + 1) * X := h
      _ = 2 * (2 ^ K * X) := by ring
  exact Nat.le_of_mul_le_mul_left this (by norm_num)

/-- One step of the budget: removing a coordinate costs the factor `2 · 2^m` of the Projection
Lemma (3), which the factors `2^m` and `2` on the left absorb. -/
theorem budget_step {P c e K X Y : ℕ} (hP : 0 < P) (h : P ^ (c + 1) * 2 ^ (e + 1) ≤ K * X)
    (hX : X ≤ 2 * P * Y) : P ^ c * 2 ^ e ≤ K * Y := by
  have : 2 * P * (P ^ c * 2 ^ e) ≤ 2 * P * (K * Y) :=
    calc 2 * P * (P ^ c * 2 ^ e) = P ^ (c + 1) * 2 ^ (e + 1) := by ring
      _ ≤ K * X := h
      _ ≤ K * (2 * P * Y) := Nat.mul_le_mul_left _ hX
      _ = 2 * P * (K * Y) := by ring
  exact Nat.le_of_mul_le_mul_left this (by positivity)

/-- A budget forces the set on the right to be nonempty. -/
theorem pos_of_budget {P c e K X : ℕ} (hP : 0 < P) (h : P ^ c * 2 ^ e ≤ K * X) : 0 < X := by
  refine Nat.pos_of_ne_zero fun hX => ?_
  rw [hX, mul_zero] at h
  exact absurd h (Nat.not_le.mpr (by positivity))

/-- The thickness threshold after the Thickness Lemma with `d = N^19 / 2`:
`d / (2|I|) ≥ N^18 / 4 ≥ N^17` for `1 ≤ |I| ≤ N` and `N ≥ 4`. -/
theorem pow_seventeen_le {N c : ℕ} (h4 : 4 ≤ N) (hc1 : 1 ≤ c) (hcN : c ≤ N) :
    (N : ℝ) ^ 17 ≤ (N : ℝ) ^ 19 / 2 / (2 * c) := by
  have hN : (4 : ℝ) ≤ N := by exact_mod_cast h4
  have hc1' : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  have hcN' : (c : ℝ) ≤ N := by exact_mod_cast hcN
  rw [le_div_iff₀ (by linarith)]
  have h18 : (0 : ℝ) ≤ (N : ℝ) ^ 18 := by positivity
  have h19 : (N : ℝ) ^ 19 = (N : ℝ) ^ 18 * N := by ring
  calc (N : ℝ) ^ 17 * (2 * c) ≤ (N : ℝ) ^ 17 * (2 * N) := by gcongr
    _ = 2 * (N : ℝ) ^ 18 := by ring
    _ ≤ (N : ℝ) ^ 19 / 2 := by rw [h19]; nlinarith [mul_le_mul_of_nonneg_left hN h18]

/-- **The last step**: `N^q ≤ 4^k` gives `(1/2) q log₂ N ≤ k`. -/
theorem half_mul_logb_le_of_pow_le {N q k : ℕ} (hN : 1 ≤ N) (h : N ^ q ≤ 4 ^ k) :
    (1 / 2 : ℝ) * q * logb 2 N ≤ k := by
  have h' : (N : ℝ) ^ q ≤ (4 : ℝ) ^ k := by exact_mod_cast h
  have hpos : (0 : ℝ) < (N : ℝ) ^ q := pow_pos (by exact_mod_cast hN) q
  have hlog := Real.logb_le_logb_of_le one_lt_two hpos h'
  have h4 : logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [Real.logb_pow, Real.logb_pow, h4] at hlog
  linarith

/-- **Deep protocols**: if `k + N > N² + 1`, then `(1/2) q log₂ N ≤ k` for every `q ≤ N`, since
`q log₂ N ≤ N · N ≤ 2k`. -/
theorem half_mul_logb_le_of_deep {N q k : ℕ} (h4 : 4 ≤ N) (hq : q ≤ N)
    (hk : ¬ k + N ≤ N ^ 2 + 1) : (1 / 2 : ℝ) * q * logb 2 N ≤ k := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog0 : 0 ≤ logb 2 (N : ℝ) := Real.logb_nonneg one_lt_two hN1
  have hlogN : logb 2 (N : ℝ) ≤ N := by
    have h2N : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    have := Real.logb_le_logb_of_le one_lt_two (by linarith) h2N
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at this
  have hk' : N ^ 2 ≤ 2 * k := by
    push Not at hk
    nlinarith [Nat.mul_le_mul_right N h4]
  have hk'' : (N : ℝ) ^ 2 ≤ 2 * k := by exact_mod_cast hk'
  have hq' : (q : ℝ) ≤ N := by exact_mod_cast hq
  have : (q : ℝ) * logb 2 N ≤ N * N := mul_le_mul hq' hlogN hlog0 (by positivity)
  nlinarith

/-! ### Protocol depths -/

/-- A child of an Alice node is shallower. -/
theorem depth_next_lt_alice {X Y O : Type*} (g : X → Bool) (next : Bool → Protocol X Y O)
    (b : Bool) : (next b).depth < (Protocol.alice g next).depth := by
  cases b <;> simp only [Protocol.depth] <;> omega

/-- A child of a Bob node is shallower. -/
theorem depth_next_lt_bob {X Y O : Type*} (g : Y → Bool) (next : Bool → Protocol X Y O)
    (b : Bool) : (next b).depth < (Protocol.bob g next).depth := by
  cases b <;> simp only [Protocol.depth] <;> omega

/-! ### The Projection Lemma at a fixed `N` and `ι` -/

/-- The Projection Lemma for one index type `ι` and one `N`: the body of `ProjectionLemma`
(`projectionLemma_iff_projAt`). -/
def ProjAt (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) : Prop :=
  ∀ (I : Finset ι), I.card ≤ N →
    ∀ (A : Finset (ι → Fin (N ^ 20))) (B : Finset (ι → Fin (N ^ 20) → Bool)),
      A.Nonempty → IsThick ((N : ℝ) ^ 17) I A →
      (2 ^ N ^ 20) ^ I.card ≤ 2 ^ N ^ 2 * (proj I B).card →
      ∀ i ∈ I, ∀ b : Bool, ∃ (U : Finset (Fin (N ^ 20))) (V : Finset (Fin (N ^ 20) → Bool)),
        (∀ a ∈ U, ∀ w ∈ V, w a = b) ∧
        proj (I.erase i) (A.filter fun x => x i ∈ U) = proj (I.erase i) A ∧
        IsThick ((N : ℝ) ^ 17) (I.erase i) (A.filter fun x => x i ∈ U) ∧
        (proj I B).card ≤ 2 * 2 ^ N ^ 20 * (proj (I.erase i) (B.filter fun y => y i ∈ V)).card

/-- `ProjAt` is literally the body of `ProjectionLemma`. -/
theorem projectionLemma_iff_projAt :
    ProjectionLemma ↔ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ProjAt ι N :=
  Iff.rfl

/-! ### States of the simulation -/

section Simulation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The invariants of a state** `(v, I, A, B, ρ)` of Algorithm 1 (`PARTITION_PLAN.md` §2.5),
for the protocol `π` of depth at most `k` on `N` variables with `m = N^20`:
* (i) `A` and `B` are nonempty and `A_I` is `N^17`-thick;
* (ii) `π` and its subtree `v` agree on `A × B`;
* (iii) `ρ` records the gadget's value outside `I` and is undefined on `I`;
* the budget `(2^m)^{|I|} · 2^{depth v + |I|} ≤ 2^{k + N} · |B_I|`, i.e.
  `β(B_I) ≤ k + N − depth v − |I|`, in multiplicative form. -/
structure Inv (N k : ℕ) (π v : Protocol (ι → Fin (N ^ 20)) (ι → Fin (N ^ 20) → Bool) Bool)
    (I : Finset ι) (A : Finset (ι → Fin (N ^ 20))) (B : Finset (ι → Fin (N ^ 20) → Bool))
    (ρ : ι → Option Bool) : Prop where
  /-- (i) Alice's set is nonempty. -/
  nonempty_A : A.Nonempty
  /-- (i) Bob's set is nonempty. -/
  nonempty_B : B.Nonempty
  /-- (i) `A_I` is `N^17`-thick. -/
  thick : IsThick ((N : ℝ) ^ 17) I A
  /-- (ii) `π` and its subtree `v` agree on `A × B`. -/
  agree : ∀ x ∈ A, ∀ y ∈ B, π.run x y = v.run x y
  /-- (iii) outside `I`, `ρ` records the gadget's value `y i (x i)`. -/
  rho_out : ∀ i ∉ I, ∀ x ∈ A, ∀ y ∈ B, ρ i = some (y i (x i))
  /-- (iii) on `I`, `ρ` is undefined. -/
  rho_in : ∀ i ∈ I, ρ i = none
  /-- The budget `(2^m)^{|I|} · 2^{depth v + |I|} ≤ 2^{k + N} · |B_I|`. -/
  budget : (2 ^ N ^ 20) ^ I.card * 2 ^ (v.depth + I.card) ≤ 2 ^ (k + N) * (proj I B).card

/-- **The claim at a state**: a decision tree `T` that computes `f` on every input consistent
with `ρ`, with the potential `N^{depth T} · |A_I| ≤ 4^{depth v} · m^{|I|}` (the paper's
`α(A_I)` in multiplicative form). -/
def Goal (N : ℕ) (f : (ι → Bool) → Bool)
    (v : Protocol (ι → Fin (N ^ 20)) (ι → Fin (N ^ 20) → Bool) Bool) (I : Finset ι)
    (A : Finset (ι → Fin (N ^ 20))) (ρ : ι → Option Bool) : Prop :=
  ∃ T : DTree ι Bool Bool, (∀ z, PartialAssignment.Consistent ρ z → T.eval z = f z) ∧
    N ^ T.depth * (proj I A).card ≤ 4 ^ v.depth * (N ^ 20) ^ I.card

variable {N k : ℕ} {f : (ι → Bool) → Bool}
  {π v : Protocol (ι → Fin (N ^ 20)) (ι → Fin (N ^ 20) → Bool) Bool}
  {I : Finset ι} {A : Finset (ι → Fin (N ^ 20))} {B : Finset (ι → Fin (N ^ 20) → Bool)}
  {ρ : ι → Option Bool}

/-- **The case `I = ∅`.** Every coordinate is fixed by `ρ`, so the input is determined and a leaf
computes `f`; `|A_∅| = 1`. Thickness is not used. -/
theorem goal_of_empty (hA : A.Nonempty) (hB : B.Nonempty)
    (hρ : ∀ i ∉ (∅ : Finset ι), ∀ x ∈ A, ∀ y ∈ B, ρ i = some (y i (x i))) :
    Goal N f v ∅ A ρ := by
  obtain ⟨x₀, hx₀⟩ := hA
  obtain ⟨y₀, hy₀⟩ := hB
  refine ⟨DTree.leaf (f fun i => y₀ i (x₀ i)), fun z hz => ?_, ?_⟩
  · rw [DTree.eval_leaf]
    congr 1
    funext i
    exact (hz i _ (hρ i (Finset.notMem_empty i) x₀ hx₀ y₀ hy₀)).symm
  · rw [DTree.depth_leaf, card_proj_empty ⟨x₀, hx₀⟩, Finset.card_empty, pow_zero, pow_zero,
      mul_one, mul_one]
    exact Nat.one_le_pow _ _ (by norm_num)

/-- **The extended execution** (plan §2.5, leaf case). With the budget
`(2^m)^{|I|} · 2^{|I|} ≤ 2^{N² + 1} |B_I|`, repeated use of the Projection Lemma with `b = z_i`
for the remaining coordinates `i` yields `x ∈ A` and `y ∈ B` with `y i (x i) = z i` on `I`. -/
theorem extended_execution (hPA : ProjAt ι N) (hN : Fintype.card ι = N) (z : ι → Bool) :
    ∀ (n : ℕ) (I : Finset ι) (A : Finset (ι → Fin (N ^ 20)))
      (B : Finset (ι → Fin (N ^ 20) → Bool)),
      I.card = n → A.Nonempty → IsThick ((N : ℝ) ^ 17) I A →
      (2 ^ N ^ 20) ^ I.card * 2 ^ I.card ≤ 2 ^ (N ^ 2 + 1) * (proj I B).card →
      ∃ x ∈ A, ∃ y ∈ B, ∀ i ∈ I, y i (x i) = z i := by
  intro n
  induction n with
  | zero =>
    intro I A B hI hA _ hB
    obtain ⟨x, hx⟩ := hA
    obtain ⟨y, hy⟩ := nonempty_of_card_proj_pos (pos_of_budget (by positivity) hB)
    refine ⟨x, hx, y, hy, fun i hi => ?_⟩
    rw [Finset.card_eq_zero] at hI
    simp [hI] at hi
  | succ n ih =>
    intro I A B hI hA hthick hB
    obtain ⟨i, hi⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
    have hIN : I.card ≤ N := hN ▸ Finset.card_le_univ I
    obtain ⟨U, V, hUV, hproj, hthick', hcard⟩ :=
      hPA I hIN A B hA hthick (budget_proj (by omega) hB) i hi (z i)
    have hc : (I.erase i).card + 1 = I.card := Finset.card_erase_add_one hi
    have hA' : (A.filter fun x => x i ∈ U).Nonempty := by
      rw [← proj_nonempty_iff (I := I.erase i), hproj]
      exact proj_nonempty_iff.mpr hA
    have hB' : (2 ^ N ^ 20) ^ (I.erase i).card * 2 ^ (I.erase i).card ≤
        2 ^ (N ^ 2 + 1) * (proj (I.erase i) (B.filter fun y => y i ∈ V)).card := by
      refine budget_step (by positivity) ?_ hcard
      rw [hc]
      exact hB
    obtain ⟨x, hx, y, hy, hxy⟩ := ih (I.erase i) _ _ (by omega) hA' hthick' hB'
    rw [Finset.mem_filter] at hx hy
    refine ⟨x, hx.1, y, hy.1, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji
      exact hUV _ hx.2 _ hy.2
    · exact hxy j (Finset.mem_erase.mpr ⟨hji, hj⟩)

/-- **The leaf case.** At a leaf `output o` the tree `leaf o` is correct by the extended
execution: every `z` consistent with `ρ` is `(y i (x i))_i` for some `x ∈ A`, `y ∈ B`, where
`π` outputs `o`. The budget suffices because `k + N ≤ N² + 1`. -/
theorem goal_of_output (hPA : ProjAt ι N) (hN : Fintype.card ι = N)
    (hπ : π.Solves (liftIndex (N ^ 20) f)) (hk : k + N ≤ N ^ 2 + 1) {o : Bool}
    (h : Inv N k π (output o) I A B ρ) : Goal N f (output o) I A ρ := by
  refine ⟨DTree.leaf o, fun z hz => ?_, ?_⟩
  · have hbud : (2 ^ N ^ 20) ^ I.card * 2 ^ I.card ≤ 2 ^ (N ^ 2 + 1) * (proj I B).card := by
      have := h.budget
      rw [show (output o : Protocol (ι → Fin (N ^ 20)) (ι → Fin (N ^ 20) → Bool) Bool).depth = 0
        from rfl, zero_add] at this
      exact this.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk))
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      extended_execution hPA hN z I.card I A B rfl h.nonempty_A h.thick hbud
    have hz' : (fun i => y i (x i)) = z := by
      funext i
      by_cases hi : i ∈ I
      · exact hxy i hi
      · exact (hz i _ (h.rho_out i hi x hx y hy)).symm
    have hrun := hπ x y (by simp)
    rw [h.agree x hx y hy, liftIndex_value, hz'] at hrun
    exact hrun
  · have := card_proj_le_pow I A
    rw [Fintype.card_fin] at this
    simpa [Protocol.depth] using this

/-- **The query case.** If `AvgDeg_i(A_I) < N^19` for some `i ∈ I`, the Projection Lemma for
each answer `b` gives a `b`-monochromatic `U_b × V_b`; recurse on `I ∖ {i}` with
`A^{i,U_b}`, `B^{i,V_b}` and `ρ[i ↦ b]`, and query `i`. The potential holds because
`|A^{i,U_b}_{I∖{i}}| = |A_{I∖{i}}| > |A_I| / N^19` and `m^{|I|} = N^20 m^{|I∖{i}|}`. -/
theorem goal_of_query (hPA : ProjAt ι N) (hN : Fintype.card ι = N) (hk : k + N ≤ N ^ 2 + 1)
    (h : Inv N k π v I A B ρ) {i : ι} (hi : i ∈ I) (hlow : avgDeg I i A < (N : ℝ) ^ 19)
    (ih : ∀ (A' : Finset (ι → Fin (N ^ 20))) (B' : Finset (ι → Fin (N ^ 20) → Bool))
      (ρ' : ι → Option Bool), Inv N k π v (I.erase i) A' B' ρ' → Goal N f v (I.erase i) A' ρ') :
    Goal N f v I A ρ := by
  have hc : (I.erase i).card + 1 = I.card := Finset.card_erase_add_one hi
  have hIN : I.card ≤ N := hN ▸ Finset.card_le_univ I
  have hbud : (2 ^ N ^ 20) ^ I.card ≤ 2 ^ N ^ 2 * (proj I B).card := by
    refine budget_proj (e := v.depth + I.card) (by omega) ?_
    exact h.budget.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk))
  have hPL := fun b => hPA I hIN A B h.nonempty_A h.thick hbud i hi b
  choose U V hUV hproj hthick hcard using hPL
  have hsub : ∀ b, Goal N f v (I.erase i) (A.filter fun x => x i ∈ U b)
      (Function.update ρ i (some b)) := by
    intro b
    apply ih
    have hbudget : (2 ^ N ^ 20) ^ (I.erase i).card * 2 ^ (v.depth + (I.erase i).card) ≤
        2 ^ (k + N) * (proj (I.erase i) (B.filter fun y => y i ∈ V b)).card := by
      refine budget_step (by positivity) ?_ (hcard b)
      rw [show v.depth + (I.erase i).card + 1 = v.depth + I.card by omega, hc]
      exact h.budget
    refine ⟨?_, ?_, hthick b, ?_, ?_, ?_, hbudget⟩
    · rw [← proj_nonempty_iff (I := I.erase i), hproj b]
      exact proj_nonempty_iff.mpr h.nonempty_A
    · exact nonempty_of_card_proj_pos (pos_of_budget (by positivity) hbudget)
    · intro x hx y hy
      exact h.agree x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    · intro j hj x hx y hy
      rw [Finset.mem_filter] at hx hy
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self, hUV b _ hx.2 _ hy.2]
      · rw [Function.update_of_ne hji]
        exact h.rho_out j (fun hjI => hj (Finset.mem_erase.mpr ⟨hji, hjI⟩)) x hx.1 y hy.1
    · intro j hj
      rw [Finset.mem_erase] at hj
      rw [Function.update_of_ne hj.1]
      exact h.rho_in j hj.2
  choose T hTc hTpot using hsub
  refine ⟨DTree.query i T, fun z hz => ?_, ?_⟩
  · rw [DTree.eval_query]
    apply hTc
    intro j a hj
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self] at hj
      exact Option.some_injective _ hj
    · rw [Function.update_of_ne hji] at hj
      exact hz j a hj
  · obtain ⟨b, -, hb⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun b => (T b).depth
    have hpos : (0 : ℝ) < (proj (I.erase i) A).card := by
      exact_mod_cast card_proj_pos h.nonempty_A
    have hlowN : (proj I A).card ≤ N ^ 19 * (proj (I.erase i) A).card := by
      rw [avgDeg_def, div_lt_iff₀ hpos] at hlow
      exact_mod_cast hlow.le
    have hTb := hTpot b
    rw [hproj b] at hTb
    rw [DTree.depth_query, hb, ← hc]
    calc N ^ ((T b).depth + 1) * (proj I A).card
        = N ^ (T b).depth * (N * (proj I A).card) := by ring
      _ ≤ N ^ (T b).depth * (N * (N ^ 19 * (proj (I.erase i) A).card)) := by gcongr
      _ = N ^ 20 * (N ^ (T b).depth * (proj (I.erase i) A).card) := by ring
      _ ≤ N ^ 20 * (4 ^ v.depth * (N ^ 20) ^ (I.erase i).card) := by gcongr
      _ = 4 ^ v.depth * (N ^ 20) ^ ((I.erase i).card + 1) := by ring

/-- **Alice communicates.** If `AvgDeg_i(A_I) ≥ N^19` for every `i ∈ I`, choose the bit `b` that
keeps at least half of `A_I`; then `AvgDeg_i ≥ N^19 / 2`, and the Thickness Lemma with
`d = N^19 / 2` gives an `N^17`-thick `A' ⊆ A ∩ {g = b}` with `|A_I| ≤ 4 |A'_I|`. The factor `4`
goes into `4^{depth v}`. -/
theorem goal_of_alice (hT : ThicknessLemma) (hN : Fintype.card ι = N) (h4 : 4 ≤ N)
    {g : (ι → Fin (N ^ 20)) → Bool}
    {next : Bool → Protocol (ι → Fin (N ^ 20)) (ι → Fin (N ^ 20) → Bool) Bool}
    (h : Inv N k π (alice g next) I A B ρ) (hI : I.Nonempty)
    (hhigh : ∀ i ∈ I, (N : ℝ) ^ 19 ≤ avgDeg I i A)
    (ih : ∀ (b : Bool) (A' : Finset (ι → Fin (N ^ 20)))
      (B' : Finset (ι → Fin (N ^ 20) → Bool)) (ρ' : ι → Option Bool),
      Inv N k π (next b) I A' B' ρ' → Goal N f (next b) I A' ρ') :
    Goal N f (alice g next) I A ρ := by
  obtain ⟨b, hb⟩ := exists_card_proj_le_two_mul_filter I A g
  have hApos := card_proj_pos (I := I) h.nonempty_A
  have hAbpos : 0 < (proj I (A.filter fun x => g x = b)).card := by omega
  have hAbne : (A.filter fun x => g x = b).Nonempty := nonempty_of_card_proj_pos hAbpos
  have havg : ∀ i ∈ I, (N : ℝ) ^ 19 / 2 ≤ avgDeg I i (A.filter fun x => g x = b) := by
    intro i hi
    have h1 : (0 : ℝ) < (proj (I.erase i) A).card := by
      exact_mod_cast card_proj_pos h.nonempty_A
    have h2 : (0 : ℝ) < (proj (I.erase i) (A.filter fun x => g x = b)).card := by
      exact_mod_cast card_proj_pos hAbne
    have h3 : ((proj (I.erase i) (A.filter fun x => g x = b)).card : ℝ) ≤
        (proj (I.erase i) A).card := by
      exact_mod_cast card_proj_le_of_subset (Finset.filter_subset _ _)
    have h5 : ((proj I A).card : ℝ) ≤ 2 * (proj I (A.filter fun x => g x = b)).card := by
      exact_mod_cast hb
    have h6 := hhigh i hi
    rw [avgDeg_def, le_div_iff₀ h1] at h6
    rw [avgDeg_def, le_div_iff₀ h2]
    have h19 : (0 : ℝ) ≤ (N : ℝ) ^ 19 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h19]
  obtain ⟨A', hA'sub, hA'thick, hA'card⟩ := hT I _ ((N : ℝ) ^ 19 / 2) (by positivity) havg
  have hτ : (N : ℝ) ^ 17 ≤ (N : ℝ) ^ 19 / 2 / (2 * I.card) :=
    pow_seventeen_le h4 (Finset.card_pos.mpr hI) (hN ▸ Finset.card_le_univ I)
  have hA'ne : A'.Nonempty := nonempty_of_card_proj_pos (I := I) (by omega)
  have hd := depth_next_lt_alice g next b
  have hinv : Inv N k π (next b) I A' B ρ := by
    refine ⟨hA'ne, h.nonempty_B, isThick_mono hτ hA'thick, ?_, ?_, h.rho_in, ?_⟩
    · intro x hx y hy
      have hx' := Finset.mem_filter.mp (hA'sub hx)
      rw [h.agree x hx'.1 y hy]
      show (next (g x)).run x y = (next b).run x y
      rw [hx'.2]
    · intro j hj x hx y hy
      exact h.rho_out j hj x (Finset.mem_filter.mp (hA'sub hx)).1 y hy
    · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))).trans
        h.budget
  obtain ⟨T, hTc, hTpot⟩ := ih b A' B ρ hinv
  refine ⟨T, hTc, ?_⟩
  calc N ^ T.depth * (proj I A).card ≤ N ^ T.depth * (4 * (proj I A').card) := by
        gcongr
        omega
    _ = 4 * (N ^ T.depth * (proj I A').card) := by ring
    _ ≤ 4 * (4 ^ (next b).depth * (N ^ 20) ^ I.card) := by gcongr
    _ = 4 ^ ((next b).depth + 1) * (N ^ 20) ^ I.card := by ring
    _ ≤ 4 ^ (alice g next).depth * (N ^ 20) ^ I.card :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hd)

/-- **Bob communicates.** Choose the bit `b` that keeps at least half of `B_I`; the budget absorbs
the factor `2` because `depth v` drops by at least `1`. -/
theorem goal_of_bob {g : (ι → Fin (N ^ 20) → Bool) → Bool}
    {next : Bool → Protocol (ι → Fin (N ^ 20)) (ι → Fin (N ^ 20) → Bool) Bool}
    (h : Inv N k π (bob g next) I A B ρ)
    (ih : ∀ (b : Bool) (A' : Finset (ι → Fin (N ^ 20)))
      (B' : Finset (ι → Fin (N ^ 20) → Bool)) (ρ' : ι → Option Bool),
      Inv N k π (next b) I A' B' ρ' → Goal N f (next b) I A' ρ') :
    Goal N f (bob g next) I A ρ := by
  obtain ⟨b, hb⟩ := exists_card_proj_le_two_mul_filter I B g
  have hd := depth_next_lt_bob g next b
  have hbudget : (2 ^ N ^ 20) ^ I.card * 2 ^ ((next b).depth + I.card) ≤
      2 ^ (k + N) * (proj I (B.filter fun y => g y = b)).card := by
    have h2 : 2 * 2 ^ ((next b).depth + I.card) ≤ 2 ^ ((bob g next).depth + I.card) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 * ((2 ^ N ^ 20) ^ I.card * 2 ^ ((next b).depth + I.card)) ≤
        2 * (2 ^ (k + N) * (proj I (B.filter fun y => g y = b)).card) :=
      calc 2 * ((2 ^ N ^ 20) ^ I.card * 2 ^ ((next b).depth + I.card))
          = (2 ^ N ^ 20) ^ I.card * (2 * 2 ^ ((next b).depth + I.card)) := by ring
        _ ≤ (2 ^ N ^ 20) ^ I.card * 2 ^ ((bob g next).depth + I.card) :=
          Nat.mul_le_mul_left _ h2
        _ ≤ 2 ^ (k + N) * (proj I B).card := h.budget
        _ ≤ 2 ^ (k + N) * (2 * (proj I (B.filter fun y => g y = b)).card) :=
          Nat.mul_le_mul_left _ hb
        _ = 2 * (2 ^ (k + N) * (proj I (B.filter fun y => g y = b)).card) := by ring
    exact Nat.le_of_mul_le_mul_left this (by norm_num)
  have hinv : Inv N k π (next b) I A (B.filter fun y => g y = b) ρ := by
    refine ⟨h.nonempty_A, nonempty_of_card_proj_pos (pos_of_budget (by positivity) hbudget),
      h.thick, ?_, ?_, h.rho_in, hbudget⟩
    · intro x hx y hy
      have hy' := Finset.mem_filter.mp hy
      rw [h.agree x hx y hy'.1]
      show (next (g y)).run x y = (next b).run x y
      rw [hy'.2]
    · intro j hj x hx y hy
      exact h.rho_out j hj x hx y (Finset.mem_filter.mp hy).1
  obtain ⟨T, hTc, hTpot⟩ := ih b A _ ρ hinv
  exact ⟨T, hTc, hTpot.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hd.le))⟩

/-- **Algorithm 1 as an existence proof**: by strong induction on `depth v + |I|`, every state
satisfying the invariants has a decision tree with the claimed correctness and potential. -/
theorem exists_tree (hT : ThicknessLemma) (hPA : ProjAt ι N) (hN : Fintype.card ι = N)
    (h4 : 4 ≤ N) (hπ : π.Solves (liftIndex (N ^ 20) f)) (hk : k + N ≤ N ^ 2 + 1) :
    ∀ (v : Protocol (ι → Fin (N ^ 20)) (ι → Fin (N ^ 20) → Bool) Bool) (I : Finset ι)
      (A : Finset (ι → Fin (N ^ 20))) (B : Finset (ι → Fin (N ^ 20) → Bool))
      (ρ : ι → Option Bool), Inv N k π v I A B ρ → Goal N f v I A ρ := by
  suffices H : ∀ (n : ℕ) (v : Protocol (ι → Fin (N ^ 20)) (ι → Fin (N ^ 20) → Bool) Bool)
      (I : Finset ι) (A : Finset (ι → Fin (N ^ 20))) (B : Finset (ι → Fin (N ^ 20) → Bool))
      (ρ : ι → Option Bool), v.depth + I.card = n → Inv N k π v I A B ρ → Goal N f v I A ρ from
    fun v I A B ρ h => H _ v I A B ρ rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v I A B ρ hn h
  rcases I.eq_empty_or_nonempty with hI | hI
  · subst hI
    exact goal_of_empty h.nonempty_A h.nonempty_B h.rho_out
  by_cases hleaf : ∃ o, v = output o
  · obtain ⟨o, rfl⟩ := hleaf
    exact goal_of_output hPA hN hπ hk h
  by_cases hq : ∃ i ∈ I, avgDeg I i A < (N : ℝ) ^ 19
  · obtain ⟨i, hi, hlow⟩ := hq
    exact goal_of_query hPA hN hk h hi hlow fun A' B' ρ' h' =>
      ih _ (by rw [← hn]; have := Finset.card_erase_lt_of_mem hi; omega) _ _ _ _ _ rfl h'
  push Not at hq
  cases v with
  | output o => exact absurd ⟨o, rfl⟩ hleaf
  | alice g next =>
    exact goal_of_alice hT hN h4 h hI hq fun b A' B' ρ' h' =>
      ih _ (by rw [← hn]; have := depth_next_lt_alice g next b; omega) _ _ _ _ _ rfl h'
  | bob g next =>
    exact goal_of_bob h fun b A' B' ρ' h' =>
      ih _ (by rw [← hn]; have := depth_next_lt_bob g next b; omega) _ _ _ _ _ rfl h'

/-- **The root state** `(π, ι, [m]^ι, ({0,1}^m)^ι, ∅)` satisfies the invariants: the full set is
`m`-thick and `m ≥ N^17`, and the budget holds because `depth π ≤ k`. -/
theorem inv_root (hN : Fintype.card ι = N) (h1 : 1 ≤ N)
    (π : Protocol (ι → Fin (N ^ 20)) (ι → Fin (N ^ 20) → Bool) Bool) (hk : π.depth ≤ k) :
    Inv N k π π Finset.univ Finset.univ Finset.univ fun _ => none := by
  have hm : 0 < N ^ 20 := pow_pos h1 20
  refine ⟨⟨fun _ => ⟨0, hm⟩, Finset.mem_univ _⟩, ⟨fun _ _ => false, Finset.mem_univ _⟩, ?_,
    fun _ _ _ _ => rfl, fun i hi => absurd (Finset.mem_univ i) hi, fun _ _ => rfl, ?_⟩
  · refine isThick_mono ?_ isThick_univ
    rw [Fintype.card_fin]
    push_cast
    exact pow_le_pow_right₀ (by exact_mod_cast h1) (by norm_num)
  · rw [card_proj_univ, Finset.card_univ, hN, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    calc (2 ^ N ^ 20) ^ N * 2 ^ (π.depth + N) ≤ (2 ^ N ^ 20) ^ N * 2 ^ (k + N) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ (k + N) * (2 ^ N ^ 20) ^ N := by ring

/-- **The lower bound at a fixed `N`**: `(1/2) P^dt(f) log₂ N ≤ D(liftIndex (N^20) f)` for
`N = |ι| ≥ 4`, given the Thickness Lemma and the Projection Lemma at `N`. -/
theorem lowerBound_core (hT : ThicknessLemma) (hPA : ProjAt ι N) (hN : Fintype.card ι = N)
    (h4 : 4 ≤ N) (f : (ι → Bool) → Bool) :
    (1 / 2 : ℝ) * queryComplexity f * logb 2 N ≤ detComplexity (liftIndex (N ^ 20) f) := by
  obtain ⟨π, hπd, hπs⟩ := hasProtocol_detComplexity (liftIndex (N ^ 20) f)
  by_cases hk : detComplexity (liftIndex (N ^ 20) f) + N ≤ N ^ 2 + 1
  · obtain ⟨T, hTc, hTpot⟩ := exists_tree hT hPA hN h4 hπs hk π Finset.univ Finset.univ
      Finset.univ (fun _ => none) (inv_root hN (by omega) π hπd)
    have hq : queryComplexity f ≤ T.depth :=
      queryComplexity_le ⟨T, le_rfl, fun z => hTc z fun _ _ h => by simp at h⟩
    rw [card_proj_univ, Fintype.card_fin, Finset.card_univ] at hTpot
    have hpow : N ^ queryComplexity f ≤ 4 ^ detComplexity (liftIndex (N ^ 20) f) := by
      have h1 : N ^ T.depth ≤ 4 ^ π.depth :=
        Nat.le_of_mul_le_mul_right hTpot (pow_pos (pow_pos (by omega) 20) _)
      calc N ^ queryComplexity f ≤ N ^ T.depth := Nat.pow_le_pow_right (by omega) hq
        _ ≤ 4 ^ π.depth := h1
        _ ≤ 4 ^ detComplexity (liftIndex (N ^ 20) f) := Nat.pow_le_pow_right (by norm_num) hπd
    exact half_mul_logb_le_of_pow_le (by omega) hpow
  · exact half_mul_logb_le_of_deep h4 (hN ▸ queryComplexity_le_card f) hk

end Simulation

end Sim

/-- **Theorem 3, lower half** (the Raz–McKenzie simulation, Section 3 of Göös–Pitassi–Watson),
from the Thickness Lemma and the Projection Lemma: for every set `ι` of `N ≥ N₀` variables and
every `f`, `(1/2) · P^dt(f) · log₂ N ≤ D(f ∘ g^N)` for the index gadget on `m = N^20` values.
`N₀` is the larger of `4` and the Projection Lemma's threshold. -/
theorem simulation_lowerBound_of (hT : ThicknessLemma) (hP : ProjectionLemma) :
    ∃ N₀ : ℕ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι], N₀ ≤ Fintype.card ι →
      ∀ f : (ι → Bool) → Bool,
        (1 / 2 : ℝ) * queryComplexity f * logb 2 (Fintype.card ι) ≤
          detComplexity (liftIndex (Fintype.card ι ^ 20) f) := by
  obtain ⟨N₀, hN₀⟩ := hP
  refine ⟨max N₀ 4, fun {ι} _ _ hN f => ?_⟩
  exact Sim.lowerBound_core hT (hN₀ _ (le_of_max_le_left hN)) rfl (le_of_max_le_right hN) f

end CommunicationComplexity.Partition
