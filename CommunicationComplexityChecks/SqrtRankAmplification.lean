import CommunicationComplexity

/-!
# Sanity checks for elementary amplification (Stage 2)

These examples test `CommunicationComplexity.Bounds.DiscrepancyAmplification`, which proves
bound (3) of `LOVETT_RANK_PLAN.md` (`SqrtRank.amplificationBound`):

* **the scalar lemma (2)** at specific values, and an instance with `tκ < 1` where its strict
  inequality fails (so the hypothesis `tκ ≥ 1` is needed); the exponent `⌈3/δ⌉₊` at a few `δ`;
* **hereditary discrepancy of small matrices:** every function on `X × Y` has
  `DiscAtLeast f (1/(|X||Y|))`, witnessed by singleton rectangles; so every `2 × 2` function has
  `DiscAtLeast f (1/4)`;
* **both values of `b`:** for XOR on `Fin 2` under the uniform distribution, each output has mass
  `1/2`, so both `b = true` and `b = false` are majority outputs and (3) applies to both;
* **an almost monochromatic matrix:** a `2 × 2` function with one error toward `true` has error
  fraction `1/4 < ε = 1/2`, and the whole rectangle satisfies (3) (the first case of the proof);
* **the majority hypothesis is needed:** for the constant `true` function, `b = true` gives (3),
  while `b = false` is not a majority output and no rectangle satisfies the conclusion of (3);
* **the rebalanced distribution:** for that almost monochromatic matrix, rebalancing gives the
  single error entry mass `1/2` and each correct entry mass `1/6`;
* **the logarithmic form** at `δ = 1`, `ε = 1/2`.
-/

namespace CommunicationComplexityChecks.SqrtRankAmplification

open CommunicationComplexity CommunicationComplexity.SqrtRank

/-! ### The scalar lemma (2) -/

-- The natural-power inequality `a^t (1 + t(1 - a)) ≤ 1` at `a = 1/2`, `t = 3`, where the left
-- side is `5/16`.
example : (1 / 2 : ℝ) ^ 3 * (1 + (3 : ℕ) * (1 - 1 / 2)) ≤ 1 :=
  pow_mul_one_add_mul_one_sub_le_one (by norm_num) 3

example : (1 / 2 : ℝ) ^ 3 * (1 + (3 : ℕ) * (1 - 1 / 2)) = 5 / 16 := by norm_num

-- (2) at `κ = 1/3`, `m = 1/2`, `t = 3` (so `tκ = 1`): `(1 - 2/3)^3 = 1/27 < 1/2`.
example : (1 - (1 / 3 : ℝ) / (1 / 2)) ^ 3 < 1 / 2 :=
  one_sub_div_pow_lt (t := 3) (by norm_num) (by norm_num) (by norm_num)

example : (1 - (1 / 3 : ℝ) / (1 / 2)) ^ 3 = 1 / 27 := by norm_num

-- Without `tκ ≥ 1` the strict inequality can fail: `t = 1`, `κ = 1/4`, `m = 1/2` gives equality.
example : ¬ ((1 - (1 / 4 : ℝ) / (1 / 2)) ^ 1 < 1 / 2) := by norm_num

-- The multiplied-out form at `κ = 1/3`, `m = 1`, `t = 3`.
example : ((1 : ℝ) - 1 / 3) ^ 3 < 1 ^ (3 + 1) :=
  sub_pow_lt_pow_succ (by norm_num) (by norm_num) (by norm_num)

-- The exponent `t = ⌈3/δ⌉₊`.
example : ⌈(3 : ℝ) / 1⌉₊ = 3 := by norm_num
example : ⌈(3 : ℝ) / (1 / 2)⌉₊ = 6 := by norm_num
example : ⌈(3 : ℝ) / (2 / 5)⌉₊ = 8 := by
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-! ### Discrepancy of small matrices -/

/-- Every function has hereditary discrepancy at least `1/(|X||Y|)`: under any distribution some
input has mass at least `1/(|X||Y|)`, and its singleton rectangle has that absolute signed
mass. -/
theorem discAtLeast_card {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    DiscAtLeast f (1 / (Fintype.card X * Fintype.card Y)) := by
  intro σ
  have hN : (0 : ℝ) < Fintype.card X * Fintype.card Y := by
    have hne : Nonempty (X × Y) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := σ.sum_eq_one
      simp at this
    obtain ⟨⟨x, y⟩⟩ := hne
    have : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨x⟩
    have : 0 < Fintype.card Y := Fintype.card_pos_iff.2 ⟨y⟩
    positivity
  obtain ⟨z, hz⟩ : ∃ z, 1 / (Fintype.card X * Fintype.card Y : ℝ) ≤ σ.prob z := by
    by_contra h
    push Not at h
    have hne : (Finset.univ : Finset (X × Y)).Nonempty := by
      by_contra h'
      rw [Finset.not_nonempty_iff_eq_empty] at h'
      have := σ.sum_eq_one
      rw [h'] at this
      simp at this
    have := Finset.sum_lt_sum_of_nonempty hne fun z _ => h z
    rw [σ.sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul] at this
    push_cast at this
    rw [mul_one_div_cancel hN.ne'] at this
    exact lt_irrefl _ this
  refine ⟨{z.1}, {z.2}, ?_⟩
  have : signedRectMass f σ {z.1} {z.2} = σ.prob z * sgn (f z.1 z.2) := by
    rw [signedRectMass, Set.singleton_prod_singleton,
      Fintype.sum_eq_single z fun w hw => Set.indicator_of_notMem (by simpa using hw) _,
      Set.indicator_of_mem (Set.mem_singleton z)]
  rw [this, abs_mul, abs_sgn, mul_one, abs_of_nonneg (σ.nonneg z)]
  exact hz

/-- Every `2 × 2` function has hereditary discrepancy at least `1/4`. -/
theorem disc_quarter (f : Fin 2 → Fin 2 → Bool) : DiscAtLeast f (1 / 4) := by
  have h := discAtLeast_card f
  simp only [Fintype.card_fin] at h
  norm_num at h
  exact h

/-- The uniform distribution on `Fin 2 × Fin 2`. -/
noncomputable def unif : FinDist (Fin 2 × Fin 2) :=
  FinDist.uniform Finset.univ Finset.univ_nonempty

/-! ### Both values of `b`: XOR -/

/-- XOR on `Fin 2`. -/
def xor2 : Fin 2 → Fin 2 → Bool := fun x y => decide (x ≠ y)

/-- Under the uniform distribution each output of XOR has mass `1/2`. -/
theorem unif_xor2 (b : Bool) : unif.eventMass {z | xor2 z.1 z.2 ≠ b} = 1 / 2 := by
  rw [unif, FinDist.eventMass_uniform]
  have hc : (Finset.univ.filter (· ∈ {z : Fin 2 × Fin 2 | xor2 z.1 z.2 ≠ b})).card = 2 := by
    cases b <;> decide
  rw [hc, Finset.card_univ]
  norm_num

-- Both outputs are majority outputs, and (3) applies to each.
example (b : Bool) : ∃ (A : Set (Fin 2)) (B : Set (Fin 2)),
    1 / 4 / 3 * (1 / 2 : ℝ) ^ ⌈3 / (1 / 4 : ℝ)⌉₊ ≤ unif.eventMass (A ×ˢ B) ∧
      unif.eventMass ((A ×ˢ B) ∩ {z | xor2 z.1 z.2 ≠ b}) ≤ 1 / 2 * unif.eventMass (A ×ˢ B) :=
  amplificationBound _ _ xor2 unif b (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (disc_quarter xor2) (unif_xor2 b).le

/-! ### An almost monochromatic matrix -/

/-- `true` everywhere except at `(1, 1)`. -/
def f₁ : Fin 2 → Fin 2 → Bool := fun x y => !decide (x = 1 ∧ y = 1)

theorem unif_f₁ : unif.eventMass {z | f₁ z.1 z.2 ≠ true} = 1 / 4 := by
  rw [unif, FinDist.eventMass_uniform]
  have hc : (Finset.univ.filter (· ∈ {z : Fin 2 × Fin 2 | f₁ z.1 z.2 ≠ true})).card = 1 := by
    decide
  rw [hc, Finset.card_univ]
  norm_num

-- The whole rectangle already satisfies (3) with `δ = 1/4`, `ε = 1/2` (`t = 12`).
example : 1 / 4 / 3 * (1 / 2 : ℝ) ^ ⌈3 / (1 / 4 : ℝ)⌉₊ ≤ unif.eventMass (Set.univ ×ˢ Set.univ) ∧
    unif.eventMass ((Set.univ ×ˢ Set.univ) ∩ {z | f₁ z.1 z.2 ≠ true}) ≤
      1 / 2 * unif.eventMass (Set.univ ×ˢ Set.univ) := by
  rw [Set.univ_prod_univ, Set.univ_inter, unif_f₁, FinDist.eventMass_univ]
  have ht : ⌈3 / (1 / 4 : ℝ)⌉₊ = 12 := by norm_num
  rw [ht]
  norm_num

-- The theorem applies.
example : ∃ (A : Set (Fin 2)) (B : Set (Fin 2)),
    1 / 4 / 3 * (1 / 2 : ℝ) ^ ⌈3 / (1 / 4 : ℝ)⌉₊ ≤ unif.eventMass (A ×ˢ B) ∧
      unif.eventMass ((A ×ˢ B) ∩ {z | f₁ z.1 z.2 ≠ true}) ≤ 1 / 2 * unif.eventMass (A ×ˢ B) :=
  amplificationBound _ _ f₁ unif true (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (disc_quarter f₁) (by rw [unif_f₁]; norm_num)

/-! ### The majority hypothesis is needed: a constant function -/

/-- The constant `true` on `Fin 2 × Fin 2`. -/
def const₂ : Fin 2 → Fin 2 → Bool := fun _ _ => true

-- Toward `b = true` (no errors), (3) holds with `δ = 1`.
example : ∃ (A : Set (Fin 2)) (B : Set (Fin 2)),
    1 / 3 * (1 / 2 : ℝ) ^ ⌈3 / (1 : ℝ)⌉₊ ≤ unif.eventMass (A ×ˢ B) ∧
      unif.eventMass ((A ×ˢ B) ∩ {z | const₂ z.1 z.2 ≠ true}) ≤ 1 / 2 * unif.eventMass (A ×ˢ B) :=
  amplificationBound _ _ const₂ unif true 1 (1 / 2) one_pos le_rfl (by norm_num) le_rfl
    (discAtLeast_const true) (by
      have : {z : Fin 2 × Fin 2 | const₂ z.1 z.2 ≠ true} = ∅ := by
        ext z
        simp [const₂]
      rw [this, FinDist.eventMass_empty]
      norm_num)

-- `b = false` is not a majority output: every input is an error.
example : ¬ unif.eventMass {z | const₂ z.1 z.2 ≠ false} ≤ 1 / 2 := by
  have : {z : Fin 2 × Fin 2 | const₂ z.1 z.2 ≠ false} = Set.univ := by
    ext z
    simp [const₂]
  rw [this, FinDist.eventMass_univ]
  norm_num

-- And the conclusion of (3) toward `false` fails for every rectangle.
example : ¬ ∃ (A : Set (Fin 2)) (B : Set (Fin 2)),
    1 / 3 * (1 / 2 : ℝ) ^ ⌈3 / (1 : ℝ)⌉₊ ≤ unif.eventMass (A ×ˢ B) ∧
      unif.eventMass ((A ×ˢ B) ∩ {z | const₂ z.1 z.2 ≠ false}) ≤
        1 / 2 * unif.eventMass (A ×ˢ B) := by
  rintro ⟨A, B, h1, h2⟩
  have : {z : Fin 2 × Fin 2 | const₂ z.1 z.2 ≠ false} = Set.univ := by
    ext z
    simp [const₂]
  rw [this, Set.inter_univ] at h2
  have h3 : (0 : ℝ) < 1 / 3 * (1 / 2) ^ ⌈3 / (1 : ℝ)⌉₊ := by positivity
  linarith

/-! ### The rebalanced distribution -/

theorem he₁ : 0 < unif.eventMass (Set.univ ∩ {z | f₁ z.1 z.2 ≠ true}) := by
  rw [Set.univ_inter, unif_f₁]
  norm_num

theorem hg₁ : 0 < unif.eventMass (Set.univ \ {z | f₁ z.1 z.2 ≠ true}) := by
  rw [← Set.compl_eq_univ_sdiff, FinDist.eventMass_compl, unif_f₁]
  norm_num

-- Rebalancing `f₁` on the whole matrix gives the single error mass `1/2` ...
example : (unif.rebalance Set.univ {z | f₁ z.1 z.2 ≠ true} he₁ hg₁).eventMass
    {z | f₁ z.1 z.2 ≠ true} = 1 / 2 :=
  FinDist.eventMass_rebalance_event _ _ _

-- ... and each of the three correct entries mass `1/6`.
example :
    (unif.rebalance Set.univ {z | f₁ z.1 z.2 ≠ true} he₁ hg₁).eventMass {(0, 0)} = 1 / 6 := by
  have h := FinDist.two_mul_eventMass_rebalance_diff unif he₁ hg₁ (T := {(0, 0)})
    (Set.subset_univ _)
  have hd : ({(0, 0)} : Set (Fin 2 × Fin 2)) \ {z | f₁ z.1 z.2 ≠ true} = {(0, 0)} := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_not]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, by decide⟩
  have h0 : unif.eventMass {(0, 0)} = 1 / 4 := by
    rw [unif, FinDist.eventMass_uniform]
    have hc : (Finset.univ.filter (· ∈ ({(0, 0)} : Set (Fin 2 × Fin 2)))).card = 1 := by decide
    rw [hc, Finset.card_univ]
    norm_num
  have hS : unif.eventMass (Set.univ \ {z | f₁ z.1 z.2 ≠ true}) = 3 / 4 := by
    rw [← Set.compl_eq_univ_sdiff, FinDist.eventMass_compl, unif_f₁]
    norm_num
  rw [hd, hS, h0] at h
  linarith

/-! ### The logarithmic form -/

-- At `δ = 1`, `ε = 1/2`: `2^(-8) ≤ (1/3) (1/2)^3`.
example : (2 : ℝ) ^ (-(8 / 1 * Real.logb 2 (1 / (1 / 2)))) ≤ 1 / 3 * (1 / 2) ^ ⌈3 / (1 : ℝ)⌉₊ :=
  two_rpow_le_mass_bound one_pos le_rfl (by norm_num) le_rfl

end CommunicationComplexityChecks.SqrtRankAmplification
