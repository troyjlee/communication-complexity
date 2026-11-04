import CommunicationComplexity.Bounds.SqrtRankInterfaces

/-!
# Large monochromatic rectangles in low-rank sign matrices (conditional form)

This is Stage 5 of `LOVETT_RANK_PLAN.md` (§6, the paragraph after the cleanup steps), stated
conditionally on the pinned hand-off statements of `Bounds/SqrtRankInterfaces.lean`. Every
hypothesis below is an instance of one of the `Prop`s pinned there, for arbitrary finite types,
so the conditional theorems become unconditional once Stages 2, 3 and 4 prove (3), the cleanup
theorem and (4) for all finite types.

## The explicit bound (7)

Let `f` have sign-matrix rank at most `r ≥ 1` on nonempty inputs. Take the uniform distribution
on `X × Y` and a majority output `b`, so that at most half of the entries differ from `b`.
By (4) and monotonicity, `f` has hereditary discrepancy at least `δ = 1/(8√r)`. Bound (3) with
this `δ` and `ε = 1/(4r)` gives a rectangle `A × B` with
`|A||B| ≥ (1/(24√r)) (1/(4r))^⌈24√r⌉ |X||Y|` and at most `|A||B|/(4r)` entries different from
`b`. The restriction of `f` to `A × B` is a submatrix, of rank at most `r`, so the cleanup theorem
gives a monochromatic subrectangle of at least `|A||B|/8` entries. On empty inputs the empty
rectangle suffices.

## The exponent

`lowRankRectExponent r = (⌈24√r⌉ + 1)(⌈log₂ r⌉ + 2) + 6` is monotone, satisfies
`2 ^ q(r) ≥ 192 √r (4r)^⌈24√r⌉` for `r ≥ 1` (because `192 √r ≤ 2^8 r` and `r ≤ 2^⌈log₂ r⌉`),
and `q(r) ≤ 110 √(r+1) log₂(r+2)` for all `r`.

## Main results

* `explicitMonoRectBound_of`: (3) + (4) + cleanup ⇒ `ExplicitMonoRectBound X Y`;
* `largeMonoRectBound_of`: explicit (7) for all finite types ⇒ `LargeMonoRectBound`, with the
  exponent `lowRankRectExponent` and `C₁ = 110`;
* `largeMonoRectBound_of_ingredients`: the composition of the two;
* `lowRank_natClog_two_le_logb_add_one`: `⌈log₂ n⌉ ≤ log₂ n + 1` for `n ≥ 1`, used again in Stage 7.
-/

namespace CommunicationComplexity.SqrtRank

open Matrix

universe u v

/-! ### Uniform distributions and elementary estimates -/

/-- Under the uniform distribution on a whole finite type, an event has probability
`|S| / |Ω|`. -/
theorem lowRank_eventMass_uniform_univ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (S : Set Ω) :
    (FinDist.uniform (Finset.univ : Finset Ω) Finset.univ_nonempty).eventMass S =
      (S.ncard : ℝ) / Fintype.card Ω := by
  classical
  rw [FinDist.eventMass_uniform, Finset.card_univ, ← Set.ncard_coe_finset]
  congr 3
  ext ω
  simp

/-- **`⌈log₂ n⌉ ≤ log₂ n + 1`** for `n ≥ 1`. -/
theorem lowRank_natClog_two_le_logb_add_one {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have hlt := Nat.pow_pred_clog_lt_self one_lt_two h
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos one_lt_two h
    have hlog : ((Nat.clog 2 n).pred : ℝ) < Real.logb 2 n := by
      rw [Real.lt_logb_iff_rpow_lt one_lt_two (by exact_mod_cast hn.trans_lt' zero_lt_one),
        Real.rpow_natCast]
      exact_mod_cast hlt
    have hcast : ((Nat.clog 2 n).pred : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.pred_eq_sub_one, Nat.cast_sub hpos, Nat.cast_one]
    linarith
  · obtain rfl : n = 1 := le_antisymm h hn
    simp [Nat.clog_one_right]

/-- `1 ≤ log₂ (r + 2)`. -/
theorem lowRank_one_le_logb_two_add_two (r : ℕ) : 1 ≤ Real.logb 2 ((r : ℝ) + 2) := by
  rw [← Real.logb_self_eq_one (b := 2) one_lt_two]
  exact Real.logb_le_logb_of_le one_lt_two two_pos (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])

/-- `1 ≤ √(r + 1)`. -/
theorem lowRank_one_le_sqrt_add_one (r : ℕ) : 1 ≤ Real.sqrt ((r : ℝ) + 1) :=
  Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])

/-! ### (3) + (4) + cleanup ⇒ explicit (7) -/

/-- **Explicit form of (7) from its ingredients** (plan §6). Bound (3) under the uniform
distribution with `δ = 1/(8√r)` and `ε = 1/(4r)`, using (4) for the discrepancy hypothesis,
followed by the cleanup theorem on the resulting submatrix, gives a monochromatic rectangle of
relative area at least `(1/(192√r)) (1/(4r))^⌈24√r⌉`.

The cleanup theorem is used only for submatrices indexed by finsets of rows and columns. -/
theorem explicitMonoRectBound_of (X Y : Type*) [Fintype X] [Fintype Y]
    (hamp : AmplificationBound X Y) (hdisc : RankDiscrepancyBound X Y)
    (hclean : ∀ (A : Finset X) (B : Finset Y), CleanupBound A B) :
    ExplicitMonoRectBound X Y := by
  intro f r hr hrank
  -- Empty inputs: the empty rectangle has the required area `0`.
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨∅, ∅, true, IsMonoRect.empty_left _ _ _, ?_⟩
    simp [Fintype.card_eq_zero]
  rcases isEmpty_or_nonempty Y with hY | hY
  · refine ⟨∅, ∅, true, IsMonoRect.empty_left _ _ _, ?_⟩
    simp [Fintype.card_eq_zero]
  classical
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hs1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.2 hr1
  have hspos : 0 < Real.sqrt r := zero_lt_one.trans_le hs1
  set N : ℝ := (Fintype.card X : ℝ) * Fintype.card Y with hN
  have hNpos : 0 < N := by
    rw [hN]
    exact mul_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)
  -- The uniform distribution and a majority output.
  set μ : FinDist (X × Y) := FinDist.uniform Finset.univ Finset.univ_nonempty with hμ
  have hmassN : ∀ S : Set (X × Y), μ.eventMass S = (S.ncard : ℝ) / N := by
    intro S
    rw [hμ, lowRank_eventMass_uniform_univ, Fintype.card_prod, Nat.cast_mul]
  obtain ⟨b, hb⟩ : ∃ b : Bool, μ.eventMass {z | f z.1 z.2 ≠ b} ≤ 1 / 2 := by
    have hc : {z : X × Y | f z.1 z.2 ≠ false} = {z | f z.1 z.2 ≠ true}ᶜ := by
      ext z
      cases f z.1 z.2 <;> simp
    by_cases h : μ.eventMass {z | f z.1 z.2 ≠ true} ≤ 1 / 2
    · exact ⟨true, h⟩
    · refine ⟨false, ?_⟩
      rw [hc, FinDist.eventMass_compl]
      linarith
  -- The parameters `δ = 1/(8√r)` and `ε = 1/(4r)`.
  set δ : ℝ := 1 / (8 * Real.sqrt r) with hδ
  set ε : ℝ := 1 / (4 * r) with hε
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith
  have hεpos : 0 < ε := by positivity
  have hε2 : ε ≤ 1 / 2 := by
    rw [hε]
    exact one_div_le_one_div_of_le two_pos (by linarith)
  have hdiscδ : DiscAtLeast f δ := by
    have hrk : 1 ≤ (signMatrix f).rank := one_le_rank_signMatrix f
    refine (hdisc f hrk).mono ?_
    have hrk1 : (1 : ℝ) ≤ (signMatrix f).rank := by exact_mod_cast hrk
    have hle : Real.sqrt (signMatrix f).rank ≤ Real.sqrt r :=
      Real.sqrt_le_sqrt (by exact_mod_cast hrank)
    have hpos : 0 < Real.sqrt (signMatrix f).rank := Real.sqrt_pos.2 (by linarith)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  -- Bound (3).
  obtain ⟨A, B, hmass, herr⟩ := hamp f μ b δ ε hδpos hδ1 hεpos hε2 hdiscδ hb
  obtain ⟨A', rfl⟩ : ∃ A' : Finset X, (A' : Set X) = A := ⟨A.toFinset, Set.coe_toFinset A⟩
  obtain ⟨B', rfl⟩ : ∃ B' : Finset Y, (B' : Set Y) = B := ⟨B.toFinset, Set.coe_toFinset B⟩
  have harea : ((A' : Set X) ×ˢ (B' : Set Y)).ncard = A'.card * B'.card := by
    rw [Set.ncard_prod, Set.ncard_coe_finset, Set.ncard_coe_finset]
  rw [hmassN, hmassN, harea] at herr
  rw [hmassN, harea] at hmass
  have hK : ⌈3 / δ⌉₊ = ⌈24 * Real.sqrt r⌉₊ := by
    congr 1
    rw [hδ]
    field_simp
    ring
  rw [hK] at hmass
  -- The restriction to `A' × B'`.
  let g : A' → B' → Bool := fun a b => f a b
  have hrankg : (signMatrix g).rank ≤ r :=
    (rank_signMatrix_comap_le f Subtype.val Subtype.val).trans hrank
  have hcount : {z : A' × B' | g z.1 z.2 ≠ b}.ncard =
      (((A' : Set X) ×ˢ (B' : Set Y)) ∩ {z | f z.1 z.2 ≠ b}).ncard := by
    let φ : A' × B' → X × Y := fun z => (z.1.1, z.2.1)
    have hφ : Function.Injective φ := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [φ, Prod.mk.injEq] at h
      rw [Subtype.ext h.1, Subtype.ext h.2]
    rw [← Set.ncard_image_of_injective _ hφ]
    congr 1
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨a, b'⟩, hz, hφz⟩
      simp only [φ, Prod.mk.injEq] at hφz
      obtain ⟨rfl, rfl⟩ := hφz
      exact ⟨⟨a.2, b'.2⟩, hz⟩
    · rintro ⟨⟨hx, hy⟩, hz⟩
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hz, rfl⟩
  have herrg : 4 * r * {z : A' × B' | g z.1 z.2 ≠ b}.ncard ≤
      Fintype.card A' * Fintype.card B' := by
    rw [hcount, Fintype.card_coe, Fintype.card_coe]
    have h1 : ((((A' : Set X) ×ˢ (B' : Set Y)) ∩ {z | f z.1 z.2 ≠ b}).ncard : ℝ) ≤
        ε * ((A'.card * B'.card : ℕ) : ℝ) := by
      have := herr
      rw [div_le_iff₀ hNpos] at this
      calc _ ≤ ε * (((A'.card * B'.card : ℕ) : ℝ) / N) * N := this
        _ = ε * ((A'.card * B'.card : ℕ) : ℝ) := by field_simp
    have h2 : (4 * r : ℝ) *
        ((((A' : Set X) ×ˢ (B' : Set Y)) ∩ {z | f z.1 z.2 ≠ b}).ncard : ℝ) ≤
        ((A'.card * B'.card : ℕ) : ℝ) := by
      have h4 : (4 * r : ℝ) * ε = 1 := by
        rw [hε]
        field_simp
      nlinarith
    exact_mod_cast h2
  -- The cleanup theorem on the submatrix.
  obtain ⟨A'', B'', c, hmono, hclean'⟩ := hclean A' B' g r b hr hrankg herrg
  refine ⟨Subtype.val '' A'', Subtype.val '' B'', c, ?_, ?_⟩
  · rintro x ⟨a, ha, rfl⟩ y ⟨b', hb', rfl⟩ _
    exact hmono a ha b' hb' (Set.mem_univ _)
  · rw [Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_image_of_injective _ Subtype.val_injective]
    rw [Fintype.card_coe, Fintype.card_coe] at hclean'
    have hc8 : ((A'.card * B'.card : ℕ) : ℝ) ≤ 8 * ((A''.ncard : ℝ) * B''.ncard) := by
      exact_mod_cast hclean'
    have hm : δ / 3 * ε ^ ⌈24 * Real.sqrt r⌉₊ * N ≤ ((A'.card * B'.card : ℕ) : ℝ) :=
      (le_div_iff₀ hNpos).1 hmass
    have hcoef : 1 / (192 * Real.sqrt r) = 1 / 8 * (δ / 3) := by
      rw [hδ]
      field_simp
      ring
    rw [hcoef]
    calc 1 / 8 * (δ / 3) * ε ^ ⌈24 * Real.sqrt r⌉₊ * N
        = 1 / 8 * (δ / 3 * ε ^ ⌈24 * Real.sqrt r⌉₊ * N) := by ring
      _ ≤ 1 / 8 * ((A'.card * B'.card : ℕ) : ℝ) := by gcongr
      _ ≤ (A''.ncard : ℝ) * B''.ncard := by linarith

/-! ### Explicit (7) ⇒ (7) -/

/-- The rectangle exponent `q(r) = (⌈24√r⌉ + 1)(⌈log₂ r⌉ + 2) + 6`. -/
noncomputable def lowRankRectExponent (r : ℕ) : ℕ :=
  (⌈24 * Real.sqrt r⌉₊ + 1) * (Nat.clog 2 r + 2) + 6

theorem lowRankRectExponent_monotone : Monotone lowRankRectExponent := by
  intro r s hrs
  have hK : ⌈24 * Real.sqrt r⌉₊ ≤ ⌈24 * Real.sqrt s⌉₊ :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hrs))
      (by norm_num))
  have hc : Nat.clog 2 r ≤ Nat.clog 2 s := Nat.clog_mono_right 2 hrs
  unfold lowRankRectExponent
  gcongr

/-- **The exponent is `O(√(r+1) log(r+2))`:** `q(r) ≤ 110 √(r+1) log₂(r+2)`. -/
theorem lowRankRectExponent_le (r : ℕ) :
    (lowRankRectExponent r : ℝ) ≤ 110 * Real.sqrt ((r : ℝ) + 1) * Real.logb 2 ((r : ℝ) + 2) := by
  set s := Real.sqrt ((r : ℝ) + 1) with hs
  set L := Real.logb 2 ((r : ℝ) + 2) with hL
  have hs1 : 1 ≤ s := lowRank_one_le_sqrt_add_one r
  have hL1 : 1 ≤ L := lowRank_one_le_logb_two_add_two r
  have hK : (⌈24 * Real.sqrt r⌉₊ : ℝ) ≤ 24 * Real.sqrt r + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hsr : Real.sqrt r ≤ s := Real.sqrt_le_sqrt (by linarith)
  have hc : (Nat.clog 2 r : ℝ) ≤ L + 1 := by
    have h1 : Nat.clog 2 r ≤ Nat.clog 2 (r + 2) := Nat.clog_mono_right 2 (by omega)
    have h2 := lowRank_natClog_two_le_logb_add_one (n := r + 2) (by omega)
    push_cast at h2
    calc (Nat.clog 2 r : ℝ) ≤ Nat.clog 2 (r + 2) := by exact_mod_cast h1
      _ ≤ L + 1 := h2
  have hA : (⌈24 * Real.sqrt r⌉₊ : ℝ) + 1 ≤ 26 * s := by linarith
  have hB : (Nat.clog 2 r : ℝ) + 2 ≤ 4 * L := by linarith
  have hAB : ((⌈24 * Real.sqrt r⌉₊ : ℝ) + 1) * ((Nat.clog 2 r : ℝ) + 2) ≤ (26 * s) * (4 * L) :=
    mul_le_mul hA hB (by positivity) (by positivity)
  have h6 : 1 ≤ s * L := one_le_mul_of_one_le_of_one_le hs1 hL1
  unfold lowRankRectExponent
  push_cast
  nlinarith

/-- `192 √r (4r)^⌈24√r⌉ ≤ 2 ^ q(r)` for `r ≥ 1`. -/
theorem lowRank_explicit_le_two_pow {r : ℕ} (hr : 1 ≤ r) :
    192 * Real.sqrt r * (4 * r) ^ ⌈24 * Real.sqrt r⌉₊ ≤ (2 : ℝ) ^ lowRankRectExponent r := by
  set K := ⌈24 * Real.sqrt r⌉₊
  set c := Nat.clog 2 r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrc : (r : ℝ) ≤ 2 ^ c := by exact_mod_cast Nat.le_pow_clog one_lt_two r
  have hsq : Real.sqrt r ≤ r := (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
  have h1 : 192 * Real.sqrt r ≤ 2 ^ (c + 8) := by
    rw [pow_add]
    norm_num
    nlinarith
  have h2 : (4 * r : ℝ) ^ K ≤ 2 ^ ((c + 2) * K) := by
    rw [pow_mul]
    gcongr
    rw [pow_add]
    norm_num
    linarith
  have hexp : lowRankRectExponent r = (c + 8) + (c + 2) * K := by
    unfold lowRankRectExponent
    ring
  rw [hexp, pow_add]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- **Explicit (7) gives a rectangle exponent.** If every pair of finite types satisfies the
explicit bound (7), then `lowRankRectExponent` is a rectangle exponent. -/
theorem isMonoRectExponent_lowRankRectExponent
    (hexp : ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y], ExplicitMonoRectBound X Y) :
    IsMonoRectExponent.{u, v} lowRankRectExponent := by
  intro X Y _ _ f r hr hrank
  obtain ⟨A, B, c, hmono, harea⟩ := hexp X Y f r hr hrank
  refine ⟨A, B, c, hmono, ?_⟩
  set F : ℝ := 1 / (192 * Real.sqrt r) * (1 / (4 * r)) ^ ⌈24 * Real.sqrt r⌉₊ with hF
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hden : 0 < 192 * Real.sqrt r * (4 * r) ^ ⌈24 * Real.sqrt r⌉₊ := by
    have : 0 < Real.sqrt r := Real.sqrt_pos.2 (by linarith)
    positivity
  have hF' : F = 1 / (192 * Real.sqrt r * (4 * r) ^ ⌈24 * Real.sqrt r⌉₊) := by
    rw [hF, one_div_pow, one_div_mul_one_div]
  have h1 : 1 ≤ (2 : ℝ) ^ lowRankRectExponent r * F := by
    rw [hF', mul_one_div, le_div_iff₀ hden, one_mul]
    exact lowRank_explicit_le_two_pow hr
  have hN : (0 : ℝ) ≤ (Fintype.card X : ℝ) * Fintype.card Y := by positivity
  have key : (Fintype.card X : ℝ) * Fintype.card Y ≤
      (2 : ℝ) ^ lowRankRectExponent r * ((A.ncard : ℝ) * B.ncard) :=
    calc (Fintype.card X : ℝ) * Fintype.card Y
        ≤ ((2 : ℝ) ^ lowRankRectExponent r * F) * ((Fintype.card X : ℝ) * Fintype.card Y) :=
          le_mul_of_one_le_left hN h1
      _ = (2 : ℝ) ^ lowRankRectExponent r * (F * ((Fintype.card X : ℝ) * Fintype.card Y)) := by
          ring
      _ ≤ (2 : ℝ) ^ lowRankRectExponent r * ((A.ncard : ℝ) * B.ncard) := by gcongr
  exact_mod_cast key

/-- **(7) from its explicit form** (plan §6). The monotone exponent `lowRankRectExponent`
satisfies `q(r) ≤ 110 √(r+1) log₂(r+2)` and, given the explicit bound for all finite types, is a
rectangle exponent. -/
theorem largeMonoRectBound_of
    (hexp : ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y], ExplicitMonoRectBound X Y) :
    LargeMonoRectBound.{u, v} :=
  ⟨lowRankRectExponent, lowRankRectExponent_monotone, ⟨110, lowRankRectExponent_le⟩,
    isMonoRectExponent_lowRankRectExponent hexp⟩

/-- **(7) from (3), (4) and cleanup**, the composition of `explicitMonoRectBound_of` and
`largeMonoRectBound_of`. -/
theorem largeMonoRectBound_of_ingredients
    (hamp : ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y], AmplificationBound X Y)
    (hdisc : ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y], RankDiscrepancyBound X Y)
    (hclean : ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y], CleanupBound X Y) :
    LargeMonoRectBound.{u, v} :=
  largeMonoRectBound_of fun X Y _ _ =>
    explicitMonoRectBound_of X Y (hamp X Y) (hdisc X Y) fun A B => hclean A B

end CommunicationComplexity.SqrtRank
