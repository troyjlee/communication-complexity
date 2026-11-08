import CommunicationComplexity.NOF.Cylinder
import CommunicationComplexity.Combinatorics.APFreeColoring
import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exact-`N`

Stage 7 of `NOF_PLAN.md` (route in §2.6), after Chandra, Furst and Lipton [CFL83]. Three players
hold numbers `x 0, x 1, x 2 ∈ {0, …, N}` and decide whether they sum to `N` (`exactN N`).

## Lower bound: the cost tends to infinity

`not_hasNOFProtocol_exactN`: no protocol of cost `c` computes `exactN N` once
`cornersTheoremBound (2^{−(c+1)} / 9) ≤ N + 1`; hence `exactNLowerBound : ExactNLowerBound`.

1. Color each point `(a, b)` of the triangle `T = {(a, b) : a + b ≤ N}` (`ExactN.triangle`) by
   the transcript of its 1-input `(a, b, N − a − b)` (`ExactN.oneInput`). The class of a
   transcript `τ` is `ExactN.colorClass π τ`.
2. Each class is corner-free in Mathlib's sense (`ExactN.isCornerFree_colorClass`), which allows
   either sign of the side. For a corner `(x₁, y₁), (x₁, y₂), (x₂, y₁)` with `x₁ + y₂ = x₂ + y₁`
   in one class, the fooling input `z = (x₁, y₁, N − x₂ − y₁)` (`ExactN.foolingInput`) is a valid
   input because `x₂ + y₁ ≤ N`. It agrees off coordinate `0` with the 1-input of `(x₂, y₁)`, off
   coordinate `1` with that of `(x₁, y₂)`, and off coordinate `2` with that of `(x₁, y₁)`. The
   star lemma `transcript_eq_of_star` gives `z` the common transcript, hence the output `true`,
   hence `x₁ + y₁ + (N − x₂ − y₁) = N`, that is `x₁ = x₂`.
3. `(N + 1)² ≤ 2 |T|` (`ExactN.sq_le_two_mul_card_triangle`: the reflection
   `(a, b) ↦ (N − a, N − b)` maps the rest of the square into `T`), and at most `2^c` transcripts
   occur (`card_leaves_le`). So some class has at least `(N + 1)² / 2^{c+1}` points, and
   `corners_theorem_nat` with `ε = 2^{−(c+1)}` and `n = N + 1` contradicts corner-freeness.

## Upper bound: `O(√(log N))` bits

Let `d = N − x 0 − x 1 − x 2` (in `ℤ`). Player `2` computes `s = x 0 + 2 x 1 + 2N`
(`ExactN.num2`), player `0` computes `3N + x 1 − x 2 = s + d` (`ExactN.num0`), and player `1`
computes `4N − x 0 − 2 x 2 = s + 2d` (`ExactN.num1`). These are the images of the points
`(x 0, x 1)`, `(N − x 1 − x 2, x 1)`, `(x 0, N − x 0 − x 2)` under `φ(a, b) = a + 2b + 2N`. All
three are naturals below `L = 5N + 1`, computed without truncated subtraction
(`3N + x 1 ≥ x 2` and `4N ≥ x 0 + 2 x 2`), and `s + (s + 2d) = 2 (s + d)`
(`ExactN.num2_add_num1`).

* `ExactN.protocol N χ`: for a coloring `χ : ℕ → Fin K` whose classes within `range L` are
  `ThreeAPFree`, player `2` announces `χ s` (`sendFin`, `⌈log₂ K⌉` bits), players `0` and `1`
  announce whether their numbers have that color, and the output is the AND. If the sum is `N`
  the three numbers coincide; otherwise `d ≠ 0` and a monochromatic progression would contradict
  `ThreeAPFree` (`ExactN.run_protocol_eq`).
* `ExactN.hasNOFProtocol_exactN_behrend`: with the coloring of
  `exists_threeAPFree_coloring_behrend` (`Combinatorics/APFreeColoring.lean`), cost
  `⌈log₂ K⌉ + 2` with `K ≤ 2 e^{4√(ln L)} (ln L + 1) + 1`, for every `N`.
* `ExactN.clog_add_two_le`: for `N ≥ 2`, `⌈log₂ K⌉ + 2 ≤ 35 √(log₂ N)`. With `u = √(ln L)`:
  `K ≤ 5 e^{6u} ≤ e^{6u + 4}`, so `⌈log₂ K⌉ ≤ (6u + 4) / ln 2 + 1`; and
  `ln L ≤ ln (8N) ≤ 4 ln N ≤ 4 log₂ N`, so `u ≤ 2 √(log₂ N)`, while `√(log₂ N) ≥ 1` and
  `ln 2 > 1/2`.
* `ExactN.hasNOFProtocol_exactN_le` and `exactNUpperBound : ExactNUpperBound`, with `C = 35`.
-/

namespace CommunicationComplexity.NOF

open CommunicationComplexity Finset

namespace ExactN

/-! ### Inputs, the triangle and the fooling input -/

/-- The input `(a, b, e)` of `exactN N`. Each entry is reduced modulo `N + 1` by `Fin.ofNat`;
it is used only for entries at most `N`, where nothing is reduced (`val_inp_zero` etc.). -/
def inp (N a b e : ℕ) : Fin 3 → Fin (N + 1) :=
  ![Fin.ofNat (N + 1) a, Fin.ofNat (N + 1) b, Fin.ofNat (N + 1) e]

theorem val_inp_zero {N a : ℕ} (b e : ℕ) (ha : a ≤ N) : (inp N a b e 0 : ℕ) = a := by
  simp [inp, Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha)]

theorem val_inp_one {N b : ℕ} (a e : ℕ) (hb : b ≤ N) : (inp N a b e 1 : ℕ) = b := by
  simp [inp, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hb)]

theorem val_inp_two {N e : ℕ} (a b : ℕ) (he : e ≤ N) : (inp N a b e 2 : ℕ) = e := by
  simp [inp, Nat.mod_eq_of_lt (Nat.lt_succ_of_le he)]

/-- The triangle `{(a, b) : a + b ≤ N}`, inside `range (N + 1) ×ˢ range (N + 1)`. -/
def triangle (N : ℕ) : Finset (ℕ × ℕ) :=
  (range (N + 1) ×ˢ range (N + 1)).filter fun p => p.1 + p.2 ≤ N

theorem mem_triangle {N : ℕ} {p : ℕ × ℕ} : p ∈ triangle N ↔ p.1 + p.2 ≤ N := by
  simp only [triangle, mem_filter, mem_product, mem_range]
  omega

/-- **The triangle has at least half the points of the square**: the reflection
`(a, b) ↦ (N − a, N − b)` maps every point of the square outside `T` into `T`. -/
theorem sq_le_two_mul_card_triangle (N : ℕ) : (N + 1) ^ 2 ≤ 2 * #(triangle N) := by
  have hsub : range (N + 1) ×ˢ range (N + 1) ⊆
      triangle N ∪ (triangle N).image fun p : ℕ × ℕ => (N - p.1, N - p.2) := by
    rintro ⟨a, b⟩ hab
    simp only [mem_product, mem_range] at hab
    by_cases h : a + b ≤ N
    · exact mem_union_left _ (mem_triangle.2 h)
    · refine mem_union_right _ (mem_image.2 ⟨(N - a, N - b), mem_triangle.2 ?_, ?_⟩)
      · simp only
        omega
      · simp only [Prod.mk.injEq]
        omega
  calc (N + 1) ^ 2 = #(range (N + 1) ×ˢ range (N + 1)) := by simp [sq]
    _ ≤ #(triangle N ∪ (triangle N).image fun p : ℕ × ℕ => (N - p.1, N - p.2)) :=
        card_le_card hsub
    _ ≤ #(triangle N) + #((triangle N).image fun p : ℕ × ℕ => (N - p.1, N - p.2)) :=
        card_union_le _ _
    _ ≤ #(triangle N) + #(triangle N) := Nat.add_le_add_left card_image_le _
    _ = 2 * #(triangle N) := by ring

/-- The 1-input `(a, b, N − a − b)` of a point `(a, b)` of the triangle. -/
def oneInput (N : ℕ) (p : ℕ × ℕ) : Fin 3 → Fin (N + 1) :=
  inp N p.1 p.2 (N - p.1 - p.2)

/-- The 1-input of a point of the triangle is a 1-input. -/
theorem exactN_value_oneInput {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ triangle N) :
    (exactN N).value (oneInput N p) = true := by
  have h := mem_triangle.1 hp
  rw [exactN_value, oneInput, val_inp_zero _ _ (by omega), val_inp_one _ _ (by omega),
    val_inp_two _ _ (by omega)]
  simp only [decide_eq_true_eq]
  omega

/-- **The fooling input** `(x₁, y₁, N − x₂ − y₁)` of a corner `(x₁, y₁), (x₁, y₂), (x₂, y₁)`. It is
a genuine input with these entries when `x₁ ≤ N`, `y₁ ≤ N` and `x₂ + y₁ ≤ N`. -/
def foolingInput (N x₁ y₁ x₂ : ℕ) : Fin 3 → Fin (N + 1) :=
  inp N x₁ y₁ (N - x₂ - y₁)

/-- The fooling input agrees with the 1-input of `(x₂, y₁)` off coordinate `0`. -/
theorem oneInput_agree_zero (N x₁ y₁ x₂ : ℕ) :
    ∀ j, j ≠ 0 → oneInput N (x₂, y₁) j = foolingInput N x₁ y₁ x₂ j := by
  intro j hj
  fin_cases j
  · exact absurd rfl hj
  · rfl
  · rfl

/-- The fooling input agrees with the 1-input of `(x₁, y₂)` off coordinate `1`, because
`x₁ + y₂ = x₂ + y₁`: both last entries are `N − (x₁ + y₂)`, as natural numbers (`Nat.sub_sub`),
so no bound is needed here; in the use, `(x₁, y₂)` lies in the triangle. -/
theorem oneInput_agree_one {N x₁ y₁ x₂ y₂ : ℕ} (h : x₁ + y₂ = x₂ + y₁) :
    ∀ j, j ≠ 1 → oneInput N (x₁, y₂) j = foolingInput N x₁ y₁ x₂ j := by
  intro j hj
  fin_cases j
  · rfl
  · exact absurd rfl hj
  · have he : N - x₁ - y₂ = N - x₂ - y₁ := by omega
    simp [oneInput, foolingInput, inp, he]

/-- The fooling input agrees with the 1-input of `(x₁, y₁)` off coordinate `2`. -/
theorem oneInput_agree_two (N x₁ y₁ x₂ : ℕ) :
    ∀ j, j ≠ 2 → oneInput N (x₁, y₁) j = foolingInput N x₁ y₁ x₂ j := by
  intro j hj
  fin_cases j
  · rfl
  · rfl
  · exact absurd rfl hj

/-- The value of `exactN N` at the fooling input: its entries are `x₁`, `y₁` and `N − x₂ − y₁`
exactly, so it is a 1-input iff `x₁ = x₂`. -/
theorem exactN_value_foolingInput {N x₁ y₁ x₂ : ℕ} (hx₁ : x₁ ≤ N) (hy₁ : y₁ ≤ N)
    (h : x₂ + y₁ ≤ N) : (exactN N).value (foolingInput N x₁ y₁ x₂) = decide (x₁ = x₂) := by
  rw [exactN_value, foolingInput, val_inp_zero _ _ hx₁, val_inp_one _ _ hy₁,
    val_inp_two _ _ (by omega)]
  congr 1
  apply propext
  omega

/-! ### The lower bound -/

variable {N : ℕ}

/-- The color class of the transcript `τ`: the points of the triangle whose 1-input has
transcript `τ`. -/
def colorClass (π : NOFProtocol (fun _ : Fin 3 => Fin (N + 1)) Bool) (τ : List Bool) :
    Finset (ℕ × ℕ) :=
  (triangle N).filter fun p => π.transcript (oneInput N p) = τ

theorem colorClass_subset (π : NOFProtocol (fun _ : Fin 3 => Fin (N + 1)) Bool)
    (τ : List Bool) : colorClass π τ ⊆ range (N + 1) ×ˢ range (N + 1) :=
  (filter_subset _ _).trans (filter_subset _ _)

/-- **Every color class is corner-free**, for a protocol computing `exactN N`. The side of the
corner may have either sign. -/
theorem isCornerFree_colorClass (π : NOFProtocol (fun _ : Fin 3 => Fin (N + 1)) Bool)
    (hπ : ∀ x, π.run x = (exactN N).value x) (τ : List Bool) :
    IsCornerFree (colorClass π τ : Set (ℕ × ℕ)) := by
  rintro x₁ y₁ x₂ y₂ ⟨h11, h12, h21, hxy⟩
  simp only [colorClass, coe_filter, Set.mem_ofPred_eq] at h11 h12 h21
  have t11 := mem_triangle.1 h11.1
  have t21 := mem_triangle.1 h21.1
  have hz : π.transcript (foolingInput N x₁ y₁ x₂) = τ := by
    refine π.transcript_eq_of_star _ h11.2 fun i => ?_
    fin_cases i
    · exact ⟨_, h21.2, oneInput_agree_zero N x₁ y₁ x₂⟩
    · exact ⟨_, h12.2, oneInput_agree_one hxy⟩
    · exact ⟨_, h11.2, oneInput_agree_two N x₁ y₁ x₂⟩
  have hrun := NOFProtocol.run_eq_of_transcript_eq (hz.trans h11.2.symm)
  rw [hπ, hπ, exactN_value_oneInput h11.1,
    exactN_value_foolingInput (by omega) (by omega) t21] at hrun
  exact of_decide_eq_true hrun

/-! ### The upper bound -/

/-- Player `2`'s number `s = x 0 + 2 x 1 + 2N`, the image of `(x 0, x 1)` under
`φ(a, b) = a + 2b + 2N`. -/
def num2 (N : ℕ) (x : Fin 3 → Fin (N + 1)) : ℕ :=
  (x 0 : ℕ) + 2 * x 1 + 2 * N

/-- Player `0`'s number `3N + x 1 − x 2 = s + d`, the image under `φ` (computed in `ℤ`) of
`(N − x 1 − x 2, x 1)`. The subtraction does not truncate, because `x 2 ≤ N` (`num0_eq`). -/
def num0 (N : ℕ) (x : Fin 3 → Fin (N + 1)) : ℕ :=
  3 * N + x 1 - x 2

/-- Player `1`'s number `4N − x 0 − 2 x 2 = s + 2d`, the image under `φ` (computed in `ℤ`) of
`(x 0, N − x 0 − x 2)`. The subtraction does not truncate, because `x 0, x 2 ≤ N`
(`num1_eq`). -/
def num1 (N : ℕ) (x : Fin 3 → Fin (N + 1)) : ℕ :=
  4 * N - x 0 - 2 * x 2

theorem val_le (x : Fin 3 → Fin (N + 1)) (i : Fin 3) : (x i : ℕ) ≤ N :=
  Nat.le_of_lt_succ (x i).isLt

/-- `num0 = s + d` in `ℤ`, with `d = N − x 0 − x 1 − x 2`. -/
theorem num0_eq (x : Fin 3 → Fin (N + 1)) :
    (num0 N x : ℤ) = num2 N x + ((N : ℤ) - x 0 - x 1 - x 2) := by
  have h2 := val_le x 2
  rw [num0, num2, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- `num1 = s + 2d` in `ℤ`, with `d = N − x 0 − x 1 − x 2`. -/
theorem num1_eq (x : Fin 3 → Fin (N + 1)) :
    (num1 N x : ℤ) = num2 N x + 2 * ((N : ℤ) - x 0 - x 1 - x 2) := by
  have h0 := val_le x 0
  have h2 := val_le x 2
  rw [num1, num2, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The three numbers form a 3-term progression: `s + (s + 2d) = 2 (s + d)`. -/
theorem num2_add_num1 (x : Fin 3 → Fin (N + 1)) :
    num2 N x + num1 N x = num0 N x + num0 N x := by
  have h0 := val_le x 0
  have h2 := val_le x 2
  simp only [num0, num1, num2]
  omega

theorem num2_lt (x : Fin 3 → Fin (N + 1)) : num2 N x < 5 * N + 1 := by
  have h0 := val_le x 0
  have h1 := val_le x 1
  simp only [num2]
  omega

theorem num0_lt (x : Fin 3 → Fin (N + 1)) : num0 N x < 5 * N + 1 := by
  have h1 := val_le x 1
  simp only [num0]
  omega

theorem num1_lt (x : Fin 3 → Fin (N + 1)) : num1 N x < 5 * N + 1 := by
  simp only [num1]
  omega

/-- `s + d = s` exactly when the sum is `N`. -/
theorem num0_eq_num2_iff (x : Fin 3 → Fin (N + 1)) :
    num0 N x = num2 N x ↔ (x 0 : ℕ) + x 1 + x 2 = N := by
  have h2 := val_le x 2
  simp only [num0, num2]
  omega

/-- `s + 2d = s` exactly when the sum is `N`. -/
theorem num1_eq_num2_iff (x : Fin 3 → Fin (N + 1)) :
    num1 N x = num2 N x ↔ (x 0 : ℕ) + x 1 + x 2 = N := by
  have h0 := val_le x 0
  have h1 := val_le x 1
  have h2 := val_le x 2
  simp only [num1, num2]
  omega

theorem blind_num2 (N : ℕ) : Blind 2 (num2 N) := fun x y h => by
  simp only [num2, h 0 (by decide), h 1 (by decide)]

theorem blind_num0 (N : ℕ) : Blind 0 (num0 N) := fun x y h => by
  simp only [num0, h 1 (by decide), h 2 (by decide)]

theorem blind_num1 (N : ℕ) : Blind 1 (num1 N) := fun x y h => by
  simp only [num1, h 0 (by decide), h 2 (by decide)]

/-- **The Exact-`N` protocol** for a coloring `χ : ℕ → Fin K`. Player `2` announces `χ s` in
`⌈log₂ K⌉` bits; players `0` and `1` each announce whether their number has that color; the
output is the AND of the two bits. -/
noncomputable def protocol (N : ℕ) {K : ℕ} [NeZero K] (χ : ℕ → Fin K) :
    NOFProtocol (fun _ : Fin 3 => Fin (N + 1)) Bool :=
  NOFProtocol.sendFin 2 (fun x => χ (num2 N x)) ((blind_num2 N).comp χ) fun k =>
    .speak 0 (fun x => decide (χ (num0 N x) = k)) ((blind_num0 N).comp fun n => decide (χ n = k))
      fun b₀ =>
        .speak 1 (fun x => decide (χ (num1 N x) = k))
          ((blind_num1 N).comp fun n => decide (χ n = k)) fun b₁ => .output (b₀ && b₁)

theorem run_protocol (N : ℕ) {K : ℕ} [NeZero K] (χ : ℕ → Fin K) (x : Fin 3 → Fin (N + 1)) :
    (protocol N χ).run x =
      (decide (χ (num0 N x) = χ (num2 N x)) && decide (χ (num1 N x) = χ (num2 N x))) := by
  simp [protocol]

theorem depth_protocol_le (N : ℕ) {K : ℕ} [NeZero K] (χ : ℕ → Fin K) :
    (protocol N χ).depth ≤ Nat.clog 2 K + 2 :=
  NOFProtocol.depth_sendFin_le _ _ _ _ fun _ => by simp

/-- **The protocol is correct** when the color classes within `range (5N + 1)` are free of
3-term progressions. -/
theorem run_protocol_eq (N : ℕ) {K : ℕ} [NeZero K] (χ : ℕ → Fin K)
    (hχ : ∀ j : Fin K, ThreeAPFree {z : ℕ | z < 5 * N + 1 ∧ χ z = j})
    (x : Fin 3 → Fin (N + 1)) : (protocol N χ).run x = (exactN N).value x := by
  rw [run_protocol, exactN_value]
  by_cases hsum : (x 0 : ℕ) + x 1 + x 2 = N
  · rw [(num0_eq_num2_iff x).2 hsum, (num1_eq_num2_iff x).2 hsum]
    simp [hsum]
  · rw [decide_eq_false hsum, Bool.and_eq_false_iff]
    by_contra hne
    simp only [not_or, Bool.not_eq_false, decide_eq_true_eq] at hne
    have h := hχ (χ (num2 N x)) ⟨num2_lt x, rfl⟩ ⟨num0_lt x, hne.1⟩ ⟨num1_lt x, hne.2⟩
      (num2_add_num1 x)
    exact hsum ((num0_eq_num2_iff x).1 h.symm)

/-- **Exact-`N` from a progression-free coloring**: cost `⌈log₂ K⌉ + 2`. -/
theorem hasNOFProtocol_of_coloring (N : ℕ) {K : ℕ} [NeZero K] (χ : ℕ → Fin K)
    (hχ : ∀ j : Fin K, ThreeAPFree {z : ℕ | z < 5 * N + 1 ∧ χ z = j}) :
    HasNOFProtocol (exactN N) (Nat.clog 2 K + 2) :=
  ⟨protocol N χ, depth_protocol_le N χ, fun x _ => run_protocol_eq N χ hχ x⟩

/-- **Exact-`N` through Behrend's construction**, for every `N`: cost `⌈log₂ K⌉ + 2` with
`K ≤ 2 e^{4√(ln L)} (ln L + 1) + 1` and `L = 5N + 1`. -/
theorem hasNOFProtocol_exactN_behrend (N : ℕ) :
    ∃ K : ℕ, (K : ℝ) ≤ 2 * Real.exp (4 * Real.sqrt (Real.log ((5 * N + 1 : ℕ) : ℝ))) *
        (Real.log ((5 * N + 1 : ℕ) : ℝ) + 1) + 1 ∧
      HasNOFProtocol (exactN N) (Nat.clog 2 K + 2) := by
  obtain ⟨K, χ, hK, hχ⟩ := exists_threeAPFree_coloring_behrend (5 * N + 1) (by omega)
  have : NeZero K := ⟨(χ 0).pos.ne'⟩
  exact ⟨K, hK, hasNOFProtocol_of_coloring N χ hχ⟩

/-- **The cost bound.** For `N ≥ 2`, the Behrend bound on `K` gives
`⌈log₂ K⌉ + 2 ≤ 35 √(log₂ N)`. -/
theorem clog_add_two_le {N K : ℕ} (hN : 2 ≤ N)
    (hK : (K : ℝ) ≤ 2 * Real.exp (4 * Real.sqrt (Real.log ((5 * N + 1 : ℕ) : ℝ))) *
      (Real.log ((5 * N + 1 : ℕ) : ℝ) + 1) + 1) :
    ((Nat.clog 2 K + 2 : ℕ) : ℝ) ≤ 35 * Real.sqrt (Real.logb 2 N) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set ℓ := Real.log ((5 * N + 1 : ℕ) : ℝ) with hℓ
  have hL : (1 : ℝ) ≤ ((5 * N + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hL
  set u := Real.sqrt ℓ with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have huu : u ^ 2 = ℓ := Real.sq_sqrt hℓ0
  -- `K ≤ exp (6u + 4)`
  have hK' : (K : ℝ) ≤ Real.exp (6 * u + 4) := by
    have e4 : 1 ≤ Real.exp (4 * u) := Real.one_le_exp (by positivity)
    have e2 : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by positivity)
    have hsq : u ^ 2 ≤ Real.exp (2 * u) := by
      have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have h2 : Real.exp (2 * u) = Real.exp u * Real.exp u := by
        rw [← Real.exp_add]; ring_nf
      rw [h2, sq]
      exact mul_le_mul h1 h1 hu0 (Real.exp_pos u).le
    have h5 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
    have hsplit : Real.exp (6 * u + 4) = Real.exp (4 * u) * Real.exp (2 * u) * Real.exp 4 := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hE : 0 ≤ Real.exp (4 * u) * Real.exp (2 * u) := by positivity
    rw [hsplit]
    calc (K : ℝ) ≤ 2 * Real.exp (4 * u) * (ℓ + 1) + 1 := hK
      _ ≤ Real.exp (4 * u) * Real.exp (2 * u) * 5 := by
          rw [← huu]
          nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ Real.exp (4 * u)),
            mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ Real.exp (4 * u)),
            one_le_mul_of_one_le_of_one_le e4 e2]
      _ ≤ Real.exp (4 * u) * Real.exp (2 * u) * Real.exp 4 :=
          mul_le_mul_of_nonneg_left h5 hE
  -- `⌈log₂ K⌉ ≤ ⌈(6u + 4) / ln 2⌉₊`
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog2pos : 0 < Real.log 2 := by linarith
  set m := ⌈(6 * u + 4) / Real.log 2⌉₊ with hm
  have hKm : K ≤ 2 ^ m := by
    have h : (K : ℝ) ≤ (2 : ℝ) ^ m := by
      calc (K : ℝ) ≤ Real.exp (6 * u + 4) := hK'
        _ ≤ Real.exp (m * Real.log 2) := by
          apply Real.exp_le_exp.2
          have := Nat.le_ceil ((6 * u + 4) / Real.log 2)
          rwa [div_le_iff₀ hlog2pos] at this
        _ = 2 ^ m := by rw [Real.exp_nat_mul, Real.exp_log two_pos]
    exact_mod_cast h
  have hclog : ((Nat.clog 2 K : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.clog_le_of_le_pow hKm
  have hm_lt : (m : ℝ) < (6 * u + 4) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  -- `u ≤ 2 √(log₂ N)` and `1 ≤ √(log₂ N)`
  set v := Real.sqrt (Real.logb 2 N) with hv
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log two_pos hNr
  have hlogb : Real.log N = Real.log 2 * Real.logb 2 N := by
    rw [← Real.log_div_log]; field_simp
  have hlogb1 : 1 ≤ Real.logb 2 N := by
    rw [← Real.log_div_log, le_div_iff₀ hlog2pos]; linarith
  have hv1 : 1 ≤ v := Real.one_le_sqrt.2 hlogb1
  have hℓle : ℓ ≤ 4 * Real.logb 2 N := by
    have h8 : ℓ ≤ Real.log (8 * N) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    have h8' : Real.log (8 * N) = 3 * Real.log 2 + Real.log N := by
      rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num,
        Real.log_pow]
      push_cast
      ring
    nlinarith
  have huv : u ≤ 2 * v := by
    calc u ≤ Real.sqrt (4 * Real.logb 2 N) := Real.sqrt_le_sqrt hℓle
      _ = 2 * v := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  -- conclusion: `⌈log₂ K⌉ + 2 < (6u + 4) / ln 2 + 3 ≤ 32 v + 3 v`
  have hfin : (6 * u + 4) / Real.log 2 ≤ 32 * v := by
    rw [div_le_iff₀ hlog2pos]
    nlinarith
  push_cast
  linarith

/-- **The explicit upper bound for Exact-`N`**: for `N ≥ 2`, a protocol of cost at most
`35 √(log₂ N)`. -/
theorem hasNOFProtocol_exactN_le (N : ℕ) (hN : 2 ≤ N) :
    ∃ c : ℕ, (c : ℝ) ≤ 35 * Real.sqrt (Real.logb 2 N) ∧ HasNOFProtocol (exactN N) c := by
  obtain ⟨K, hK, hπ⟩ := hasNOFProtocol_exactN_behrend N
  exact ⟨Nat.clog 2 K + 2, clog_add_two_le hN hK, hπ⟩

end ExactN

open ExactN

/-- **The explicit lower bound for Exact-`N`.** No protocol of cost `c` computes `exactN N` once
`cornersTheoremBound (2^{−(c+1)} / 9) ≤ N + 1`. -/
theorem not_hasNOFProtocol_exactN (c N : ℕ)
    (hN : cornersTheoremBound ((1 / 2 ^ (c + 1) : ℝ) / 9) ≤ N + 1) :
    ¬ HasNOFProtocol (exactN N) c := by
  rintro ⟨π, hdepth, hπ⟩
  have hπ' : ∀ x, π.run x = (exactN N).value x := fun x => hπ x (Set.mem_univ x)
  have hcount : #π.leaves • ((1 / 2 ^ (c + 1) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2) ≤
      (#(triangle N) : ℝ) := by
    rw [nsmul_eq_mul]
    have hl : (#π.leaves : ℝ) ≤ 2 ^ c := by
      exact_mod_cast (NOFProtocol.card_leaves_le π).trans (Nat.pow_le_pow_right two_pos hdepth)
    have ht : ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * #(triangle N) := by
      exact_mod_cast sq_le_two_mul_card_triangle N
    calc (#π.leaves : ℝ) * ((1 / 2 ^ (c + 1) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2)
        ≤ 2 ^ c * ((1 / 2 ^ (c + 1) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2) := by gcongr
      _ = ((N + 1 : ℕ) : ℝ) ^ 2 / 2 := by rw [pow_succ]; field_simp
      _ ≤ #(triangle N) := by linarith
  obtain ⟨τ, -, hτ⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (f := fun p => π.transcript (oneInput N p))
    (fun p _ => NOFProtocol.transcript_mem_leaves π (oneInput N p))
    ⟨_, NOFProtocol.transcript_mem_leaves π (oneInput N (0, 0))⟩ hcount
  exact corners_theorem_nat (by positivity) hN (colorClass π τ) (colorClass_subset π τ) hτ
    (isCornerFree_colorClass π hπ' τ)

/-- **Exact-`N` needs unboundedly many bits** ([CFL83]): for every `c`, no protocol of cost `c`
computes `exactN N` once `N ≥ cornersTheoremBound (2^{−(c+1)} / 9)`. -/
theorem exactNLowerBound : ExactNLowerBound := fun c =>
  ⟨cornersTheoremBound ((1 / 2 ^ (c + 1) : ℝ) / 9), fun N hN =>
    not_hasNOFProtocol_exactN c N (by omega)⟩

/-- **Exact-`N` in `O(√(log N))` bits** ([CFL83], through Behrend's construction), with the
constant `C = 35` (`ExactN.hasNOFProtocol_exactN_le`). -/
theorem exactNUpperBound : ExactNUpperBound :=
  ⟨35, hasNOFProtocol_exactN_le⟩

end CommunicationComplexity.NOF
