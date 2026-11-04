import CommunicationComplexity.Bounds.SqrtRankInterfaces
import CommunicationComplexity.Protocol.NestedRectangles

/-!
# The rank-sensitive Nisan–Wigderson protocol

This file proves the protocol theorem `NisanWigdersonBound` of
`CommunicationComplexity.Bounds.SqrtRankInterfaces` (plan §7), conditional on the two pieces of
low-rank algebra that Stage 3 provides: the slab-rank inequality `SlabRankBound` and the bound
`DistinctRowsBound` on distinct rows (used for rows and, after transposition, for columns). The
hypotheses of `nisanWigdersonBound_of` quantify over all finite types of the relevant universes,
which is the form in which Stage 3 proves them.

## The construction

Let `q` be a rectangle exponent (`IsMonoRectExponent q`) and let `D` satisfy the recurrence of
`NisanWigdersonBound`. The proof is a strong induction on the rank bound `r`.

* **Rank `0`.** The sign matrix of a function with a row and a column is nonzero, so one of the
  input types is empty and no communication is needed.
* **Rank `1`.** There are at most `2` distinct rows. Alice sends the class of her row (one bit)
  and Bob announces the answer (the public output bit): `2 ≤ D 1` bits.
* **Rank bound `k ≥ 2`: one phase.**
  1. *Compression* (`exists_compression_of_distinctRows`). Both players replace their inputs by
     fixed representatives of their row and column classes. These local maps cost nothing and preserve
     every value. Afterwards the inputs lie in `X₀ × Y₀` with `|X₀|, |Y₀| ≤ 2 ^ k`, so the area
     is at most `4 ^ k`.
  2. *Cuts* (`exists_cut`). In any rectangle `A × B` (inside the ambient types, so its rank is at
     most `k`), the rectangle exponent applied to the submatrix on the subtypes `A`, `B` gives a
     monochromatic `A₁ × B₁` with `|A||B| ≤ 2 ^ q(k) |A₁||B₁|`. By the slab inequality one of the
     slabs `A₁ × B`, `A × B₁` has rank at most `⌊(k + 1)/2⌋`. That slab is the *exit*, and its
     complement in `A × B` (delete the rows `A₁` or the columns `B₁`) is the *continuation*. The
     continuation's area `a'` satisfies `2 ^ q(k) a' + a ≤ 2 ^ q(k) a`.
  3. *The chain* (`hasProtocol_phase`). Iterating cuts from `X₀ × Y₀` gives nested continuation
     rectangles `S₀ ⊇ S₁ ⊇ ⋯`. After every block of `2 ^ q(k)` cuts the area at least halves
     (`two_pow_mul_le_of_step`), so after `N = 2 ^ q(k) (2k + 1)` cuts the integer area is below
     `1`, hence `0`, and `S N` is empty. The exit of an input is located by binary search
     (`hasProtocol_restrict_of_exits`, `Protocol/NestedRectangles.lean`) in
     `2 ⌈log₂ N⌉ ≤ 2 q(k) + 2 ⌈log₂(k + 1)⌉ + 2` bits (`clog_two_pow_mul_le`), and the players
     continue with a protocol for the exit, whose rank is at most `⌊(k+1)/2⌋ ≤ ⌊3k/4⌋`.

  A phase therefore costs `2 q(k) + 2 ⌈log₂(k + 1)⌉ + 2 + D ⌊3k/4⌋ ≤ D k`; the recurrence in
  `NisanWigdersonBound` allows `16` in place of the additive `2`.

The phase does not stop early when the continuation's rank drops to `⌊3k/4⌋`; it runs until the
continuation is empty. This simplifies the proof and does not affect the bound.

## Conventions

Rectangles inside the ambient types are pairs of `Finset`s; the submatrix on `A × B` is
`rectFun f A B`, a function on the subtypes. Areas are natural numbers `|A| * |B|`, so "area
below `1`" is "area `0`". No division or real logarithm occurs: bit counts use `Nat.clog 2`.

## Main results

* `nisanWigdersonBound_of`: the protocol theorem, from `SlabRankBound` and `DistinctRowsBound`;
* `hasProtocol_phase`: one phase, as a protocol on the restricted problem;
* `exists_cut`: one cut of a rectangle;
* `exists_compression_of_distinctRows`: the zero-communication compression of repeated rows and
  columns;
* `hasProtocol_two_of_rank_le_one`: the rank-one base case.
-/

namespace CommunicationComplexity.SqrtRank

open Protocol

universe u v

variable {X : Type u} {Y : Type v}

/-! ### Submatrices on rectangles -/

/-- The restriction of `f` to the rectangle `A × B`, as a function on the subtypes. -/
def rectFun (f : X → Y → Bool) (A : Finset X) (B : Finset Y) : A → B → Bool :=
  fun x y => f x y

theorem rank_rectFun_le [Fintype Y] (f : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    (signMatrix (rectFun f A B)).rank ≤ (signMatrix f).rank :=
  rank_signMatrix_comap_le f Subtype.val Subtype.val

/-- **Local tests on the ambient types.** A protocol for the submatrix on `A × B` gives a protocol
of the same depth on the ambient types, correct on the inputs of `A × B`: each player maps an
input outside the rectangle to a fixed element of it. -/
theorem hasProtocol_restrict_of_rectFun (f : X → Y → Bool) (A : Finset X) (B : Finset Y) {c : ℕ}
    (h : HasProtocol (Problem.total (rectFun f A B)) c) :
    HasProtocol ((Problem.total f).restrict (↑A ×ˢ ↑B)) c := by
  classical
  by_cases hne : A.Nonempty ∧ B.Nonempty
  · obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := hne
    refine h.of_reduction
      { mapA := fun x => if hx : x ∈ A then ⟨x, hx⟩ else ⟨a₀, ha₀⟩
        mapB := fun y => if hy : y ∈ B then ⟨y, hy⟩ else ⟨b₀, hb₀⟩
        valid := fun _ _ _ => Set.mem_univ _
        value_eq := ?_ }
    rintro x y ⟨-, hx, hy⟩
    rw [Finset.mem_coe] at hx hy
    simp only [Problem.restrict_value, Problem.total_value, rectFun, dite_eq_left hx,
      dite_eq_left hy]
  · refine ⟨Protocol.output false, Nat.zero_le _, ?_⟩
    rintro x y ⟨-, hx, hy⟩
    exact absurd ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ hne

/-! ### Compression of repeated rows and columns -/

/-- **Compression** (plan §7, "Repeated rows and columns"). If the sign matrix of `f` has rank at
most `k`, there are local maps `rx`, `ry` into sets `X₀`, `Y₀` of at most `2 ^ k` elements each
that preserve every value of `f`. They send each input to a fixed representative of its row
(column) class. -/
theorem exists_compression_of_distinctRows [Fintype X] [Fintype Y] (hrows : DistinctRowsBound X Y)
    (hcols : ∀ X₀ : Finset X, DistinctRowsBound Y X₀) (f : X → Y → Bool) {k : ℕ}
    (hf : (signMatrix f).rank ≤ k) :
    ∃ (X₀ : Finset X) (Y₀ : Finset Y) (rx : X → X) (ry : Y → Y),
      X₀.card ≤ 2 ^ k ∧ Y₀.card ≤ 2 ^ k ∧
        ∀ x y, rx x ∈ X₀ ∧ ry y ∈ Y₀ ∧ f (rx x) (ry y) = f x y := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨∅, ∅, id, id, by simp, by simp, fun x => isEmptyElim x⟩
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨∅, ∅, id, id, by simp, by simp, fun _ y => isEmptyElim y⟩
  -- Rows: representatives of the row classes.
  let rx : X → X := fun x => Function.invFun f (f x)
  have hrx : ∀ x, f (rx x) = f x := fun x => Function.invFun_eq ⟨x, rfl⟩
  let X₀ : Finset X := Finset.univ.image rx
  have hX₀ : X₀.card ≤ 2 ^ k := by
    have h₁ : X₀ = (Finset.univ.image f).image (Function.invFun f) := by
      rw [Finset.image_image]; rfl
    have h₂ : (Finset.univ.image f).card = (Set.range f).ncard := by
      rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    calc X₀.card ≤ (Finset.univ.image f).card := by rw [h₁]; exact Finset.card_image_le
      _ ≤ 2 ^ (signMatrix f).rank := h₂ ▸ hrows f
      _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hf
  -- Columns of the row-compressed matrix.
  let g : Y → X₀ → Bool := fun y x => f x y
  have hg : (signMatrix g).rank ≤ k := by
    have h₁ : (signMatrix g).rank = (signMatrix fun (x : X₀) (y : Y) => f x y).rank :=
      rank_signMatrix_swap (fun (x : X₀) (y : Y) => f x y)
    rw [h₁]
    exact (rank_signMatrix_comap_le f Subtype.val id).trans hf
  let ry : Y → Y := fun y => Function.invFun g (g y)
  have hry : ∀ y, g (ry y) = g y := fun y => Function.invFun_eq ⟨y, rfl⟩
  let Y₀ : Finset Y := Finset.univ.image ry
  have hY₀ : Y₀.card ≤ 2 ^ k := by
    have h₁ : Y₀ = (Finset.univ.image g).image (Function.invFun g) := by
      rw [Finset.image_image]; rfl
    have h₂ : (Finset.univ.image g).card = (Set.range g).ncard := by
      rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    calc Y₀.card ≤ (Finset.univ.image g).card := by rw [h₁]; exact Finset.card_image_le
      _ ≤ 2 ^ (signMatrix g).rank := h₂ ▸ hcols X₀ g
      _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hg
  refine ⟨X₀, Y₀, rx, ry, hX₀, hY₀, fun x y => ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x),
    Finset.mem_image_of_mem _ (Finset.mem_univ y), ?_⟩⟩
  have hx₀ : rx x ∈ X₀ := Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have h₁ : f (rx x) (ry y) = f (rx x) y := congrFun (hry y) ⟨rx x, hx₀⟩
  rw [h₁, hrx x]

/-- Compression is a local reduction: a protocol that is correct on `X₀ × Y₀` solves `f`. -/
theorem hasProtocol_of_compression (f : X → Y → Bool) {X₀ : Finset X} {Y₀ : Finset Y}
    {rx : X → X} {ry : Y → Y} (h : ∀ x y, rx x ∈ X₀ ∧ ry y ∈ Y₀ ∧ f (rx x) (ry y) = f x y)
    {c : ℕ} (hp : HasProtocol ((Problem.total f).restrict (↑X₀ ×ˢ ↑Y₀)) c) :
    HasProtocol (Problem.total f) c :=
  hp.of_reduction
    { mapA := rx
      mapB := ry
      valid := fun x y _ => Set.mem_inter (Set.mem_univ _) (Set.mk_mem_prod (h x y).1 (h x y).2.1)
      value_eq := fun x y _ => (h x y).2.2 }

/-! ### One cut -/

/-- The rectangle exponent, applied to the submatrix on `A × B`, gives a large monochromatic
rectangle inside `A × B`, expressed in the ambient types. -/
theorem exists_monoRect_sub {q : ℕ → ℕ} (hq : IsMonoRectExponent.{u, v} q) {k : ℕ} (hk : 1 ≤ k)
    (f : X → Y → Bool) (A : Finset X) (B : Finset Y)
    (hr : (signMatrix (rectFun f A B)).rank ≤ k) :
    ∃ (A₁ : Finset X) (B₁ : Finset Y) (c : Bool), A₁ ⊆ A ∧ B₁ ⊆ B ∧
      IsMonoRect (Problem.total f) c ↑A₁ ↑B₁ ∧ A.card * B.card ≤ 2 ^ q k * (A₁.card * B₁.card) := by
  classical
  obtain ⟨A₁, B₁, c, hmono, hcard⟩ := hq A B (rectFun f A B) k hk hr
  let A₁' : Finset A := Finset.univ.filter (· ∈ A₁)
  let B₁' : Finset B := Finset.univ.filter (· ∈ B₁)
  have hA₁' : (↑A₁' : Set A) = A₁ := by simp [A₁']
  have hB₁' : (↑B₁' : Set B) = B₁ := by simp [B₁']
  refine ⟨A₁'.map (Function.Embedding.subtype _), B₁'.map (Function.Embedding.subtype _), c,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
    exact a.2
  · intro y hy
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hy
    exact b.2
  · intro x hx y hy _
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hy)
    have ha' : a ∈ A₁ := by rw [← hA₁']; exact ha
    have hb' : b ∈ B₁ := by rw [← hB₁']; exact hb
    exact hmono a ha' b hb' (Set.mem_univ _)
  · rw [Finset.card_map, Finset.card_map, ← Set.ncard_coe_finset A₁', ← Set.ncard_coe_finset B₁',
      hA₁', hB₁']
    simpa only [Fintype.card_coe] using hcard

/-- **The slab inequality on a sub-rectangle.** If `A₁ × B₁ ⊆ A × B` is monochromatic, the slabs
`A₁ × B` and `A × B₁` of the submatrix on `A × B` have ranks summing to at most its rank plus
one. This is `SlabRankBound` for the submatrix on the subtypes `A`, `B`. -/
theorem rank_slab_add_le (f : X → Y → Bool) {A A₁ : Finset X} {B B₁ : Finset Y}
    (hslab : SlabRankBound A B) (hA₁ : A₁ ⊆ A) (hB₁ : B₁ ⊆ B) {c : Bool}
    (hmono : IsMonoRect (Problem.total f) c ↑A₁ ↑B₁) :
    (signMatrix (rectFun f A₁ B)).rank + (signMatrix (rectFun f A B₁)).rank ≤
      (signMatrix (rectFun f A B)).rank + 1 := by
  classical
  have hm : IsMonoRect (Problem.total (rectFun f A B)) c ↑(A₁.subtype (· ∈ A))
      ↑(B₁.subtype (· ∈ B)) := fun x hx y hy _ =>
    hmono x.1 (Finset.mem_subtype.1 hx) y.1 (Finset.mem_subtype.1 hy) (Set.mem_univ _)
  have h := hslab (rectFun f A B) (A₁.subtype (· ∈ A)) (B₁.subtype (· ∈ B)) c hm
  have h₁ : (signMatrix (rectFun f A₁ B)).rank ≤
      (signMatrix fun (x : A₁.subtype (· ∈ A)) (y : B) => rectFun f A B x y).rank :=
    rank_signMatrix_comap_le (fun (x : A₁.subtype (· ∈ A)) (y : B) => rectFun f A B x y)
      (fun (x : A₁) => (⟨⟨x.1, hA₁ x.2⟩, Finset.mem_subtype.2 x.2⟩ : A₁.subtype (· ∈ A)))
      (id : B → B)
  have h₂ : (signMatrix (rectFun f A B₁)).rank ≤
      (signMatrix fun (x : A) (y : B₁.subtype (· ∈ B)) => rectFun f A B x y).rank :=
    rank_signMatrix_comap_le (fun (x : A) (y : B₁.subtype (· ∈ B)) => rectFun f A B x y)
      (id : A → A)
      (fun (y : B₁) => (⟨⟨y.1, hB₁ y.2⟩, Finset.mem_subtype.2 y.2⟩ : B₁.subtype (· ∈ B)))
  omega

/-- **One cut** (plan §7, "One phase as a chain of nested rectangles"). Let the sign matrix of
`f` have rank at most `k ≥ 1`, and let `A × B` be any rectangle. There is a continuation
`A' × B' ⊆ A × B`, obtained by deleting rows or columns, and an exit rectangle `EA × EB`
containing `A × B \ A' × B'` whose submatrix has rank at most `⌊(k + 1)/2⌋`. The areas satisfy
`2 ^ q(k) |A'||B'| + |A||B| ≤ 2 ^ q(k) |A||B|`, that is, the continuation loses at least a
`2 ^ (-q(k))` fraction of the area. -/
theorem exists_cut {q : ℕ → ℕ} (hq : IsMonoRectExponent.{u, v} q) {k : ℕ} (hk : 1 ≤ k)
    [Fintype Y] (f : X → Y → Bool) (hf : (signMatrix f).rank ≤ k) (A : Finset X) (B : Finset Y)
    (hslab : SlabRankBound A B) :
    ∃ (A' : Finset X) (B' : Finset Y) (EA : Finset X) (EB : Finset Y),
      A' ⊆ A ∧ B' ⊆ B ∧ (↑A ×ˢ ↑B : Set (X × Y)) \ (↑A' ×ˢ ↑B') ⊆ ↑EA ×ˢ ↑EB ∧
        (signMatrix (rectFun f EA EB)).rank ≤ (k + 1) / 2 ∧
        2 ^ q k * (A'.card * B'.card) + A.card * B.card ≤ 2 ^ q k * (A.card * B.card) := by
  classical
  have hr : (signMatrix (rectFun f A B)).rank ≤ k := (rank_rectFun_le f A B).trans hf
  obtain ⟨A₁, B₁, c, hA₁, hB₁, hmono, hcard⟩ := exists_monoRect_sub hq hk f A B hr
  have hsl := rank_slab_add_le f hslab hA₁ hB₁ hmono
  have ha : A₁.card ≤ A.card := Finset.card_le_card hA₁
  have hb : B₁.card ≤ B.card := Finset.card_le_card hB₁
  by_cases h₁ : (signMatrix (rectFun f A₁ B)).rank ≤ (k + 1) / 2
  · -- Exit through the rows `A₁`; continue with the remaining rows.
    refine ⟨A \ A₁, B, A₁, B, Finset.sdiff_subset, subset_rfl, ?_, h₁, ?_⟩
    · rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hn⟩
      refine ⟨?_, hy⟩
      by_contra hx₁
      exact hn ⟨by simpa [Finset.mem_coe.1 hx] using hx₁, hy⟩
    · have e : A.card = (A \ A₁).card + A₁.card := (Finset.card_sdiff_add_card_eq_card hA₁).symm
      have h3 : 2 ^ q k * (A₁.card * B₁.card) ≤ 2 ^ q k * (A₁.card * B.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
      rw [e] at hcard ⊢
      nlinarith
  · -- Exit through the columns `B₁`; continue with the remaining columns.
    refine ⟨A, B \ B₁, A, B₁, subset_rfl, Finset.sdiff_subset, ?_, by omega, ?_⟩
    · rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hn⟩
      refine ⟨hx, ?_⟩
      by_contra hy₁
      exact hn ⟨hx, by simpa [Finset.mem_coe.1 hy] using hy₁⟩
    · have e : B.card = (B \ B₁).card + B₁.card := (Finset.card_sdiff_add_card_eq_card hB₁).symm
      have h3 : 2 ^ q k * (A₁.card * B₁.card) ≤ 2 ^ q k * (A.card * B₁.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)
      rw [e] at hcard ⊢
      nlinarith

/-! ### Length of the chain -/

/-- **Halving.** If a sequence of natural numbers loses at least a `1/M` fraction at each step,
`M a (t + 1) + a t ≤ M a t`, then it at least halves every `M` steps:
`2 ^ m a (M m) ≤ a 0`. -/
theorem two_pow_mul_le_of_step {a : ℕ → ℕ} {M : ℕ} (hM : 0 < M)
    (h : ∀ t, M * a (t + 1) + a t ≤ M * a t) (m : ℕ) : 2 ^ m * a (M * m) ≤ a 0 := by
  have hanti : ∀ t, a (t + 1) ≤ a t := fun t =>
    Nat.le_of_mul_le_mul_left (by have := h t; omega) hM
  have hblock : ∀ t j, j ≤ M → M * a (t + j) + j * a (t + j) ≤ M * a t := by
    intro t j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := h (t + j)
      have h4 : j * a (t + j + 1) ≤ j * a (t + j) := Nat.mul_le_mul_left j (hanti (t + j))
      rw [← add_assoc]
      nlinarith [hanti (t + j)]
  have hhalf : ∀ t, 2 * a (t + M) ≤ a t := fun t => by
    have h1 := hblock t M le_rfl
    have h2 : M * (2 * a (t + M)) ≤ M * a t := by linarith
    exact Nat.le_of_mul_le_mul_left h2 hM
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := hhalf (M * m)
    calc 2 ^ (m + 1) * a (M * (m + 1)) = 2 ^ m * (2 * a (M * m + M)) := by ring_nf
      _ ≤ 2 ^ m * a (M * m) := Nat.mul_le_mul_left _ h1
      _ ≤ a 0 := ih

/-- The binary-search cost of a chain of `2 ^ q (2k + 1)` exits. -/
theorem clog_two_pow_mul_le (q k : ℕ) :
    Nat.clog 2 (2 ^ q * (2 * k + 1)) ≤ q + Nat.clog 2 (k + 1) + 1 := by
  apply Nat.clog_le_of_le_pow
  have h := Nat.le_pow_clog Nat.one_lt_two (k + 1)
  rw [pow_add, pow_add, pow_one, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-! ### One phase -/

/-- **One phase** (plan §7). Let the sign matrix of `f` have rank at most `k ≥ 1`, and let
`X₀ × Y₀` have area at most `4 ^ k`. Suppose every submatrix of rank at most `⌊(k + 1)/2⌋` has a
protocol of depth `d`. Then the inputs of `X₀ × Y₀` can be solved at depth
`2 q(k) + 2 ⌈log₂(k + 1)⌉ + 2 + d`.

The continuation rectangles of repeated cuts (`exists_cut`) form a nested chain starting at
`X₀ × Y₀` that is empty after `N = 2 ^ q(k) (2k + 1)` cuts. The exit is located by
`hasProtocol_restrict_of_exits` and solved by the protocol of its submatrix. -/
theorem hasProtocol_phase [Fintype Y] {q : ℕ → ℕ} (hq : IsMonoRectExponent.{u, v} q)
    (hslab : ∀ (A : Finset X) (B : Finset Y), SlabRankBound A B) {k d : ℕ} (hk : 1 ≤ k)
    (f : X → Y → Bool) (hf : (signMatrix f).rank ≤ k) (X₀ : Finset X) (Y₀ : Finset Y)
    (harea : X₀.card * Y₀.card ≤ 4 ^ k)
    (hsub : ∀ (A : Finset X) (B : Finset Y), (signMatrix (rectFun f A B)).rank ≤ (k + 1) / 2 →
      HasProtocol (Problem.total (rectFun f A B)) d) :
    HasProtocol ((Problem.total f).restrict (↑X₀ ×ˢ ↑Y₀))
      (2 * q k + 2 * Nat.clog 2 (k + 1) + 2 + d) := by
  classical
  have hcut : ∀ S : Finset X × Finset Y, ∃ T : (Finset X × Finset Y) × (Finset X × Finset Y),
      T.1.1 ⊆ S.1 ∧ T.1.2 ⊆ S.2 ∧
        (↑S.1 ×ˢ ↑S.2 : Set (X × Y)) \ (↑T.1.1 ×ˢ ↑T.1.2) ⊆ ↑T.2.1 ×ˢ ↑T.2.2 ∧
        (signMatrix (rectFun f T.2.1 T.2.2)).rank ≤ (k + 1) / 2 ∧
        2 ^ q k * (T.1.1.card * T.1.2.card) + S.1.card * S.2.card ≤
          2 ^ q k * (S.1.card * S.2.card) := by
    rintro ⟨A, B⟩
    obtain ⟨A', B', EA, EB, h⟩ := exists_cut hq hk f hf A B (hslab A B)
    exact ⟨((A', B'), (EA, EB)), h⟩
  choose step hstep using hcut
  -- The continuation rectangles.
  let chain : ℕ → Finset X × Finset Y := fun t => (fun S => (step S).1)^[t] (X₀, Y₀)
  have hsucc : ∀ t, chain (t + 1) = (step (chain t)).1 := fun t =>
    Function.iterate_succ_apply' _ t _
  let a : ℕ → ℕ := fun t => (chain t).1.card * (chain t).2.card
  have ha : ∀ t, 2 ^ q k * a (t + 1) + a t ≤ 2 ^ q k * a t := by
    intro t
    simp only [a, hsucc]
    exact (hstep (chain t)).2.2.2.2
  -- After `N` cuts the area is `0`.
  have hN : a (2 ^ q k * (2 * k + 1)) = 0 := by
    have h1 := two_pow_mul_le_of_step (Nat.two_pow_pos (q k)) ha (2 * k + 1)
    have h2 : a 0 ≤ 4 ^ k := harea
    have h3 : (4 : ℕ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
    have h4 : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [pow_succ]; ring
    by_contra hne
    have h5 : 2 ^ (2 * k + 1) ≤ 2 ^ (2 * k + 1) * a (2 ^ q k * (2 * k + 1)) :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
    have h6 : 0 < 2 ^ (2 * k) := Nat.two_pow_pos _
    omega
  have hempty : (↑(chain (2 ^ q k * (2 * k + 1))).1 : Set X) ×ˢ
      (↑(chain (2 ^ q k * (2 * k + 1))).2 : Set Y) = ∅ := by
    rcases Nat.mul_eq_zero.1 hN with h | h
    · rw [Finset.card_eq_zero.1 h, Finset.coe_empty, Set.empty_prod]
    · rw [Finset.card_eq_zero.1 h, Finset.coe_empty, Set.prod_empty]
  have hprot := hasProtocol_restrict_of_exits (Problem.total f) (fun t => ↑(chain t).1)
    (fun t => ↑(chain t).2) (d := d) hempty fun t _ => by
      obtain ⟨-, -, hdiff, hrank, -⟩ := hstep (chain t)
      rw [hsucc]
      exact (hasProtocol_restrict_of_rectFun f _ _ (hsub _ _ hrank)).restrict_mono hdiff
  refine hprot.mono ?_
  have := clog_two_pow_mul_le (q k) k
  omega

/-! ### Base cases -/

/-- **Rank zero.** A function whose sign matrix has rank `0` has an empty input type, so it needs
no communication. -/
theorem hasProtocol_zero_of_rank_eq_zero [Fintype X] [Fintype Y] (f : X → Y → Bool)
    (hf : (signMatrix f).rank = 0) : HasProtocol (Problem.total f) 0 := by
  refine ⟨Protocol.output false, le_rfl, fun x y _ => ?_⟩
  rcases (rank_signMatrix_eq_zero_iff f).1 hf with h | h
  · exact isEmptyElim x
  · exact isEmptyElim y

/-- **Rank one.** If the sign matrix has rank at most `1`, there are at most `2` distinct rows.
Alice sends the class of her row and Bob announces the answer: `2` bits, including the public
output bit. -/
theorem hasProtocol_two_of_rank_le_one [Fintype X] [Fintype Y] (hrows : DistinctRowsBound X Y)
    (f : X → Y → Bool) (hf : (signMatrix f).rank ≤ 1) : HasProtocol (Problem.total f) 2 := by
  classical
  have hcard : Fintype.card (Set.range f) ≤ Fintype.card (Fin 1 → Bool) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    simpa using (hrows f).trans (Nat.pow_le_pow_right two_pos hf)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact hasProtocol_of_factor (Problem.total f) (fun x => ⟨f x, x, rfl⟩) e
    fun x x' y h _ _ => congrFun (congrArg Subtype.val h) y

/-! ### The protocol theorem -/

/-- **The rank-sensitive Nisan–Wigderson protocol** (plan §7), assuming the slab-rank inequality
and the distinct-row bound for all finite types, which Stage 3 proves. The row bound is used for
rows (`hrows`) and, after transposition, for columns (`hcols`, with the universes exchanged).

Strong induction on the rank bound `r`: rank `0` costs nothing, rank `1` costs `2 ≤ D 1`, and
for `r ≥ 2` a phase (`hasProtocol_phase`) after compression
(`exists_compression_of_distinctRows`) costs `2 q(r) + 2 ⌈log₂(r + 1)⌉ + 2 + D ⌊3r/4⌋ ≤ D r`. -/
theorem nisanWigdersonBound_of
    (hslab : ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y], SlabRankBound X Y)
    (hrows : ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y], DistinctRowsBound X Y)
    (hcols : ∀ (Y : Type v) (X : Type u) [Fintype Y] [Fintype X], DistinctRowsBound Y X) :
    NisanWigdersonBound.{u, v} := by
  intro q D hq hD1 hrec X Y _ _ f r hr
  induction r using Nat.strong_induction_on generalizing X Y f with
  | _ r ih =>
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · interval_cases r
    · exact (hasProtocol_zero_of_rank_eq_zero f (by omega)).mono (Nat.zero_le _)
    · exact (hasProtocol_two_of_rank_le_one (hrows X Y) f hr).mono hD1
  · obtain ⟨X₀, Y₀, rx, ry, hX₀, hY₀, hred⟩ :=
      exists_compression_of_distinctRows (hrows X Y) (fun X₀ => hcols Y X₀) f hr
    have harea : X₀.card * Y₀.card ≤ 4 ^ r :=
      calc X₀.card * Y₀.card ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul hX₀ hY₀
        _ = 4 ^ r := by rw [← mul_pow]; norm_num
    have hph := hasProtocol_phase hq (fun A B => hslab A B) (d := D (3 * r / 4)) (by omega) f hr
      X₀ Y₀ harea fun A B hAB =>
        ih (3 * r / 4) (by omega) A B (rectFun f A B) (hAB.trans (by omega))
    refine (hasProtocol_of_compression f hred hph).mono ?_
    have := hrec r hr2
    omega

end CommunicationComplexity.SqrtRank
