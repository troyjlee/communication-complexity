import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Gram expansion

Analytic milestone 4 of `docs/plans/CUBE_ROOT_RANK_PLAN.md`: the lemma "Expansion by number of
branchings" of Song–Zhang (`gramExpansion`). For real numbers `P, k ≥ 1` and real positive
semidefinite matrices `N 0, …, N l` with `N i ≤ P · N 0` and
`N (i+1) ≤ N 0 + k (N i)^{∘2} + k² (N i)^{∘3}`, and an integer `h` with `8^h ≥ P^{2l+1}`, it gives
`N l ≤ exp_ent(2t · N 0)` with `t = 64 k (2h + 1)`.
Here `∘` is the entrywise product, `exp_ent` the entrywise exponential, and `≤` the positive
semidefinite order. `N 0` may be singular.

## The proof

The paper expands `N l` into a sum over ordered trees and counts the trees. This file keeps the
paper's depth-first expansion, uses a cutoff of the same kind, and replaces the count by a
weight. The cutoff is not literally the paper's, which stops after `h` branchings: here a budget
is charged one unit at a binary branching and two units at a ternary one (truncated at zero),
and a factor of positive level reached with budget zero is cut (a factor `N 0` is always a
complete term of degree one). In some expansions this cuts earlier than the
paper does. Only the three bounds listed under `exists_gen_level` below are used.

* A *combination* (`Gen`) is a sum of complete terms `c E^{∘m}` and cut terms `c P^j E^{∘m}`,
  where `E = N 0`. Its weight is `∑ c ρ^m` with `ρ = 1/(8k)`.
* `Gen.seq` multiplies a combination for one factor by a second factor: next to a complete term
  of degree `j` the second factor is expanded with a budget that depends on `j`, and next to a
  cut term it is replaced by a power of `P · N 0`. This is the left-to-right expansion that
  completes each descendant before the next sibling. The weight of the result is at most the
  product of the two weight bounds.
* `exists_gen_level`: every `N i` is below a combination of weight at most `2ρ`, for every
  budget `d`. All its terms have degree at most `2d + 1`, its cut terms have degree at least
  `d + 1`, and `P` occurs with exponent at most `2i + 1` (the paper's bound on the number of
  unfinished factors). The weight bound is `ρ + k (2ρ)² + k² (2ρ)³ ≤ 2ρ`.
* `Gen.le_smul_expEnt`: a term of weight `w` is `w/(2ρ)` times a term with coefficient
  `2ρ (8k)^m` (complete) or `2ρ (8k)^m P^j` (cut; the factor `P^j` is not part of the weight). For budget `d = h` each such coefficient is at most
  `(128 k)^m ≤ (2t)^m / m!`, using `P^j ≤ P^{2l+1} ≤ 8^h ≤ 8^m` on cut terms and `m ≤ 2h + 1`.
  One term of the entrywise exponential series is below the whole series
  (`smul_hpow_le_expEnt`), because every term is positive semidefinite and the cone is closed.
  So the combination is below `(W/(2ρ)) · exp_ent(2t · N 0) ≤ exp_ent(2t · N 0)`.

The weight replaces the paper's count `3^{2m-1} ≤ 16^m` of trees with `m` leaves: a combination
of weight at most `2ρ` has total coefficient at most `2ρ (8k)^m` in degree `m`, before the
factors `P^j` of its cut terms.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

variable {n : Type*}

/-- The entrywise (Hadamard) power `E^{∘m}`. -/
def hpow (E : Matrix n n ℝ) (m : ℕ) : Matrix n n ℝ :=
  E.map (· ^ m)

theorem hpow_apply (E : Matrix n n ℝ) (m : ℕ) (i j : n) : hpow E m i j = E i j ^ m := rfl

/-- The entrywise exponential `exp_ent(E)`. -/
noncomputable def expEnt (E : Matrix n n ℝ) : Matrix n n ℝ :=
  E.map Real.exp

theorem expEnt_apply (E : Matrix n n ℝ) (i j : n) : expEnt E i j = Real.exp (E i j) := rfl

theorem hpow_one (E : Matrix n n ℝ) : hpow E 1 = E := by
  ext i j
  simp [hpow_apply]

theorem hpow_add (E : Matrix n n ℝ) (a b : ℕ) : hpow E (a + b) = hpow E a ⊙ hpow E b := by
  ext i j
  simp [hpow_apply, pow_add]

/-! ### The Loewner order and entrywise products -/

theorem smul_le_smul_of_le {A B : Matrix n n ℝ} {c : ℝ} (hc : 0 ≤ c) (h : A ≤ B) :
    c • A ≤ c • B := by
  rw [Matrix.le_iff] at h ⊢
  rw [← smul_sub]
  exact h.smul hc

theorem smul_le_smul_of_nonneg {A : Matrix n n ℝ} {c c' : ℝ} (hc : c ≤ c') (hA : 0 ≤ A) :
    c • A ≤ c' • A := by
  rw [Matrix.le_iff, ← sub_smul]
  exact (Matrix.nonneg_iff_posSemidef.1 hA).smul (sub_nonneg.2 hc)

theorem smul_nonneg_of_nonneg {A : Matrix n n ℝ} {c : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) :
    0 ≤ c • A :=
  Matrix.nonneg_iff_posSemidef.2 ((Matrix.nonneg_iff_posSemidef.1 hA).smul hc)

theorem hadamard_nonneg {A B : Matrix n n ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ A ⊙ B :=
  Matrix.nonneg_iff_posSemidef.2
    ((Matrix.nonneg_iff_posSemidef.1 hA).hadamard (Matrix.nonneg_iff_posSemidef.1 hB))

/-- The entrywise product is monotone in its right factor when the left factor is positive
semidefinite. -/
theorem hadamard_le_hadamard_left {A B C : Matrix n n ℝ} (hC : 0 ≤ C) (h : A ≤ B) :
    C ⊙ A ≤ C ⊙ B := by
  rw [Matrix.le_iff] at h ⊢
  have : C ⊙ B - C ⊙ A = C ⊙ (B - A) := by
    ext i j
    simp [mul_sub]
  rw [this]
  exact (Matrix.nonneg_iff_posSemidef.1 hC).hadamard h

theorem hadamard_le_hadamard_right {A B C : Matrix n n ℝ} (hC : 0 ≤ C) (h : A ≤ B) :
    A ⊙ C ≤ B ⊙ C := by
  rw [hadamard_comm A, hadamard_comm B]
  exact hadamard_le_hadamard_left hC h

theorem hadamard_le_hadamard {A B C D : Matrix n n ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (h₁ : A ≤ B)
    (h₂ : C ≤ D) : A ⊙ C ≤ B ⊙ D :=
  (hadamard_le_hadamard_left hA h₂).trans (hadamard_le_hadamard_right hD h₁)

variable [Finite n]

theorem hpow_nonneg {E : Matrix n n ℝ} (hE : 0 ≤ E) (m : ℕ) : 0 ≤ hpow E m := by
  induction m with
  | zero =>
    have h := posSemidef_vecMulVec_self_star (fun _ : n => (1 : ℝ))
    have : hpow E 0 = vecMulVec (fun _ : n => (1 : ℝ)) (star fun _ : n => (1 : ℝ)) := by
      ext i j
      simp [hpow_apply, vecMulVec_apply]
    rw [this]
    exact Matrix.nonneg_iff_posSemidef.2 h
  | succ m ih =>
    rw [hpow_add, hpow_one]
    exact hadamard_nonneg ih hE

/-! ### One term of the exponential series -/

omit [Finite n] in
/-- The entrywise exponential series: `exp_ent(s E) = ∑ (s^m / m!) E^{∘m}`. -/
theorem hasSum_expEnt (E : Matrix n n ℝ) (s : ℝ) :
    HasSum (fun m : ℕ => (s ^ m / (m.factorial : ℝ)) • hpow E m) (expEnt (s • E)) := by
  refine (Pi.hasSum (f := fun (m : ℕ) (i : n) => ((s ^ m / (m.factorial : ℝ)) • hpow E m) i)).2
    fun i => Pi.hasSum.2 fun j => ?_
  have h := NormedSpace.expSeries_div_hasSum_exp (s * E i j)
  rw [← Real.exp_eq_exp_ℝ] at h
  convert h using 2 with m
  · simp [hpow_apply, mul_pow]
    ring
  · simp [expEnt_apply]

/-- **One term is below the exponential.** For positive semidefinite `E` and `s ≥ 0`, a multiple
`β E^{∘m}` with `β ≤ s^m / m!` is below `exp_ent(s E)`: all other terms of the series are
positive semidefinite. -/
theorem smul_hpow_le_expEnt {E : Matrix n n ℝ} (hE : 0 ≤ E) {s β : ℝ} (hs : 0 ≤ s) (m : ℕ)
    (hβ : β ≤ s ^ m / (m.factorial : ℝ)) : β • hpow E m ≤ expEnt (s • E) := by
  have hterm : ∀ j : ℕ, 0 ≤ (s ^ j / (j.factorial : ℝ)) • hpow E j := fun j =>
    smul_nonneg_of_nonneg (by positivity) (hpow_nonneg hE j)
  exact (smul_le_smul_of_nonneg hβ (hpow_nonneg hE m)).trans
    (le_hasSum (hasSum_expEnt E s) m fun j _ => hterm j)

theorem expEnt_smul_nonneg {E : Matrix n n ℝ} (hE : 0 ≤ E) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ expEnt (s • E) := by
  have h := smul_hpow_le_expEnt hE hs 0 (β := 0) (by positivity)
  simpa using h

/-! ### Weighted combinations of entrywise powers -/

/-- `Gen E P ρ lo U q W S`: the matrix `S` is a sum of terms of two kinds,

* *complete* terms `c E^{∘m}` with `1 ≤ m ≤ U`, and
* *cut* terms `c P^j E^{∘m}` with `lo ≤ m`, `1 ≤ m ≤ U` and `j ≤ q`,

with coefficients `c ≥ 0`, and `W` is the sum of the weights `c ρ^m` of its terms. The power of
`P` in a cut term is not part of the weight. -/
inductive Gen (E : Matrix n n ℝ) (P ρ : ℝ) (lo U q : ℕ) : ℝ → Matrix n n ℝ → Prop
  | zero : Gen E P ρ lo U q 0 0
  | complete (m : ℕ) (c : ℝ) (hm : 1 ≤ m) (hmU : m ≤ U) (hc : 0 ≤ c) :
      Gen E P ρ lo U q (c * ρ ^ m) (c • hpow E m)
  | cut (m j : ℕ) (c : ℝ) (hlo : lo ≤ m) (hm : 1 ≤ m) (hmU : m ≤ U) (hj : j ≤ q) (hc : 0 ≤ c) :
      Gen E P ρ lo U q (c * ρ ^ m) ((c * P ^ j) • hpow E m)
  | add {W₁ W₂ : ℝ} {S₁ S₂ : Matrix n n ℝ} :
      Gen E P ρ lo U q W₁ S₁ → Gen E P ρ lo U q W₂ S₂ → Gen E P ρ lo U q (W₁ + W₂) (S₁ + S₂)

namespace Gen

variable {E : Matrix n n ℝ} {P ρ : ℝ} {lo U q : ℕ} {W : ℝ} {S : Matrix n n ℝ}

omit [Finite n] in
theorem cast {W' : ℝ} {S' : Matrix n n ℝ} (h : Gen E P ρ lo U q W S) (hW : W = W')
    (hS : S = S') : Gen E P ρ lo U q W' S' := by
  subst hW hS
  exact h

omit [Finite n] in
/-- The constraints may be weakened. -/
theorem mono {lo' U' q' : ℕ} (h : Gen E P ρ lo U q W S) (hlo : lo' ≤ lo) (hU : U ≤ U')
    (hq : q ≤ q') : Gen E P ρ lo' U' q' W S := by
  induction h with
  | zero => exact .zero
  | complete m c hm hmU hc => exact .complete m c hm (hmU.trans hU) hc
  | cut m j c hlom hm hmU hj hc =>
    exact .cut m j c (hlo.trans hlom) hm (hmU.trans hU) (hj.trans hq) hc
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂

omit [Finite n] in
/-- Multiplying a combination by one complete term `c E^{∘j}`: degrees shift by `j` and the
weight is multiplied by `c ρ^j`. -/
theorem hmul_term (h : Gen E P ρ lo U q W S) (j : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Gen E P ρ (j + lo) (j + U) q (c * ρ ^ j * W) ((c • hpow E j) ⊙ S) := by
  induction h with
  | zero => exact Gen.zero.cast (by ring) (by simp)
  | complete m c₀ hm hmU hc₀ =>
    refine (Gen.complete (j + m) (c * c₀) (by omega) (by omega) (mul_nonneg hc hc₀)).cast
      (by ring) ?_
    rw [hpow_add, smul_hadamard, hadamard_smul, smul_smul]
  | cut m i c₀ hlom hm hmU hi hc₀ =>
    refine (Gen.cut (j + m) i (c * c₀) (by omega) (by omega) (by omega) hi
      (mul_nonneg hc hc₀)).cast (by ring) ?_
    rw [hpow_add, smul_hadamard, hadamard_smul, smul_smul, mul_assoc]
  | add _ _ ih₁ ih₂ => exact (ih₁.add ih₂).cast (by ring) (by rw [hadamard_add])

omit [Finite n] in
/-- A nonnegative multiple of a combination. -/
theorem smul (h : Gen E P ρ lo U q W S) {c : ℝ} (hc : 0 ≤ c) :
    Gen E P ρ lo U q (c * W) (c • S) := by
  induction h with
  | zero => exact Gen.zero.cast (by ring) (by simp)
  | complete m c₀ hm hmU hc₀ =>
    exact (Gen.complete m (c * c₀) hm hmU (mul_nonneg hc hc₀)).cast (by ring)
      (by rw [smul_smul])
  | cut m j c₀ hlom hm hmU hj hc₀ =>
    exact (Gen.cut m j (c * c₀) hlom hm hmU hj (mul_nonneg hc hc₀)).cast (by ring)
      (by rw [smul_smul, mul_assoc])
  | add _ _ ih₁ ih₂ => exact (ih₁.add ih₂).cast (by ring) (by rw [smul_add])

omit [Finite n] in
theorem weight_nonneg (h : Gen E P ρ lo U q W S) (hρ : 0 ≤ ρ) : 0 ≤ W := by
  induction h with
  | zero => exact le_rfl
  | complete m c hm hmU hc => positivity
  | cut m j c hlom hm hmU hj hc => positivity
  | add _ _ ih₁ ih₂ => exact add_nonneg ih₁ ih₂

/-- **Sequential product.** Let `S_F` be a combination, and let `G` be a matrix such that

* for every degree `j` of a complete term of `S_F`, `G` is below a combination `S_j` of weight
  at most `W_G`, whose constraints may depend on `j`, and
* `G ≤ P^g E^{∘g}` (the replacement used after a cut).

Then `S_F ∘ G` is below a combination of weight at most `W_F W_G`: a complete term of degree
`j` is multiplied by `S_j`, and a cut term by `P^g E^{∘g}`. -/
theorem seq {loF UF qF LO UU QQ g : ℕ} {WF WG : ℝ} {SF G : Matrix n n ℝ}
    (hE : 0 ≤ E) (hP : 0 ≤ P) (hρ : 0 ≤ ρ) (hF : Gen E P ρ loF UF qF WF SF)
    (hG : ∀ j, 1 ≤ j → j ≤ UF →
      ∃ W S, Gen E P ρ (LO - j) (UU - j) QQ W S ∧ W ≤ WG ∧ G ≤ S)
    (hrep : G ≤ (P ^ g) • hpow E g)
    (hlo : LO ≤ loF + g) (hU : UF + g ≤ UU) (hq : qF + g ≤ QQ) (hW : ρ ^ g ≤ WG) :
    ∃ W S, Gen E P ρ LO UU QQ W S ∧ W ≤ WF * WG ∧ SF ⊙ G ≤ S := by
  induction hF with
  | zero => exact ⟨0, 0, .zero, by simp, by simp⟩
  | complete m c hm hmU hc =>
    obtain ⟨W, S, hS, hWle, hGS⟩ := hG m hm hmU
    refine ⟨c * ρ ^ m * W, (c • hpow E m) ⊙ S,
      (hS.hmul_term m hc).mono (by omega) (by omega) le_rfl,
      mul_le_mul_of_nonneg_left hWle (by positivity),
      hadamard_le_hadamard_left (smul_nonneg_of_nonneg hc (hpow_nonneg hE m)) hGS⟩
  | cut m j c hlom hm hmU hj hc =>
    refine ⟨c * ρ ^ (m + g), (c * P ^ (j + g)) • hpow E (m + g),
      .cut (m + g) (j + g) c (by omega) (by omega) (by omega) (by omega) hc, ?_, ?_⟩
    · rw [pow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hW (by positivity)
    · have h := hadamard_le_hadamard_left
        (smul_nonneg_of_nonneg (mul_nonneg hc (pow_nonneg hP j)) (hpow_nonneg hE m)) hrep
      refine h.trans_eq ?_
      rw [hpow_add, smul_hadamard, hadamard_smul, smul_smul, pow_add]
      congr 1
      ring
  | add _ _ ih₁ ih₂ =>
    obtain ⟨W₁, S₁, h₁, hW₁, hS₁⟩ := ih₁
    obtain ⟨W₂, S₂, h₂, hW₂, hS₂⟩ := ih₂
    refine ⟨W₁ + W₂, S₁ + S₂, h₁.add h₂, by linarith, ?_⟩
    rw [add_hadamard]
    exact add_le_add hS₁ hS₂

/-- **Comparison with the exponential.** Let every complete term have coefficient bound
`τ (8k)^m ≤ s^m / m!`, written `hcomp`, and every cut term `τ (8k)^m P^j ≤ s^m / m!`, written
`hcut`, where `8 k ρ = 1`. Then a combination of weight `W` is below
`(W / τ) · exp_ent(s E)`. -/
theorem le_smul_expEnt {k τ s : ℝ} (hE : 0 ≤ E) (h : Gen E P ρ lo U q W S) (hτ : 0 < τ)
    (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (hkρ : 8 * k * ρ = 1)
    (hcomp : ∀ m, 1 ≤ m → m ≤ U → τ * (8 * k) ^ m ≤ s ^ m / (m.factorial : ℝ))
    (hcut : ∀ m j, lo ≤ m → m ≤ U → j ≤ q →
      τ * (8 * k) ^ m * P ^ j ≤ s ^ m / (m.factorial : ℝ)) :
    S ≤ (W / τ) • expEnt (s • E) := by
  have hone : ∀ m : ℕ, ρ ^ m * (8 * k) ^ m = 1 := fun m => by
    rw [← mul_pow, mul_comm, hkρ, one_pow]
  induction h with
  | zero => simp
  | complete m c hm hmU hc =>
    have h1 := smul_hpow_le_expEnt hE hs m (hcomp m hm hmU)
    have h2 := smul_le_smul_of_le (c := c * ρ ^ m / τ) (by positivity) h1
    refine le_of_eq_of_le ?_ h2
    rw [smul_smul]
    congr 1
    field_simp
    linear_combination (-c) * hone m
  | cut m j c hlom hm hmU hj hc =>
    have h1 := smul_hpow_le_expEnt hE hs m (hcut m j hlom hmU hj)
    have h2 := smul_le_smul_of_le (c := c * ρ ^ m / τ) (by positivity) h1
    refine le_of_eq_of_le ?_ h2
    rw [smul_smul]
    congr 1
    field_simp
    linear_combination (-c * P ^ j) * hone m
  | add _ _ ih₁ ih₂ =>
    rw [add_div, add_smul]
    exact add_le_add ih₁ ih₂

end Gen

/-! ### The expansion -/

section Expansion

variable {N : ℕ → Matrix n n ℝ} {l i : ℕ} {P k ρ : ℝ}

/-- **Two factors.** If `N i` has a bound with every budget `d`, then `N i ∘ N i` has a bound
with every budget `e`: expand the first factor with budget `e`; next to a complete term of
degree `j` expand the second factor with budget `e - (j - 1)`; next to a cut term replace it by
`P N 0`. -/
theorem exists_gen_pair (hE : 0 ≤ N 0) (hP : 1 ≤ P) (hρ : 0 ≤ ρ) (hNi : 0 ≤ N i)
    (hle : N i ≤ P • N 0)
    (H : ∀ d, ∃ W S, Gen (N 0) P ρ (d + 1) (2 * d + 1) (2 * i + 1) W S ∧ W ≤ 2 * ρ ∧ N i ≤ S)
    (e : ℕ) :
    ∃ W S, Gen (N 0) P ρ (e + 2) (2 * e + 2) (2 * i + 2) W S ∧ W ≤ (2 * ρ) ^ 2 ∧
      N i ⊙ N i ≤ S := by
  obtain ⟨WF, SF, hF, hWF, hNS⟩ := H e
  obtain ⟨W, S, hS, hW, hle'⟩ := hF.seq (g := 1) (LO := e + 2) (UU := 2 * e + 2)
    (QQ := 2 * i + 2) (WG := 2 * ρ) (G := N i) hE (by linarith) hρ
    (fun j hj hjU => by
      obtain ⟨W, S, h, hW, hle⟩ := H (e - (j - 1))
      exact ⟨W, S, h.mono (by omega) (by omega) (by omega), hW, hle⟩)
    (by simpa [hpow_one] using hle) (by omega) (by omega) (by omega)
    (by rw [pow_one]; linarith)
  refine ⟨W, S, hS, hW.trans ?_, (hadamard_le_hadamard_right hNi hNS).trans hle'⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_right hWF (by linarith)

/-- **Three factors**, in the same way: the first factor, then the remaining pair, which after
a cut is replaced by `P² (N 0)^{∘2}`. -/
theorem exists_gen_triple (hE : 0 ≤ N 0) (hP : 1 ≤ P) (hρ : 0 ≤ ρ) (hNi : 0 ≤ N i)
    (hle : N i ≤ P • N 0)
    (H : ∀ d, ∃ W S, Gen (N 0) P ρ (d + 1) (2 * d + 1) (2 * i + 1) W S ∧ W ≤ 2 * ρ ∧ N i ≤ S)
    (e : ℕ) :
    ∃ W S, Gen (N 0) P ρ (e + 3) (2 * e + 3) (2 * i + 3) W S ∧ W ≤ (2 * ρ) ^ 3 ∧
      N i ⊙ (N i ⊙ N i) ≤ S := by
  have hP0 : 0 ≤ P := by linarith
  obtain ⟨WF, SF, hF, hWF, hNS⟩ := H e
  have hrep : N i ⊙ N i ≤ (P ^ 2) • hpow (N 0) 2 := by
    have h := hadamard_le_hadamard hNi (smul_nonneg_of_nonneg hP0 hE) hle hle
    refine h.trans_eq ?_
    have h2 : hpow (N 0) 2 = N 0 ⊙ N 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, hpow_add, hpow_one]
    rw [h2, smul_hadamard, hadamard_smul, smul_smul, sq]
  obtain ⟨W, S, hS, hW, hle'⟩ := hF.seq (g := 2) (LO := e + 3) (UU := 2 * e + 3)
    (QQ := 2 * i + 3) (WG := (2 * ρ) ^ 2) (G := N i ⊙ N i) hE hP0 hρ
    (fun j hj hjU => by
      obtain ⟨W, S, h, hW, hle⟩ := exists_gen_pair hE hP hρ hNi hle H (e - (j - 1))
      exact ⟨W, S, h.mono (by omega) (by omega) (by omega), hW, hle⟩)
    hrep (by omega) (by omega) (by omega) (by nlinarith)
  refine ⟨W, S, hS, hW.trans ?_,
    (hadamard_le_hadamard_right (hadamard_nonneg hNi hNi) hNS).trans hle'⟩
  rw [pow_succ (2 * ρ) 2, mul_comm ((2 * ρ) ^ 2)]
  exact mul_le_mul_of_nonneg_right hWF (by positivity)

/-- **Every level, every budget.** With `8 k ρ = 1`, each `N i` is below a combination of
weight at most `2ρ` whose terms have degree at most `2d + 1`, whose cut terms have degree at
least `d + 1`, and in which `P` occurs with exponent at most `2i + 1`.

The budget `d` counts the leaves that may still be added. With budget `0` a factor of level
`i + 1` is cut, that is, replaced by `P N 0`. With budget `d + 1` the recurrence is applied; the
product of two factors gets budget `d` and the product of three gets budget `d - 1`. The weight
obeys `ρ + k (2ρ)² + k² (2ρ)³ = ρ (1 + 1/2 + 1/8) ≤ 2ρ`. -/
theorem exists_gen_level (hP : 1 ≤ P) (hk : 0 ≤ k) (hρ : 0 ≤ ρ) (hkρ : 8 * k * ρ = 1)
    (hpsd : ∀ i ≤ l, 0 ≤ N i) (hle : ∀ i ≤ l, N i ≤ P • N 0)
    (hrec : ∀ i < l, N (i + 1) ≤ N 0 + k • (N i ⊙ N i) + k ^ 2 • (N i ⊙ (N i ⊙ N i))) :
    ∀ i ≤ l, ∀ d, ∃ W S,
      Gen (N 0) P ρ (d + 1) (2 * d + 1) (2 * i + 1) W S ∧ W ≤ 2 * ρ ∧ N i ≤ S := by
  intro i
  induction i with
  | zero =>
    intro _ d
    exact ⟨ρ, N 0, (Gen.complete 1 1 le_rfl (by omega) zero_le_one).cast (by ring)
      (by rw [one_smul, hpow_one]), by linarith, le_rfl⟩
  | succ i ih =>
    intro hi d
    have H := ih (by omega)
    have hE := hpsd 0 (by omega)
    rcases d with _ | d
    · exact ⟨ρ, P • N 0, (Gen.cut 1 1 1 le_rfl le_rfl (by omega) (by omega) zero_le_one).cast
        (by ring) (by rw [one_mul, pow_one, hpow_one]), by linarith, hle _ hi⟩
    · obtain ⟨W₂, S₂, h₂, hW₂, hS₂⟩ :=
        exists_gen_pair hE hP hρ (hpsd i (by omega)) (hle i (by omega)) H d
      obtain ⟨W₃, S₃, h₃, hW₃, hS₃⟩ :=
        exists_gen_triple hE hP hρ (hpsd i (by omega)) (hle i (by omega)) H (d - 1)
      have h₁ : Gen (N 0) P ρ (d + 1 + 1) (2 * (d + 1) + 1) (2 * (i + 1) + 1) ρ (N 0) :=
        (Gen.complete 1 1 le_rfl (by omega) zero_le_one).cast (by ring)
          (by rw [one_smul, hpow_one])
      have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
      refine ⟨ρ + k * W₂ + k ^ 2 * W₃, N 0 + k • S₂ + k ^ 2 • S₃,
        (h₁.add ((h₂.mono (by omega) (by omega) (by omega)).smul hk)).add
          ((h₃.mono (by omega) (by omega) (by omega)).smul hk2), ?_, ?_⟩
      · have e₁ : k * (2 * ρ) ^ 2 = ρ / 2 := by linear_combination (ρ / 2) * hkρ
        have e₂ : k ^ 2 * (2 * ρ) ^ 3 = ρ / 8 := by
          linear_combination (ρ / 8) * (8 * k * ρ + 1) * hkρ
        have b₁ := mul_le_mul_of_nonneg_left hW₂ hk
        have b₂ := mul_le_mul_of_nonneg_left hW₃ hk2
        linarith
      · exact (hrec i (by omega)).trans (add_le_add (add_le_add le_rfl
          (smul_le_smul_of_le hk hS₂)) (smul_le_smul_of_le hk2 hS₃))

end Expansion

/-! ### The Gram expansion -/

/-- `(128 k)^m ≤ (128 k (2h + 1))^m / m!` for `m ≤ 2h + 1`, since `m! ≤ m^m`. -/
theorem pow_le_pow_div_factorial {k : ℝ} (hk : 0 ≤ k) {m h : ℕ} (hm : m ≤ 2 * h + 1) :
    (128 * k) ^ m ≤ (2 * (64 * k * (2 * h + 1))) ^ m / (m.factorial : ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : (m.factorial : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) ^ m := by
    have : m.factorial ≤ (2 * h + 1) ^ m :=
      (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left hm m)
    exact_mod_cast this
  calc (128 * k) ^ m * (m.factorial : ℝ)
      ≤ (128 * k) ^ m * ((2 * h + 1 : ℕ) : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 * (64 * k * (2 * h + 1))) ^ m := by
        rw [← mul_pow]
        push_cast
        ring

/-- **The Gram expansion** (Song–Zhang, "Expansion by number of branchings"). Let
`N 0, …, N l` be real positive semidefinite matrices of one finite size, and let `P, k ≥ 1`.
Suppose, in the positive semidefinite order and with `⊙` the entrywise product, that
`N i ≤ P · N 0` for every `i ≤ l` and
`N (i + 1) ≤ N 0 + k (N i)^{∘2} + k² (N i)^{∘3}` for every `i < l`. If `8^h ≥ P^{2l+1}` and
`t = 64 k (2h + 1)`, then `N l ≤ exp_ent(2t · N 0)`, the entrywise exponential.

Inequalities `A ≤ B` are stated as `(B - A).PosSemidef`. `N 0` may be singular. The paper's
hypothesis `h ≥ 1` is not needed. -/
theorem gramExpansion (N : ℕ → Matrix n n ℝ) (l h : ℕ) (P k : ℝ) (hP : 1 ≤ P) (hk : 1 ≤ k)
    (hpsd : ∀ i ≤ l, (N i).PosSemidef) (hle : ∀ i ≤ l, (P • N 0 - N i).PosSemidef)
    (hrec : ∀ i < l,
      (N 0 + k • (N i ⊙ N i) + k ^ 2 • (N i ⊙ N i ⊙ N i) - N (i + 1)).PosSemidef)
    (hh : P ^ (2 * l + 1) ≤ 8 ^ h) :
    (expEnt ((2 * (64 * k * (2 * h + 1))) • N 0) - N l).PosSemidef := by
  have hk0 : (0 : ℝ) < k := by linarith
  have hkρ : 8 * k * (1 / (8 * k)) = 1 := by field_simp
  have hρ : (0 : ℝ) ≤ 1 / (8 * k) := by positivity
  have hE : 0 ≤ N 0 := Matrix.nonneg_iff_posSemidef.2 (hpsd 0 (Nat.zero_le l))
  obtain ⟨W, S, hS, hW, hNS⟩ := exists_gen_level (ρ := 1 / (8 * k)) hP hk0.le hρ hkρ
    (fun i hi => Matrix.nonneg_iff_posSemidef.2 (hpsd i hi))
    (fun i hi => Matrix.le_iff.2 (hle i hi))
    (fun i hi => by
      have := hrec i hi
      rw [hadamard_assoc] at this
      exact Matrix.le_iff.2 this) l le_rfl h
  have hs : (0 : ℝ) ≤ 2 * (64 * k * (2 * h + 1)) := by positivity
  have hτ : (0 : ℝ) < 2 * (1 / (8 * k)) := by positivity
  have hτ1 : 2 * (1 / (8 * k)) ≤ (1 : ℝ) := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have h8 : ∀ m : ℕ, (0 : ℝ) ≤ (8 * k) ^ m := fun m => by positivity
  have hcomp : ∀ m, 1 ≤ m → m ≤ 2 * h + 1 → 2 * (1 / (8 * k)) * (8 * k) ^ m ≤
      (2 * (64 * k * (2 * h + 1))) ^ m / (m.factorial : ℝ) := by
    intro m _ hm
    refine le_trans ?_ (pow_le_pow_div_factorial hk0.le hm)
    calc 2 * (1 / (8 * k)) * (8 * k) ^ m ≤ 1 * (8 * k) ^ m :=
          mul_le_mul_of_nonneg_right hτ1 (h8 m)
      _ = (8 * k) ^ m := one_mul _
      _ ≤ (128 * k) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
  have hcut : ∀ m j, h + 1 ≤ m → m ≤ 2 * h + 1 → j ≤ 2 * l + 1 →
      2 * (1 / (8 * k)) * (8 * k) ^ m * P ^ j ≤
        (2 * (64 * k * (2 * h + 1))) ^ m / (m.factorial : ℝ) := by
    intro m j hhm hm hj
    refine le_trans ?_ (pow_le_pow_div_factorial hk0.le hm)
    have hPj : P ^ j ≤ (8 : ℝ) ^ m :=
      calc P ^ j ≤ P ^ (2 * l + 1) := pow_le_pow_right₀ hP hj
        _ ≤ 8 ^ h := hh
        _ ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : 2 * (1 / (8 * k)) * (8 * k) ^ m ≤ (8 * k) ^ m := by
      simpa using mul_le_mul_of_nonneg_right hτ1 (h8 m)
    calc 2 * (1 / (8 * k)) * (8 * k) ^ m * P ^ j ≤ (8 * k) ^ m * 8 ^ m :=
          mul_le_mul h1 hPj (by positivity) (h8 m)
      _ = (64 * k) ^ m := by rw [← mul_pow]; ring_nf
      _ ≤ (128 * k) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
  have hSZ := hS.le_smul_expEnt (k := k) hE hτ hs hρ hkρ hcomp hcut
  have hZ := expEnt_smul_nonneg hE hs
  have hW1 : W / (2 * (1 / (8 * k))) ≤ 1 := (div_le_one hτ).2 hW
  have hfinal : N l ≤ expEnt ((2 * (64 * k * (2 * h + 1))) • N 0) :=
    hNS.trans (hSZ.trans ((smul_le_smul_of_nonneg hW1 hZ).trans_eq (one_smul _ _)))
  exact Matrix.le_iff.1 hfinal

end CommunicationComplexity.CubeRootRank
