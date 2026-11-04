import CommunicationComplexity.Randomized.Basic

/-!
# The discrepancy lower bound

Fix an input distribution `ν` on finite `X × Y`. Encode Booleans as signs (`sgn true = 1`,
`sgn false = -1`). The bias of `P` on a rectangle `A × B` is `∑_{x ∈ A, y ∈ B} ν(x, y) sgn(P x y)`.
`DiscBound P ν γ` says every rectangle has bias at most `γ` in absolute value.

* `abs_corr_le`: a protocol of depth `d` has `ν`-correlation with `P` at most `2 ^ d · γ` on every
  rectangle. By induction on the tree: Alice's message splits `A`, Bob's splits `B`, and a leaf
  is one rectangle.
* `HasDistributionalProtocol.one_sub_two_mul_le`: if a depth-`c` protocol has `ν`-error `≤ ε`,
  then `1 - 2ε ≤ 2 ^ c · γ`. Its correlation on the whole input space is `1 - 2·(ν-error)`.
* `HasPublicCoinProtocol.one_sub_two_mul_le`: the same for public-coin protocols with worst-case
  error `ε`, by coin fixing, for every `ν` supported on valid inputs.
-/

namespace CommunicationComplexity

open Protocol

/-- Booleans as signs: `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

theorem sgn_mul_sgn (o v : Bool) : sgn o * sgn v = 1 - 2 * (if o = v then 0 else 1) := by
  cases o <;> cases v <;> norm_num [sgn]

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The signed `ν`-weight of `P` on the rectangle `A × B`. -/
noncomputable def rectBias (P : Problem X Y) (ν : FinDist (X × Y)) (A : Finset X)
    (B : Finset Y) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, ν.prob (x, y) * sgn (P.value x y)

/-- Every rectangle has bias at most `γ` in absolute value under `ν`. -/
def DiscBound (P : Problem X Y) (ν : FinDist (X × Y)) (γ : ℝ) : Prop :=
  ∀ A B, |rectBias P ν A B| ≤ γ

/-- The `ν`-correlation of the protocol `π` with `P` on `A × B`. -/
noncomputable def corr (P : Problem X Y) (ν : FinDist (X × Y)) (π : Protocol X Y Bool)
    (A : Finset X) (B : Finset Y) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, ν.prob (x, y) * (sgn (π.run x y) * sgn (P.value x y))

variable {P : Problem X Y} {ν : FinDist (X × Y)} {γ : ℝ}

theorem DiscBound.nonneg (hγ : DiscBound P ν γ) : 0 ≤ γ := by
  have := hγ ∅ ∅
  simp only [rectBias, Finset.sum_empty, abs_zero] at this
  exact this

/-- **Correlation on a rectangle.** A protocol of depth `d` has correlation at most `2 ^ d · γ`
with `P` on every rectangle. -/
theorem abs_corr_le (hγ : DiscBound P ν γ) (π : Protocol X Y Bool) (A : Finset X)
    (B : Finset Y) : |corr P ν π A B| ≤ 2 ^ π.depth * γ := by
  have hγ0 := hγ.nonneg
  induction π generalizing A B with
  | output o =>
    have : corr P ν (output o) A B = sgn o * rectBias P ν A B := by
      simp only [corr, rectBias, run, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [this, abs_mul, abs_sgn, one_mul, depth, pow_zero, one_mul]
    exact hγ A B
  | alice f next ih =>
    have hsplit : corr P ν (alice f next) A B =
        corr P ν (next false) (A.filter fun x => f x = false) B +
          corr P ν (next true) (A.filter fun x => ¬ f x = false) B := by
      unfold corr
      rw [← Finset.sum_filter_add_sum_filter_not A (fun x => f x = false)]
      congr 1
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp only [run, (Finset.mem_filter.1 hx).2]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have : f x = true := by simpa using (Finset.mem_filter.1 hx).2
        simp only [run, this]
    rw [hsplit, depth]
    have h0 := ih false (A.filter fun x => f x = false) B
    have h1 := ih true (A.filter fun x => ¬ f x = false) B
    have hm0 : (2 : ℝ) ^ (next false).depth ≤ 2 ^ max (next false).depth (next true).depth :=
      pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
    have hm1 : (2 : ℝ) ^ (next true).depth ≤ 2 ^ max (next false).depth (next true).depth :=
      pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    rw [pow_succ]
    calc |corr P ν (next false) _ B + corr P ν (next true) _ B|
        ≤ |corr P ν (next false) _ B| + |corr P ν (next true) _ B| := abs_add_le _ _
      _ ≤ 2 ^ (next false).depth * γ + 2 ^ (next true).depth * γ := add_le_add h0 h1
      _ ≤ 2 ^ max (next false).depth (next true).depth * 2 * γ := by nlinarith
  | bob g next ih =>
    have hsplit : corr P ν (bob g next) A B =
        corr P ν (next false) A (B.filter fun y => g y = false) +
          corr P ν (next true) A (B.filter fun y => ¬ g y = false) := by
      unfold corr
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter_add_sum_filter_not B (fun y => g y = false)]
      congr 1
      · refine Finset.sum_congr rfl fun y hy => ?_
        simp only [run, (Finset.mem_filter.1 hy).2]
      · refine Finset.sum_congr rfl fun y hy => ?_
        have : g y = true := by simpa using (Finset.mem_filter.1 hy).2
        simp only [run, this]
    rw [hsplit, depth]
    have h0 := ih false A (B.filter fun y => g y = false)
    have h1 := ih true A (B.filter fun y => ¬ g y = false)
    have hm0 : (2 : ℝ) ^ (next false).depth ≤ 2 ^ max (next false).depth (next true).depth :=
      pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
    have hm1 : (2 : ℝ) ^ (next true).depth ≤ 2 ^ max (next false).depth (next true).depth :=
      pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    rw [pow_succ]
    calc |corr P ν (next false) A _ + corr P ν (next true) A _|
        ≤ |corr P ν (next false) A _| + |corr P ν (next true) A _| := abs_add_le _ _
      _ ≤ 2 ^ (next false).depth * γ + 2 ^ (next true).depth * γ := add_le_add h0 h1
      _ ≤ 2 ^ max (next false).depth (next true).depth * 2 * γ := by nlinarith

/-- On the whole input space, correlation is `1 - 2·(ν-error)`. -/
theorem corr_univ (π : Protocol X Y Bool) :
    corr P ν π Finset.univ Finset.univ = 1 - 2 * distErr P ν π := by
  have h1 : ∑ x, ∑ y, ν.prob (x, y) = 1 := by
    rw [← Fintype.sum_prod_type (fun p => ν.prob p)]
    exact ν.sum_eq_one
  have hpt : ∀ x y, ν.prob (x, y) * (sgn (π.run x y) * sgn (P.value x y)) =
      ν.prob (x, y) - 2 * (ν.prob (x, y) * wrong P (π.run x y) x y) := by
    intro x y
    rw [sgn_mul_sgn]
    unfold wrong
    ring
  unfold corr distErr
  rw [Fintype.sum_prod_type (fun p => ν.prob p * wrong P (π.run p.1 p.2) p.1 p.2)]
  simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]

/-- **Discrepancy bound, distributional form.** A depth-`c` protocol with `ν`-error `≤ ε` gives
`1 - 2ε ≤ 2 ^ c · γ` when every rectangle has `ν`-bias at most `γ`. -/
theorem HasDistributionalProtocol.one_sub_two_mul_le {ε : ℝ} {c : ℕ}
    (h : HasDistributionalProtocol P ν ε c) (hγ : DiscBound P ν γ) : 1 - 2 * ε ≤ 2 ^ c * γ := by
  obtain ⟨-, π, hd, herr⟩ := h
  calc 1 - 2 * ε ≤ 1 - 2 * distErr P ν π := by linarith
    _ = corr P ν π Finset.univ Finset.univ := (corr_univ π).symm
    _ ≤ |corr P ν π Finset.univ Finset.univ| := le_abs_self _
    _ ≤ 2 ^ π.depth * γ := abs_corr_le hγ π _ _
    _ ≤ 2 ^ c * γ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) hγ.nonneg

/-- **Discrepancy bound for public coins.** A public-coin protocol of cost `c` and worst-case
error `ε` gives `1 - 2ε ≤ 2 ^ c · γ` for every `ν` supported on valid inputs whose rectangles
all have bias at most `γ`. -/
theorem HasPublicCoinProtocol.one_sub_two_mul_le {ε : ℝ} {c : ℕ}
    (h : HasPublicCoinProtocol P ε c) (hν : ∀ p, ν.prob p ≠ 0 → p ∈ P.domain)
    (hγ : DiscBound P ν γ) : 1 - 2 * ε ≤ 2 ^ c * γ :=
  (h.hasDistributional ν hν).one_sub_two_mul_le hγ

end CommunicationComplexity
