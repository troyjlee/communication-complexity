import CommunicationComplexity.Bounds.SqrtRankInterfaces
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Elementary amplification of discrepancy (bound (3))

This module proves bound (3) of `LOVETT_RANK_PLAN.md` (§4), the pinned statement
`SqrtRank.AmplificationBound`: if `f` has hereditary discrepancy at least `δ` (`DiscAtLeast f δ`),
with `0 < δ ≤ 1` and `0 < ε ≤ 1/2`, then for every input distribution `μ` and every majority
output `b` (`μ(f ≠ b) ≤ 1/2`) some rectangle `T = A × B` has

`μ(T) ≥ (δ/3) ε^⌈3/δ⌉` and `μ(T ∩ {f ≠ b}) ≤ ε μ(T)`.

The proof is Shraibman's rebalancing step with the mass of the chosen rectangle retained,
followed by a finite maximum of a potential instead of an iteration.

Throughout, `E = {z | f z.1 z.2 ≠ b}` is the set of errors toward the fixed output `b`, and the
error fraction of a rectangle `S` of positive mass is `β(S) = μ(S ∩ E) / μ(S)`. Error fractions
are used directly: a fraction `ε` of errors is a signed expectation `1 - 2ε`, not `1 - ε`.
Statements never divide by a quantity that is not proved positive; most of them are stated with
denominators multiplied out.

## Main results

* (a) **Positive bias toward a specified output.** `signedRectMass_add_compl_left`,
  `signedRectMass_add_compl_right`: the signed mass is additive over the split of a rectangle by a
  set and its complement. `exists_third_le_bias`: if the total signed mass is `0` and some
  rectangle has absolute signed mass at least `δ`, then for **either** output `c` some rectangle
  has bias `sgn c · (signed mass) ≥ δ/3`; if the given rectangle has the wrong sign, one of the
  three rectangles into which its complement splits has the right one.
  `signedRectMass_univ_eq_zero_of_balanced`: a distribution giving each output mass `1/2` has
  total signed mass `0`. Together: `DiscAtLeast.exists_third_le_bias_of_balanced`.
* (b) **The rebalancing calculation (1).** `FinDist.rebalance μ S E he hg` is the average of `μ`
  conditioned on `S ∩ E` and `μ` conditioned on `S \ E`; it is built only from proofs that both
  masses are positive. It gives `E` mass `1/2` (`FinDist.eventMass_rebalance_event`) and is
  supported on `S` (`FinDist.mem_of_rebalance_prob_ne_zero`). For every `T ⊆ S`, with
  `m = σ(T)` and `γ = σ(T \ E) - σ(T ∩ E)` the `σ`-bias of `T` toward the correct answers,
  `FinDist.eventMass_of_rebalance` is the identity (1) with denominators multiplied out:
  `μ(T) = m μ(S) + (μ(S) - 2 μ(S ∩ E)) γ` and `μ(T ∩ E) = μ(S ∩ E) (m - γ)`.
  `DiscAtLeast.exists_subrect_rebalance` combines it with (a) on a rectangle `S` with
  `0 < β(S) ≤ 1/2`: there is a subrectangle `T ⊆ S` with `δ/3 ≤ γ ≤ m ≤ 1` and these identities.
  `DiscAtLeast.exists_subrect_ratio` is the same statement in the plan's ratio form,
  `s = μ(T)/μ(S) = m + (1 - 2β)γ ≥ m` and `β(T) = β(m - γ)/s ≤ β(1 - κ/m)` with `κ = δ/3`; its
  denominators are proved positive (the real arithmetic is `SqrtRank.rebalance_ratio_form`).
  `DiscAtLeast.exists_subrect_step` keeps only the two inequalities used later, multiplied out.
* (c) **The scalar lemma (2).** `SqrtRank.pow_mul_one_add_mul_one_sub_le_one`:
  `a^t (1 + t(1 - a)) ≤ 1` for `0 ≤ a`. Hence `SqrtRank.one_sub_div_pow_lt`:
  `(1 - κ/m)^t < m` whenever `0 < κ ≤ m` and `tκ ≥ 1`, and its multiplied-out form
  `SqrtRank.sub_pow_lt_pow_succ`: `(m - κ)^t < m^(t+1)`. No logarithms are used.
  `SqrtRank.one_le_ceil_mul_third`: `t = ⌈3/δ⌉₊` satisfies `t (δ/3) ≥ 1`; this is the only use of
  `Nat.ceil`.
* (d) **The finite maximum.** `DiscAtLeast.exists_rect_error_le`: bound (3) for every natural `t`
  with `t (δ/3) ≥ 1` and every `0 < ε ≤ 1`. If `μ(E) < ε` the whole rectangle works. Otherwise
  the eligible rectangles are those with `μ(S) > 0` (zero mass is explicitly excluded) and
  `ε ≤ β(S) ≤ 1/2`, stated as `ε μ(S) ≤ μ(S ∩ E)` and `2 μ(S ∩ E) ≤ μ(S)`. They form a finite
  nonempty set (the whole rectangle is eligible), on which we maximize
  `Φ(S) = μ(S)^(t+1) / μ(S ∩ E)^t`, which is `μ(S) / β(S)^t` with the fraction multiplied out;
  its denominator is positive on eligible rectangles. `Φ(S) ≥ Φ(whole) ≥ 1` gives
  `μ(S) ≥ ε^t`. A rebalancing step in a maximizer gives `T` with `μ(T) ≥ m μ(S) ≥ (δ/3) ε^t`.
  If `T` had error fraction at least `ε`, it would be eligible with `Φ(T) > Φ(S)` by (2); this
  case is decided (`ε μ(T) ≤ μ(T ∩ E)`, which gives `μ(T ∩ E) > 0`) before any division by
  `μ(T ∩ E)^t`. So `T` has error fraction below `ε`.
* `SqrtRank.amplificationBound`: the pinned statement (3), with `t = ⌈3/δ⌉₊`.
* **Logarithmic form.** `SqrtRank.two_rpow_le_mass_bound`: for `0 < δ ≤ 1` and `0 < ε ≤ 1/2`,
  `2^(-(8/δ) log₂(1/ε)) ≤ (δ/3) ε^⌈3/δ⌉`, so the mass in (3) is `2^(-O(δ⁻¹ log(1/ε)))`
  (`SqrtRank.exists_rect_two_rpow_le`).
-/

open Set

namespace CommunicationComplexity

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-! ### (a) A rectangle of positive bias toward a specified output -/

/-- The empty rectangle has signed mass `0`. -/
theorem signedRectMass_empty_left (f : X → Y → Bool) (σ : FinDist (X × Y)) (B : Set Y) :
    signedRectMass f σ ∅ B = 0 := by
  simp [signedRectMass]

/-- Splitting the rows of a rectangle by `A` and its complement. -/
theorem signedRectMass_add_compl_left (f : X → Y → Bool) (σ : FinDist (X × Y)) (A : Set X)
    (B : Set Y) :
    signedRectMass f σ A B + signedRectMass f σ Aᶜ B = signedRectMass f σ univ B := by
  simp only [signedRectMass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hA : z.1 ∈ A <;> by_cases hB : z.2 ∈ B <;> simp [Set.indicator, hA, hB]

/-- Splitting the columns of a rectangle by `B` and its complement. -/
theorem signedRectMass_add_compl_right (f : X → Y → Bool) (σ : FinDist (X × Y)) (A : Set X)
    (B : Set Y) :
    signedRectMass f σ A B + signedRectMass f σ A Bᶜ = signedRectMass f σ A univ := by
  simp only [signedRectMass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hA : z.1 ∈ A <;> by_cases hB : z.2 ∈ B <;> simp [Set.indicator, hA, hB]

/-- **Balanced distributions have total signed mass zero.** If `σ` gives the inputs with value
`≠ b` mass `1/2` (so each output value has mass `1/2`), the whole input space has signed mass
`0`. -/
theorem signedRectMass_univ_eq_zero_of_balanced {f : X → Y → Bool} {σ : FinDist (X × Y)}
    {b : Bool} (hσ : σ.eventMass {z | f z.1 z.2 ≠ b} = 1 / 2) :
    signedRectMass f σ univ univ = 0 := by
  have h := sgn_mul_signedRectMass b f σ univ univ
  have hc : {z : X × Y | f z.1 z.2 = b} = {z | f z.1 z.2 ≠ b}ᶜ := by
    ext z
    simp
  rw [univ_prod_univ, univ_inter, univ_inter, hc, σ.eventMass_compl, hσ] at h
  have hs : sgn b ≠ 0 := by cases b <;> norm_num [sgn]
  have h0 : sgn b * signedRectMass f σ univ univ = 0 := by
    rw [h]
    ring
  exact (mul_eq_zero.1 h0).resolve_left hs

/-- **From absolute bias to bias toward either output** (plan §4). If the total signed mass is
`0` and some rectangle has absolute signed mass at least `δ`, then for each output `c` some
rectangle has bias at least `δ/3` toward `c`. If the given rectangle `A × B` is biased the wrong
way, its complement is the disjoint union of the three rectangles `A × Bᶜ`, `Aᶜ × B` and
`Aᶜ × Bᶜ`, whose biases toward `c` add up to at least `δ`. -/
theorem exists_third_le_bias {f : X → Y → Bool} {σ : FinDist (X × Y)} {δ : ℝ}
    (hzero : signedRectMass f σ univ univ = 0) {A : Set X} {B : Set Y}
    (hAB : δ ≤ |signedRectMass f σ A B|) (c : Bool) :
    ∃ (A' : Set X) (B' : Set Y), δ / 3 ≤ sgn c * signedRectMass f σ A' B' := by
  rcases le_or_gt δ 0 with hδ | hδ
  · exact ⟨∅, univ, by rw [signedRectMass_empty_left, mul_zero]; linarith⟩
  have habs : |sgn c * signedRectMass f σ A B| = |signedRectMass f σ A B| := by
    rw [abs_mul, abs_sgn, one_mul]
  rw [← habs] at hAB
  rcases le_abs'.1 hAB with hneg | hpos
  · -- The other three rectangles have total bias at least `δ` toward `c`.
    have htot : sgn c * signedRectMass f σ A B + sgn c * signedRectMass f σ A Bᶜ +
        sgn c * signedRectMass f σ Aᶜ B + sgn c * signedRectMass f σ Aᶜ Bᶜ = 0 := by
      have h1 := signedRectMass_add_compl_right f σ A B
      have h2 := signedRectMass_add_compl_right f σ Aᶜ B
      have h3 := signedRectMass_add_compl_left f σ A univ
      rw [hzero] at h3
      have h4 : sgn c * (signedRectMass f σ A B + signedRectMass f σ A Bᶜ +
          (signedRectMass f σ Aᶜ B + signedRectMass f σ Aᶜ Bᶜ)) = 0 := by
        rw [h1, h2, h3, mul_zero]
      linarith
    by_contra hall
    push Not at hall
    have h1 := hall A Bᶜ
    have h2 := hall Aᶜ B
    have h3 := hall Aᶜ Bᶜ
    linarith
  · exact ⟨A, B, by linarith⟩

/-- **(a) for hereditary discrepancy.** Under a distribution giving each output value mass
`1/2`, a function of hereditary discrepancy at least `δ` has, for each output `c`, a rectangle
of bias at least `δ/3` toward `c`. -/
theorem DiscAtLeast.exists_third_le_bias_of_balanced {f : X → Y → Bool} {δ : ℝ}
    (hf : DiscAtLeast f δ) {σ : FinDist (X × Y)} {b : Bool}
    (hσ : σ.eventMass {z | f z.1 z.2 ≠ b} = 1 / 2) (c : Bool) :
    ∃ (A : Set X) (B : Set Y), δ / 3 ≤ sgn c * signedRectMass f σ A B := by
  obtain ⟨A, B, hAB⟩ := hf σ
  exact exists_third_le_bias (signedRectMass_univ_eq_zero_of_balanced hσ) hAB c

/-! ### (b) The rebalanced distribution and the calculation (1) -/

namespace FinDist

variable {Ω : Type*} [Fintype Ω]

/-- **The rebalanced distribution.** For events `S`, `E` with `μ(S ∩ E) > 0` and
`μ(S \ E) > 0`, the average of `μ(· | S ∩ E)` and `μ(· | S \ E)`: conditioned on `S`, the inputs
in `E` and those outside `E` are reweighted to have probability `1/2` each. The positivity
proofs are part of the data. -/
noncomputable def rebalance (μ : FinDist Ω) (S E : Set Ω) (he : 0 < μ.eventMass (S ∩ E))
    (hg : 0 < μ.eventMass (S \ E)) : FinDist Ω :=
  mix (uniform (Finset.univ : Finset Bool) Finset.univ_nonempty)
    fun c => if c then μ.cond (S ∩ E) he else μ.cond (S \ E) hg

variable (μ : FinDist Ω) {S E : Set Ω} (he : 0 < μ.eventMass (S ∩ E))
  (hg : 0 < μ.eventMass (S \ E))

/-- The rebalanced distribution is the average of the two conditional distributions. -/
theorem eventMass_rebalance (U : Set Ω) :
    (μ.rebalance S E he hg).eventMass U =
      (μ.cond (S ∩ E) he).eventMass U / 2 + (μ.cond (S \ E) hg).eventMass U / 2 := by
  rw [rebalance, eventMass_mix, Fintype.sum_bool, uniform_prob, uniform_prob]
  simp only [Finset.mem_univ, ite_true, Finset.card_univ, Fintype.card_bool, Bool.false_eq_true,
    ite_false]
  push_cast
  ring

/-- Inside `S`, the rebalanced mass of an error event is its `μ`-mass divided by `2 μ(S ∩ E)`;
multiplied out. -/
theorem two_mul_eventMass_rebalance_inter {T : Set Ω} (hT : T ⊆ S) :
    2 * μ.eventMass (S ∩ E) * (μ.rebalance S E he hg).eventMass (T ∩ E) =
      μ.eventMass (T ∩ E) := by
  have h1 := μ.eventMass_cond_mul he (T ∩ E)
  have h2 : (μ.cond (S \ E) hg).eventMass (T ∩ E) = 0 :=
    μ.eventMass_cond_of_disjoint hg (Set.disjoint_left.2 fun _ h h' => h'.2 h.2)
  have h3 : T ∩ E ∩ (S ∩ E) = T ∩ E := by
    ext z
    exact ⟨fun h => h.1, fun h => ⟨h, hT h.1, h.2⟩⟩
  rw [h3] at h1
  rw [eventMass_rebalance, h2, ← h1]
  ring

/-- Inside `S`, the rebalanced mass of a correct event is its `μ`-mass divided by
`2 μ(S \ E)`; multiplied out. -/
theorem two_mul_eventMass_rebalance_diff {T : Set Ω} (hT : T ⊆ S) :
    2 * μ.eventMass (S \ E) * (μ.rebalance S E he hg).eventMass (T \ E) =
      μ.eventMass (T \ E) := by
  have h1 := μ.eventMass_cond_mul hg (T \ E)
  have h2 : (μ.cond (S ∩ E) he).eventMass (T \ E) = 0 :=
    μ.eventMass_cond_of_disjoint he (Set.disjoint_left.2 fun _ h h' => h.2 h'.2)
  have h3 : T \ E ∩ (S \ E) = T \ E := by
    ext z
    exact ⟨fun h => h.1, fun h => ⟨h, hT h.1, h.2⟩⟩
  rw [h3] at h1
  rw [eventMass_rebalance, h2, ← h1]
  ring

/-- The rebalanced distribution gives the event `E` mass `1/2`. -/
theorem eventMass_rebalance_event : (μ.rebalance S E he hg).eventMass E = 1 / 2 := by
  rw [eventMass_rebalance, μ.eventMass_cond_of_subset he Set.inter_subset_right,
    μ.eventMass_cond_of_disjoint hg Set.disjoint_sdiff_right]
  ring

/-- The rebalanced distribution is supported on `S`. -/
theorem mem_of_rebalance_prob_ne_zero {z : Ω} (h : (μ.rebalance S E he hg).prob z ≠ 0) :
    z ∈ S := by
  by_contra hz
  apply h
  rw [rebalance, mix_prob, Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [μ.cond_prob_of_notMem he (fun h' => hz h'.1), μ.cond_prob_of_notMem hg (fun h' => hz h'.1)]
  ring

/-- **The rebalancing calculation (1), multiplied out** (plan §4; Shraibman, Section 5, with the
mass parameter retained). Let `σ` be the rebalanced distribution and `T ⊆ S`. Put `m = σ(T)` and
let `γ = σ(T \ E) - σ(T ∩ E)` be the `σ`-bias of `T` toward the inputs outside `E`. Then

`μ(T) = m μ(S) + (μ(S) - 2 μ(S ∩ E)) γ` and `μ(T ∩ E) = μ(S ∩ E) (m - γ)`.

Dividing by `μ(S)` and writing `β = μ(S ∩ E)/μ(S)`, these are `μ(T)/μ(S) = m + (1 - 2β)γ` and
`μ(T ∩ E)/μ(T) = β (m - γ) / (μ(T)/μ(S))`. -/
theorem eventMass_of_rebalance {T : Set Ω} (hT : T ⊆ S) :
    μ.eventMass T = (μ.rebalance S E he hg).eventMass T * μ.eventMass S +
        (μ.eventMass S - 2 * μ.eventMass (S ∩ E)) *
          ((μ.rebalance S E he hg).eventMass (T \ E) -
            (μ.rebalance S E he hg).eventMass (T ∩ E)) ∧
      μ.eventMass (T ∩ E) = μ.eventMass (S ∩ E) *
        ((μ.rebalance S E he hg).eventMass T -
          ((μ.rebalance S E he hg).eventMass (T \ E) -
            (μ.rebalance S E he hg).eventMass (T ∩ E))) := by
  have h1 := μ.two_mul_eventMass_rebalance_inter he hg hT
  have h2 := μ.two_mul_eventMass_rebalance_diff he hg hT
  have hT' := μ.eventMass_inter_add_diff T E
  have hS' := μ.eventMass_inter_add_diff S E
  have hσ := (μ.rebalance S E he hg).eventMass_inter_add_diff T E
  constructor
  · rw [← hσ, ← hT', ← hS', ← h1, ← h2]
    ring
  · rw [← hσ, ← h1]
    ring

end FinDist

/-- **One rebalancing step** (plan §4, (1)). Let `S = A₀ × B₀` have error mass
`μ(S ∩ E) > 0` and error fraction at most `1/2` (`2 μ(S ∩ E) ≤ μ(S)`), where `E = {f ≠ b}`.
If `f` has hereditary discrepancy at least `δ`, there are a subrectangle `T = A × B ⊆ S` and
reals `δ/3 ≤ γ ≤ m ≤ 1` with

`μ(T) = m μ(S) + (μ(S) - 2 μ(S ∩ E)) γ` and `μ(T ∩ E) = μ(S ∩ E) (m - γ)`.

Here `m` and `γ` are the mass and the bias toward `b` of `T` under the rebalanced distribution
`σ`, which is constructed only after `μ(S \ E) > 0` is proved. The rectangle comes from (a)
applied to `σ`, intersected with `S`; since `σ` is supported on `S`, this keeps its bias. -/
theorem DiscAtLeast.exists_subrect_rebalance {f : X → Y → Bool} {δ : ℝ} (hf : DiscAtLeast f δ)
    (μ : FinDist (X × Y)) (b : Bool) {A₀ : Set X} {B₀ : Set Y}
    (he : 0 < μ.eventMass ((A₀ ×ˢ B₀) ∩ {z | f z.1 z.2 ≠ b}))
    (hhalf : 2 * μ.eventMass ((A₀ ×ˢ B₀) ∩ {z | f z.1 z.2 ≠ b}) ≤ μ.eventMass (A₀ ×ˢ B₀)) :
    ∃ (A : Set X) (B : Set Y) (m γ : ℝ), A ⊆ A₀ ∧ B ⊆ B₀ ∧ δ / 3 ≤ γ ∧ γ ≤ m ∧ m ≤ 1 ∧
      μ.eventMass (A ×ˢ B) = m * μ.eventMass (A₀ ×ˢ B₀) +
        (μ.eventMass (A₀ ×ˢ B₀) - 2 * μ.eventMass ((A₀ ×ˢ B₀) ∩ {z | f z.1 z.2 ≠ b})) * γ ∧
      μ.eventMass ((A ×ˢ B) ∩ {z | f z.1 z.2 ≠ b}) =
        μ.eventMass ((A₀ ×ˢ B₀) ∩ {z | f z.1 z.2 ≠ b}) * (m - γ) := by
  set E : Set (X × Y) := {z | f z.1 z.2 ≠ b} with hE
  have hg : 0 < μ.eventMass ((A₀ ×ˢ B₀) \ E) := by
    have := μ.eventMass_inter_add_diff (A₀ ×ˢ B₀) E
    linarith
  set σ := μ.rebalance (A₀ ×ˢ B₀) E he hg with hσ
  obtain ⟨A', B', hbias⟩ :=
    hf.exists_third_le_bias_of_balanced (μ.eventMass_rebalance_event he hg) b
  rw [← signedRectMass_inter_of_support f (A₀ := A₀) (B₀ := B₀)
    (fun z hz => μ.mem_of_rebalance_prob_ne_zero he hg hz)] at hbias
  set T := (A' ∩ A₀) ×ˢ (B' ∩ B₀) with hT
  have hTS : T ⊆ A₀ ×ˢ B₀ := prod_mono inter_subset_right inter_subset_right
  have hγ : sgn b * signedRectMass f σ (A' ∩ A₀) (B' ∩ B₀) =
      σ.eventMass (T \ E) - σ.eventMass (T ∩ E) := by
    rw [sgn_mul_signedRectMass]
    congr 2
    ext z
    simp [E, T]
  rw [hγ] at hbias
  obtain ⟨h1, h2⟩ := μ.eventMass_of_rebalance he hg hTS
  have hsplit := σ.eventMass_inter_add_diff T E
  refine ⟨A' ∩ A₀, B' ∩ B₀, σ.eventMass T, σ.eventMass (T \ E) - σ.eventMass (T ∩ E),
    inter_subset_right, inter_subset_right, hbias, ?_, σ.eventMass_le_one T, h1, h2⟩
  linarith [σ.eventMass_nonneg (T ∩ E)]

/-- **The ratio form of (1), as real arithmetic.** Let `μS = μ(S) > 0`, `eS = μ(S ∩ E)` with
`0 ≤ 2 eS ≤ μS`, and `0 < κ ≤ γ ≤ m`. If `μT = m μS + (μS - 2 eS) γ` and `eT = eS (m - γ)`, then
`μT > 0` and, with `β = eS/μS` and `s = μT/μS`: `s = m + (1 - 2β)γ ≥ m` and
`eT/μT = β (m - γ)/s ≤ β (1 - κ/m)`. -/
theorem SqrtRank.rebalance_ratio_form {μS eS μT eT m γ κ : ℝ} (hS : 0 < μS) (he : 0 ≤ eS)
    (hhalf : 2 * eS ≤ μS) (hκ : 0 < κ) (hκγ : κ ≤ γ) (hγm : γ ≤ m)
    (h1 : μT = m * μS + (μS - 2 * eS) * γ) (h2 : eT = eS * (m - γ)) :
    0 < μT ∧ μT / μS = m + (1 - 2 * (eS / μS)) * γ ∧ m ≤ μT / μS ∧
      eT / μT = eS / μS * (m - γ) / (μT / μS) ∧ eT / μT ≤ eS / μS * (1 - κ / m) := by
  have hm : 0 < m := hκ.trans_le (hκγ.trans hγm)
  have hmT : m * μS ≤ μT := by
    rw [h1]
    nlinarith
  have hT : 0 < μT := (mul_pos hm hS).trans_le hmT
  refine ⟨hT, ?_, (le_div_iff₀ hS).2 hmT, ?_, ?_⟩
  · rw [h1]
    field_simp
  · rw [h2]
    field_simp
  · have hrhs : eS / μS * (1 - κ / m) = eS * (m - κ) / (μS * m) := by
      field_simp
    rw [hrhs, div_le_div_iff₀ hT (mul_pos hS hm), h2]
    have h3 : eS * (m - γ) ≤ eS * (m - κ) := mul_le_mul_of_nonneg_left (by linarith) he
    have h4 : 0 ≤ eS * (m - κ) := mul_nonneg he (by linarith)
    calc eS * (m - γ) * (μS * m) ≤ eS * (m - κ) * (μS * m) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = eS * (m - κ) * (m * μS) := by ring
      _ ≤ eS * (m - κ) * μT := mul_le_mul_of_nonneg_left hmT h4

/-- **One rebalancing step, in the plan's ratio form (1).** With `S = A₀ × B₀`,
`β = μ(S ∩ E)/μ(S)` and `κ = δ/3 > 0`, the subrectangle `T ⊆ S` of
`DiscAtLeast.exists_subrect_rebalance` has positive mass, and

`s = μ(T)/μ(S) = m + (1 - 2β)γ ≥ m` and `β(T) = μ(T ∩ E)/μ(T) = β (m - γ)/s ≤ β (1 - κ/m)`.

Every denominator is positive: `μ(S) ≥ μ(S ∩ E) > 0`, `μ(T) > 0` is part of the conclusion,
`s ≥ m ≥ κ > 0`. -/
theorem DiscAtLeast.exists_subrect_ratio {f : X → Y → Bool} {δ : ℝ} (hf : DiscAtLeast f δ)
    (hδ : 0 < δ) (μ : FinDist (X × Y)) (b : Bool) {A₀ : Set X} {B₀ : Set Y}
    (he : 0 < μ.eventMass ((A₀ ×ˢ B₀) ∩ {z | f z.1 z.2 ≠ b}))
    (hhalf : 2 * μ.eventMass ((A₀ ×ˢ B₀) ∩ {z | f z.1 z.2 ≠ b}) ≤ μ.eventMass (A₀ ×ˢ B₀)) :
    ∃ (A : Set X) (B : Set Y) (m γ : ℝ), A ⊆ A₀ ∧ B ⊆ B₀ ∧ δ / 3 ≤ γ ∧ γ ≤ m ∧ m ≤ 1 ∧
      0 < μ.eventMass (A ×ˢ B) ∧
      μ.eventMass (A ×ˢ B) / μ.eventMass (A₀ ×ˢ B₀) =
        m + (1 - 2 * (μ.eventMass ((A₀ ×ˢ B₀) ∩ {z | f z.1 z.2 ≠ b}) /
          μ.eventMass (A₀ ×ˢ B₀))) * γ ∧
      m ≤ μ.eventMass (A ×ˢ B) / μ.eventMass (A₀ ×ˢ B₀) ∧
      μ.eventMass ((A ×ˢ B) ∩ {z | f z.1 z.2 ≠ b}) / μ.eventMass (A ×ˢ B) =
        μ.eventMass ((A₀ ×ˢ B₀) ∩ {z | f z.1 z.2 ≠ b}) / μ.eventMass (A₀ ×ˢ B₀) * (m - γ) /
          (μ.eventMass (A ×ˢ B) / μ.eventMass (A₀ ×ˢ B₀)) ∧
      μ.eventMass ((A ×ˢ B) ∩ {z | f z.1 z.2 ≠ b}) / μ.eventMass (A ×ˢ B) ≤
        μ.eventMass ((A₀ ×ˢ B₀) ∩ {z | f z.1 z.2 ≠ b}) / μ.eventMass (A₀ ×ˢ B₀) *
          (1 - δ / 3 / m) := by
  obtain ⟨A, B, m, γ, hA, hB, hκγ, hγm, hm1, h1, h2⟩ := hf.exists_subrect_rebalance μ b he hhalf
  have hS : 0 < μ.eventMass (A₀ ×ˢ B₀) := he.trans_le (μ.eventMass_mono inter_subset_left)
  exact ⟨A, B, m, γ, hA, hB, hκγ, hγm, hm1,
    SqrtRank.rebalance_ratio_form hS he.le hhalf (by positivity) hκγ hγm h1 h2⟩

/-- **One rebalancing step, the inequalities used** (plan §4, (1)). The subrectangle
`T = A × B` of `S = A₀ × B₀` and its rebalanced mass `m` satisfy `δ/3 ≤ m ≤ 1`,
`m μ(S) ≤ μ(T)` and `μ(T ∩ E) ≤ μ(S ∩ E) (m - δ/3)`. -/
theorem DiscAtLeast.exists_subrect_step {f : X → Y → Bool} {δ : ℝ} (hf : DiscAtLeast f δ)
    (hδ : 0 ≤ δ) (μ : FinDist (X × Y)) (b : Bool) {A₀ : Set X} {B₀ : Set Y}
    (he : 0 < μ.eventMass ((A₀ ×ˢ B₀) ∩ {z | f z.1 z.2 ≠ b}))
    (hhalf : 2 * μ.eventMass ((A₀ ×ˢ B₀) ∩ {z | f z.1 z.2 ≠ b}) ≤ μ.eventMass (A₀ ×ˢ B₀)) :
    ∃ (A : Set X) (B : Set Y) (m : ℝ), δ / 3 ≤ m ∧ m ≤ 1 ∧
      m * μ.eventMass (A₀ ×ˢ B₀) ≤ μ.eventMass (A ×ˢ B) ∧
      μ.eventMass ((A ×ˢ B) ∩ {z | f z.1 z.2 ≠ b}) ≤
        μ.eventMass ((A₀ ×ˢ B₀) ∩ {z | f z.1 z.2 ≠ b}) * (m - δ / 3) := by
  obtain ⟨A, B, m, γ, -, -, hκγ, hγm, hm1, h1, h2⟩ := hf.exists_subrect_rebalance μ b he hhalf
  refine ⟨A, B, m, hκγ.trans hγm, hm1, ?_, ?_⟩
  · rw [h1]
    have : 0 ≤ (μ.eventMass (A₀ ×ˢ B₀) - 2 * μ.eventMass ((A₀ ×ˢ B₀) ∩ {z | f z.1 z.2 ≠ b})) *
        γ := mul_nonneg (by linarith) (by linarith)
    linarith
  · rw [h2]
    exact mul_le_mul_of_nonneg_left (by linarith) he.le

namespace SqrtRank

/-! ### (c) The scalar lemma (2) -/

/-- **A natural-power inequality.** `a^t (1 + t(1 - a)) ≤ 1` for `0 ≤ a`. The left side
decreases in `t`: its increment is `-a^t (t + 1) (1 - a)^2`. (The plan states it for
`0 ≤ a ≤ 1`; the upper bound is not needed.) -/
theorem pow_mul_one_add_mul_one_sub_le_one {a : ℝ} (ha : 0 ≤ a) (t : ℕ) :
    a ^ t * (1 + t * (1 - a)) ≤ 1 := by
  induction t with
  | zero => simp
  | succ n ih =>
    have key : a ^ (n + 1) * (1 + ((n + 1 : ℕ) : ℝ) * (1 - a)) =
        a ^ n * (1 + n * (1 - a)) - a ^ n * ((n : ℝ) + 1) * (1 - a) ^ 2 := by
      push_cast
      ring
    rw [key]
    have : 0 ≤ a ^ n * ((n : ℝ) + 1) * (1 - a) ^ 2 := by positivity
    linarith

/-- **The scalar lemma (2).** `(1 - κ/m)^t < m` whenever `0 < κ ≤ m` and `tκ ≥ 1`. With
`a = 1 - κ/m`, the natural-power inequality gives `a^t (1 + tκ/m) ≤ 1`, and
`1 + tκ/m ≥ (m + 1)/m`. -/
theorem one_sub_div_pow_lt {κ m : ℝ} {t : ℕ} (hκ : 0 < κ) (hκm : κ ≤ m) (ht : 1 ≤ t * κ) :
    (1 - κ / m) ^ t < m := by
  have hm : 0 < m := hκ.trans_le hκm
  set a := 1 - κ / m with ha
  have ha0 : 0 ≤ a := by
    have := (div_le_one hm).2 hκm
    linarith
  have h := pow_mul_one_add_mul_one_sub_le_one ha0 t
  have h1a : 1 - a = κ / m := by
    rw [ha]
    ring
  rw [h1a] at h
  have hpos : 0 ≤ a ^ t := pow_nonneg ha0 t
  have h2 : 1 / m ≤ (t : ℝ) * (κ / m) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right ht hm.le
  have h3 : a ^ t * (1 + 1 / m) ≤ 1 :=
    calc a ^ t * (1 + 1 / m) ≤ a ^ t * (1 + t * (κ / m)) := by gcongr
      _ ≤ 1 := h
  have h4 : a ^ t * (1 + 1 / m) * m = a ^ t * (m + 1) := by
    field_simp
  nlinarith

/-- **The scalar lemma (2), multiplied out.** `(m - κ)^t < m^(t+1)` whenever `0 < κ ≤ m` and
`tκ ≥ 1`. -/
theorem sub_pow_lt_pow_succ {κ m : ℝ} {t : ℕ} (hκ : 0 < κ) (hκm : κ ≤ m) (ht : 1 ≤ t * κ) :
    (m - κ) ^ t < m ^ (t + 1) := by
  have hm : 0 < m := hκ.trans_le hκm
  have h := one_sub_div_pow_lt hκ hκm ht
  have h1 : (m - κ) ^ t = m ^ t * (1 - κ / m) ^ t := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [h1, pow_succ]
  exact mul_lt_mul_of_pos_left h (pow_pos hm t)

/-- The exponent `t = ⌈3/δ⌉₊` satisfies `t (δ/3) ≥ 1`. This is the only property of the
ceiling used. -/
theorem one_le_ceil_mul_third {δ : ℝ} (hδ : 0 < δ) : 1 ≤ (⌈3 / δ⌉₊ : ℝ) * (δ / 3) := by
  have h := Nat.le_ceil (3 / δ)
  calc (1 : ℝ) = 3 / δ * (δ / 3) := by field_simp
    _ ≤ (⌈3 / δ⌉₊ : ℝ) * (δ / 3) := mul_le_mul_of_nonneg_right h (by positivity)

end SqrtRank

/-! ### (d) The finite maximum of the potential -/

/-- **Bound (3) for a general exponent** (plan §4). Let `0 < δ ≤ 1`, `0 < ε ≤ 1`, and let `t` be
a natural number with `t (δ/3) ≥ 1`. If `f` has hereditary discrepancy at least `δ` and `b` is a
majority output for `μ`, some rectangle `T = A × B` has `μ(T) ≥ (δ/3) ε^t` and
`μ(T ∩ {f ≠ b}) ≤ ε μ(T)`.

If the whole input space has error mass below `ε`, it is the rectangle. Otherwise, among the
rectangles `S` with `μ(S) > 0`, `ε μ(S) ≤ μ(S ∩ E)` and `2 μ(S ∩ E) ≤ μ(S)` (positive mass and
`ε ≤ β(S) ≤ 1/2`), choose one maximizing `Φ(S) = μ(S)^(t+1) / μ(S ∩ E)^t = μ(S)/β(S)^t`. A
rebalancing step inside it gives the rectangle; were its error fraction at least `ε`, it would
be eligible with a larger potential, by the scalar lemma (2). -/
theorem DiscAtLeast.exists_rect_error_le {f : X → Y → Bool} {δ ε : ℝ} (hf : DiscAtLeast f δ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) {t : ℕ} (ht : 1 ≤ t * (δ / 3))
    (μ : FinDist (X × Y)) (b : Bool) (hmaj : μ.eventMass {z | f z.1 z.2 ≠ b} ≤ 1 / 2) :
    ∃ (A : Set X) (B : Set Y), δ / 3 * ε ^ t ≤ μ.eventMass (A ×ˢ B) ∧
      μ.eventMass ((A ×ˢ B) ∩ {z | f z.1 z.2 ≠ b}) ≤ ε * μ.eventMass (A ×ˢ B) := by
  set κ := δ / 3 with hκdef
  set E : Set (X × Y) := {z | f z.1 z.2 ≠ b} with hE
  have hκ : 0 < κ := by positivity
  have hεt : ε ^ t ≤ 1 := pow_le_one₀ hε.le hε1
  -- If the whole input space already has error fraction below `ε`, take it.
  by_cases h0 : μ.eventMass E < ε
  · refine ⟨univ, univ, ?_, ?_⟩
    · rw [univ_prod_univ, μ.eventMass_univ]
      calc κ * ε ^ t ≤ 1 * 1 := mul_le_mul (by linarith) hεt (by positivity) zero_le_one
        _ = 1 := one_mul 1
    · rw [univ_prod_univ, univ_inter, μ.eventMass_univ, mul_one]
      exact h0.le
  push Not at h0
  -- The eligible rectangles (positive mass, error fraction in `[ε, 1/2]`) and the potential.
  let Elig : Set (Set X × Set Y) := {R | 0 < μ.eventMass (R.1 ×ˢ R.2) ∧
    ε * μ.eventMass (R.1 ×ˢ R.2) ≤ μ.eventMass ((R.1 ×ˢ R.2) ∩ E) ∧
    2 * μ.eventMass ((R.1 ×ˢ R.2) ∩ E) ≤ μ.eventMass (R.1 ×ˢ R.2)}
  let Φ : Set X × Set Y → ℝ := fun R =>
    μ.eventMass (R.1 ×ˢ R.2) ^ (t + 1) / μ.eventMass ((R.1 ×ˢ R.2) ∩ E) ^ t
  have huniv : ((univ : Set X), (univ : Set Y)) ∈ Elig := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [univ_prod_univ, univ_inter, μ.eventMass_univ]
    · exact one_pos
    · linarith
    · linarith
  obtain ⟨⟨A₀, B₀⟩, ⟨hSpos, hSε, hShalf⟩, hmax⟩ :=
    Set.exists_max_image Elig Φ (Set.toFinite _) ⟨_, huniv⟩
  have heS : 0 < μ.eventMass ((A₀ ×ˢ B₀) ∩ E) := lt_of_lt_of_le (mul_pos hε hSpos) hSε
  -- `Φ(S) ≥ Φ(whole) ≥ 1`, hence `μ(S) ≥ ε ^ t`.
  have hE0 : 0 < μ.eventMass E := hε.trans_le h0
  have hΦuniv : 1 ≤ Φ (univ, univ) := by
    simp only [Φ, univ_prod_univ, univ_inter, μ.eventMass_univ, one_pow]
    exact one_le_one_div (pow_pos hE0 t) (pow_le_one₀ hE0.le (by linarith))
  have hΦS : 1 ≤ Φ (A₀, B₀) := hΦuniv.trans (hmax _ huniv)
  have hSmass : ε ^ t ≤ μ.eventMass (A₀ ×ˢ B₀) := by
    have h1 : μ.eventMass ((A₀ ×ˢ B₀) ∩ E) ^ t ≤ μ.eventMass (A₀ ×ˢ B₀) ^ (t + 1) :=
      (one_le_div (pow_pos heS t)).1 hΦS
    have h2 : (ε * μ.eventMass (A₀ ×ˢ B₀)) ^ t ≤ μ.eventMass ((A₀ ×ˢ B₀) ∩ E) ^ t :=
      pow_le_pow_left₀ (by positivity) hSε t
    rw [mul_pow] at h2
    rw [pow_succ] at h1
    exact le_of_mul_le_mul_right (by linarith) (pow_pos hSpos t)
  -- One rebalancing step inside the maximizing rectangle `S = A₀ × B₀`.
  obtain ⟨A, B, m, hκm, -, hmass, herr⟩ := hf.exists_subrect_step hδ.le μ b heS hShalf
  have hm : 0 < m := hκ.trans_le hκm
  have hTpos : 0 < μ.eventMass (A ×ˢ B) := lt_of_lt_of_le (mul_pos hm hSpos) hmass
  by_cases hT : ε * μ.eventMass (A ×ˢ B) ≤ μ.eventMass ((A ×ˢ B) ∩ E)
  · -- `T = A × B` would be eligible, with a strictly larger potential.
    exfalso
    have heT : 0 < μ.eventMass ((A ×ˢ B) ∩ E) := lt_of_lt_of_le (mul_pos hε hTpos) hT
    have hThalf : 2 * μ.eventMass ((A ×ˢ B) ∩ E) ≤ μ.eventMass (A ×ˢ B) := by
      have : μ.eventMass ((A₀ ×ˢ B₀) ∩ E) * (m - κ) ≤ μ.eventMass ((A₀ ×ˢ B₀) ∩ E) * m :=
        mul_le_mul_of_nonneg_left (by linarith) heS.le
      nlinarith
    have hle : Φ (A, B) ≤ Φ (A₀, B₀) := hmax _ ⟨hTpos, hT, hThalf⟩
    simp only [Φ] at hle
    rw [div_le_div_iff₀ (pow_pos heT t) (pow_pos heS t)] at hle
    have hscalar := SqrtRank.sub_pow_lt_pow_succ (t := t) hκ hκm ht
    have hk1 : μ.eventMass ((A ×ˢ B) ∩ E) ^ t ≤
        μ.eventMass ((A₀ ×ˢ B₀) ∩ E) ^ t * (m - κ) ^ t := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (μ.eventMass_nonneg _) herr t
    have hk2 : (m * μ.eventMass (A₀ ×ˢ B₀)) ^ (t + 1) ≤ μ.eventMass (A ×ˢ B) ^ (t + 1) :=
      pow_le_pow_left₀ (by positivity) hmass (t + 1)
    rw [mul_pow] at hk2
    have hpos : 0 < μ.eventMass (A₀ ×ˢ B₀) ^ (t + 1) * μ.eventMass ((A₀ ×ˢ B₀) ∩ E) ^ t := by
      positivity
    have hlt := calc μ.eventMass (A₀ ×ˢ B₀) ^ (t + 1) * μ.eventMass ((A ×ˢ B) ∩ E) ^ t
        ≤ μ.eventMass (A₀ ×ˢ B₀) ^ (t + 1) *
            (μ.eventMass ((A₀ ×ˢ B₀) ∩ E) ^ t * (m - κ) ^ t) :=
          mul_le_mul_of_nonneg_left hk1 (by positivity)
      _ = (μ.eventMass (A₀ ×ˢ B₀) ^ (t + 1) * μ.eventMass ((A₀ ×ˢ B₀) ∩ E) ^ t) *
            (m - κ) ^ t := by ring
      _ < (μ.eventMass (A₀ ×ˢ B₀) ^ (t + 1) * μ.eventMass ((A₀ ×ˢ B₀) ∩ E) ^ t) *
            m ^ (t + 1) := mul_lt_mul_of_pos_left hscalar hpos
      _ = m ^ (t + 1) * μ.eventMass (A₀ ×ˢ B₀) ^ (t + 1) *
            μ.eventMass ((A₀ ×ˢ B₀) ∩ E) ^ t := by ring
      _ ≤ μ.eventMass (A ×ˢ B) ^ (t + 1) * μ.eventMass ((A₀ ×ˢ B₀) ∩ E) ^ t :=
          mul_le_mul_of_nonneg_right hk2 (by positivity)
    linarith
  · -- `T = A × B` has error fraction below `ε`.
    push Not at hT
    refine ⟨A, B, ?_, hT.le⟩
    calc κ * ε ^ t ≤ m * μ.eventMass (A₀ ×ˢ B₀) :=
          mul_le_mul hκm hSmass (by positivity) hm.le
      _ ≤ μ.eventMass (A ×ˢ B) := hmass

namespace SqrtRank

/-- **Bound (3)** (plan §4), the pinned statement `AmplificationBound`: for `0 < δ ≤ 1`,
`0 < ε ≤ 1/2`, hereditary discrepancy at least `δ` and a majority output `b`, some rectangle
`T` has `μ(T) ≥ (δ/3) ε^⌈3/δ⌉` and `μ(T ∩ {f ≠ b}) ≤ ε μ(T)`. -/
theorem amplificationBound (X Y : Type*) [Fintype X] [Fintype Y] : AmplificationBound X Y := by
  intro f μ b δ ε hδ hδ1 hε hε2 hf hmaj
  exact hf.exists_rect_error_le hδ hδ1 hε (by linarith) (one_le_ceil_mul_third hδ) μ b hmaj

/-! ### The logarithmic form -/

/-- **The mass bound in logarithmic form.** For `0 < δ ≤ 1` and `0 < ε ≤ 1/2`,
`2^(-(8/δ) log₂(1/ε)) ≤ (δ/3) ε^⌈3/δ⌉`. Each factor is at least `2^(-(4/δ) log₂(1/ε))`: with
`t = ⌈3/δ⌉ ≤ 4/δ`, `δ/3 ≥ 1/t ≥ 2^(-t)`, and `ε^t = 2^(-t log₂(1/ε))`; and `log₂(1/ε) ≥ 1`. -/
theorem two_rpow_le_mass_bound {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) :
    (2 : ℝ) ^ (-(8 / δ * Real.logb 2 (1 / ε))) ≤ δ / 3 * ε ^ ⌈3 / δ⌉₊ := by
  set t := ⌈3 / δ⌉₊ with ht_def
  set L := Real.logb 2 (1 / ε) with hL_def
  have hL : 1 ≤ L := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two two_pos (by rw [le_div_iff₀ hε]; linarith)
  have h3t : 3 / δ ≤ t := Nat.le_ceil _
  have ht4 : (t : ℝ) ≤ 4 / δ := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 3 / δ by positivity)
    have h2 : 1 ≤ 1 / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    have h3 : 4 / δ = 3 / δ + 1 / δ := by ring
    linarith
  have htpos : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) h3t
  have hεL : ε = (2 : ℝ) ^ (-L) := by
    rw [Real.rpow_neg (zero_le_two (α := ℝ)), hL_def, Real.rpow_logb two_pos (by norm_num)
      (by positivity), one_div, inv_inv]
  have h4L : 4 / δ ≤ 4 / δ * L := le_mul_of_one_le_right (by positivity) hL
  have h1 : (2 : ℝ) ^ (-(4 / δ * L)) ≤ ε ^ t := by
    rw [hεL, ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_two (α := ℝ))]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    have : L * t ≤ 4 / δ * L := by nlinarith
    linarith
  have h2 : (2 : ℝ) ^ (-(4 / δ * L)) ≤ δ / 3 := by
    calc (2 : ℝ) ^ (-(4 / δ * L)) ≤ (2 : ℝ) ^ (-(t : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 1 / 2 ^ t := by rw [Real.rpow_neg (zero_le_two (α := ℝ)), Real.rpow_natCast, one_div]
      _ ≤ 1 / t := by
          apply one_div_le_one_div_of_le htpos
          exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ δ / 3 := by
          rw [div_le_div_iff₀ htpos (by norm_num)]
          rw [div_le_iff₀ hδ] at h3t
          linarith
  calc (2 : ℝ) ^ (-(8 / δ * L)) = (2 : ℝ) ^ (-(4 / δ * L)) * (2 : ℝ) ^ (-(4 / δ * L)) := by
        rw [← Real.rpow_add two_pos]
        ring_nf
    _ ≤ δ / 3 * ε ^ t := mul_le_mul h2 h1 (by positivity) (by positivity)

/-- **Bound (3) in logarithmic form.** Under the hypotheses of `AmplificationBound`, some
rectangle `T` has `μ(T) ≥ 2^(-(8/δ) log₂(1/ε))` and `μ(T ∩ {f ≠ b}) ≤ ε μ(T)`. The logarithm
has the argument `1/ε ≥ 2`. -/
theorem exists_rect_two_rpow_le {f : X → Y → Bool} {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hf : DiscAtLeast f δ) (μ : FinDist (X × Y)) (b : Bool)
    (hmaj : μ.eventMass {z | f z.1 z.2 ≠ b} ≤ 1 / 2) :
    ∃ (A : Set X) (B : Set Y),
      (2 : ℝ) ^ (-(8 / δ * Real.logb 2 (1 / ε))) ≤ μ.eventMass (A ×ˢ B) ∧
        μ.eventMass ((A ×ˢ B) ∩ {z | f z.1 z.2 ≠ b}) ≤ ε * μ.eventMass (A ×ˢ B) := by
  obtain ⟨A, B, hmass, herr⟩ := amplificationBound X Y f μ b δ ε hδ hδ1 hε hε2 hf hmaj
  exact ⟨A, B, (two_rpow_le_mass_bound hδ hδ1 hε hε2).trans hmass, herr⟩

end SqrtRank

end CommunicationComplexity
