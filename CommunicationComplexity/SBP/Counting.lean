import CommunicationComplexity.SBP.Geometric

/-!
# SBP query separation for approximate counting

The promise on `ℓ²` bits distinguishes weight at least `ℓ` from weight
at most `⌊ℓ/2⌋`. One query suffices. On two independent copies the AND
requires depth exceeding `⌊ℓ/32⌋`, regardless of the positive threshold.
-/

namespace CommunicationComplexity.SBP.Counting

variable {ℓ : ℕ}

/-- Approximate counting, with all weights between the two ranges excluded. -/
def problem (ℓ : ℕ) : QueryProblem (Fin (ℓ ^ 2)) where
  domain := {x | ℓ ≤ weight x ∨ weight x ≤ ℓ / 2}
  value x := decide (ℓ ≤ weight x)

/-- Sample one coordinate uniformly. -/
theorem one_query (hℓ : 0 < ℓ) : HasSBPQueryAt (problem ℓ) (1 / ℓ) 1 := by
  have hm : 0 < ℓ ^ 2 := by positivity
  have hu : (Finset.univ : Finset (Fin (ℓ ^ 2))).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let μ := FinDist.uniform _ hu
  let T : Fin (ℓ ^ 2) → DTree (Fin (ℓ ^ 2)) Bool Bool :=
    fun i => .query i (fun b => .leaf b)
  refine ⟨by positivity, _, μ, T, fun i _ => DTree.depth_query_le (fun b => by simp),
    fun x hx => ?_⟩
  have he : mean μ (fun i => bit ((T i).eval x)) = (weight x : ℝ) / ℓ ^ 2 := by
    change mean μ (fun i => bit (x i)) = _
    rw [mean_bit, FinDist.eventMass_uniform]
    simp [weight]
  rw [he]
  have hp : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  by_cases h : ℓ ≤ weight x
  · simp only [problem, h, decide_true, gap, ite_true]
    have hh : (ℓ : ℝ) ≤ weight x := by exact_mod_cast h
    field_simp
    exact hh
  · have hlo : weight x ≤ ℓ / 2 := Or.resolve_left hx h
    have hh : 2 * (weight x : ℝ) ≤ ℓ := by exact_mod_cast (show 2 * weight x ≤ ℓ by omega)
    simp [problem, h, gap]
    field_simp
    linarith

private theorem is_yes (hℓ : 8 ≤ ℓ) (x : Pair (Fin (ℓ ^ 2)))
    (hx : ((middle hℓ).prod (middle hℓ)).prob x ≠ 0) :
    join x ∈ (both (problem ℓ)).domain ∧ (both (problem ℓ)).value (join x) = true := by
  rw [FinDist.prod_prob, mul_ne_zero_iff] at hx
  have h₁ := slice_support hx.1
  have h₂ := slice_support hx.2
  change (x.1 ∈ (problem ℓ).domain ∧ x.2 ∈ (problem ℓ).domain) ∧
    ((problem ℓ).value x.1 && (problem ℓ).value x.2) = true
  simp [problem, h₁, h₂]

private theorem is_no (hℓ : 8 ≤ ℓ) (x : Pair (Fin (ℓ ^ 2)))
    (hx : (half ((low hℓ).prod (high hℓ)) ((high hℓ).prod (low hℓ))).prob x ≠ 0) :
    join x ∈ (both (problem ℓ)).domain ∧ (both (problem ℓ)).value (join x) = false := by
  have h : ((low hℓ).prod (high hℓ)).prob x ≠ 0 ∨
      ((high hℓ).prod (low hℓ)).prob x ≠ 0 := by
    by_contra! he
    exact hx (by simp [half, he.1, he.2])
  change (x.1 ∈ (problem ℓ).domain ∧ x.2 ∈ (problem ℓ).domain) ∧
    ((problem ℓ).value x.1 && (problem ℓ).value x.2) = false
  simp only [FinDist.prod_prob, mul_ne_zero_iff] at h
  have hlo : ¬ℓ ≤ ℓ / 2 := by omega
  have hhi : ℓ ≤ 4 * ℓ := by omega
  rcases h with h | h <;> simp [problem, slice_support h.1, slice_support h.2, hlo, hhi]

/-- The witness also compares arbitrary nonnegative functions of at most
`⌊ℓ/32⌋` bits in each block, as needed for a private encoding. -/
noncomputable def witness (hℓ : 8 ≤ ℓ) : Witness (problem ℓ) (ℓ / 32) (36 / 25) where
  yes := (middle hℓ).prod (middle hℓ)
  no := half ((low hℓ).prod (high hℓ)) ((high hℓ).prod (low hℓ))
  onYes := is_yes hℓ
  onNo := is_no hℓ
  compare := (marginal_bound hℓ).compare

/-- The two-copy AND defeats every adaptive randomized tree of depth at
most `⌊ℓ/32⌋`, including trees with arbitrarily small thresholds. -/
theorem two_copy_lower (hℓ : 8 ≤ ℓ) : ¬ HasSBPQuery (both (problem ℓ)) (ℓ / 32) :=
  (witness hℓ).lower (by norm_num) (by norm_num)

end CommunicationComplexity.SBP.Counting
