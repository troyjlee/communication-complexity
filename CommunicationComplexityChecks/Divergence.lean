import CommunicationComplexity

/-!
# Sanity checks for divergences

These examples test `Probability/Divergence.lean`:

* the bit mixture of a distribution with itself carries no information, and the KL divergence
  of a distribution from itself is `0`;
* two distinct point masses on `Bool` have total variation distance `1` and squared Hellinger
  distance `1`;
* the support hypothesis of Pinsker's inequality can be met by a point mass against the
  uniform distribution on `Bool`;
* the constant chain of `INFORMATION_COMPLEXITY_PLAN.md`, §2 item 4, run through the Stage 2b
  lemmas on the factored family of point masses at `(u, v)` with the event `{(0, 0)}`, gives the
  bound `(1 − 2ε)² / 16` of `AndInfoBound` at `ε = 0`.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity

/-! ### Degenerate cases -/

/-- The bit mixture of `p` with itself carries no information about the bit. -/
example {α : Type*} [Fintype α] [DecidableEq α] (p : FinDist α) :
    FinDist.mutualInfo (FinDist.bitMix p p) Prod.fst Prod.snd = 0 := by
  have h : (FinDist.bitMix p p).law Prod.snd = p :=
    FinDist.ext (funext fun a => by rw [FinDist.bitMix_law_snd_prob]; ring)
  rw [FinDist.mutualInfo_bitMix_eq, h]
  ring

/-- The KL divergence of a distribution from itself is `0`. -/
example {α : Type*} [Fintype α] (p : FinDist α) : FinDist.klDiv p p = 0 := by
  rw [FinDist.klDiv_eq]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h : p.prob a = 0
  · rw [h, zero_mul]
  · rw [div_self h, Real.logb_one, mul_zero]

/-! ### Point masses -/

/-- The point mass at `a`. -/
noncomputable def divPoint {α : Type*} [Fintype α] [DecidableEq α] (a : α) : FinDist α :=
  FinDist.uniform {a} (Finset.singleton_nonempty a)

theorem divPoint_prob {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    (divPoint a).prob b = if b = a then 1 else 0 := by
  simp [divPoint, FinDist.uniform_prob]

example : FinDist.tvDist (divPoint false) (divPoint true) = 1 := by
  simp [FinDist.tvDist_eq, divPoint_prob]

example : FinDist.hellingerSq (divPoint false) (divPoint true) = 1 := by
  simp [FinDist.hellingerSq_eq, divPoint_prob]

/-- The uniform distribution on `Bool`. -/
noncomputable def divUnifBool : FinDist Bool :=
  FinDist.uniform Finset.univ Finset.univ_nonempty

/-- Pinsker's inequality for a point mass against the uniform distribution on `Bool`; the
support hypothesis holds because the uniform distribution has full support. -/
example : FinDist.tvDist (divPoint false) divUnifBool ^ 2 ≤
    Real.log 2 / 2 * FinDist.klDiv (divPoint false) divUnifBool :=
  FinDist.tvDist_sq_le_klDiv fun b hb => by
    simp [divUnifBool, FinDist.uniform_prob] at hb

/-! ### The constant chain on a factored family -/

/-- The family of point masses at `(u, v)`. -/
noncomputable def pointFamily (u v : Bool) : FinDist (Bool × Bool) :=
  divPoint (u, v)

/-- The point-mass family is factored. -/
theorem pointFamily_prob (u v : Bool) (τ : Bool × Bool) :
    (pointFamily u v).prob τ =
      (if τ.1 = u then (1 : ℝ) else 0) * (if τ.2 = v then (1 : ℝ) else 0) := by
  obtain ⟨s, t⟩ := τ
  simp only [pointFamily, divPoint_prob, Prod.mk.injEq]
  by_cases hs : s = u <;> by_cases ht : t = v <;> simp [hs, ht]

/-- The constant chain of plan §2 item 4 at `ε = 0`:
`(I(P₀₀, P₀₁) + I(P₀₀, P₁₀)) / 2 ≥ (h²(P₀₀, P₀₁) + h²(P₀₀, P₁₀)) / 4 ≥ h²(P₀₁, P₁₀) / 8
= h²(P₀₀, P₁₁) / 8 ≥ tv(P₀₀, P₁₁)² / 16 ≥ 1 / 16`. -/
example : (1 - 2 * (0 : ℝ)) ^ 2 / 16 ≤
    (FinDist.mutualInfo (FinDist.bitMix (pointFamily false false) (pointFamily false true))
        Prod.fst Prod.snd +
      FinDist.mutualInfo (FinDist.bitMix (pointFamily false false) (pointFamily true false))
        Prod.fst Prod.snd) / 2 := by
  set P := pointFamily with hP
  -- The event `S = {(0, 0)}` has mass `1` under `P₀₀` and `0` under `P₁₁`.
  have hmass : ∀ u v,
      (P u v).eventMass {(false, false)} = if (false, false) = (u, v) then 1 else 0 :=
    fun u v => by
      rw [← Finset.coe_singleton, FinDist.eventMass_coe_finset, Finset.sum_singleton, hP,
        pointFamily, divPoint_prob]
  have htv : 1 ≤ FinDist.tvDist (P false false) (P true true) := by
    have := FinDist.sub_le_tvDist (P false false) (P true true) {(false, false)}
    rw [hmass, hmass] at this
    simpa using this
  -- `tv² ≤ 2 h²`.
  have hh : 1 ≤ 2 * FinDist.hellingerSq (P false false) (P true true) := by
    nlinarith [FinDist.tvDist_sq_le_two_mul_hellingerSq (P false false) (P true true)]
  -- Cut-and-paste.
  have hcut := FinDist.hellingerSq_cutPaste P (fun u τ => if τ.1 = u then (1 : ℝ) else 0)
    (fun v τ => if τ.2 = v then (1 : ℝ) else 0) (fun u τ => by split_ifs <;> norm_num)
    (fun v τ => by split_ifs <;> norm_num) pointFamily_prob
  -- The triangle inequality through `P₀₀`.
  have htri := FinDist.hellinger_triangle (P false true) (P false false) (P true false)
  rw [FinDist.hellingerSq_comm (P false true) (P false false)] at htri
  have hx := Real.sq_sqrt (FinDist.hellingerSq_nonneg (P false false) (P false true))
  have hy := Real.sq_sqrt (FinDist.hellingerSq_nonneg (P false false) (P true false))
  have hz := Real.sq_sqrt (FinDist.hellingerSq_nonneg (P false true) (P true false))
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
  -- Information versus Hellinger.
  have hI1 := FinDist.mutualInfo_bitMix_ge_hellingerSq (P false false) (P false true)
  have hI2 := FinDist.mutualInfo_bitMix_ge_hellingerSq (P false false) (P true false)
  nlinarith [sq_nonneg (√(FinDist.hellingerSq (P false false) (P false true)) -
    √(FinDist.hellingerSq (P false false) (P true false)))]

end CommunicationComplexityChecks
