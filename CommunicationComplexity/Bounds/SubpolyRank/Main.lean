import CommunicationComplexity.Bounds.SubpolyRank.LocalInterp
import CommunicationComplexity.Bounds.SubpolyRank.CommonRowRepr

/-!
# Theorem 1.1 of Luo: the subpolynomial log-rank bound

J. Luo, *A Subpolynomial Bound for the Log-Rank Problem* (Hexagon 2612.02635v1), Theorem 1.1:
one absolute constant `C > 0` such that every total Boolean function whose sign matrix has real
rank `r` has a deterministic protocol of cost at most `H_C(r) = exp(C √(ℓ(r) · ℓ(ℓ(r))))`, with
`ℓ(x) = max(1, ln x)` (the paper takes each logarithm to be at least one; `subRate`), and under
every product distribution a monochromatic rectangle of cost at most `H_C(r)`.

* `mainBound : MainBound`: Theorem 1.1 as pinned in `Interfaces.lean`, from Lemma 2.1
  (`localInterpBound`, `LocalInterp.lean`) and Proposition 2.2 (`commonRowRepr`,
  `CommonRowRepr.lean`) by the reduction `mainBound_of_local_common` (`Reduction.lean`).
* `mainBound_boolMatrix`: the same for the rank of the `0/1` matrix, with the constant doubled
  ("The theorem applies to `0/1` matrices as well").
* `detComplexity_le_mul_rpow`: the cost is `o(r^ε)` for every fixed `ε > 0`, uniformly in `f`
  ("In particular, for every fixed `ε > 0`, the communication cost is `o(r^ε)`").

The companions `subRate_le_rpow` (`H_C(r) = r^{o(1)}`) and `subRate_le_rate` (`H_C(r)` is
eventually below the cube-root rate `r^{1/3} log⁷(2r)` of Song–Zhang) are in `Reduction.lean`.
-/

namespace CommunicationComplexity.SubpolyRank

open Matrix SqrtRank CubeRootRank

universe u v

/-- **Theorem 1.1** (Luo): one absolute constant `C > 0` such that every total `f` whose sign
matrix has real rank `r` has deterministic complexity at most `H_C(r)` and, under every product
law, a monochromatic rectangle of mass at least `exp(-H_C(r))`. -/
theorem mainBound : MainBound.{u, v} :=
  mainBound_of_local_common localInterpBound commonRowRepr

/-- **Theorem 1.1 for the `0/1` rank** (Luo, after Theorem 1.1: "The theorem applies to `0/1`
matrices as well, since changing the output alphabet changes rank by at most one"): the same
bounds with the real rank of the `0/1` matrix `boolMatrix ℝ f`, for another absolute constant. -/
theorem mainBound_boolMatrix :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y]
        [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
        let r := (boolMatrix ℝ f).rank
        (detComplexity (Problem.total f) : ℝ) ≤ subRate C r ∧
        ∀ (μ : FinDist X) (ν : FinDist Y),
          ∃ (A : Set X) (B : Set Y) (b : Bool),
            IsMonoRect (Problem.total f) b A B ∧
            Real.exp (-(subRate C r)) ≤ μ.eventMass A * ν.eventMass B :=
  mainBound_boolRank mainBound

/-- **The cost is `o(r^ε)`** (Luo, after Theorem 1.1): for every `ε > 0` and `δ > 0` there is a
threshold `r₀` such that every total `f` whose sign matrix has real rank `r ≥ r₀` has
deterministic complexity at most `δ r^ε`. -/
theorem detComplexity_le_mul_rpow {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r₀ : ℕ, ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y]
      [Nonempty X] [Nonempty Y] (f : X → Y → Bool),
      r₀ ≤ (signMatrix f).rank →
        (detComplexity (Problem.total f) : ℝ) ≤ δ * ((signMatrix f).rank : ℝ) ^ ε := by
  obtain ⟨C, -, H⟩ := mainBound.{u, v}
  have h1 := subRate_le_rpow C (ε / 2) (by positivity)
  have h2 : ∀ᶠ r : ℕ in Filter.atTop, 1 / δ ≤ (r : ℝ) ^ (ε / 2) :=
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < ε / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / δ)
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.1 (h1.and h2)
  refine ⟨r₀, fun X Y _ _ _ _ f hr => ?_⟩
  obtain ⟨hsub, hδr⟩ := hr₀ _ hr
  have hdet := (H X Y f).1
  have hpos : (0 : ℝ) ≤ ((signMatrix f).rank : ℝ) ^ (ε / 2) := by positivity
  have hsplit : ((signMatrix f).rank : ℝ) ^ ε =
      ((signMatrix f).rank : ℝ) ^ (ε / 2) * ((signMatrix f).rank : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add' (Nat.cast_nonneg _) (by positivity)]
    ring_nf
  have hδ' : 1 ≤ δ * ((signMatrix f).rank : ℝ) ^ (ε / 2) := by
    rw [div_le_iff₀ hδ] at hδr
    linarith
  calc (detComplexity (Problem.total f) : ℝ) ≤ subRate C (signMatrix f).rank := hdet
    _ ≤ ((signMatrix f).rank : ℝ) ^ (ε / 2) := hsub
    _ = 1 * ((signMatrix f).rank : ℝ) ^ (ε / 2) := (one_mul _).symm
    _ ≤ (δ * ((signMatrix f).rank : ℝ) ^ (ε / 2)) * ((signMatrix f).rank : ℝ) ^ (ε / 2) :=
        mul_le_mul_of_nonneg_right hδ' hpos
    _ = δ * ((signMatrix f).rank : ℝ) ^ ε := by rw [hsplit]; ring

end CommunicationComplexity.SubpolyRank
