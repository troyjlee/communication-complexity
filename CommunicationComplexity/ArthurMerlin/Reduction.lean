import CommunicationComplexity.ArthurMerlin.Discrepancy
import CommunicationComplexity.ArthurMerlin.ProductRows

/-!
# Finite reduction to a private transcript for the row promise

For a desired log inverse discrepancy `d`, the raw data use quadratically many
columns in `d`. The number of rows pays for the low-degree characters on the
entire encoded string. The index gadget has polynomial width. All distributional
and lifting steps are proved here. The construction of a sound, honest and
private layout is an explicit hypothesis.
-/

namespace CommunicationComplexity.ArthurMerlin

/-- List up to `D` distinct coordinates, padding with an extra symbol. -/
theorem IndexLift.card_supports_le (l D : ℕ) : (supports l D).card ≤ (l + 1) ^ D := by
  classical
  let decode := fun f : Fin D → Option (Fin l) =>
    Finset.univ.filter fun i => ∃ j, f j = some i
  have hs : supports l D ⊆ Finset.univ.image decode := by
    intro T hT
    have hc : T.card ≤ D := (Finset.mem_filter.mp hT).2
    obtain ⟨e⟩ : Nonempty (T ↪ Fin D) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hc)
    let f := Function.extend e (fun i : T => some i.val) (fun _ => none)
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ _, ?_⟩
    ext i
    simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      by_cases h : ∃ t, e t = j
      · obtain ⟨t, rfl⟩ := h
        rw [show f (e t) = some t.val from e.injective.extend_apply _ _ t] at hj
        exact (Option.some.inj hj) ▸ t.property
      · rw [show f j = none from Function.extend_apply' _ _ _ h] at hj
        contradiction
    · intro hi
      exact ⟨e ⟨i, hi⟩, e.injective.extend_apply _ _ _⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))

namespace Rows

open IndexLift

variable {m k l s q M d : ℕ} {L : Layout (Fin l) m k s q} {E : Encoder m k l}

/-- The index lift of the total function. Alice has the addresses and Bob has
the tables for the data and transcript bits. -/
def Layout.indexProblem (L : Layout (Fin l) m k s q) (M : ℕ) :=
  L.problem (IndexLift.index (M := M))

/-- The number of rows suffices to pay for all parity tests of degree `D`. -/
private theorem tail_budget {D : ℕ} (hrows : D * Nat.clog 2 (l + 1) + (d + 1) ≤ m) :
    ((supports l D).card : ℝ) * ((2 : ℝ) ^ m)⁻¹ ≤ ((2 : ℝ) ^ (d + 1))⁻¹ := by
  have hn : (supports l D).card * 2 ^ (d + 1) ≤ 2 ^ m := by
    calc
      _ ≤ (2 ^ Nat.clog 2 (l + 1)) ^ D * 2 ^ (d + 1) := by
        exact Nat.mul_le_mul_right _ ((card_supports_le l D).trans
          (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) D))
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add, mul_comm (Nat.clog 2 (l + 1))]
        exact Nat.pow_le_pow_right (by decide) hrows
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hn

/-- Discrepancy of the total function, given an honest private encoding. The
distribution only uses honest proofs on promised data, so this bound needs no
soundness assumption on other transcripts. -/
theorem Layout.exists_discBound [NeZero m] (hM : 0 < M)
    (hsize : 12 * l ≤ (d + 2) * M)
    (hwidth : (1285 * (2 * (d + 2))) ^ 2 ≤ k)
    (hrows : 2 * (d + 2) * Nat.clog 2 (l + 1) + (d + 1) ≤ m)
    (he : L.Honest E) (hp : Private E (2 * (d + 2))) :
    ∃ ν, DiscBound (L.indexProblem M) ν ((2 : ℝ) ^ d)⁻¹ := by
  obtain ⟨R⟩ := exists_rowLaws ((by positivity : 0 < (1285 * (2 * (d + 2))) ^ 2).trans_le
    hwidth) hwidth
  let μ := (balanced (R.yes.pi m) (R.no.pi m)).mix E
  refine ⟨distribution hM μ, discBound_of_lowMass (f := L.answer) hM hsize ?_⟩
  refine (lowMass_le he hp (R.matchOn m) R.full_yes).trans ?_
  exact (mul_le_mul_of_nonneg_left (R.tail m) (Nat.cast_nonneg _)).trans (tail_budget hrows)

/-- Finite AM versus MA bounds on the same total communication problem. AM
uses `m` seeds. MA may use arbitrary public randomness and an interactive verifier. -/
theorem Layout.bounds [NeZero m] (hM : 0 < M)
    (hsize : 12 * l ≤ (d + 2) * M)
    (hwidth : (1285 * (2 * (d + 2))) ^ 2 ≤ k)
    (hrows : 2 * (d + 2) * Nat.clog 2 (l + 1) + (d + 1) ≤ m)
    (hL : L.Sound) (he : L.Honest E) (hp : Private E (2 * (d + 2))) :
    HasAMCover (L.indexProblem M) 0 (1 / 4) m (s * M ^ q + k * M) ∧
    (∃ ν, DiscBound (L.indexProblem M) ν ((2 ^ d : ℝ)⁻¹)) ∧
    ∀ a c, HasMAProtocol (L.indexProblem M) (1 / 3) a c → 4 * d ≤ 13 * (a + c + 2) ^ 2 := by
  obtain ⟨ν, hν⟩ := Layout.exists_discBound hM hsize hwidth hrows he hp
  refine ⟨?_, ⟨ν, hν⟩, fun a c h => ?_⟩
  · simpa only [Layout.indexProblem, Fintype.card_fin] using
      L.hasAMCover hL (IndexLift.index (M := M))
  · exact h.total_cost_of_discrepancy (fun _ _ => trivial) hν

end Rows

end CommunicationComplexity.ArthurMerlin
