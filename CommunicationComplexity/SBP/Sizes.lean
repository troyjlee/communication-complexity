import CommunicationComplexity.SBP.Total
import Mathlib.Tactic.GCongr

/-!
# Quantitative size of the total query separation

The unoptimized share-and-graph encoding gives polynomial length, a
one-copy threshold at least inverse linear in that length, and an
unconditional power lower bound on the two-copy cost.
-/

namespace CommunicationComplexity.SBP.Counting

open Allocation ArthurMerlin.Rows

def wireCount (ℓ : ℕ) := 1 + (ℓ * ℓ ^ 2 + ℓ ^ 2 * (ℓ / 2))
def equationCount (ℓ : ℕ) :=
  ℓ + (ℓ ^ 2 + (ℓ * (ℓ * ℓ ^ 2) + ℓ ^ 2 * (ℓ ^ 2 * (ℓ / 2))))
def vertexCount (ℓ : ℕ) := ℓ + (ℓ ^ 2 * ℓ + (ℓ / 2 * ℓ + (ℓ * ℓ + 1)))

theorem vertex_eq (ℓ : ℕ) : vertices ℓ = vertexCount ℓ := by
  simp [vertices, Vertex, Index, vertexCount]

theorem length_eq (ℓ : ℕ) :
    length ℓ = ℓ ^ 2 + (wireCount ℓ * ℓ +
      equationCount ℓ * (vertexCount ℓ * (2 * vertexCount ℓ + 1))) := by
  unfold length Certificate.length Certificate.Location
  rw [vertex_eq]
  simp only [Wire, Equation, Index, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, mul_one, wireCount, equationCount, two_mul, add_assoc]

theorem checks_eq (ℓ : ℕ) :
    checks ℓ = equationCount ℓ * (vertexCount ℓ * (vertexCount ℓ + 2)) := by
  unfold checks Certificate.tests Certificate.Test
  rw [vertex_eq]
  simp only [Equation, Index, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_option, equationCount, add_assoc]

theorem length_ge (ℓ : ℕ) : ℓ ^ 2 ≤ length ℓ := by rw [length_eq]; omega

theorem checks_le (ℓ : ℕ) : checks ℓ ≤ length ℓ := by
  have hv := vertices_pos ℓ
  rw [vertex_eq] at hv
  rw [checks_eq, length_eq]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

theorem length_le {ℓ : ℕ} (hℓ : 0 < ℓ) : length ℓ ≤ 224 * ℓ ^ 11 := by
  have hp (i j : ℕ) (h : i ≤ j) : ℓ ^ i ≤ ℓ ^ j := Nat.pow_le_pow_right hℓ h
  have h₁ : 1 ≤ ℓ ^ 3 := Nat.one_le_pow _ _ hℓ
  have hd := Nat.div_le_self ℓ 2
  have hw : wireCount ℓ ≤ 3 * ℓ ^ 3 := by
    unfold wireCount
    linarith only [h₁, Nat.mul_le_mul_left (ℓ ^ 2) hd]
  have he : equationCount ℓ ≤ 4 * ℓ ^ 5 := by
    unfold equationCount
    linarith only [hp 1 5 (by decide), hp 2 5 (by decide), hp 4 5 (by decide),
      Nat.mul_le_mul_left (ℓ ^ 2) (Nat.mul_le_mul_left (ℓ ^ 2) hd)]
  have hv : vertexCount ℓ ≤ 5 * ℓ ^ 3 := by
    unfold vertexCount
    linarith only [h₁, hp 1 3 (by decide), hp 2 3 (by decide), Nat.mul_le_mul_right ℓ hd]
  rw [length_eq]
  calc
    _ ≤ ℓ ^ 2 + (3 * ℓ ^ 3 * ℓ + 4 * ℓ ^ 5 * (5 * ℓ ^ 3 * (11 * ℓ ^ 3))) := by
      have : 2 * vertexCount ℓ + 1 ≤ 11 * ℓ ^ 3 := by omega
      gcongr
    _ ≤ _ := by linarith only [hp 2 11 (by decide), hp 4 11 (by decide)]

/-- Total Boolean query separation. The one-copy threshold is large enough
to cost only logarithmically many bits in the communication model. -/
theorem total_query_separation {ℓ : ℕ} (hℓ : 8 ≤ ℓ) :
    ∃ (N : ℕ) (F : Bits (Fin N) → Bool) (α : ℝ),
      ℓ ^ 2 ≤ N ∧ N ≤ 224 * ℓ ^ 11 ∧ (1 / (2 * (N : ℝ))) ≤ α ∧
      HasSBPQueryAt (total F) α 4 ∧
      ¬ HasSBPQuery (both (total F)) (ℓ / 32) ∧
      ∀ c, HasSBPQuery (both (total F)) c → N < (64 * c) ^ 11 := by
  let : NeZero ℓ := ⟨by omega⟩
  have hp : 0 < ℓ := by omega
  have hlen := length_le hp
  refine ⟨length ℓ, answer ℓ, _, length_ge ℓ, hlen, ?_, answer_upper ℓ,
    answer_lower hℓ, fun c h => ?_⟩
  · apply one_div_le_one_div_of_le (by positivity)
    have hside : ℓ ≤ length ℓ := (show ℓ ≤ ℓ ^ 2 by nlinarith).trans (length_ge ℓ)
    exact_mod_cast (show ℓ + checks ℓ ≤ 2 * length ℓ by have := checks_le ℓ; omega)
  · have hc : ℓ / 32 < c := lt_of_not_ge fun h' => answer_lower hℓ (h.mono h')
    have hlt : ℓ < 32 * c := by omega
    calc
      _ ≤ 224 * ℓ ^ 11 := hlen
      _ < 224 * (32 * c) ^ 11 := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left hlt (by decide)) (by decide)
      _ ≤ _ := by
        rw [mul_pow, mul_pow 64, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide)

end CommunicationComplexity.SBP.Counting
