import CommunicationComplexity.ArthurMerlin.Encoding

/-!
# An unconditional finite family of total problems

The number of wires, equations and vertices are explicit polynomials with a
floor in the slot count. The only hypotheses of `finite_bounds` are numerical.
In particular no encoder, distribution, circuit or correctness assumption
appears in the statement.
-/

namespace CommunicationComplexity.ArthurMerlin.Rows.Certificate

open Parity

def wireCount (m k : ℕ) := 1 + (m * k + m * (m / 4))
def equationCount (m k : ℕ) := m + (m * k + m * (m * (m / 4)))
def vertexCount (m k t : ℕ) := t + (k * t + (m / 4 * t + (t * t + 1)))

/-- Bits for the inputs and shares, and one block per equation. -/
def bits (m k t : ℕ) : ℕ :=
  let v := vertexCount m k t
  m * k + (wireCount m k * t + equationCount m k * (v * (v + (v + 1))))

/-- Number of four-bit tests. -/
def checks (m k t : ℕ) : ℕ :=
  let v := vertexCount m k t
  equationCount m k * (v * (v + 1 + 1))

theorem length_eq (m k t : ℕ) :
    length m k t (Wire m k) (Equation m k) (vertices m k t) = bits m k t := by
  simp only [length, Location, Wire, Equation, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_unit, bits, wireCount, equationCount, vertexCount]

theorem tests_eq (m k t : ℕ) :
    tests (Equation m k) (vertices m k t) = checks m k t := by
  simp only [tests, Test, Equation, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum,
    Fintype.card_option, Fintype.card_unit, checks, equationCount, vertexCount]

/-- Choose the sharing tapes and instantiate the four-bit layout. This gives
the AM and MA bounds on the same total function for every feasible size. -/
theorem finite_bounds {N m k t d M : ℕ} (hm : 0 < m) (hk : 0 < k)
    (ht : 2 * (2 * (d + 2)) < t) (hM : 0 < M)
    (hn : M * bits m k t ≤ N) (hsize : 12 * bits m k t ≤ (d + 2) * M)
    (hwidth : (1285 * (2 * (d + 2))) ^ 2 ≤ k)
    (hrows : 2 * (d + 2) * Nat.clog 2 (bits m k t + 1) + (d + 1) ≤ m) :
    ∃ F : (Fin N → Bool) → (Fin N → Bool) → Bool,
      HasAMProtocol (Problem.total F) 0 (1 / 4) (Nat.clog 2 (checks m k t * M ^ 4 + k * M)) ∧
      (∃ ν, DiscBound (Problem.total F) ν ((2 ^ d : ℝ)⁻¹)) ∧
      ∀ a c, HasMAProtocol (Problem.total F) (1 / 3) a c → 4 * d ≤ 13 * (a + c + 2) ^ 2 := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero k := ⟨hk.ne'⟩
  let : NeZero t := ⟨by omega⟩
  let v : Fin (vertices m k t) := ⟨0, vertices_pos m k t⟩
  rw [← length_eq] at hn hsize hrows
  rw [← tests_eq]
  exact Layout.binary_bounds_of_probes hM hn hsize hwidth hrows sound
    (fun u hu r => generate_correct (system m k t) witness 0 v u r (valid hu))
    (fun _ hu => valid hu) (probes (system m k t) witness 0 v)
    (by rw [Fintype.card_fin]; exact ht)

end CommunicationComplexity.ArthurMerlin.Rows.Certificate
