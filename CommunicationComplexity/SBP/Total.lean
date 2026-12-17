import CommunicationComplexity.SBP.LocalChecks
import CommunicationComplexity.SBP.Privacy
import CommunicationComplexity.SBP.Equations

/-!
# A total query problem whose intersection is hard for SBP

Apply the graph and share encoding to the two-injection certificate.
The choice of a valid assignment affects only the lower-bound distribution.
The Boolean function itself evaluates the deterministic four-bit checks
and the raw weight on every string.
-/

namespace CommunicationComplexity.SBP.Counting

open ArthurMerlin.Rows
open Allocation

noncomputable section

/-- Number of bits after adding the private certificate. -/
abbrev length (ℓ : ℕ) :=
  Certificate.length (ℓ ^ 2) 1 ℓ (Wire ℓ) (Equation ℓ) (vertices ℓ)

abbrev checks (ℓ : ℕ) := Certificate.tests (Equation ℓ) (vertices ℓ)

abbrev Tapes (ℓ : ℕ) := ArthurMerlin.Parity.Coins (Wire ℓ) (Equation ℓ) (Fin ℓ) Bit (vertices ℓ)

variable {ℓ : ℕ} [NeZero ℓ]

/-- The total Boolean function. The raw string is stored as a one-column matrix. -/
def answer (ℓ : ℕ) [NeZero ℓ] : Bits (Fin (length ℓ)) → Bool :=
  complete (Certificate.layout (system ℓ))

theorem sound (z : Bits (Fin (length ℓ))) (hz : (Certificate.layout (system ℓ)).bad z = false) :
    raw (Certificate.layout (system ℓ)) z ∈ (problem ℓ).domain := by
  let x := Certificate.wires (Certificate.unpack z)
  exact ((zero_iff (Certificate.input (Certificate.unpack z)) x).mp
    (fun j => ((Certificate.passes_iff _ _).mp hz j).sum_eq_zero)).promised

private def matrix (u : Bits (Index ℓ)) : Data (ℓ ^ 2) 1 := fun i _ => u i

private def write (u : Data (ℓ ^ 2) 1) : Wire ℓ → Bit :=
  assignment (readRaw u)

/-- Generate the input for the hard distribution. Every tape is valid on
the raw promise. -/
def run (u : Bits (Index ℓ)) (r : Tapes ℓ) : Bits (Fin (length ℓ)) :=
  Certificate.generate (system ℓ) write 0 ⟨0, vertices_pos ℓ⟩ (matrix u) r

theorem honest : Honest (problem ℓ) (total (answer ℓ)) run := by
  intro u hu r
  have hv := valid_terms (matrix u) hu
  obtain ⟨hb, he⟩ := Certificate.generate_correct (system ℓ) write 0 ⟨0, vertices_pos ℓ⟩
    (matrix u) r hv
  refine ⟨trivial, ?_⟩
  change complete (Certificate.layout (system ℓ)) (run u r) = _
  rw [complete, run, hb, Bool.false_or]
  unfold raw
  rw [he]
  rfl

/-- Privacy at every smaller support size, preserving the number of probes. -/
theorem private_run_of_le {d : ℕ} (hd : d ≤ ℓ / 32) :
    Private (problem ℓ) run d d := by
  intro T hT
  have hD : 2 * d < Fintype.card (Fin ℓ) := by
    rw [Fintype.card_fin]
    have := NeZero.pos ℓ
    omega
  obtain ⟨S, hs, hc⟩ := couple_on_of_probes
    (fun u => readRaw u ∈ (problem ℓ).domain) (fun u hu => valid_terms u hu)
    (Certificate.probes (system ℓ) write 0 ⟨0, vertices_pos ℓ⟩) hD T hT
  refine ⟨S.image Prod.fst, Finset.card_image_le.trans hs, fun u v hu hv he => ?_⟩
  exact hc (matrix u) (matrix v) hu hv
    (fun i hi => he i.1 (Finset.mem_image_of_mem Prod.fst hi))

theorem private_run :
    Private (problem ℓ) run (ℓ / 32) (ℓ / 32) :=
  private_run_of_le le_rfl

/-- Four queries achieve threshold `1/(ℓ + checks ℓ)` on one copy. -/
theorem answer_upper (ℓ : ℕ) [NeZero ℓ] :
    HasSBPQueryAt (total (answer ℓ)) (1 / ((ℓ : ℝ) + checks ℓ)) 4 := by
  have h := complete_upper (Certificate.layout (system ℓ)) (NeZero.pos ℓ) sound
  have he : (ℓ : ℝ) / Fintype.card (Seed ℓ (checks ℓ)) = 1 / ((ℓ : ℝ) + checks ℓ) := by
    have hp : (0 : ℝ) < ℓ := by exact_mod_cast NeZero.pos ℓ
    simp only [Seed, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow]
    field_simp
  exact he ▸ h

set_option synthInstance.maxSize 2048 in
/-- The witness remains valid on the full cube of extended inputs. -/
def total_witness (hℓ : 8 ≤ ℓ) : Witness (total (answer ℓ)) (ℓ / 32) (36 / 25) := by
  classical
  exact (witness hℓ).encode honest private_run

theorem answer_lower (hℓ : 8 ≤ ℓ) :
    ¬ HasSBPQuery (both (total (answer ℓ))) (ℓ / 32) :=
  (total_witness hℓ).lower (by norm_num) (by norm_num)

end
end CommunicationComplexity.SBP.Counting
