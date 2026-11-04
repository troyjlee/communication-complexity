import CommunicationComplexity.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
# Certificate systems

The certificate model of nondeterministic communication. A certificate is a string of `c` bits
that both parties see. Each party checks it against its own input only. On every valid input
the answer equals the accepting value `b` exactly when some certificate passes both checks.
Only the certificate length is charged; local computation is free.

`HasCertificates P true c` is the statement `N₁(P) ≤ c`, and `HasCertificates P false c` is
`N₀(P) ≤ c`. The accepting side is always explicit. Numerical minimum costs, the rectangle-cover
characterization `N_b = ⌈log₂ max(1, C_b)⌉`, and the operational model come in Milestone 1.

See `docs/CONVENTIONS.md`, "Certificates and nondeterminism".
-/

namespace CommunicationComplexity

universe u v

variable {X : Type u} {Y : Type v}

/-- A cost-`c` certificate system for the problem `P` with accepting value `b`. Alice's and
Bob's checks are arbitrary predicates of their own input and the shared certificate. On every
valid input, `P.value x y = b` holds iff some certificate passes both checks. -/
structure CertificateSystem (P : Problem X Y) (b : Bool) (c : ℕ) where
  /-- Alice's check: depends only on her input and the certificate. -/
  checkA : X → (Fin c → Bool) → Prop
  /-- Bob's check: depends only on his input and the certificate. -/
  checkB : Y → (Fin c → Bool) → Prop
  /-- Completeness and soundness on the promise. -/
  correct : ∀ x y, (x, y) ∈ P.domain → (P.value x y = b ↔ ∃ w, checkA x w ∧ checkB y w)

/-- `P` has `b`-certificates of length `c`; for `b = true` this says `N₁(P) ≤ c`. -/
def HasCertificates (P : Problem X Y) (b : Bool) (c : ℕ) : Prop :=
  Nonempty (CertificateSystem P b c)

/-- Certificates can be lengthened: the checks ignore the extra bits. Consequently, once
`N_b(P)` is defined as the least cost, `HasCertificates P b k ↔ N_b(P) ≤ k`. -/
theorem HasCertificates.mono {P : Problem X Y} {b : Bool} {c c' : ℕ} (h : c ≤ c')
    (hc : HasCertificates P b c) : HasCertificates P b c' := by
  obtain ⟨S⟩ := hc
  let r : (Fin c' → Bool) → (Fin c → Bool) := fun w i => w (Fin.castLE h i)
  let e : (Fin c → Bool) → (Fin c' → Bool) := fun w j => if hj : (j : ℕ) < c then w ⟨j, hj⟩ else false
  have hre : ∀ w, r (e w) = w := fun w => funext fun i => by simp [r, e]
  refine ⟨{ checkA := fun x w => S.checkA x (r w)
            checkB := fun y w => S.checkB y (r w)
            correct := fun x y hxy => ?_ }⟩
  rw [S.correct x y hxy]
  constructor
  · rintro ⟨w, ha, hb⟩
    exact ⟨e w, by simpa only [hre] using ha, by simpa only [hre] using hb⟩
  · rintro ⟨w, ha, hb⟩
    exact ⟨r w, ha, hb⟩

/-- Alice can write her whole input into the certificate. If `X` embeds into `c`-bit strings,
every problem on `X × Y` has `b`-certificates of length `c`, for either accepting value. -/
theorem hasCertificates_of_embedding (P : Problem X Y) (b : Bool) {c : ℕ}
    (e : X ↪ (Fin c → Bool)) : HasCertificates P b c :=
  ⟨{ checkA := fun x w => w = e x
     checkB := fun y w => ∃ x, e x = w ∧ P.value x y = b
     correct := fun x y _ => by
       constructor
       · intro h
         exact ⟨e x, rfl, x, rfl, h⟩
       · rintro ⟨w, rfl, x', hx', h⟩
         rwa [e.injective hx'] at h }⟩

/-- Finite-input form of `hasCertificates_of_embedding`: `N_b(P) ≤ c` whenever
`|X| ≤ 2 ^ c`. -/
theorem hasCertificates_of_card_le [Fintype X] (P : Problem X Y) (b : Bool) {c : ℕ}
    (h : Fintype.card X ≤ 2 ^ c) : HasCertificates P b c := by
  obtain ⟨e⟩ : Nonempty (X ↪ (Fin c → Bool)) :=
    Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; exact h)
  exact hasCertificates_of_embedding P b e

end CommunicationComplexity
