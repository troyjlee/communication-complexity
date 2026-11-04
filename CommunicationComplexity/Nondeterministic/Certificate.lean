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

section Operations

variable {X' : Type*} {Y' : Type*} {P : Problem X Y} {b : Bool} {c : ℕ}

/-- Certificates pull back along local reductions: each party applies its map before checking. -/
theorem HasCertificates.of_reduction {Q : Problem X' Y'} (r : P.Reduction Q)
    (h : HasCertificates Q b c) : HasCertificates P b c := by
  obtain ⟨S⟩ := h
  refine ⟨{ checkA := fun x w => S.checkA (r.mapA x) w
            checkB := fun y w => S.checkB (r.mapB y) w
            correct := fun x y hv => ?_ }⟩
  rw [← r.value_eq x y hv]
  exact S.correct _ _ (r.valid x y hv)

/-- Exchanging the parties exchanges the two checks. -/
def CertificateSystem.swap (S : CertificateSystem P b c) : CertificateSystem P.swap b c where
  checkA y w := S.checkB y w
  checkB x w := S.checkA x w
  correct y x hv := by
    rw [Problem.swap_value, S.correct x y hv]
    exact exists_congr fun _ => and_comm

theorem hasCertificates_swap_iff : HasCertificates P.swap b c ↔ HasCertificates P b c :=
  ⟨fun ⟨S⟩ => ⟨S.swap⟩, fun ⟨S⟩ => ⟨S.swap⟩⟩

/-- **Complement duality.** `b`-certificates for the complement are `!b`-certificates for `P`;
in particular `N₁(P.compl) = N₀(P)`. -/
theorem hasCertificates_compl_iff : HasCertificates P.compl b c ↔ HasCertificates P (!b) c := by
  have key : ∀ x y, (P.compl.value x y = b ↔ P.value x y = !b) := by
    intro x y
    rw [Problem.compl_value]
    generalize P.value x y = v
    cases v <;> cases b <;> decide
  constructor
  · rintro ⟨S⟩
    exact ⟨{ checkA := S.checkA, checkB := S.checkB
             correct := fun x y hv => (key x y).symm.trans (S.correct x y hv) }⟩
  · rintro ⟨S⟩
    exact ⟨{ checkA := S.checkA, checkB := S.checkB
             correct := fun x y hv => (key x y).trans (S.correct x y hv) }⟩

end Operations

end CommunicationComplexity
