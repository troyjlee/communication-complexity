import CommunicationComplexity.Nondeterministic.Certificate
import CommunicationComplexity.Rectangle.Cover
import Mathlib.Data.Nat.Log

/-!
# Certificates are rectangle covers

A cost-`c` certificate system is the same thing as a `b`-cover by `2 ^ c` rectangles. Each
certificate `w` determines the rectangle `{x | checkA x w} × {y | checkB y w}`. Conversely, a
cover is verified by naming one of its rectangles. Hence, for finite input types, the
certificate complexity is `N_b(P) = ⌈log₂ C_b(P)⌉`, written `Nat.clog 2 (coverNumber P b)`. With
no valid `b`-inputs, `C_b = 0` and `N_b = 0`: the verifier always rejects.

## Main results

* `hasCertificates_iff_hasCover`: `HasCertificates P b c ↔ HasCover P b (2 ^ c)`;
* `certComplexity`: the least certificate length `N_b(P)` for finite input types;
* `certComplexity_eq_clog_coverNumber`: `N_b(P) = Nat.clog 2 (C_b(P))`, and the plan's form
  `certComplexity_eq_clog_max`: `N_b(P) = Nat.clog 2 (max 1 (C_b(P)))`;
* monotonicity under reductions, invariance under swapping the parties, and complement duality
  `certComplexity_compl : N_b(P.compl) = N_{!b}(P)`.
-/

namespace CommunicationComplexity

variable {X Y X' Y' : Type*} {P : Problem X Y} {b : Bool}

/-- **Certificate/cover equivalence.** `P` has `b`-certificates of length `c` iff it has a
`b`-cover by `2 ^ c` rectangles. -/
theorem hasCertificates_iff_hasCover {c : ℕ} : HasCertificates P b c ↔ HasCover P b (2 ^ c) := by
  have hcard : Fintype.card (Fin c → Bool) = 2 ^ c := by simp
  constructor
  · rintro ⟨S⟩
    refine IsCover.hasCover (R := fun w => ({x | S.checkA x w}, {y | S.checkB y w}))
      ⟨fun w x hx y hy hv => (S.correct x y hv).2 ⟨w, hx, hy⟩,
        fun x y hv hb => (S.correct x y hv).1 hb⟩ hcard.le
  · rintro ⟨R, hR⟩
    let e : (Fin c → Bool) ≃ Fin (2 ^ c) := Fintype.equivFinOfCardEq hcard
    refine ⟨{ checkA := fun x w => x ∈ (R (e w)).1
              checkB := fun y w => y ∈ (R (e w)).2
              correct := fun x y hv => ⟨fun hb => ?_, ?_⟩ }⟩
    · obtain ⟨i, hx, hy⟩ := hR.covers x y hv hb
      exact ⟨e.symm i, by simpa using hx, by simpa using hy⟩
    · rintro ⟨w, hx, hy⟩
      exact hR.mono (e w) x hx y hy hv

theorem exists_hasCertificates [Finite X] [Finite Y] (P : Problem X Y) (b : Bool) :
    ∃ c, HasCertificates P b c := by
  obtain ⟨k, hk⟩ := exists_hasCover P b
  exact ⟨k, hasCertificates_iff_hasCover.2 (hk.mono Nat.lt_two_pow_self.le)⟩

open Classical in
/-- The certificate complexity `N_b(P)`: the least length of a `b`-certificate system. It is
defined for finite input types, where `exists_hasCertificates` provides one. `N₁` is
`certComplexity P true` and `N₀` is `certComplexity P false`. -/
noncomputable def certComplexity [Finite X] [Finite Y] (P : Problem X Y) (b : Bool) : ℕ :=
  Nat.find (exists_hasCertificates P b)

section certComplexity

variable [Finite X] [Finite Y]

theorem hasCertificates_certComplexity (P : Problem X Y) (b : Bool) :
    HasCertificates P b (certComplexity P b) := by
  classical
  exact Nat.find_spec (exists_hasCertificates P b)

theorem certComplexity_le {c : ℕ} (h : HasCertificates P b c) : certComplexity P b ≤ c := by
  classical
  exact Nat.find_min' (exists_hasCertificates P b) h

theorem hasCertificates_iff_certComplexity_le {c : ℕ} :
    HasCertificates P b c ↔ certComplexity P b ≤ c :=
  ⟨certComplexity_le, fun h => (hasCertificates_certComplexity P b).mono h⟩

/-- **`N_b = ⌈log₂ C_b⌉`.** The certificate complexity is the binary ceiling logarithm of the
cover number. -/
theorem certComplexity_eq_clog_coverNumber (P : Problem X Y) (b : Bool) :
    certComplexity P b = Nat.clog 2 (coverNumber P b) := by
  apply le_antisymm
  · apply certComplexity_le
    rw [hasCertificates_iff_hasCover, hasCover_iff_coverNumber_le]
    exact Nat.le_pow_clog Nat.one_lt_two _
  · have h := hasCertificates_certComplexity P b
    rw [hasCertificates_iff_hasCover, hasCover_iff_coverNumber_le] at h
    exact Nat.clog_le_of_le_pow h

/-- The plan's form of `certComplexity_eq_clog_coverNumber`: `N_b = ⌈log₂ max(1, C_b)⌉`. -/
theorem certComplexity_eq_clog_max (P : Problem X Y) (b : Bool) :
    certComplexity P b = Nat.clog 2 (max 1 (coverNumber P b)) := by
  rw [certComplexity_eq_clog_coverNumber]
  rcases Nat.eq_zero_or_pos (coverNumber P b) with h | h
  · simp [h]
  · rw [max_eq_right h]

/-- With no valid `b`-inputs, the always-rejecting verifier uses no certificate bits. -/
theorem certComplexity_eq_zero_of_forall_ne (h : ∀ x y, (x, y) ∈ P.domain → P.value x y ≠ b) :
    certComplexity P b = 0 := by
  rw [certComplexity_eq_clog_coverNumber, coverNumber_eq_zero_iff.2 h, Nat.clog_zero_right]

theorem certComplexity_le_of_reduction [Finite X'] [Finite Y'] {Q : Problem X' Y'}
    (r : P.Reduction Q) : certComplexity P b ≤ certComplexity Q b :=
  certComplexity_le ((hasCertificates_certComplexity Q b).of_reduction r)

theorem certComplexity_swap : certComplexity P.swap b = certComplexity P b :=
  le_antisymm (certComplexity_le (hasCertificates_swap_iff.2 (hasCertificates_certComplexity P b)))
    (certComplexity_le (hasCertificates_swap_iff.1 (hasCertificates_certComplexity P.swap b)))

/-- **Complement duality**: `N_b(P.compl) = N_{!b}(P)`; for example `N₁(P.compl) = N₀(P)`. -/
theorem certComplexity_compl : certComplexity P.compl b = certComplexity P (!b) :=
  le_antisymm
    (certComplexity_le (hasCertificates_compl_iff.2 (hasCertificates_certComplexity P (!b))))
    (certComplexity_le (hasCertificates_compl_iff.1 (hasCertificates_certComplexity P.compl b)))

end certComplexity

end CommunicationComplexity
