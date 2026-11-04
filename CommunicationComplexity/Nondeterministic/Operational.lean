import CommunicationComplexity.Protocol.Transcript
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Operational nondeterministic protocols

In the operational model the parties guess bits and then run a protocol. A
`NondetProtocol X Y m d` guesses `m` bits; each guess `g` selects a deterministic public-output
protocol of depth at most `d`. The input is accepted when some guess leads to output `true`.
Both the guessed and the communicated bits are charged: `HasNondetProtocol P b c` asks for
`m + d ≤ c`, with acceptance meaning `P.value x y = b` on every valid input.

The two models agree up to an additive constant (plan §2, "Nondeterminism and rectangle
covers"):

* `hasNondetProtocol_of_hasCertificates`: certificates of length `c` give cost `c + 2`. The
  guess is the certificate, Alice and Bob each send their check bit, and the leaf outputs
  their conjunction publicly.
* `hasCertificates_of_hasNondetProtocol`: cost `c` gives certificates of length `c`. Each guess
  and each accepting transcript give a rectangle, at most `2^m · 2^d` of them.

So `N_b(P) ≤ nondetComplexity P b ≤ N_b(P) + 2`. The certificate model's equality
`N_b = ⌈log₂ C_b⌉` is exact; the operational model charges the verification bits too.
-/

namespace CommunicationComplexity

open Protocol

variable {X Y X' Y' : Type*}

/-- A nondeterministic protocol: a guess of `m` bits selects a deterministic public-output
protocol of depth at most `d`. -/
structure NondetProtocol (X Y : Type*) (m d : ℕ) where
  /-- The protocol run after guessing `g`. -/
  proto : (Fin m → Bool) → Protocol X Y Bool
  /-- Every guessed protocol has depth at most `d`. -/
  depth_le : ∀ g, (proto g).depth ≤ d

/-- Some guess leads to output `true`. -/
def NondetProtocol.Accepts {m d : ℕ} (π : NondetProtocol X Y m d) (x : X) (y : Y) : Prop :=
  ∃ g, (π.proto g).run x y = true

/-- `P` has a nondeterministic protocol of total cost at most `c`, guessed plus communicated
bits, accepting exactly the valid inputs with value `b`. -/
def HasNondetProtocol (P : Problem X Y) (b : Bool) (c : ℕ) : Prop :=
  ∃ m d, m + d ≤ c ∧ ∃ π : NondetProtocol X Y m d,
    ∀ x y, (x, y) ∈ P.domain → (P.value x y = b ↔ π.Accepts x y)

variable {P : Problem X Y} {b : Bool}

theorem HasNondetProtocol.mono {c c' : ℕ} (h : c ≤ c') (hc : HasNondetProtocol P b c) :
    HasNondetProtocol P b c' := by
  obtain ⟨m, d, hmd, π, hπ⟩ := hc
  exact ⟨m, d, hmd.trans h, π, hπ⟩

/-- **Certificates to protocols, with two extra bits.** The guess is the certificate, Alice and
Bob each announce whether their check passes, and the leaf outputs the conjunction. -/
theorem hasNondetProtocol_of_hasCertificates {c : ℕ} (h : HasCertificates P b c) :
    HasNondetProtocol P b (c + 2) := by
  classical
  obtain ⟨S⟩ := h
  let π : NondetProtocol X Y c 2 :=
    { proto := fun w => alice (fun x => decide (S.checkA x w)) fun β₁ =>
        bob (fun y => decide (S.checkB y w)) fun β₂ => output (β₁ && β₂)
      depth_le := fun w => by simp [depth] }
  refine ⟨c, 2, le_rfl, π, fun x y hv => ?_⟩
  rw [S.correct x y hv]
  simp [NondetProtocol.Accepts, π, run]

/-- **Protocols to certificates, losing nothing.** Each guess `g` and each accepting transcript
of `π.proto g` give a `b`-monochromatic rectangle. There are at most `2^m · 2^d ≤ 2^c` of them,
so `P` has `b`-certificates of length `c`. -/
theorem hasCertificates_of_hasNondetProtocol {c : ℕ} (h : HasNondetProtocol P b c) :
    HasCertificates P b c := by
  obtain ⟨m, d, hmd, π, hπ⟩ := h
  rw [hasCertificates_iff_hasCover]
  let R : (Σ g : Fin m → Bool, (π.proto g).paths) → Set X × Set Y := fun gt =>
    ({x | ∃ y, (π.proto gt.1).transcript x y = gt.2.1 ∧ (π.proto gt.1).run x y = true},
      {y | ∃ x, (π.proto gt.1).transcript x y = gt.2.1 ∧ (π.proto gt.1).run x y = true})
  refine IsCover.hasCover (R := R) ⟨?_, ?_⟩ ?_
  · rintro ⟨g, t⟩ x ⟨y₀, hx, hxb⟩ y ⟨x₀, hy, -⟩ hv
    have hcross := (π.proto g).transcript_cross (hx.trans hy.symm)
    have hrun : (π.proto g).run x y = true :=
      ((π.proto g).run_eq_of_transcript_eq hcross).trans hxb
    exact (hπ x y hv).2 ⟨g, hrun⟩
  · intro x y hv hb
    obtain ⟨g, hg⟩ := (hπ x y hv).1 hb
    exact ⟨⟨g, (π.proto g).transcript x y, (π.proto g).transcript_mem_paths x y⟩,
      ⟨y, rfl, hg⟩, ⟨x, rfl, hg⟩⟩
  · calc Fintype.card (Σ g : Fin m → Bool, (π.proto g).paths)
        = ∑ g, (π.proto g).paths.card := by simp [Fintype.card_sigma]
      _ ≤ ∑ _g : Fin m → Bool, 2 ^ d := Finset.sum_le_sum fun g _ =>
          ((π.proto g).card_paths_le).trans (Nat.pow_le_pow_right (by decide) (π.depth_le g))
      _ = 2 ^ m * 2 ^ d := by simp
      _ = 2 ^ (m + d) := (pow_add 2 m d).symm
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hmd

/-- A deterministic protocol is a nondeterministic one that guesses nothing. -/
theorem HasProtocol.hasNondetProtocol {c : ℕ} (h : HasProtocol P c) (b : Bool) :
    HasNondetProtocol P b c := by
  obtain ⟨π, hd, hπ⟩ := h
  refine ⟨0, c, by simp, ⟨fun _ => π.map (fun o => o == b), fun _ => by simpa using hd⟩,
    fun x y hv => ?_⟩
  simp [NondetProtocol.Accepts, hπ x y hv]

/-- Nondeterministic protocols pull back along local reductions. -/
theorem HasNondetProtocol.of_reduction {Q : Problem X' Y'} (r : P.Reduction Q) {c : ℕ}
    (h : HasNondetProtocol Q b c) : HasNondetProtocol P b c := by
  obtain ⟨m, d, hmd, π, hπ⟩ := h
  refine ⟨m, d, hmd, ⟨fun g => (π.proto g).comap r.mapA r.mapB, fun g => by
    simpa using π.depth_le g⟩, fun x y hv => ?_⟩
  rw [← r.value_eq x y hv, hπ _ _ (r.valid x y hv)]
  simp [NondetProtocol.Accepts]

/-- Exchange the parties in every guessed protocol. -/
def NondetProtocol.swap {m d : ℕ} (π : NondetProtocol X Y m d) : NondetProtocol Y X m d where
  proto g := (π.proto g).swap
  depth_le g := by rw [Protocol.depth_swap]; exact π.depth_le g

@[simp] theorem NondetProtocol.accepts_swap {m d : ℕ} (π : NondetProtocol X Y m d) (x : X)
    (y : Y) : π.swap.Accepts y x ↔ π.Accepts x y := by
  simp [NondetProtocol.Accepts, NondetProtocol.swap]

theorem HasNondetProtocol.swap {c : ℕ} (h : HasNondetProtocol P b c) :
    HasNondetProtocol P.swap b c := by
  obtain ⟨m, d, hmd, π, hπ⟩ := h
  exact ⟨m, d, hmd, π.swap, fun y x hv => by simpa using hπ x y hv⟩

theorem hasNondetProtocol_swap_iff {c : ℕ} : HasNondetProtocol P.swap b c ↔ HasNondetProtocol P b c :=
  ⟨fun h => h.swap, fun h => h.swap⟩

/-- Accepting the valid inputs of `P.compl` with value `b` is accepting those of `P` with value
`!b`; the same protocol works. -/
theorem HasNondetProtocol.compl {c : ℕ} (h : HasNondetProtocol P b c) :
    HasNondetProtocol P.compl (!b) c := by
  obtain ⟨m, d, hmd, π, hπ⟩ := h
  refine ⟨m, d, hmd, π, fun x y hv => ?_⟩
  rw [← hπ x y hv, Problem.compl_value]
  cases P.value x y <;> cases b <;> decide

theorem hasNondetProtocol_compl_iff {c : ℕ} :
    HasNondetProtocol P.compl b c ↔ HasNondetProtocol P (!b) c :=
  ⟨fun h => by simpa using h.compl, fun h => by simpa using h.compl⟩

theorem exists_hasNondetProtocol [Finite X] [Finite Y] (P : Problem X Y) (b : Bool) :
    ∃ c, HasNondetProtocol P b c := by
  obtain ⟨c, hc⟩ := exists_hasCertificates P b
  exact ⟨c + 2, hasNondetProtocol_of_hasCertificates hc⟩

open Classical in
/-- The operational nondeterministic complexity: the least total cost of a nondeterministic
protocol accepting exactly the valid inputs with value `b`. -/
noncomputable def nondetComplexity [Finite X] [Finite Y] (P : Problem X Y) (b : Bool) : ℕ :=
  Nat.find (exists_hasNondetProtocol P b)

theorem certComplexity_le_nondetComplexity [Finite X] [Finite Y] (P : Problem X Y) (b : Bool) :
    certComplexity P b ≤ nondetComplexity P b := by
  classical
  exact certComplexity_le (hasCertificates_of_hasNondetProtocol
    (Nat.find_spec (exists_hasNondetProtocol P b)))

theorem nondetComplexity_le_certComplexity_add_two [Finite X] [Finite Y] (P : Problem X Y)
    (b : Bool) : nondetComplexity P b ≤ certComplexity P b + 2 := by
  classical
  exact Nat.find_min' (exists_hasNondetProtocol P b)
    (hasNondetProtocol_of_hasCertificates (hasCertificates_certComplexity P b))

end CommunicationComplexity
