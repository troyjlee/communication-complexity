import CommunicationComplexity.ArthurMerlin.Classes
import CommunicationComplexity.Protocol.Transcript

/-!
# AM with an interactive verifier

Merlin sees the public seed and sends an `a`-bit string. The players then
communicate at most `c` bits using the library's deterministic protocol trees.
A cover gives this model with just two bits of verification. Conversely, the
proof and accepting transcript together index an accepting rectangle.
-/

namespace CommunicationComplexity

variable {X Y : Type*} {P : Problem X Y} {δ ε : ℝ} {a c : ℕ}

/-- Acceptance when the prover knows the seed and both inputs. -/
noncomputable def amAccept (V : (Fin a → Bool) → Protocol X Y Bool) (x : X) (y : Y) : Bool :=
  decide (∃ w, (V w).run x y = true)

/-- The proof is chosen separately for each public seed. Both players see the output. -/
def HasAMVerifier (P : Problem X Y) (δ ε : ℝ) (a c : ℕ) : Prop :=
  ∃ (n : ℕ) (μ : FinDist (Fin n)) (V : Fin n → (Fin a → Bool) → Protocol X Y Bool),
    (∀ r, μ.prob r ≠ 0 → ∀ w, (V r w).depth ≤ c) ∧
    ∀ x y, (x, y) ∈ P.domain →
      μ.eventMass {r | amAccept (V r) x y ≠ P.value x y} ≤ if P.value x y then δ else ε

/-- Alice and Bob each announce whether their local part of the proof checks out. -/
theorem HasAMProtocol.verifier (h : HasAMProtocol P δ ε a) : HasAMVerifier P δ ε a 2 := by
  classical
  obtain ⟨n, μ, A, hc, herr⟩ := h
  have aux (r : Fin n) : ∃ V : (Fin a → Bool) → Protocol X Y Bool,
      (∀ w, (V w).depth ≤ 2) ∧ (μ.prob r ≠ 0 → ∀ x y, amAccept V x y = A r x y) := by
    by_cases hr : μ.prob r = 0
    · exact ⟨fun _ => .output false, fun _ => by simp [Protocol.depth], by simp [hr]⟩
    obtain ⟨S⟩ := hasCertificates_iff_hasCover.2 (hc r hr)
    let V : (Fin a → Bool) → Protocol X Y Bool := fun w =>
      .alice (fun x => decide (S.checkA x w)) fun u =>
        .bob (fun y => decide (S.checkB y w)) fun v => .output (u && v)
    refine ⟨V, fun _ => by simp [V, Protocol.depth], fun _ x y => ?_⟩
    have hs : A r x y = true ↔ ∃ w, S.checkA x w ∧ S.checkB y w := S.correct x y trivial
    apply Bool.eq_iff_iff.mpr
    simp only [amAccept, decide_eq_true_eq, V, Protocol.run, Bool.and_eq_true, hs]
  choose V hd hv using aux
  refine ⟨n, μ, V, fun r _ => hd r, fun x y hp => ?_⟩
  have he : μ.eventMass {r | amAccept (V r) x y ≠ P.value x y} =
      μ.eventMass {r | A r x y ≠ P.value x y} := by
    let T := {r | μ.prob r ≠ 0}
    have ht : ∀ r, μ.prob r ≠ 0 → r ∈ T := fun _ hr => hr
    rw [← μ.eventMass_inter_of_support ht, ← μ.eventMass_inter_of_support
      (S := {r | A r x y ≠ P.value x y}) ht]
    congr 1
    ext r
    by_cases hr : μ.prob r = 0
    · simp [T, hr]
    · simp [T, hr, hv r hr]
  exact he.le.trans (herr x y hp)

/-- Index each accepting rectangle by a proof and an accepting transcript. -/
theorem HasAMVerifier.protocol (h : HasAMVerifier P δ ε a c) : HasAMProtocol P δ ε (a + c) := by
  classical
  obtain ⟨n, μ, V, hd, herr⟩ := h
  refine ⟨n, μ, fun r => amAccept (V r), fun r hr => ?_, herr⟩
  have aux (w : Fin a → Bool) : HasCover (Problem.total (V r w).run) true (2 ^ c) :=
    hasCover_of_hasProtocol ⟨V r w, hd r hr w, fun _ _ _ => rfl⟩ true
  choose R hR using aux
  let T : ((Fin a → Bool) × Fin (2 ^ c)) → Set X × Set Y := fun i => R i.1 i.2
  refine IsCover.hasCover (R := T) ⟨?_, ?_⟩ (by simp [pow_add])
  · rintro ⟨w, i⟩ x hx y hy _
    exact decide_eq_true (show ∃ v, (V r v).run x y = true from
      ⟨w, (hR w).mono i x hx y hy trivial⟩)
  · intro x y _ hxy
    obtain ⟨w, hw⟩ := of_decide_eq_true hxy
    obtain ⟨i, hi⟩ := (hR w).covers x y trivial hw
    exact ⟨(w, i), hi⟩

namespace ArthurMerlin
open Filter

/-- The total separation holds when both proofs are bit strings and both
verifiers are interactive public-output protocols. -/
theorem total_separation_verifier {N : ℕ} (hN : 2 ^ 1704 ≤ N) :
    ∃ F : (Fin N → Bool) → (Fin N → Bool) → Bool,
      HasAMVerifier (Problem.total F) 0 (1 / 4) (3 * Nat.clog 2 N) 2 ∧
      ∀ a c, HasMAProtocol (Problem.total F) (1 / 3) a c →
        N < (1024 * (a + c + 2)) ^ 36 := by
  obtain ⟨F, ham, hma⟩ := total_separation hN
  exact ⟨F, ham.verifier, hma⟩

/-- Counting all communication in the AM protocol gives the same class. -/
theorem inAM_iff_verifier (F : Family) :
    InAM F ↔ ∃ C k : ℕ, ∀ᶠ N in atTop,
      ∃ a c, a + c ≤ C * Nat.clog 2 N ^ k ∧
        HasAMVerifier (Problem.total (F N)) (1 / 3) (1 / 3) a c := by
  constructor
  · rintro ⟨C, k, h⟩
    refine ⟨C + 2, k, ?_⟩
    filter_upwards [h, eventually_gt_atTop 1] with N hN hn
    refine ⟨_, _, ?_, hN.verifier⟩
    have : 1 ≤ Nat.clog 2 N ^ k := Nat.one_le_pow _ _ (Nat.clog_pos Nat.one_lt_two hn)
    rw [add_mul]
    omega
  · rintro ⟨C, k, h⟩
    refine ⟨C, k, h.mono ?_⟩
    rintro N ⟨a, c, hac, hv⟩
    exact hv.protocol.mono_cost hac

end ArthurMerlin
end CommunicationComplexity
