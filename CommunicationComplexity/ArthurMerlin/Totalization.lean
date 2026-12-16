import CommunicationComplexity.ArthurMerlin.Basic
import Mathlib.Data.Fintype.Sum

/-!
# Removing promises by accepting failed checks

The two players may receive larger inputs, including a proposed transcript. On a
failed check the new function accepts. If all checks pass, the old promise must
hold on the projected inputs. A failed check gives Merlin another certificate
after seeing the coins. This preserves the number of seeds and both error bounds.
-/

namespace CommunicationComplexity

variable {X Y X' Y' : Type*} {P : Problem X Y} {δ ε : ℝ} {n k b : ℕ}

/-- Accept a failed check. Otherwise return the answer on the projected inputs. -/
def Problem.totalize (P : Problem X Y) (L : X' → X) (R : Y' → Y) (bad : X' → Y' → Bool) :
    Problem X' Y' :=
  Problem.total fun x y => bad x y || P.value (L x) (R y)

@[simp] theorem Problem.totalize_domain (P : Problem X Y) (L : X' → X) (R : Y' → Y)
    (bad : X' → Y' → Bool) : (P.totalize L R bad).domain = Set.univ := rfl

/-- Use either of two certificates, spending the sum of their rectangle counts. -/
theorem HasCover.or_total {f g : X → Y → Bool}
    (hf : HasCover (Problem.total f) true k) (hg : HasCover (Problem.total g) true b) :
    HasCover (Problem.total fun x y => f x y || g x y) true (k + b) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine IsCover.hasCover (R := Sum.elim F G) ⟨?_, ?_⟩ (by simp)
  · rintro (i | j) x hx y hy hv
    · exact Bool.or_eq_true_iff.mpr (.inl (hF.mono i x hx y hy hv))
    · exact Bool.or_eq_true_iff.mpr (.inr (hG.mono j x hx y hy hv))
  · intro x y hv h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨i, hi⟩ := hF.covers x y hv h
      exact ⟨.inl i, hi⟩
    · obtain ⟨j, hj⟩ := hG.covers x y hv h
      exact ⟨.inr j, hj⟩

/-- To certify that some local test accepts, name the test and Alice's view of it.
For each fixed announcement the condition on Bob's input is local to Bob. -/
theorem hasCover_local_tests {I A : Type*} [Fintype I] [Fintype A]
    {f : X → Y → Bool} (view : I → X → A) (test : I → A → Y → Prop)
    (hf : ∀ x y, f x y = true ↔ ∃ i, test i (view i x) y) :
    HasCover (Problem.total f) true (Fintype.card I * Fintype.card A) := by
  let rect : I × A → Set X × Set Y := fun p =>
    ({x | view p.1 x = p.2}, {y | test p.1 p.2 y})
  refine IsCover.hasCover (R := rect) ⟨?_, ?_⟩ (by simp)
  · rintro ⟨i, z⟩ x (hx : view i x = z) y (hy : test i z y) _
    exact (hf x y).mpr ⟨i, hx.symm ▸ hy⟩
  · intro x y _ h
    obtain ⟨i, hi⟩ := (hf x y).mp h
    exact ⟨(i, view i x), rfl, hi⟩

/-- Transfer an AM cover to a total problem. The original verifier only needs to
work when all tests pass. The extra certificates are available on every seed. -/
theorem HasAMCover.totalize (h : HasAMCover P δ ε n k) (hδ : 0 ≤ δ)
    (L : X' → X) (R : Y' → Y) {bad : X' → Y' → Bool}
    (hsound : ∀ x y, bad x y = false → (L x, R y) ∈ P.domain)
    (hbad : HasCover (Problem.total bad) true b) :
    HasAMCover (P.totalize L R bad) δ ε n (b + k) := by
  obtain ⟨μ, accept, hcov, herr⟩ := h
  refine ⟨μ, fun r x y => bad x y || accept r (L x) (R y), fun r hr => ?_, fun x y _ => ?_⟩
  · let red : (Problem.total fun x y => accept r (L x) (R y)).Reduction
        (Problem.total (accept r)) := ⟨L, R, fun _ _ _ => trivial, fun _ _ _ => rfl⟩
    exact hbad.or_total ((hcov r hr).of_reduction red)
  · cases hb : bad x y with
    | false =>
      simpa [Problem.totalize, hb] using herr (L x) (R y) (hsound x y hb)
    | true => simp [Problem.totalize, hb, hδ]

end CommunicationComplexity
