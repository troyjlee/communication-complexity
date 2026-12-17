import CommunicationComplexity.QMA.Registers

/-!
# Expansion of fixed-schedule protocols

Each step sends a qubit by contracting the sender's outgoing register
against the receiver's incoming register. The two basis contributions
are added coherently. The sender at each step is fixed independently
of the inputs. Local spaces include idle workspace, and final local
maps can include the accepting projection.
-/

namespace CommunicationComplexity.QMA
open Matrix Finset
open scoped Kronecker
noncomputable section

variable {X Y : Type*} {A B : Type} [Fintype A] [Fintype B] {a c : ℕ}

abbrev State (X Y : Type*) (A B : Type) (a : ℕ) :=
  X → Y → Proof a → A × B → ℂ

/-- Coherent contraction along a single two-dimensional register. -/
def step (U : X → Bool → Matrix A A ℂ) (V : Y → Bool → Matrix B B ℂ)
    (F : State X Y A B a) : State X Y A B a :=
  fun x y i => ∑ m, (U x m ⊗ₖ V y m) *ᵥ F x y i

/-- Alice initially receives the witness. She and Bob share the vector ψ.
The state records the action on each witness basis vector. -/
inductive Run (ψ : A × B → ℂ) : ℕ → State X Y A B a → Prop
  | start (U : X → Matrix A (Proof a × A) ℂ) (V : Y → Matrix B B ℂ)
      (hu : ∀ x, Contraction (U x)) (hv : ∀ y, Contraction (V y)) :
      Run ψ 0 (fun x y i => (recvBlock (U x) i ⊗ₖ V y) *ᵥ ψ)
  | alice {F : State X Y A B a} {k : ℕ} (prev : Run ψ k F)
      (U : X → Matrix (Bool × A) A ℂ) (V : Y → Matrix B (Bool × B) ℂ)
      (hu : ∀ x, Contraction (U x)) (hv : ∀ y, Contraction (V y)) :
      Run ψ (k+1) (step (fun x => sendBlock (U x)) (fun y => recvBlock (V y)) F)
  | bob {F : State X Y A B a} {k : ℕ} (prev : Run ψ k F)
      (U : X → Matrix A (Bool × A) ℂ) (V : Y → Matrix (Bool × B) B ℂ)
      (hu : ∀ x, Contraction (U x)) (hv : ∀ y, Contraction (V y)) :
      Run ψ (k+1) (step (fun x => recvBlock (U x)) (fun y => sendBlock (V y)) F)

variable {ψ : A × B → ℂ} {F : State X Y A B a}

def Expanded (ψ : A × B → ℂ) (c : ℕ) (F : State X Y A B a) : Prop :=
  ∃ (L : X → Proof a → Path c → Matrix A A ℂ) (R : Y → Path c → Matrix B B ℂ),
    (∀ x i s, Contraction (L x i s)) ∧ (∀ y s, Contraction (R y s)) ∧
    ∀ x y i, F x y i = ∑ s, (L x i s ⊗ₖ R y s) *ᵥ ψ

private theorem Expanded.next (h : Expanded ψ c F) (U : X → Bool → Matrix A A ℂ)
    (V : Y → Bool → Matrix B B ℂ)
    (hu : ∀ x m, Contraction (U x m)) (hv : ∀ y m, Contraction (V y m)) :
    Expanded ψ (c+1) (step U V F) := by
  obtain ⟨L, R, hl, hr, he⟩ := h
  let e : Path (c+1) ≃ Bool × Path c :=
    Fintype.equivOfCardEq (by simp [Path, pow_succ, mul_comm])
  refine ⟨fun x i s => U x (e s).1 * L x i (e s).2, fun y s => V y (e s).1 * R y (e s).2,
    fun x i s => (hu _ _).comp (hl _ _ _), fun y s => (hv _ _).comp (hr _ _), fun x y i => ?_⟩
  let g (p : Bool × Path c) :=
    ((U x p.1 * L x i p.2) ⊗ₖ (V y p.1 * R y p.2)) *ᵥ ψ
  refine Eq.trans ?_ (Equiv.sum_comp e g).symm
  simp only [step, he, Matrix.mulVec_sum, mulVec_mulVec, ← mul_kronecker_mul,
    Fintype.sum_prod_type, g]

theorem Run.expand (h : Run ψ c F) : Expanded ψ c F := by
  induction h with
  | start U V hu hv =>
    refine ⟨fun x i _ => recvBlock (U x) i, fun y _ => V y,
      fun x i _ => (hu x).recv i, fun y _ => hv y, fun x y i => ?_⟩
    simp [Path]
  | alice _ U V hu hv ih =>
    exact ih.next _ _ (fun x m => (hu x).send m) (fun y m => (hv y).recv m)
  | bob _ U V hu hv ih =>
    exact ih.next _ _ (fun x m => (hu x).recv m) (fun y m => (hv y).send m)

/-- Any such protocol satisfies the expanded verifier model with exactly
the same accepting map, proof length and communication. -/
theorem Run.verifier (h : Run ψ c F) (hψ : energy ψ = 1) :
    ∃ V : Verifier X Y (A × B) a c, V.amplitude = F := by
  classical
  obtain ⟨L, R, hl, hr, he⟩ := h.expand
  let V : Verifier X Y (A × B) a c :=
    { prior := ψ
      unit := hψ
      left := fun x i s => L x i s ⊗ₖ (1 : Matrix B B ℂ)
      right := fun y s => (1 : Matrix A A ℂ) ⊗ₖ R y s
      left_bound := fun x i s => (hl x i s).left
      right_bound := fun y s => (hr y s).right
      local_actions := fun x y i s t => ⟨local_commute _ _, by
        rw [conjTranspose_kronecker, conjTranspose_one]
        exact local_commute _ _⟩ }
  refine ⟨V, ?_⟩
  funext x y i
  simp only [Verifier.amplitude, V, mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, he]

theorem Run.protocol {f : X → Y → Bool} (h : Run ψ c F) (hψ : energy ψ = 1)
    (hf : Verifies F f) : HasQMAProtocol f a c := by
  obtain ⟨V, he⟩ := h.verifier hψ
  refine .inl ⟨A × B, inferInstance, V, V.correct_iff.mpr ?_⟩
  rwa [he]

theorem Run.protocol_flip {f : Y → X → Bool} (h : Run ψ c F) (hψ : energy ψ = 1)
    (hf : Verifies F (flip f)) : HasQMAProtocol f a c := by
  obtain ⟨V, he⟩ := h.verifier hψ
  refine .inr ⟨A × B, inferInstance, V, V.correct_iff.mpr ?_⟩
  rwa [he]

end
end CommunicationComplexity.QMA
