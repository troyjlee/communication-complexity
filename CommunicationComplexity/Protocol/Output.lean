import CommunicationComplexity.Protocol.Deterministic

/-!
# Output conventions and one-way protocols

The core model (`Protocol`) has public output: a leaf names the answer and both parties know
it. Here the answer is produced locally instead. An `LProtocol` leaf is either Alice outputting
a function of her input or Bob outputting a function of his.

* `ReceiverOutputs` is the paper's convention: only the receiver of the last message outputs.
  With no message at all, either party may output.
* `hasReceiverProtocol_of_hasProtocol`: public output of depth `c` gives receiver output of
  depth `c`, since the receiver outputs the leaf's constant.
* `hasProtocol_of_hasReceiverProtocol`: receiver output of depth `c` gives public output of
  depth `c + 1`, since the outputting party announces its answer bit.
* **One-way protocols** (`IsOneWay`): only Alice speaks, and Bob outputs. One-way is a
  restriction on who speaks, not on depth. `hasOneWayProtocol_of_factor`: if the answer depends
  on Alice's input only through `φ x`, whose values embed into `c` bits, cost `c` suffices.

The complexities are named by these predicates (`HasProtocol`, `HasReceiverProtocol`,
`HasOneWayProtocol`), so the output convention is always visible.
-/

namespace CommunicationComplexity

universe u v w

/-- A protocol tree whose leaves are local outputs: `outA f` means Alice outputs `f x`, and
`outB g` means Bob outputs `g y`. -/
inductive LProtocol (X : Type u) (Y : Type v) (O : Type w) : Type (max u v w) where
  /-- Alice outputs `f x`. -/
  | outA (f : X → O)
  /-- Bob outputs `g y`. -/
  | outB (g : Y → O)
  /-- Alice sends `f x`; continue with `next (f x)`. -/
  | alice (f : X → Bool) (next : Bool → LProtocol X Y O)
  /-- Bob sends `g y`; continue with `next (g y)`. -/
  | bob (g : Y → Bool) (next : Bool → LProtocol X Y O)

namespace LProtocol

variable {X : Type u} {Y : Type v} {O : Type w}

/-- The output on input `(x, y)`. -/
def run : LProtocol X Y O → X → Y → O
  | outA f, x, _ => f x
  | outB g, _, y => g y
  | alice f next, x, y => (next (f x)).run x y
  | bob g next, x, y => (next (g y)).run x y

/-- The depth: the worst-case number of bits sent. -/
def depth : LProtocol X Y O → ℕ
  | outA _ => 0
  | outB _ => 0
  | alice _ next => max (next false).depth (next true).depth + 1
  | bob _ next => max (next false).depth (next true).depth + 1

/-- **The paper's convention**: only the receiver of the last message outputs. The argument
records who spoke last: `some false` for Alice (so Bob must output), `some true` for Bob, and
`none` before any message. -/
def ReceiverOutputs : Option Bool → LProtocol X Y O → Prop
  | some false, outA _ => False
  | some true, outB _ => False
  | _, outA _ => True
  | _, outB _ => True
  | _, alice _ next => ∀ β, ReceiverOutputs (some false) (next β)
  | _, bob _ next => ∀ β, ReceiverOutputs (some true) (next β)

/-- One-way from Alice to Bob: every message is Alice's, and Bob outputs. -/
def IsOneWay : LProtocol X Y O → Prop
  | outA _ => False
  | outB _ => True
  | alice _ next => ∀ β, IsOneWay (next β)
  | bob _ _ => False

/-- A one-way protocol obeys the receiver convention. -/
theorem IsOneWay.receiverOutputs : ∀ {π : LProtocol X Y O} (_ : π.IsOneWay) (last : Option Bool),
    last ≠ some true → π.ReceiverOutputs last
  | outA _, h, _, _ => h.elim
  | outB _, _, none, _ => trivial
  | outB _, _, some false, _ => trivial
  | outB _, _, some true, hl => (hl rfl).elim
  | alice _ next, h, last, _ => by
      rcases last with _ | ⟨_ | _⟩ <;>
        exact fun β => IsOneWay.receiverOutputs (h β) (some false) (by simp)
  | bob _ _, h, _, _ => h.elim

/-- Publish the answer: the outputting party sends its answer bit, which becomes a public leaf.
This costs one extra bit. -/
def publish : LProtocol X Y Bool → Protocol X Y Bool
  | outA f => .alice f fun β => .output β
  | outB g => .bob g fun β => .output β
  | alice f next => .alice f fun β => (next β).publish
  | bob g next => .bob g fun β => (next β).publish

theorem run_publish (π : LProtocol X Y Bool) (x : X) (y : Y) : π.publish.run x y = π.run x y := by
  induction π with
  | outA f => rfl
  | outB g => rfl
  | alice f next ih => exact ih _
  | bob g next ih => exact ih _

theorem depth_publish (π : LProtocol X Y Bool) : π.publish.depth ≤ π.depth + 1 := by
  induction π with
  | outA f => simp [publish, Protocol.depth, depth]
  | outB g => simp [publish, Protocol.depth, depth]
  | alice f next ih =>
    simp only [publish, Protocol.depth, depth]
    have h0 := ih false
    have h1 := ih true
    omega
  | bob g next ih =>
    simp only [publish, Protocol.depth, depth]
    have h0 := ih false
    have h1 := ih true
    omega

end LProtocol

namespace Protocol

variable {X : Type u} {Y : Type v} {O : Type w}

/-- Turn a public-output protocol into a local-output one. At a leaf the receiver of the last
message outputs the leaf's constant; with no message, Alice does. -/
def toLocal : Option Bool → Protocol X Y O → LProtocol X Y O
  | some false, output o => .outB fun _ => o
  | _, output o => .outA fun _ => o
  | _, alice f next => .alice f fun β => toLocal (some false) (next β)
  | _, bob g next => .bob g fun β => toLocal (some true) (next β)

theorem run_toLocal (π : Protocol X Y O) (last : Option Bool) (x : X) (y : Y) :
    (π.toLocal last).run x y = π.run x y := by
  induction π generalizing last with
  | output o => cases last with
    | none => rfl
    | some b => cases b <;> rfl
  | alice f next ih => rcases last with _ | ⟨_ | _⟩ <;> exact ih _ _
  | bob g next ih => rcases last with _ | ⟨_ | _⟩ <;> exact ih _ _

theorem depth_toLocal (π : Protocol X Y O) (last : Option Bool) :
    (π.toLocal last).depth = π.depth := by
  induction π generalizing last with
  | output o => cases last with
    | none => rfl
    | some b => cases b <;> rfl
  | alice f next ih => rcases last with _ | ⟨_ | _⟩ <;> simp [toLocal, LProtocol.depth, depth, ih]
  | bob g next ih => rcases last with _ | ⟨_ | _⟩ <;> simp [toLocal, LProtocol.depth, depth, ih]

theorem receiverOutputs_toLocal (π : Protocol X Y O) (last : Option Bool) :
    (π.toLocal last).ReceiverOutputs last := by
  induction π generalizing last with
  | output o => cases last with
    | none => trivial
    | some b => cases b <;> trivial
  | alice f next ih => rcases last with _ | ⟨_ | _⟩ <;> exact fun β => ih β _
  | bob g next ih => rcases last with _ | ⟨_ | _⟩ <;> exact fun β => ih β _

end Protocol

open LProtocol

variable {X Y : Type*} {P : Problem X Y}

/-- `P` has a protocol of depth at most `c` obeying the receiver convention. -/
def HasReceiverProtocol (P : Problem X Y) (c : ℕ) : Prop :=
  ∃ π : LProtocol X Y Bool, π.depth ≤ c ∧ π.ReceiverOutputs none ∧
    ∀ x y, (x, y) ∈ P.domain → π.run x y = P.value x y

/-- `P` has a one-way protocol of depth at most `c`: only Alice speaks, and Bob outputs. -/
def HasOneWayProtocol (P : Problem X Y) (c : ℕ) : Prop :=
  ∃ π : LProtocol X Y Bool, π.depth ≤ c ∧ π.IsOneWay ∧
    ∀ x y, (x, y) ∈ P.domain → π.run x y = P.value x y

/-- **Public output to receiver output, at no cost.** -/
theorem hasReceiverProtocol_of_hasProtocol {c : ℕ} (h : HasProtocol P c) :
    HasReceiverProtocol P c := by
  obtain ⟨π, hd, hπ⟩ := h
  refine ⟨π.toLocal none, by rw [Protocol.depth_toLocal]; exact hd,
    π.receiverOutputs_toLocal none, fun x y hv => ?_⟩
  rw [Protocol.run_toLocal]
  exact hπ x y hv

/-- **Receiver output to public output, with one extra bit**: the receiver announces its
answer. -/
theorem hasProtocol_of_hasReceiverProtocol {c : ℕ} (h : HasReceiverProtocol P c) :
    HasProtocol P (c + 1) := by
  obtain ⟨π, hd, -, hπ⟩ := h
  refine ⟨π.publish, (depth_publish π).trans (by omega), fun x y hv => ?_⟩
  rw [run_publish]
  exact hπ x y hv

/-- A one-way protocol is a receiver-output protocol. -/
theorem HasOneWayProtocol.hasReceiverProtocol {c : ℕ} (h : HasOneWayProtocol P c) :
    HasReceiverProtocol P c := by
  obtain ⟨π, hd, h1, hπ⟩ := h
  exact ⟨π, hd, h1.receiverOutputs none (by simp), hπ⟩

namespace LProtocol

variable {X : Type u} {Y : Type v}

/-- Alice announces `enc x` bit by bit, and then Bob outputs `out w y` for the announced string
`w`. -/
def aliceSendsThenBob : (c : ℕ) → (X → Fin c → Bool) → ((Fin c → Bool) → Y → Bool) →
    LProtocol X Y Bool
  | 0, _, out => .outB (out Fin.elim0)
  | c + 1, enc, out => .alice (fun x => enc x 0) fun β =>
      aliceSendsThenBob c (fun x i => enc x i.succ) fun w => out (Fin.cons β w)

theorem run_aliceSendsThenBob (c : ℕ) (enc : X → Fin c → Bool) (out : (Fin c → Bool) → Y → Bool)
    (x : X) (y : Y) : (aliceSendsThenBob c enc out).run x y = out (enc x) y := by
  induction c with
  | zero =>
    simp only [aliceSendsThenBob, run]
    congr 1
    exact Subsingleton.elim _ _
  | succ c ih =>
    simp only [aliceSendsThenBob, run]
    rw [ih]
    congr 1
    exact Fin.cons_self_tail (enc x)

theorem depth_aliceSendsThenBob (c : ℕ) (enc : X → Fin c → Bool)
    (out : (Fin c → Bool) → Y → Bool) : (aliceSendsThenBob c enc out).depth ≤ c := by
  induction c with
  | zero => simp [aliceSendsThenBob, depth]
  | succ c ih =>
    simp only [aliceSendsThenBob, depth]
    have h0 := ih (fun x i => enc x i.succ) (fun w => out (Fin.cons false w))
    have h1 := ih (fun x i => enc x i.succ) (fun w => out (Fin.cons true w))
    omega

theorem isOneWay_aliceSendsThenBob (c : ℕ) (enc : X → Fin c → Bool)
    (out : (Fin c → Bool) → Y → Bool) : (aliceSendsThenBob c enc out).IsOneWay := by
  induction c with
  | zero => trivial
  | succ c ih => exact fun β => ih _ _

end LProtocol

/-- **One-way: Alice sends a sufficient statistic.** If, on valid inputs, the answer depends on
Alice's input only through `φ x`, and the values of `φ` embed into `c`-bit strings, then a
one-way protocol of cost `c` exists. -/
theorem hasOneWayProtocol_of_factor {Z : Type*} (P : Problem X Y) (φ : X → Z) {c : ℕ}
    (e : Z ↪ (Fin c → Bool))
    (hφ : ∀ x x' y, φ x = φ x' → (x, y) ∈ P.domain → (x', y) ∈ P.domain →
      P.value x y = P.value x' y) :
    HasOneWayProtocol P c := by
  classical
  let out : (Fin c → Bool) → Y → Bool := fun w y =>
    if h : ∃ x, e (φ x) = w ∧ (x, y) ∈ P.domain then P.value h.choose y else false
  refine ⟨aliceSendsThenBob c (fun x => e (φ x)) out, depth_aliceSendsThenBob _ _ _,
    isOneWay_aliceSendsThenBob _ _ _, fun x y hv => ?_⟩
  rw [run_aliceSendsThenBob]
  have h : ∃ x', e (φ x') = e (φ x) ∧ (x', y) ∈ P.domain := ⟨x, rfl, hv⟩
  have hspec := h.choose_spec
  simp only [out, dite_eq_left h]
  exact hφ _ _ _ (e.injective hspec.1) hspec.2 hv

/-- Alice sends her whole input: one-way cost `c` whenever `|X| ≤ 2 ^ c`. -/
theorem hasOneWayProtocol_of_card_le [Fintype X] (P : Problem X Y) {c : ℕ}
    (h : Fintype.card X ≤ 2 ^ c) : HasOneWayProtocol P c := by
  obtain ⟨e⟩ : Nonempty (X ↪ (Fin c → Bool)) :=
    Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; exact h)
  exact hasOneWayProtocol_of_factor P id e fun x x' y hxx' _ _ => by rw [show x = x' from hxx']

end CommunicationComplexity
