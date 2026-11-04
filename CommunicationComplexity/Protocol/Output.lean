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

/-- One-way from Bob to Alice: every message is Bob's, and Alice outputs. Swapping the parties
exchanges it with `IsOneWay` (`isOneWay_swap`). -/
def IsOneWayFromBob : LProtocol X Y O → Prop
  | outA _ => True
  | outB _ => False
  | alice _ _ => False
  | bob _ next => ∀ β, IsOneWayFromBob (next β)

/-! ### Reductions, output maps and swapping -/

variable {X' Y' O' : Type*}

/-- Precompose with local maps: Alice applies `f` and Bob applies `g` first. -/
def comap (f : X' → X) (g : Y' → Y) : LProtocol X Y O → LProtocol X' Y' O
  | outA h => outA (h ∘ f)
  | outB h => outB (h ∘ g)
  | alice h next => alice (h ∘ f) fun β => (next β).comap f g
  | bob h next => bob (h ∘ g) fun β => (next β).comap f g

/-- Postcompose the output with `h`; the outputting party applies it. -/
def map (h : O → O') : LProtocol X Y O → LProtocol X Y O'
  | outA f => outA (h ∘ f)
  | outB g => outB (h ∘ g)
  | alice f next => alice f fun β => (next β).map h
  | bob g next => bob g fun β => (next β).map h

/-- Exchange the parties, including who outputs. -/
def swap : LProtocol X Y O → LProtocol Y X O
  | outA f => outB f
  | outB g => outA g
  | alice f next => bob f fun β => (next β).swap
  | bob g next => alice g fun β => (next β).swap

@[simp] theorem run_comap (f : X' → X) (g : Y' → Y) (π : LProtocol X Y O) (x : X') (y : Y') :
    (π.comap f g).run x y = π.run (f x) (g y) := by
  induction π with
  | outA h => rfl
  | outB h => rfl
  | alice h next ih => exact ih _
  | bob h next ih => exact ih _

@[simp] theorem depth_comap (f : X' → X) (g : Y' → Y) (π : LProtocol X Y O) :
    (π.comap f g).depth = π.depth := by
  induction π with
  | outA h => rfl
  | outB h => rfl
  | alice h next ih => simp [comap, depth, ih]
  | bob h next ih => simp [comap, depth, ih]

theorem receiverOutputs_comap (f : X' → X) (g : Y' → Y) (π : LProtocol X Y O)
    (last : Option Bool) : (π.comap f g).ReceiverOutputs last ↔ π.ReceiverOutputs last := by
  induction π generalizing last with
  | outA h => rcases last with _ | ⟨_ | _⟩ <;> exact Iff.rfl
  | outB h => rcases last with _ | ⟨_ | _⟩ <;> exact Iff.rfl
  | alice h next ih => rcases last with _ | ⟨_ | _⟩ <;> exact forall_congr' fun β => ih β _
  | bob h next ih => rcases last with _ | ⟨_ | _⟩ <;> exact forall_congr' fun β => ih β _

theorem isOneWay_comap (f : X' → X) (g : Y' → Y) (π : LProtocol X Y O) :
    (π.comap f g).IsOneWay ↔ π.IsOneWay := by
  induction π with
  | outA h => exact Iff.rfl
  | outB h => exact Iff.rfl
  | alice h next ih => exact forall_congr' fun β => ih β
  | bob h next ih => exact Iff.rfl

theorem isOneWayFromBob_comap (f : X' → X) (g : Y' → Y) (π : LProtocol X Y O) :
    (π.comap f g).IsOneWayFromBob ↔ π.IsOneWayFromBob := by
  induction π with
  | outA h => exact Iff.rfl
  | outB h => exact Iff.rfl
  | alice h next ih => exact Iff.rfl
  | bob h next ih => exact forall_congr' fun β => ih β

@[simp] theorem run_map (h : O → O') (π : LProtocol X Y O) (x : X) (y : Y) :
    (π.map h).run x y = h (π.run x y) := by
  induction π with
  | outA f => rfl
  | outB g => rfl
  | alice f next ih => exact ih _
  | bob g next ih => exact ih _

@[simp] theorem depth_map (h : O → O') (π : LProtocol X Y O) : (π.map h).depth = π.depth := by
  induction π with
  | outA f => rfl
  | outB g => rfl
  | alice f next ih => simp [map, depth, ih]
  | bob g next ih => simp [map, depth, ih]

theorem receiverOutputs_map (h : O → O') (π : LProtocol X Y O) (last : Option Bool) :
    (π.map h).ReceiverOutputs last ↔ π.ReceiverOutputs last := by
  induction π generalizing last with
  | outA f => rcases last with _ | ⟨_ | _⟩ <;> exact Iff.rfl
  | outB g => rcases last with _ | ⟨_ | _⟩ <;> exact Iff.rfl
  | alice f next ih => rcases last with _ | ⟨_ | _⟩ <;> exact forall_congr' fun β => ih β _
  | bob g next ih => rcases last with _ | ⟨_ | _⟩ <;> exact forall_congr' fun β => ih β _

theorem isOneWay_map (h : O → O') (π : LProtocol X Y O) : (π.map h).IsOneWay ↔ π.IsOneWay := by
  induction π with
  | outA f => exact Iff.rfl
  | outB g => exact Iff.rfl
  | alice f next ih => exact forall_congr' fun β => ih β
  | bob g next ih => exact Iff.rfl

theorem isOneWayFromBob_map (h : O → O') (π : LProtocol X Y O) :
    (π.map h).IsOneWayFromBob ↔ π.IsOneWayFromBob := by
  induction π with
  | outA f => exact Iff.rfl
  | outB g => exact Iff.rfl
  | alice f next ih => exact Iff.rfl
  | bob g next ih => exact forall_congr' fun β => ih β

@[simp] theorem run_swap (π : LProtocol X Y O) (x : X) (y : Y) : π.swap.run y x = π.run x y := by
  induction π with
  | outA f => rfl
  | outB g => rfl
  | alice f next ih => exact ih _
  | bob g next ih => exact ih _

@[simp] theorem depth_swap (π : LProtocol X Y O) : π.swap.depth = π.depth := by
  induction π with
  | outA f => rfl
  | outB g => rfl
  | alice f next ih => simp [swap, depth, ih]
  | bob g next ih => simp [swap, depth, ih]

/-- Swapping the parties also swaps who spoke last, so the receiver convention is preserved. -/
theorem receiverOutputs_swap (π : LProtocol X Y O) (last : Option Bool) :
    π.swap.ReceiverOutputs (last.map (!·)) ↔ π.ReceiverOutputs last := by
  induction π generalizing last with
  | outA f => rcases last with _ | ⟨_ | _⟩ <;> exact Iff.rfl
  | outB g => rcases last with _ | ⟨_ | _⟩ <;> exact Iff.rfl
  | alice f next ih => rcases last with _ | ⟨_ | _⟩ <;> exact forall_congr' fun β => ih β (some false)
  | bob g next ih => rcases last with _ | ⟨_ | _⟩ <;> exact forall_congr' fun β => ih β (some true)

/-- Swapping a protocol that is one-way from Alice gives one that is one-way from Bob. -/
theorem isOneWayFromBob_swap (π : LProtocol X Y O) : π.swap.IsOneWayFromBob ↔ π.IsOneWay := by
  induction π with
  | outA f => exact Iff.rfl
  | outB g => exact Iff.rfl
  | alice f next ih => exact forall_congr' fun β => ih β
  | bob g next ih => exact Iff.rfl

theorem isOneWay_swap (π : LProtocol X Y O) : π.swap.IsOneWay ↔ π.IsOneWayFromBob := by
  induction π with
  | outA f => exact Iff.rfl
  | outB g => exact Iff.rfl
  | alice f next ih => exact Iff.rfl
  | bob g next ih => exact forall_congr' fun β => ih β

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

/-- `P` has a one-way protocol from Bob of depth at most `c`: only Bob speaks, and Alice
outputs. This is the one-way model for `P.swap` (`hasOneWayProtocol_swap_iff`). -/
def HasOneWayProtocolFromBob (P : Problem X Y) (c : ℕ) : Prop :=
  ∃ π : LProtocol X Y Bool, π.depth ≤ c ∧ π.IsOneWayFromBob ∧
    ∀ x y, (x, y) ∈ P.domain → π.run x y = P.value x y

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

/-! ### Monotonicity, reductions, swapping and complements -/

section Laws

variable {X' Y' : Type*} {c c' : ℕ}

theorem HasReceiverProtocol.mono (h : c ≤ c') (hc : HasReceiverProtocol P c) :
    HasReceiverProtocol P c' := by
  obtain ⟨π, hd, hr, hπ⟩ := hc
  exact ⟨π, hd.trans h, hr, hπ⟩

theorem HasOneWayProtocol.mono (h : c ≤ c') (hc : HasOneWayProtocol P c) :
    HasOneWayProtocol P c' := by
  obtain ⟨π, hd, hr, hπ⟩ := hc
  exact ⟨π, hd.trans h, hr, hπ⟩

theorem HasOneWayProtocolFromBob.mono (h : c ≤ c') (hc : HasOneWayProtocolFromBob P c) :
    HasOneWayProtocolFromBob P c' := by
  obtain ⟨π, hd, hr, hπ⟩ := hc
  exact ⟨π, hd.trans h, hr, hπ⟩

theorem HasReceiverProtocol.of_reduction {Q : Problem X' Y'} (r : P.Reduction Q)
    (h : HasReceiverProtocol Q c) : HasReceiverProtocol P c := by
  obtain ⟨π, hd, hr, hπ⟩ := h
  refine ⟨π.comap r.mapA r.mapB, by simpa using hd, (receiverOutputs_comap _ _ _ _).2 hr,
    fun x y hv => ?_⟩
  rw [run_comap, hπ _ _ (r.valid x y hv), r.value_eq x y hv]

theorem HasOneWayProtocol.of_reduction {Q : Problem X' Y'} (r : P.Reduction Q)
    (h : HasOneWayProtocol Q c) : HasOneWayProtocol P c := by
  obtain ⟨π, hd, hr, hπ⟩ := h
  refine ⟨π.comap r.mapA r.mapB, by simpa using hd, (isOneWay_comap _ _ _).2 hr,
    fun x y hv => ?_⟩
  rw [run_comap, hπ _ _ (r.valid x y hv), r.value_eq x y hv]

theorem HasOneWayProtocolFromBob.of_reduction {Q : Problem X' Y'} (r : P.Reduction Q)
    (h : HasOneWayProtocolFromBob Q c) : HasOneWayProtocolFromBob P c := by
  obtain ⟨π, hd, hr, hπ⟩ := h
  refine ⟨π.comap r.mapA r.mapB, by simpa using hd, (isOneWayFromBob_comap _ _ _).2 hr,
    fun x y hv => ?_⟩
  rw [run_comap, hπ _ _ (r.valid x y hv), r.value_eq x y hv]

theorem HasReceiverProtocol.swap (h : HasReceiverProtocol P c) : HasReceiverProtocol P.swap c := by
  obtain ⟨π, hd, hr, hπ⟩ := h
  exact ⟨π.swap, by simpa using hd, (receiverOutputs_swap π none).2 hr,
    fun y x hv => by simpa using hπ x y hv⟩

/-- The receiver convention is symmetric in the parties. -/
theorem hasReceiverProtocol_swap_iff : HasReceiverProtocol P.swap c ↔ HasReceiverProtocol P c :=
  ⟨fun h => h.swap, fun h => h.swap⟩

/-- One-way complexity is not symmetric: swapping the inputs turns one-way from Alice into
one-way from Bob. -/
theorem hasOneWayProtocol_swap_iff : HasOneWayProtocol P.swap c ↔ HasOneWayProtocolFromBob P c := by
  constructor
  · rintro ⟨π, hd, hr, hπ⟩
    exact ⟨π.swap, by simpa using hd, (isOneWayFromBob_swap π).2 hr,
      fun x y hv => by simpa using hπ y x hv⟩
  · rintro ⟨π, hd, hr, hπ⟩
    exact ⟨π.swap, by simpa using hd, (isOneWay_swap π).2 hr,
      fun y x hv => by simpa using hπ x y hv⟩

theorem hasOneWayProtocolFromBob_swap_iff :
    HasOneWayProtocolFromBob P.swap c ↔ HasOneWayProtocol P c := by
  rw [← hasOneWayProtocol_swap_iff, Problem.swap_swap]

theorem HasReceiverProtocol.compl (h : HasReceiverProtocol P c) :
    HasReceiverProtocol P.compl c := by
  obtain ⟨π, hd, hr, hπ⟩ := h
  exact ⟨π.map (!·), by simpa using hd, (receiverOutputs_map _ _ _).2 hr,
    fun x y hv => by simp [hπ x y hv]⟩

theorem HasOneWayProtocol.compl (h : HasOneWayProtocol P c) : HasOneWayProtocol P.compl c := by
  obtain ⟨π, hd, hr, hπ⟩ := h
  exact ⟨π.map (!·), by simpa using hd, (isOneWay_map _ _).2 hr,
    fun x y hv => by simp [hπ x y hv]⟩

theorem HasOneWayProtocolFromBob.compl (h : HasOneWayProtocolFromBob P c) :
    HasOneWayProtocolFromBob P.compl c := by
  obtain ⟨π, hd, hr, hπ⟩ := h
  exact ⟨π.map (!·), by simpa using hd, (isOneWayFromBob_map _ _).2 hr,
    fun x y hv => by simp [hπ x y hv]⟩

theorem hasReceiverProtocol_compl_iff : HasReceiverProtocol P.compl c ↔ HasReceiverProtocol P c :=
  ⟨fun h => by simpa using h.compl, fun h => h.compl⟩

theorem hasOneWayProtocol_compl_iff : HasOneWayProtocol P.compl c ↔ HasOneWayProtocol P c :=
  ⟨fun h => by simpa using h.compl, fun h => h.compl⟩

theorem hasOneWayProtocolFromBob_compl_iff :
    HasOneWayProtocolFromBob P.compl c ↔ HasOneWayProtocolFromBob P c :=
  ⟨fun h => by simpa using h.compl, fun h => h.compl⟩

end Laws

end CommunicationComplexity
