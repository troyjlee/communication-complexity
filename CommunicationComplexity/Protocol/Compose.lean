import CommunicationComplexity.Protocol.Deterministic

/-!
# Composing protocols

* `Protocol.bind π k` runs `π` and then the protocol `k o` chosen by its public output `o`. The
  depth adds (`depth_bind_le`).
* `Protocol.seqAll k πs` runs `k` protocols one after another and outputs the vector of their
  outputs. The depth is at most `k * d` when each has depth at most `d`. Amplification uses it.
* `Protocol.bobSends` is Bob's analogue of `aliceSends`: he announces `c` bits, one per node.

Only communication is counted. Rounds are not modeled here; a message model is later work.
-/

namespace CommunicationComplexity

namespace Protocol

universe u v w w'

variable {X : Type u} {Y : Type v} {O : Type w} {O' : Type w'}

/-- Run `π`, then the protocol `k o` chosen by its public output `o`. -/
def bind : Protocol X Y O → (O → Protocol X Y O') → Protocol X Y O'
  | output o, k => k o
  | alice f next, k => alice f fun β => (next β).bind k
  | bob g next, k => bob g fun β => (next β).bind k

@[simp] theorem run_bind (π : Protocol X Y O) (k : O → Protocol X Y O') (x : X) (y : Y) :
    (π.bind k).run x y = (k (π.run x y)).run x y := by
  induction π with
  | output o => rfl
  | alice f next ih => exact ih _
  | bob g next ih => exact ih _

theorem depth_bind_le (π : Protocol X Y O) (k : O → Protocol X Y O') {d : ℕ}
    (h : ∀ o, (k o).depth ≤ d) : (π.bind k).depth ≤ π.depth + d := by
  induction π with
  | output o => simpa [bind, depth] using h o
  | alice f next ih =>
    simp only [bind, depth]
    have h0 := ih false
    have h1 := ih true
    omega
  | bob g next ih =>
    simp only [bind, depth]
    have h0 := ih false
    have h1 := ih true
    omega

/-- Run `k` protocols one after another and output the vector of their outputs. -/
def seqAll : (k : ℕ) → (Fin k → Protocol X Y O) → Protocol X Y (Fin k → O)
  | 0, _ => output Fin.elim0
  | k + 1, πs => (πs 0).bind fun o =>
      (seqAll k fun i => πs i.succ).map (Fin.cons (α := fun _ => O) o)

@[simp] theorem run_seqAll (k : ℕ) (πs : Fin k → Protocol X Y O) (x : X) (y : Y) :
    (seqAll k πs).run x y = fun i => (πs i).run x y := by
  induction k with
  | zero => funext i; exact i.elim0
  | succ k ih =>
    funext i
    simp only [seqAll, run_bind, run_map, ih]
    cases i using Fin.cases <;> simp

theorem depth_seqAll_le (k : ℕ) (πs : Fin k → Protocol X Y O) {d : ℕ}
    (h : ∀ i, (πs i).depth ≤ d) : (seqAll k πs).depth ≤ k * d := by
  induction k with
  | zero => simp [seqAll, depth]
  | succ k ih =>
    simp only [seqAll]
    refine (depth_bind_le _ _ (d := k * d) fun o => ?_).trans ?_
    · rw [depth_map]
      exact ih _ fun i => h _
    · have := h 0
      rw [Nat.succ_mul]
      omega

/-- Bob announces the `c` bits `enc y 0, …, enc y (c - 1)`, one per node. Then `cont w` runs,
where `w` is the announced string. -/
def bobSends :
    (c : ℕ) → (Y → Fin c → Bool) → ((Fin c → Bool) → Protocol X Y O) → Protocol X Y O
  | 0, _, cont => cont Fin.elim0
  | c + 1, enc, cont => bob (fun y => enc y 0) fun β =>
      bobSends c (fun y i => enc y i.succ) fun w => cont (Fin.cons β w)

theorem run_bobSends (c : ℕ) (enc : Y → Fin c → Bool) (cont : (Fin c → Bool) → Protocol X Y O)
    (x : X) (y : Y) : (bobSends c enc cont).run x y = (cont (enc y)).run x y := by
  induction c with
  | zero => simp only [bobSends]; congr 2; exact Subsingleton.elim _ _
  | succ c ih =>
    simp only [bobSends, run]
    rw [ih]
    congr 2
    exact Fin.cons_self_tail (enc y)

theorem depth_bobSends_le (c : ℕ) (enc : Y → Fin c → Bool)
    (cont : (Fin c → Bool) → Protocol X Y O) {d : ℕ} (h : ∀ w, (cont w).depth ≤ d) :
    (bobSends c enc cont).depth ≤ c + d := by
  induction c generalizing d with
  | zero => simpa [bobSends] using h _
  | succ c ih =>
    simp only [bobSends, depth]
    have h₀ := ih (fun y i => enc y i.succ) (fun w => cont (Fin.cons false w)) (fun w => h _)
    have h₁ := ih (fun y i => enc y i.succ) (fun w => cont (Fin.cons true w)) (fun w => h _)
    omega

end Protocol

end CommunicationComplexity
