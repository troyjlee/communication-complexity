import CommunicationComplexity.NOF.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Basic

/-!
# NOF protocols: blindness, combinators, reductions, relabeling

Deterministic model basics for the number-on-the-forehead model (`NOF_PLAN.md` §2.1, items 4
and 6; Stage 2 in §4). Source: [LS09] T. Lee and A. Shraibman, *Lower Bounds in Communication
Complexity*, Chapter 8.

## Blindness

`Blind i f` says that player `i` can compute `f`. The lemmas `blind_const`, `Blind.comp`,
`Blind.comp₂`, `blind_apply` (a coordinate other than `i`), `blind_of_restrict` (a function of
the coordinates other than `i`), `Blind.apply`, `blind_pi` and `Blind.update` build blind
functions.

## Combinators

* `NOFProtocol.map h π`: postcompose the output with `h`; depth unchanged.
* `NOFProtocol.bind π k`: run `π`, then `k o` for its public output `o`; the depth is at most
  `π.depth + d` when every `k o` has depth at most `d` (`depth_bind_le`).
* `NOFProtocol.seqAll k πs`: run `k` protocols in turn and output the vector of outputs.
* `NOFProtocol.sendBits i m enc h cont`: player `i` writes the `m` bits `enc x`, one per node
  (`h : Blind i enc`), then `cont (enc x)` runs. Depth at most `m + d`.
* `NOFProtocol.sendVal i e v hv cont`: player `i` announces `v x : α` through an injection
  `e : α ↪ (Fin m → Bool)`; `NOFProtocol.sendFin i v hv cont` announces `v x : Fin K` in
  `Nat.clog 2 K` bits.
* `NOFProtocol.comap σ F hF π`: simulate `π` on transformed inputs `F x`, where the speaker `i`
  of `π` is played by `σ i`; `hF` says that inputs agreeing off `σ i` are sent to inputs agreeing
  off `i`. Coordinatewise maps and relabelings of the players are the two instances.

## Problems

* `NOFProblem.Reduction P Q`: coordinatewise maps `map i : X i → X' i` sending valid inputs of
  `P` to valid inputs of `Q` with the same answer. `HasNOFProtocol.of_reduction`.
* `hasNOFProtocol_compl_iff`: complementing the answers costs nothing.
* `NOFProblem.relabel e P` along `e : ι' ≃ ι`, with inputs transported by `Equiv.piCongrLeft`;
  `hasNOFProtocol_relabel_iff`. The input types may differ from player to player.
* **Trivial protocol** (`hasNOFProtocol_of_card_le`): for players `j ≠ i`, player `j` writes a
  code of `x i` in `b` bits, and player `i`, who now knows the whole input, writes the answer.
  So `|X i| ≤ 2^b` gives cost `b + 1`.
* `nofDetComplexity P` for at least two players and finite inputs, the least cost of a
  deterministic protocol (`Nat.find`, as the two-party `detComplexity`), with
  `nofDetComplexity_le`, `hasNOFProtocol_nofDetComplexity` and
  `nofDetComplexity_le_clog_card_add_one`.
-/

namespace CommunicationComplexity.NOF

open CommunicationComplexity

universe u u' v v' w w'

/-! ### Blindness -/

section BlindAPI

variable {ι : Type u} {X : ι → Type v} {α : Sort w} {β : Sort w'} {i : ι}

/-- Constants are blind to every player. -/
theorem blind_const (i : ι) (a : α) : Blind (X := X) i fun _ => a :=
  fun _ _ _ => rfl

/-- Functions of a blind function are blind. -/
theorem Blind.comp {f : (∀ j, X j) → α} (hf : Blind i f) (g : α → β) : Blind i (g ∘ f) :=
  fun x y h => congrArg g (hf x y h)

/-- Combinations of two blind functions are blind. -/
theorem Blind.comp₂ {γ : Sort*} {f : (∀ j, X j) → α} {g : (∀ j, X j) → β} (hf : Blind i f)
    (hg : Blind i g) (h : α → β → γ) : Blind i fun x => h (f x) (g x) :=
  fun x y hxy => by
    show h (f x) (g x) = h (f y) (g y)
    rw [hf x y hxy, hg x y hxy]

/-- Coordinate `j` is visible to every player `i ≠ j`. -/
theorem blind_apply {j : ι} (hj : j ≠ i) : Blind i fun x : ∀ k, X k => x j :=
  fun _ _ h => h j hj

/-- A function of the coordinates other than `i` is blind to `i`. -/
theorem blind_of_restrict (g : (∀ j : {j // j ≠ i}, X j) → α) :
    Blind i fun x : ∀ k, X k => g fun j => x j :=
  fun _ _ h => congrArg g (funext fun j => h j j.2)

/-- Evaluating a blind function-valued function at a point. -/
theorem Blind.apply {γ : Sort*} {f : (∀ j, X j) → γ → α} (hf : Blind i f) (c : γ) :
    Blind i fun x => f x c :=
  fun x y h => congrFun (hf x y h) c

/-- A function-valued function is blind if each of its values is. -/
theorem blind_pi {γ : Sort*} {f : (∀ j, X j) → γ → α} (hf : ∀ c, Blind i fun x => f x c) :
    Blind i f :=
  fun x y h => funext fun c => hf c x y h

/-- Overwriting a coordinate preserves agreement off `i`. -/
theorem Model.update_agree [DecidableEq ι] {x y : ∀ k, X k} (h : ∀ k, k ≠ i → x k = y k) (j : ι)
    (a : X j) : ∀ k, k ≠ i → Function.update x j a k = Function.update y j a k := by
  intro k hk
  by_cases hkj : k = j
  · subst hkj
    simp
  · simp [Function.update_of_ne hkj, h k hk]

/-- Overwriting a coordinate before applying a blind function keeps it blind. -/
theorem Blind.update [DecidableEq ι] {f : (∀ j, X j) → α} (hf : Blind i f) (j : ι) (a : X j) :
    Blind i fun x => f (Function.update x j a) :=
  fun _ _ h => hf _ _ (Model.update_agree h j a)

end BlindAPI

/-! ### Combinators -/

namespace Model

/-- A fixed injection of `Fin K` into strings of `⌈log₂ K⌉` bits. -/
noncomputable def finCode (K : ℕ) : Fin K ↪ (Fin (Nat.clog 2 K) → Bool) :=
  Classical.choice <| Function.Embedding.nonempty_of_card_le <| by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_pow_clog Nat.one_lt_two K

end Model

namespace NOFProtocol

variable {ι : Type u} {X : ι → Type v} {O : Type w} {O' : Type w'}

/-- Postcompose the output with `h`. -/
def map (h : O → O') : NOFProtocol X O → NOFProtocol X O'
  | output o => output (h o)
  | speak i f hf next => speak i f hf fun b => (next b).map h

@[simp] theorem run_map (h : O → O') (π : NOFProtocol X O) (x : ∀ i, X i) :
    (π.map h).run x = h (π.run x) := by
  induction π with
  | output o => rfl
  | speak i f hf next ih => exact ih _

@[simp] theorem depth_map (h : O → O') (π : NOFProtocol X O) : (π.map h).depth = π.depth := by
  induction π with
  | output o => rfl
  | speak i f hf next ih => simp [map, depth, ih]

/-- Run `π`, then the protocol `k o` chosen by its public output `o`. -/
def bind : NOFProtocol X O → (O → NOFProtocol X O') → NOFProtocol X O'
  | output o, k => k o
  | speak i f hf next, k => speak i f hf fun b => (next b).bind k

@[simp] theorem run_bind (π : NOFProtocol X O) (k : O → NOFProtocol X O') (x : ∀ i, X i) :
    (π.bind k).run x = (k (π.run x)).run x := by
  induction π with
  | output o => rfl
  | speak i f hf next ih => exact ih _

theorem depth_bind_le (π : NOFProtocol X O) (k : O → NOFProtocol X O') {d : ℕ}
    (h : ∀ o, (k o).depth ≤ d) : (π.bind k).depth ≤ π.depth + d := by
  induction π with
  | output o => simpa [bind, depth] using h o
  | speak i f hf next ih =>
    simp only [bind, depth]
    have h0 := ih false
    have h1 := ih true
    omega

/-- Run `k` protocols one after another and output the vector of their outputs. -/
def seqAll : (k : ℕ) → (Fin k → NOFProtocol X O) → NOFProtocol X (Fin k → O)
  | 0, _ => output Fin.elim0
  | k + 1, πs => (πs 0).bind fun o =>
      (seqAll k fun i => πs i.succ).map (Fin.cons (α := fun _ => O) o)

@[simp] theorem run_seqAll (k : ℕ) (πs : Fin k → NOFProtocol X O) (x : ∀ i, X i) :
    (seqAll k πs).run x = fun t => (πs t).run x := by
  induction k with
  | zero => funext t; exact t.elim0
  | succ k ih =>
    funext t
    simp only [seqAll, run_bind, run_map, ih]
    refine Fin.cases ?_ (fun t => ?_) t
    · rfl
    · simp

theorem depth_seqAll_le (k : ℕ) (πs : Fin k → NOFProtocol X O) {d : ℕ}
    (h : ∀ t, (πs t).depth ≤ d) : (seqAll k πs).depth ≤ k * d := by
  induction k with
  | zero => simp [seqAll]
  | succ k ih =>
    simp only [seqAll]
    have hb := depth_bind_le (πs 0)
      (fun o => (seqAll k fun t => πs t.succ).map (Fin.cons (α := fun _ => O) o))
      (d := k * d) fun o => by rw [depth_map]; exact ih _ fun t => h t.succ
    have h0 := h 0
    calc _ ≤ (πs 0).depth + k * d := hb
      _ ≤ d + k * d := by omega
      _ = (k + 1) * d := by ring

/-- Player `i` writes the `m` bits `enc x 0, …, enc x (m - 1)`, one per node; then `cont w` runs,
where `w` is the announced string. `h` says that player `i` can compute `enc`. -/
def sendBits (i : ι) :
    (m : ℕ) → (enc : (∀ j, X j) → Fin m → Bool) → Blind i enc →
      ((Fin m → Bool) → NOFProtocol X O) → NOFProtocol X O
  | 0, _, _, cont => cont Fin.elim0
  | m + 1, enc, h, cont => speak i (fun x => enc x 0) (h.apply 0) fun b =>
      sendBits i m (fun x t => enc x t.succ) (blind_pi fun t => h.apply t.succ)
        fun w => cont (Fin.cons b w)

@[simp] theorem run_sendBits (i : ι) (m : ℕ) (enc : (∀ j, X j) → Fin m → Bool)
    (h : Blind i enc) (cont : (Fin m → Bool) → NOFProtocol X O) (x : ∀ j, X j) :
    (sendBits i m enc h cont).run x = (cont (enc x)).run x := by
  induction m with
  | zero => simp only [sendBits]; congr 2; exact Subsingleton.elim _ _
  | succ m ih =>
    simp only [sendBits, run_speak]
    rw [ih]
    congr 2
    exact Fin.cons_self_tail (enc x)

theorem depth_sendBits_le (i : ι) (m : ℕ) (enc : (∀ j, X j) → Fin m → Bool) (h : Blind i enc)
    (cont : (Fin m → Bool) → NOFProtocol X O) {d : ℕ} (hd : ∀ w, (cont w).depth ≤ d) :
    (sendBits i m enc h cont).depth ≤ m + d := by
  induction m generalizing d with
  | zero => simpa [sendBits] using hd _
  | succ m ih =>
    simp only [sendBits, depth_speak]
    have h₀ := ih (fun x t => enc x t.succ) (blind_pi fun t => h.apply t.succ)
      (fun w => cont (Fin.cons false w)) (fun w => hd _)
    have h₁ := ih (fun x t => enc x t.succ) (blind_pi fun t => h.apply t.succ)
      (fun w => cont (Fin.cons true w)) (fun w => hd _)
    omega

/-- Player `i` announces the value `v x : α`, written as the `m`-bit code `e (v x)`; then
`cont (v x)` runs. -/
noncomputable def sendVal {α : Type*} [Nonempty α] (i : ι) {m : ℕ} (e : α ↪ (Fin m → Bool))
    (v : (∀ j, X j) → α) (hv : Blind i v) (cont : α → NOFProtocol X O) : NOFProtocol X O :=
  sendBits i m (fun x => e (v x)) (hv.comp e) fun w => cont (Function.invFun e w)

@[simp] theorem run_sendVal {α : Type*} [Nonempty α] (i : ι) {m : ℕ} (e : α ↪ (Fin m → Bool))
    (v : (∀ j, X j) → α) (hv : Blind i v) (cont : α → NOFProtocol X O) (x : ∀ j, X j) :
    (sendVal i e v hv cont).run x = (cont (v x)).run x := by
  rw [sendVal, run_sendBits, Function.leftInverse_invFun e.injective (v x)]

theorem depth_sendVal_le {α : Type*} [Nonempty α] (i : ι) {m : ℕ} (e : α ↪ (Fin m → Bool))
    (v : (∀ j, X j) → α) (hv : Blind i v) (cont : α → NOFProtocol X O) {d : ℕ}
    (hd : ∀ a, (cont a).depth ≤ d) : (sendVal i e v hv cont).depth ≤ m + d :=
  depth_sendBits_le i m _ _ _ fun _ => hd _

/-- Player `i` announces `v x : Fin K` in `⌈log₂ K⌉` bits; then `cont (v x)` runs. -/
noncomputable def sendFin (i : ι) {K : ℕ} [NeZero K] (v : (∀ j, X j) → Fin K) (hv : Blind i v)
    (cont : Fin K → NOFProtocol X O) : NOFProtocol X O :=
  sendVal i (Model.finCode K) v hv cont

@[simp] theorem run_sendFin (i : ι) {K : ℕ} [NeZero K] (v : (∀ j, X j) → Fin K)
    (hv : Blind i v) (cont : Fin K → NOFProtocol X O) (x : ∀ j, X j) :
    (sendFin i v hv cont).run x = (cont (v x)).run x :=
  run_sendVal i _ v hv cont x

theorem depth_sendFin_le (i : ι) {K : ℕ} [NeZero K] (v : (∀ j, X j) → Fin K) (hv : Blind i v)
    (cont : Fin K → NOFProtocol X O) {d : ℕ} (hd : ∀ a, (cont a).depth ≤ d) :
    (sendFin i v hv cont).depth ≤ Nat.clog 2 K + d :=
  depth_sendVal_le i _ v hv cont hd

/-- **Simulation under an input map.** Run `π` on `F x`, with speaker `i` of `π` played by
`σ i`. This is a protocol because of `hF`: inputs that agree off `σ i` are sent to inputs that
agree off `i`, so `σ i` can compute `f (F x)` whenever `i` can compute `f`. -/
def comap {ι' : Type u'} {X' : ι' → Type v'} (σ : ι → ι') (F : (∀ i', X' i') → ∀ i, X i)
    (hF : ∀ i (x y : ∀ i', X' i'), (∀ j, j ≠ σ i → x j = y j) → ∀ j, j ≠ i → F x j = F y j) :
    NOFProtocol X O → NOFProtocol X' O
  | output o => output o
  | speak i f hf next => speak (σ i) (f ∘ F) (fun x y h => hf _ _ (hF i x y h)) fun b =>
      (next b).comap σ F hF

section Comap

variable {ι' : Type u'} {X' : ι' → Type v'} (σ : ι → ι') (F : (∀ i', X' i') → ∀ i, X i)
  (hF : ∀ i (x y : ∀ i', X' i'), (∀ j, j ≠ σ i → x j = y j) → ∀ j, j ≠ i → F x j = F y j)

@[simp] theorem run_comap (π : NOFProtocol X O) (x : ∀ i', X' i') :
    (π.comap σ F hF).run x = π.run (F x) := by
  induction π with
  | output o => rfl
  | speak i f hf next ih => exact ih _

@[simp] theorem depth_comap (π : NOFProtocol X O) : (π.comap σ F hF).depth = π.depth := by
  induction π with
  | output o => rfl
  | speak i f hf next ih => simp [comap, depth, ih]

end Comap

end NOFProtocol

/-! ### Reductions and complements -/

namespace NOFProblem

variable {ι : Type u} {X : ι → Type v} {X' : ι → Type v'} {X'' : ι → Type*}

@[simp] theorem compl_domain (P : NOFProblem X) : P.compl.domain = P.domain :=
  rfl

@[simp] theorem compl_value (P : NOFProblem X) (x : ∀ i, X i) : P.compl.value x = !P.value x :=
  rfl

@[simp] theorem compl_compl (P : NOFProblem X) : P.compl.compl = P := by
  cases P
  simp [compl]

/-- A coordinatewise reduction from `P` to `Q`: each player's coordinate is mapped separately,
valid inputs go to valid inputs, and answers are preserved. Player `i` sees the images of the
coordinates `j ≠ i`, so protocols for `Q` run on the images at the same cost. -/
structure Reduction (P : NOFProblem X) (Q : NOFProblem X') where
  /-- The coordinatewise maps. -/
  map : ∀ i, X i → X' i
  /-- Valid inputs go to valid inputs. -/
  valid : ∀ x ∈ P.domain, (fun i => map i (x i)) ∈ Q.domain
  /-- Answers are preserved on valid inputs. -/
  value_eq : ∀ x ∈ P.domain, Q.value (fun i => map i (x i)) = P.value x

namespace Reduction

/-- The identity reduction. -/
protected def id (P : NOFProblem X) : Reduction P P where
  map _ := id
  valid _ h := h
  value_eq _ _ := rfl

/-- Composition of reductions. -/
def comp {P : NOFProblem X} {Q : NOFProblem X'} {R : NOFProblem X''} (r : Reduction P Q)
    (s : Reduction Q R) : Reduction P R where
  map i := s.map i ∘ r.map i
  valid x h := s.valid _ (r.valid x h)
  value_eq x h := (s.value_eq _ (r.valid x h)).trans (r.value_eq x h)

/-- A reduction also reduces the complements. -/
def compl {P : NOFProblem X} {Q : NOFProblem X'} (r : Reduction P Q) :
    Reduction P.compl Q.compl where
  map := r.map
  valid := r.valid
  value_eq x h := by simp [r.value_eq x h]

/-- Simulate a protocol for `Q` on the images of the coordinates. -/
def protocol {O : Type w} {P : NOFProblem X} {Q : NOFProblem X'} (r : Reduction P Q)
    (π : NOFProtocol X' O) : NOFProtocol X O :=
  π.comap id (fun x i => r.map i (x i)) fun _ x y h j hj => by simp only [h j hj]

@[simp] theorem run_protocol {O : Type w} {P : NOFProblem X} {Q : NOFProblem X'}
    (r : Reduction P Q) (π : NOFProtocol X' O) (x : ∀ i, X i) :
    (r.protocol π).run x = π.run (fun i => r.map i (x i)) :=
  NOFProtocol.run_comap _ _ _ π x

@[simp] theorem depth_protocol {O : Type w} {P : NOFProblem X} {Q : NOFProblem X'}
    (r : Reduction P Q) (π : NOFProtocol X' O) : (r.protocol π).depth = π.depth :=
  NOFProtocol.depth_comap _ _ _ π

end Reduction

/-- Relabel the players along `e : ι' ≃ ι`: player `i'` of the new problem holds the input of
player `e i'`. Inputs are transported by `Equiv.piCongrLeft`, so the input types may differ from
player to player. -/
def relabel {ι' : Type u'} (e : ι' ≃ ι) (P : NOFProblem X) : NOFProblem (fun i' => X (e i')) where
  domain := {x | Equiv.piCongrLeft X e x ∈ P.domain}
  value x := P.value (Equiv.piCongrLeft X e x)

theorem relabel_domain {ι' : Type u'} (e : ι' ≃ ι) (P : NOFProblem X) :
    (P.relabel e).domain = {x | Equiv.piCongrLeft X e x ∈ P.domain} :=
  rfl

theorem relabel_value {ι' : Type u'} (e : ι' ≃ ι) (P : NOFProblem X) (x : ∀ i', X (e i')) :
    (P.relabel e).value x = P.value (Equiv.piCongrLeft X e x) :=
  rfl

end NOFProblem

section Laws

variable {ι : Type u} {X : ι → Type v} {X' : ι → Type v'} {P : NOFProblem X} {c c' : ℕ}

theorem HasNOFProtocol.mono (h : c ≤ c') (hc : HasNOFProtocol P c) : HasNOFProtocol P c' := by
  obtain ⟨π, hd, hπ⟩ := hc
  exact ⟨π, hd.trans h, hπ⟩

/-- Protocols pull back along coordinatewise reductions. -/
theorem HasNOFProtocol.of_reduction {Q : NOFProblem X'} (r : P.Reduction Q)
    (h : HasNOFProtocol Q c) : HasNOFProtocol P c := by
  obtain ⟨π, hd, hπ⟩ := h
  refine ⟨r.protocol π, by simpa using hd, fun x hx => ?_⟩
  rw [r.run_protocol, hπ _ (r.valid x hx), r.value_eq x hx]

theorem HasNOFProtocol.compl (h : HasNOFProtocol P c) : HasNOFProtocol P.compl c := by
  obtain ⟨π, hd, hπ⟩ := h
  exact ⟨π.map (!·), by simpa using hd, fun x hx => by simp [hπ x hx]⟩

/-- Complementing the answers does not change the deterministic cost. -/
theorem hasNOFProtocol_compl_iff : HasNOFProtocol P.compl c ↔ HasNOFProtocol P c :=
  ⟨fun h => by simpa using h.compl, fun h => h.compl⟩

end Laws

/-! ### Relabeling the players -/

namespace Model

variable {ι : Type u} {ι' : Type u'} {X : ι → Type v}

theorem piCongrLeft_agree (e : ι' ≃ ι) (i : ι) (x y : ∀ i', X (e i'))
    (h : ∀ j', j' ≠ e.symm i → x j' = y j') :
    ∀ j, j ≠ i → Equiv.piCongrLeft X e x j = Equiv.piCongrLeft X e y j := by
  intro j hj
  rw [Equiv.piCongrLeft_apply, Equiv.piCongrLeft_apply,
    h (e.symm j) fun h' => hj (e.symm.injective h')]

theorem piCongrLeft_symm_agree (e : ι' ≃ ι) (i' : ι') (x y : ∀ i, X i)
    (h : ∀ j, j ≠ e i' → x j = y j) :
    ∀ j', j' ≠ i' → (Equiv.piCongrLeft X e).symm x j' = (Equiv.piCongrLeft X e).symm y j' := by
  intro j' hj'
  rw [Equiv.piCongrLeft_symm_apply, Equiv.piCongrLeft_symm_apply,
    h (e j') fun h' => hj' (e.injective h')]

end Model

namespace NOFProtocol

variable {ι : Type u} {ι' : Type u'} {X : ι → Type v} {O : Type w}

/-- Transport a protocol along `e : ι' ≃ ι`: player `i` of `π` is played by `e.symm i`. -/
def relabel (e : ι' ≃ ι) (π : NOFProtocol X O) : NOFProtocol (fun i' => X (e i')) O :=
  π.comap e.symm (Equiv.piCongrLeft X e) (Model.piCongrLeft_agree e)

@[simp] theorem run_relabel (e : ι' ≃ ι) (π : NOFProtocol X O) (x : ∀ i', X (e i')) :
    (π.relabel e).run x = π.run (Equiv.piCongrLeft X e x) :=
  run_comap _ _ _ π x

@[simp] theorem depth_relabel (e : ι' ≃ ι) (π : NOFProtocol X O) :
    (π.relabel e).depth = π.depth :=
  depth_comap _ _ _ π

/-- Transport back: player `i'` of `π` is played by `e i'`. -/
def unrelabel (e : ι' ≃ ι) (π : NOFProtocol (fun i' => X (e i')) O) : NOFProtocol X O :=
  π.comap e (Equiv.piCongrLeft X e).symm (Model.piCongrLeft_symm_agree e)

@[simp] theorem run_unrelabel (e : ι' ≃ ι) (π : NOFProtocol (fun i' => X (e i')) O)
    (x : ∀ i, X i) : (π.unrelabel e).run x = π.run ((Equiv.piCongrLeft X e).symm x) :=
  run_comap _ _ _ π x

@[simp] theorem depth_unrelabel (e : ι' ≃ ι) (π : NOFProtocol (fun i' => X (e i')) O) :
    (π.unrelabel e).depth = π.depth :=
  depth_comap _ _ _ π

end NOFProtocol

section Relabel

variable {ι : Type u} {ι' : Type u'} {X : ι → Type v} {P : NOFProblem X} {c : ℕ}

/-- Relabeling the players does not change the deterministic cost. -/
theorem hasNOFProtocol_relabel_iff (e : ι' ≃ ι) :
    HasNOFProtocol (P.relabel e) c ↔ HasNOFProtocol P c := by
  constructor
  · rintro ⟨π, hd, hπ⟩
    refine ⟨π.unrelabel e, by simpa using hd, fun x hx => ?_⟩
    have hx' : (Equiv.piCongrLeft X e).symm x ∈ (P.relabel e).domain := by
      simpa [NOFProblem.relabel_domain] using hx
    rw [NOFProtocol.run_unrelabel, hπ _ hx', NOFProblem.relabel_value, Equiv.apply_symm_apply]
  · rintro ⟨π, hd, hπ⟩
    exact ⟨π.relabel e, by simpa using hd, fun x hx => by
      rw [NOFProtocol.run_relabel, hπ _ hx, NOFProblem.relabel_value]⟩

end Relabel

/-! ### The trivial protocol and the deterministic complexity -/

section Trivial

variable {ι : Type u} {X : ι → Type v}

open Classical in
/-- **The trivial protocol.** Player `j ≠ i` writes the code `e (x i)`; player `i`, who sees
every other coordinate, decodes `x i` and writes the answer. Cost `b + 1`. -/
theorem hasNOFProtocol_of_embedding (P : NOFProblem X) {i j : ι} (hij : j ≠ i) {b : ℕ}
    (e : X i ↪ (Fin b → Bool)) : HasNOFProtocol P (b + 1) := by
  let answer : (Fin b → Bool) → (∀ k, X k) → Bool := fun w x =>
    if h : ∃ a, e a = w then P.value (Function.update x i h.choose) else false
  have hans : ∀ w, Blind i (answer w) := fun w x y hxy => by
    by_cases h : ∃ a, e a = w
    · simp only [answer, dite_eq_left h]
      exact congrArg P.value (funext fun k => by
        by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk, hxy k hk])
    · simp only [answer, dite_eq_right h]
  let π : NOFProtocol X Bool :=
    NOFProtocol.sendBits j b (fun x => e (x i)) ((blind_apply hij.symm).comp e) fun w =>
      .speak i (answer w) (hans w) fun β => .output β
  refine ⟨π, NOFProtocol.depth_sendBits_le _ _ _ _ _ fun w => by simp, fun x _ => ?_⟩
  have h : ∃ a, e a = e (x i) := ⟨x i, rfl⟩
  have hx : h.choose = x i := e.injective h.choose_spec
  simp only [π, NOFProtocol.run_sendBits, NOFProtocol.run_speak, NOFProtocol.run_output, answer,
    dite_eq_left h, hx, Function.update_eq_self]

/-- **The trivial protocol, finite form**: `|X i| ≤ 2^b` for a coordinate `i` and a second player
`j ≠ i` give cost `b + 1`. -/
theorem hasNOFProtocol_of_card_le (P : NOFProblem X) {i j : ι} (hij : j ≠ i) [Fintype (X i)]
    {b : ℕ} (h : Fintype.card (X i) ≤ 2 ^ b) : HasNOFProtocol P (b + 1) := by
  obtain ⟨e⟩ : Nonempty (X i ↪ (Fin b → Bool)) :=
    Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; exact h)
  exact hasNOFProtocol_of_embedding P hij e

/-- With at least two players and finite inputs, every problem has a deterministic protocol. -/
theorem exists_hasNOFProtocol [Nontrivial ι] [∀ i, Finite (X i)] (P : NOFProblem X) :
    ∃ c, HasNOFProtocol P c := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have := Fintype.ofFinite (X i)
  exact ⟨_, hasNOFProtocol_of_card_le P hij.symm Nat.lt_two_pow_self.le⟩

open Classical in
/-- The deterministic NOF complexity: the least depth of a protocol solving `P`. Defined for at
least two players and finite inputs, where the trivial protocol shows that one exists. -/
noncomputable def nofDetComplexity [Nontrivial ι] [∀ i, Finite (X i)] (P : NOFProblem X) : ℕ :=
  Nat.find (exists_hasNOFProtocol P)

variable [Nontrivial ι] [∀ i, Finite (X i)] {P : NOFProblem X}

theorem hasNOFProtocol_nofDetComplexity (P : NOFProblem X) :
    HasNOFProtocol P (nofDetComplexity P) := by
  classical
  exact Nat.find_spec (exists_hasNOFProtocol P)

theorem nofDetComplexity_le {c : ℕ} (h : HasNOFProtocol P c) : nofDetComplexity P ≤ c := by
  classical
  exact Nat.find_min' (exists_hasNOFProtocol P) h

theorem hasNOFProtocol_iff_nofDetComplexity_le {c : ℕ} :
    HasNOFProtocol P c ↔ nofDetComplexity P ≤ c :=
  ⟨nofDetComplexity_le, fun h => (hasNOFProtocol_nofDetComplexity P).mono h⟩

/-- `D(P) ≤ ⌈log₂ |X i|⌉ + 1` for any coordinate `i` and a second player `j ≠ i`. -/
theorem nofDetComplexity_le_clog_card_add_one (P : NOFProblem X) {i j : ι} (hij : j ≠ i)
    [Fintype (X i)] : nofDetComplexity P ≤ Nat.clog 2 (Fintype.card (X i)) + 1 :=
  nofDetComplexity_le (hasNOFProtocol_of_card_le P hij (Nat.le_pow_clog Nat.one_lt_two _))

end Trivial

end CommunicationComplexity.NOF
