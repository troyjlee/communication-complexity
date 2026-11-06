import CommunicationComplexity.Rounds.History
import CommunicationComplexity.Rounds.Cycles
import CommunicationComplexity.Probability.FiberConditioning

/-!
# The events `E_i`, `E'_i` and Lemmas 7.6–7.7 (Stage 3 of `BOUNDED_ROUNDS_PLAN.md`)

The one-round lemmas of Section 7.1 of `docs/nondeterministic.pdf`, for a general family of
histories, so that Section 7.2 (Stage 4) can reuse them with refined histories (virtual
messages) and with thresholds that depend on the history.

## Ownership relative to a history (plan §2 item 2)

* `SameSide s ω ω'`; `OwnedOn B s V`: on each fiber of `B`, `V` is a function of party `s`'s
  input; `Refines H B`: `H` determines `B`.
* `RectFibers.of_refines`: refining a rectangle history by one party keeps rectangle fibers.
* `law_condAt_eq_of_refines`, **the rectangle property as the paper uses it**: refining by one
  party leaves the conditional law of every variable of the other party unchanged.
* `law_pair_condAt_eq_prod`: on a rectangle fiber, variables of different parties are
  independent.

## `IP∘PC` and round histories

* `IpPcΩ n r`; `ipPcOwner i`, Bob for even `i` and Alice for odd `i` (the owner of `U_i` sends
  in round `i`); `ipPcPi i = (A_i, B_i)`; `ipPcWZ i = (W_i, Z_i)`.
* `histGamma H i = (H i, W_{i−1}, Z_{i−1})`, the paper's `(Γ_{i−1}, W_{i−1}, Z_{i−1}, M_i)` when
  `H i` is `(Γ_{i−1}, M_i)`; it is trivial for `i = 0`.
* `IsRoundHistory H`: for `1 ≤ i ≤ r`, `H i` refines `histGamma H (i − 1)` by data of the
  sender of round `i`. Then every `H i` and every `histGamma H i` is a rectangle history.

## The events

* `permLaw H i ω`: the law `Q` of `(A_i, B_i)` given `H i` at `ω`.
* `collisionAt H i ω = 4^n ∑_u P(u)²` for the law `P` of `(W_i, Z_i)` given `histGamma H i`:
  `2^{D₂(W_i, Z_i | γ_{i−1}, w_{i−1}, z_{i−1}, m_i)}`.
* `CollisionGrowth H Φ i` (the paper's `E_i`: `D₂(…) > Φ_i`) and `MinEntropyLoss H d i` (the
  paper's `E'_i`: `D∞(A_i, B_i | γ_{i−1}, m_i) > d`). `collisionAt_zero`: `E_0` never happens.

**Identification with the paper's `E_i`.** `CollisionGrowth` is defined literally through the
law of `(W_i, Z_i)` given `(Γ_{i−1}, W_{i−1}, Z_{i−1}, M_i)`. `IsRoundHistory.law_ipPcWZ_eq`
proves that this law is `Q^{(w_{i−1}, z_{i−1})}`, the law of `(A_i w_{i−1}, B_i z_{i−1})` for
`(A_i, B_i) ∼ Q`, the form used in the proof of Lemma 7.6. `IsRoundHistory.law_prev_eq` proves
that the law of `(W_{i−1}, Z_{i−1})` given `(Γ_{i−1}, M_i)` equals its law given
`(Γ_{i−2}, W_{i−2}, Z_{i−2}, M_{i−1})`.

## Lemmas 7.6 and 7.7

* `IsRoundHistory.condAt_collisionGrowth_le`, `IsRoundHistory.prob_collisionGrowth_le_mul` and
  `IsRoundHistory.prob_collisionGrowth_le`: Lemma 7.6, from `collision_step`.
* `IsRoundHistory.condAt_correct_le`: Lemma 7.7 on one fiber of `H r`, from `bias_final`. The
  output belongs to the receiver of round `r` (`ownedOn_run`).

No statement divides by a quantity that may vanish, and `log₂ n` appears only with `2 ≤ n`.
-/

namespace CommunicationComplexity.Rounds

open FinDist Finset Equiv

/-! ### Ownership and refinement of histories -/

section Ownership

variable {Ωa Ωb ι κ α β : Type*}

/-- `SameSide s ω ω'`: the outcomes `ω` and `ω'` have the same input of party `s` (`false` for
Alice, `true` for Bob, as in `LProtocol.WithinRounds`). -/
def SameSide (s : Bool) (ω ω' : Ωa × Ωb) : Prop :=
  match s with
  | false => ω.1 = ω'.1
  | true => ω.2 = ω'.2

theorem sameSide_false {ω ω' : Ωa × Ωb} : SameSide false ω ω' ↔ ω.1 = ω'.1 :=
  Iff.rfl

theorem sameSide_true {ω ω' : Ωa × Ωb} : SameSide true ω ω' ↔ ω.2 = ω'.2 :=
  Iff.rfl

/-- **Ownership relative to a history** (plan §2 item 2). `OwnedOn B s V`: on each fiber of the
history `B`, the random variable `V` is a function of party `s`'s input alone. With `B` constant
this says that `V` is a function of party `s`'s input. -/
def OwnedOn (B : Ωa × Ωb → ι) (s : Bool) (V : Ωa × Ωb → α) : Prop :=
  ∀ ω ω', SameSide s ω ω' → B ω = B ω' → V ω = V ω'

/-- `Refines H B`: the history `H` determines the history `B`. -/
def Refines (H : Ωa × Ωb → κ) (B : Ωa × Ωb → ι) : Prop :=
  ∀ ω ω', H ω = H ω' → B ω = B ω'

theorem Refines.refl (H : Ωa × Ωb → ι) : Refines H H :=
  fun _ _ h => h

theorem Refines.trans {H : Ωa × Ωb → κ} {B : Ωa × Ωb → ι} {C : Ωa × Ωb → α}
    (h₁ : Refines H B) (h₂ : Refines B C) : Refines H C :=
  fun _ _ h => h₂ _ _ (h₁ _ _ h)

/-- Every history refines a constant one. -/
theorem refines_const (H : Ωa × Ωb → κ) (c : ι) : Refines H fun _ => c :=
  fun _ _ _ => rfl

/-- A refinement on a finer base is a refinement on a coarser one, and ownership relative to a
coarse history passes to a finer one. -/
theorem OwnedOn.mono {B₁ : Ωa × Ωb → ι} {B₂ : Ωa × Ωb → κ} {s : Bool} {V : Ωa × Ωb → α}
    (h : OwnedOn B₁ s V) (h₂₁ : Refines B₂ B₁) : OwnedOn B₂ s V :=
  fun ω ω' hs hB => h ω ω' hs (h₂₁ ω ω' hB)

theorem OwnedOn.pair {B : Ωa × Ωb → ι} {s : Bool} {V : Ωa × Ωb → α} {V' : Ωa × Ωb → β}
    (h : OwnedOn B s V) (h' : OwnedOn B s V') : OwnedOn B s fun ω => (V ω, V' ω) :=
  fun ω ω' hs hB => Prod.ext (h ω ω' hs hB) (h' ω ω' hs hB)

theorem OwnedOn.comp {B : Ωa × Ωb → ι} {s : Bool} {V : Ωa × Ωb → α} (h : OwnedOn B s V)
    (f : α → β) : OwnedOn B s fun ω => f (V ω) :=
  fun ω ω' hs hB => congrArg f (h ω ω' hs hB)

theorem ownedOn_self (B : Ωa × Ωb → ι) (s : Bool) : OwnedOn B s B :=
  fun _ _ _ hB => hB

/-- **Refinements by one party keep rectangle fibers** (generalizing `refineA_rectFibers` and
`refineB_rectFibers`): if `H` refines a rectangle history `B` and is owned by one party on the
fibers of `B`, then `H` has rectangle fibers. -/
theorem RectFibers.of_refines {B : Ωa × Ωb → ι} {H : Ωa × Ωb → κ} {s : Bool}
    (hB : RectFibers B) (hHB : Refines H B) (hH : OwnedOn B s H) : RectFibers H := by
  intro a a' b b' h
  have e : B (a, b') = B (a, b) := hB a a' b b' (hHB _ _ h)
  cases s with
  | false => exact hH (a, b') (a, b) rfl e
  | true => exact (hH (a, b') (a', b') rfl (e.trans (hHB _ _ h))).trans h.symm

/-- In a rectangle fiber, the cross points stay in the fiber. -/
theorem RectFibers.mem_cross {B : Ωa × Ωb → ι} (hB : RectFibers B) {a a₀ : Ωa} {b b₀ : Ωb}
    (h : B (a, b) = B (a₀, b₀)) : B (a, b₀) = B (a₀, b₀) ∧ B (a₀, b) = B (a₀, b₀) :=
  ⟨(hB a a₀ b b₀ h).trans h, (hB.cross_left h).trans h⟩

/-- On a fiber of a rectangle history, a variable owned by Alice is a function of Alice's
input. -/
theorem OwnedOn.eq_of_false {B : Ωa × Ωb → ι} {W : Ωa × Ωb → α} (hB : RectFibers B)
    (hW : OwnedOn B false W) {a₀ : Ωa} {b₀ : Ωb} (ω : Ωa × Ωb) (hω : B ω = B (a₀, b₀)) :
    W ω = W (ω.1, b₀) :=
  hW ω (ω.1, b₀) rfl (hω.trans (hB.mem_cross hω).1.symm)

/-- On a fiber of a rectangle history, a variable owned by Bob is a function of Bob's input. -/
theorem OwnedOn.eq_of_true {B : Ωa × Ωb → ι} {W : Ωa × Ωb → α} (hB : RectFibers B)
    (hW : OwnedOn B true W) {a₀ : Ωa} {b₀ : Ωb} (ω : Ωa × Ωb) (hω : B ω = B (a₀, b₀)) :
    W ω = W (a₀, ω.2) :=
  hW ω (a₀, ω.2) rfl (hω.trans (hB.mem_cross hω).2.symm)

end Ownership

/-! ### Conditional laws on rectangle fibers, relative to ownership -/

section RefineLaws

variable {Ωa Ωb ι κ α β : Type*} [Fintype Ωa] [Fintype Ωb] [DecidableEq Ωa] [DecidableEq Ωb]
  [Nonempty Ωa] [Nonempty Ωb] [DecidableEq ι] [DecidableEq κ] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

omit [DecidableEq Ωa] [DecidableEq Ωb] [Nonempty Ωa] [Nonempty Ωb] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] in
/-- An Alice refinement keeps Bob's side of the fiber. -/
theorem fiberB_eq_of_refines {B : Ωa × Ωb → ι} {H : Ωa × Ωb → κ} (hB : RectFibers B)
    (hHB : Refines H B) (hH : OwnedOn B false H) (ω₀ : Ωa × Ωb) :
    fiberB H (H ω₀) = fiberB B (B ω₀) := by
  obtain ⟨a₀, b₀⟩ := ω₀
  ext b
  simp only [mem_fiberB]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, hHB _ _ ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a₀, hH (a₀, b) (a₀, b₀) rfl (hB.mem_cross ha).2⟩

omit [DecidableEq Ωa] [DecidableEq Ωb] [Nonempty Ωa] [Nonempty Ωb] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] in
/-- A Bob refinement keeps Alice's side of the fiber. -/
theorem fiberA_eq_of_refines {B : Ωa × Ωb → ι} {H : Ωa × Ωb → κ} (hB : RectFibers B)
    (hHB : Refines H B) (hH : OwnedOn B true H) (ω₀ : Ωa × Ωb) :
    fiberA H (H ω₀) = fiberA B (B ω₀) := by
  obtain ⟨a₀, b₀⟩ := ω₀
  ext a
  simp only [mem_fiberA]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, hHB _ _ hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b₀, hH (a, b₀) (a₀, b₀) rfl (hB.mem_cross hb).1⟩

/-- **A refinement by one party leaves the other party's laws unchanged** (plan §2 item 2 and §8;
Section 7.1, proof of Lemma 7.6: "additional conditioning does not change its distribution, due
to the rectangle property"). Let `B` be a rectangle history and let `H` refine `B` by data of
party `s` (on each fiber of `B`, `H` is a function of party `s`'s input). Then every `V` owned by
the other party on the fibers of `B` has the same conditional law given `H` as given `B`. -/
theorem law_condAt_eq_of_refines {B : Ωa × Ωb → ι} {H : Ωa × Ωb → κ} {s : Bool}
    {V : Ωa × Ωb → α} (hB : RectFibers B) (hHB : Refines H B) (hH : OwnedOn B s H)
    (hV : OwnedOn B (!s) V) (ω₀ : Ωa × Ωb) :
    (condAt H ω₀).law V = (condAt B ω₀).law V := by
  have hHr := hB.of_refines hHB hH
  obtain ⟨a₀, b₀⟩ := ω₀
  cases s with
  | false =>
    have key : ∀ ω, B ω = B (a₀, b₀) → V ω = V (a₀, ω.2) := by
      rintro ⟨a, b⟩ hω
      exact hV (a, b) (a₀, b) rfl (hω.trans (hB.mem_cross hω).2.symm)
    have hpH := unif_eventMass_fiber_pos H (a₀, b₀)
    have hpB := unif_eventMass_fiber_pos B (a₀, b₀)
    calc (condAt H (a₀, b₀)).law V
        = (condAt H (a₀, b₀)).law fun ω => (fun b => V (a₀, b)) ω.2 :=
          law_condAt_congr fun ω hω => key ω (hHB _ _ hω)
      _ = (uniform (fiberB H (H (a₀, b₀))) (fiberB_nonempty_of_pos hpH)).law
            fun b => V (a₀, b) :=
            law_snd_cond_rectFiber hHr _ hpH fun b => V (a₀, b)
      _ = (uniform (fiberB B (B (a₀, b₀))) (fiberB_nonempty_of_pos hpB)).law
            fun b => V (a₀, b) := by
          rw [uniform_congr (fiberB_eq_of_refines hB hHB hH (a₀, b₀))]
      _ = (condAt B (a₀, b₀)).law fun ω => (fun b => V (a₀, b)) ω.2 :=
          (law_snd_cond_rectFiber hB _ hpB fun b => V (a₀, b)).symm
      _ = (condAt B (a₀, b₀)).law V := (law_condAt_congr fun ω hω => key ω hω).symm
  | true =>
    have key : ∀ ω, B ω = B (a₀, b₀) → V ω = V (ω.1, b₀) := by
      rintro ⟨a, b⟩ hω
      exact hV (a, b) (a, b₀) rfl (hω.trans (hB.mem_cross hω).1.symm)
    have hpH := unif_eventMass_fiber_pos H (a₀, b₀)
    have hpB := unif_eventMass_fiber_pos B (a₀, b₀)
    calc (condAt H (a₀, b₀)).law V
        = (condAt H (a₀, b₀)).law fun ω => (fun a => V (a, b₀)) ω.1 :=
          law_condAt_congr fun ω hω => key ω (hHB _ _ hω)
      _ = (uniform (fiberA H (H (a₀, b₀))) (fiberA_nonempty_of_pos hpH)).law
            fun a => V (a, b₀) :=
            law_fst_cond_rectFiber hHr _ hpH fun a => V (a, b₀)
      _ = (uniform (fiberA B (B (a₀, b₀))) (fiberA_nonempty_of_pos hpB)).law
            fun a => V (a, b₀) := by
          rw [uniform_congr (fiberA_eq_of_refines hB hHB hH (a₀, b₀))]
      _ = (condAt B (a₀, b₀)).law fun ω => (fun a => V (a, b₀)) ω.1 :=
          (law_fst_cond_rectFiber hB _ hpB fun a => V (a, b₀)).symm
      _ = (condAt B (a₀, b₀)).law V := (law_condAt_congr fun ω hω => key ω hω).symm

/-- **Independence on rectangle fibers, relative to ownership** (Section 7.1, proofs of
Lemmas 7.6 and 7.7: "conditionally independent, due to the rectangle property"). On each fiber
of a rectangle history `B`, a random variable owned by one party and one owned by the other are
independent. -/
theorem law_pair_condAt_eq_prod {B : Ωa × Ωb → ι} {s : Bool} {V : Ωa × Ωb → α}
    {V' : Ωa × Ωb → β} (hB : RectFibers B) (hV : OwnedOn B s V) (hV' : OwnedOn B (!s) V')
    (ω₀ : Ωa × Ωb) :
    (condAt B ω₀).law (fun ω => (V ω, V' ω)) =
      ((condAt B ω₀).law V).prod ((condAt B ω₀).law V') := by
  obtain ⟨a₀, b₀⟩ := ω₀
  have hp := unif_eventMass_fiber_pos B (a₀, b₀)
  cases s with
  | false =>
    have kV := hV.eq_of_false hB (a₀ := a₀) (b₀ := b₀)
    have kV' := hV'.eq_of_true hB (a₀ := a₀) (b₀ := b₀)
    have e1 : (condAt B (a₀, b₀)).law V = (uniform (fiberA B (B (a₀, b₀)))
        (fiberA_nonempty_of_pos hp)).law fun a => V (a, b₀) :=
      (law_condAt_congr kV).trans (law_fst_cond_rectFiber hB _ hp fun a => V (a, b₀))
    have e2 : (condAt B (a₀, b₀)).law V' = (uniform (fiberB B (B (a₀, b₀)))
        (fiberB_nonempty_of_pos hp)).law fun b => V' (a₀, b) :=
      (law_condAt_congr kV').trans (law_snd_cond_rectFiber hB _ hp fun b => V' (a₀, b))
    rw [e1, e2, law_condAt_congr (V' := fun ω => ((fun a => V (a, b₀)) ω.1,
      (fun b => V' (a₀, b)) ω.2)) fun ω hω => Prod.ext (kV ω hω) (kV' ω hω)]
    exact law_pair_cond_rectFiber hB _ hp (fun a => V (a, b₀)) fun b => V' (a₀, b)
  | true =>
    have kV := hV.eq_of_true hB (a₀ := a₀) (b₀ := b₀)
    have kV' := hV'.eq_of_false hB (a₀ := a₀) (b₀ := b₀)
    have e1 : (condAt B (a₀, b₀)).law V = (uniform (fiberB B (B (a₀, b₀)))
        (fiberB_nonempty_of_pos hp)).law fun b => V (a₀, b) :=
      (law_condAt_congr kV).trans (law_snd_cond_rectFiber hB _ hp fun b => V (a₀, b))
    have e2 : (condAt B (a₀, b₀)).law V' = (uniform (fiberA B (B (a₀, b₀)))
        (fiberA_nonempty_of_pos hp)).law fun a => V' (a, b₀) :=
      (law_condAt_congr kV').trans (law_fst_cond_rectFiber hB _ hp fun a => V' (a, b₀))
    rw [e1, e2, law_condAt_congr (V' := fun ω => ((fun b => V (a₀, b)) ω.2,
      (fun a => V' (a, b₀)) ω.1)) fun ω hω => Prod.ext (kV ω hω) (kV' ω hω), condAt,
      condLaw_rectFiber_eq_prod hB _ hp]
    exact law_prod_comp_swap _ _ (fun a => V' (a, b₀)) fun b => V (a₀, b)

end RefineLaws

/-! ### `IP∘PC`: histories and the events of Section 7.1 -/

section IpPc

variable {n r : ℕ}

/-- The probability space of Section 7.1: Alice's and Bob's inputs of `IP∘PC_{n,r}`, under the
uniform law. -/
abbrev IpPcΩ (n r : ℕ) : Type := IpPcAlice n r × IpPcBob n r

/-- **The owner of `U_i`**, who sends in round `i` (plan §2 item 1): Bob (`true`) for even `i`,
Alice (`false`) for odd `i`. -/
def ipPcOwner (i : ℕ) : Bool :=
  decide (i % 2 = 0)

theorem ipPcOwner_eq (i : ℕ) : ipPcOwner i = decide (i % 2 = 0) :=
  rfl

theorem ipPcOwner_eq_true_iff {i : ℕ} : ipPcOwner i = true ↔ i % 2 = 0 := by
  simp [ipPcOwner]

theorem ipPcOwner_eq_false_iff {i : ℕ} : ipPcOwner i = false ↔ i % 2 = 1 := by
  simp [ipPcOwner]

theorem ipPcOwner_succ (i : ℕ) : ipPcOwner (i + 1) = !ipPcOwner i := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
    simp [ipPcOwner, h, Nat.succ_mod_two_eq_zero_iff]

theorem ipPcOwner_sub_one {i : ℕ} (hi : 1 ≤ i) : ipPcOwner (i - 1) = !ipPcOwner i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp [ipPcOwner_succ]

/-- The paper's `(A_i, B_i)` as a random variable (`(1, 1)` outside `1 ≤ i ≤ r`). -/
def ipPcPi (i : ℕ) (ω : IpPcΩ n r) : Perm (Fin n) × Perm (Fin n) :=
  ipPcPerms ω.1 ω.2 i

/-- The paper's `(W_i, Z_i)` as a random variable. -/
def ipPcWZ (i : ℕ) (ω : IpPcΩ n r) : (Fin n → Bool) × (Fin n → Bool) :=
  (ipPcW ω.1 ω.2 i, ipPcZ ω.1 ω.2 i)

theorem ipPcWZ_succ (i : ℕ) (ω : IpPcΩ n r) :
    ipPcWZ (i + 1) ω = (permAct (ipPcPi (i + 1) ω).1 (ipPcWZ i ω).1,
      permAct (ipPcPi (i + 1) ω).2 (ipPcWZ i ω).2) :=
  rfl

/-- **Ownership of `(A_i, B_i)`**: it is a function of its owner's input. -/
theorem ipPcPi_eq_of_sameSide {i : ℕ} {ω ω' : IpPcΩ n r} (h : SameSide (ipPcOwner i) ω ω') :
    ipPcPi i ω = ipPcPi i ω' := by
  obtain ⟨a, b⟩ := ω
  obtain ⟨a', b'⟩ := ω'
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · have ho : ipPcOwner i = true := by simp [ipPcOwner, hi]
    rw [ho] at h
    change b = b' at h
    subst h
    exact ipPcPerms_eq_of_even a a' b hi
  · have ho : ipPcOwner i = false := by simp [ipPcOwner, hi]
    rw [ho] at h
    change a = a' at h
    subst h
    exact ipPcPerms_eq_of_odd a b b' hi

/-- **Ownership of `U_i`**: it is a function of its owner's input. -/
theorem ipPcU_eq_of_sameSide {i : ℕ} {ω ω' : IpPcΩ n r} (h : SameSide (ipPcOwner i) ω ω') :
    ipPcU ω.1 ω.2 i = ipPcU ω'.1 ω'.2 i := by
  obtain ⟨a, b⟩ := ω
  obtain ⟨a', b'⟩ := ω'
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · have ho : ipPcOwner i = true := by simp [ipPcOwner, hi]
    rw [ho] at h
    change b = b' at h
    subst h
    exact ipPcU_eq_of_even a a' b hi
  · have ho : ipPcOwner i = false := by simp [ipPcOwner, hi]
    rw [ho] at h
    change a = a' at h
    subst h
    exact ipPcU_eq_of_odd a b b' hi

theorem ownedOn_ipPcPi {ι : Type*} (B : IpPcΩ n r → ι) (i : ℕ) :
    OwnedOn B (ipPcOwner i) (ipPcPi i) :=
  fun _ _ hs _ => ipPcPi_eq_of_sameSide hs

theorem ownedOn_ipPcPi' {ι : Type*} (B : IpPcΩ n r → ι) (i : ℕ) :
    OwnedOn B (!!ipPcOwner i) (ipPcPi i) := by
  rw [Bool.not_not]
  exact ownedOn_ipPcPi B i

variable {ι : Type*}

/-- **The conditioning of the event `E_i`** (Section 7.1), for a history family `H`, where
`H i` plays the paper's `(Γ_{i−1}, M_i)`: `histGamma H i = (H i, W_{i−1}, Z_{i−1})` for
`i ≥ 1`, the paper's `(Γ_{i−1}, W_{i−1}, Z_{i−1}, M_i)`. For `i = 0` it is trivial
(`Γ_0 = ∅`). -/
def histGamma (H : ℕ → IpPcΩ n r → ι) :
    ℕ → IpPcΩ n r → Option (ι × (Fin n → Bool) × (Fin n → Bool))
  | 0, _ => none
  | i + 1, ω => some (H (i + 1) ω, ipPcWZ i ω)

theorem histGamma_zero (H : ℕ → IpPcΩ n r → ι) (ω : IpPcΩ n r) : histGamma H 0 ω = none :=
  rfl

theorem histGamma_succ (H : ℕ → IpPcΩ n r → ι) (i : ℕ) (ω : IpPcΩ n r) :
    histGamma H (i + 1) ω = some (H (i + 1) ω, ipPcWZ i ω) :=
  rfl

/-- **Round histories** (plan §2 items 2 and 5). A family `H` of histories, `H i` for
`1 ≤ i ≤ r` playing the paper's `(Γ_{i−1}, M_i)`, such that each `H i` refines the previous
conditioning `histGamma H (i − 1)` (the paper's `(Γ_{i−2}, W_{i−2}, Z_{i−2}, M_{i−1})`) by data of
the sender of round `i` alone: the newly revealed `U_{i−2}` (owned by the sender of round `i`),
the round-`i` messages, and in Section 7.2 the virtual message of `U_i`. -/
def IsRoundHistory (H : ℕ → IpPcΩ n r → ι) : Prop :=
  ∀ i, 1 ≤ i → i ≤ r →
    Refines (H i) (histGamma H (i - 1)) ∧ OwnedOn (histGamma H (i - 1)) (ipPcOwner i) (H i)

theorem isRoundHistory_iff (H : ℕ → IpPcΩ n r → ι) :
    IsRoundHistory H ↔ ∀ i, 1 ≤ i → i ≤ r →
      Refines (H i) (histGamma H (i - 1)) ∧ OwnedOn (histGamma H (i - 1)) (ipPcOwner i) (H i) :=
  Iff.rfl

/-- `(W_{i−1}, Z_{i−1})` is owned by the receiver of round `i` on the fibers of
`histGamma H (i − 1)`: `W_{i−2}, Z_{i−2}` are fixed there, and `(A_{i−1}, B_{i−1})` belongs to
the sender of round `i − 1`. -/
theorem ownedOn_ipPcWZ_histGamma (H : ℕ → IpPcΩ n r → ι) {i : ℕ} (hi : 1 ≤ i) :
    OwnedOn (histGamma H (i - 1)) (!ipPcOwner i) (ipPcWZ (i - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel, ipPcOwner_succ, Bool.not_not]
  cases k with
  | zero =>
    intro ω ω' hs _
    have ho : ipPcOwner 0 = true := rfl
    rw [ho] at hs
    change ω.2 = ω'.2 at hs
    simp only [ipPcWZ, ipPcW, ipPcZ, hs]
  | succ m =>
    intro ω ω' hs hB
    simp only [histGamma_succ, Option.some.injEq, Prod.mk.injEq] at hB
    rw [ipPcWZ_succ, ipPcWZ_succ, hB.2, ipPcPi_eq_of_sameSide hs]

theorem refines_histGamma_succ (H : ℕ → IpPcΩ n r → ι) (i : ℕ) :
    Refines (histGamma H (i + 1)) (H (i + 1)) := fun ω ω' h => by
  simp only [histGamma_succ, Option.some.injEq, Prod.mk.injEq] at h
  exact h.1

namespace IsRoundHistory

variable {H : ℕ → IpPcΩ n r → ι}

/-- The previous conditioning is determined by `H i`. -/
theorem refines (hH : IsRoundHistory H) {i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r) :
    Refines (H i) (histGamma H (i - 1)) :=
  (hH i hi hir).1

/-- `(W_{i−1}, Z_{i−1})` is owned by the receiver of round `i` on the fibers of `H i`. -/
theorem ownedOn_ipPcWZ (hH : IsRoundHistory H) {i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r) :
    OwnedOn (H i) (!ipPcOwner i) (ipPcWZ (i - 1)) :=
  (ownedOn_ipPcWZ_histGamma H hi).mono (hH.refines hi hir)

/-- `histGamma H i` refines `H i` by data of the receiver of round `i`. -/
theorem ownedOn_histGamma (hH : IsRoundHistory H) {i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r) :
    OwnedOn (H i) (!ipPcOwner i) (histGamma H i) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  intro ω ω' hs hH'
  have h := hH.ownedOn_ipPcWZ hi hir ω ω' hs hH'
  simp only [Nat.add_sub_cancel] at h
  simp only [histGamma_succ, hH', h]

/-- **All conditionings of Section 7.1 are rectangle histories.** -/
theorem rectFibers_histGamma (hH : IsRoundHistory H) :
    ∀ i, i ≤ r → RectFibers (histGamma H i)
  | 0, _ => fun _ _ _ _ _ => rfl
  | k + 1, hk => by
    have h1 : RectFibers (H (k + 1)) :=
      (hH.rectFibers_histGamma k (by omega)).of_refines (hH.refines (by omega) hk)
        (hH (k + 1) (by omega) hk).2
    exact h1.of_refines (refines_histGamma_succ H k) (hH.ownedOn_histGamma (by omega) hk)

/-- **The paper's `(Γ_{i−1}, M_i)` is a rectangle history.** -/
theorem rectFibers (hH : IsRoundHistory H) {i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r) :
    RectFibers (H i) :=
  (hH.rectFibers_histGamma (i - 1) (by omega)).of_refines (hH.refines hi hir) (hH i hi hir).2

end IsRoundHistory

end IpPc

/-! ### The events `E_i` and `E'_i` -/

section Events

variable {n r : ℕ} {ι : Type*}

/-- **The law `Q` of `(A_i, B_i)` given the history `H i` at `ω`** (Section 7.1: the
distribution of `(A_i, B_i)` given `(Γ_{i−1}, M_i) = (γ_{i−1}, m_i)`). -/
noncomputable def permLaw (H : ℕ → IpPcΩ n r → ι) (i : ℕ) (ω : IpPcΩ n r) :
    FinDist (Perm (Fin n) × Perm (Fin n)) :=
  (condAt (H i) ω).law (ipPcPi i)

/-- **`2^{D₂(W_i, Z_i | γ_{i−1}, w_{i−1}, z_{i−1}, m_i)}`** (Section 7.1), at the outcome `ω`:
`4^n ∑_u P(u)²` for the law `P` of `(W_i, Z_i)` given `histGamma H i`. For `i = 0` the
conditioning is trivial. -/
noncomputable def collisionAt (H : ℕ → IpPcΩ n r → ι) (i : ℕ) (ω : IpPcΩ n r) : ℝ :=
  4 ^ n * ∑ u, ((condAt (histGamma H i) ω).law (ipPcWZ i)).prob u ^ 2

/-- **The event `E_i`** (Section 7.1): `D₂(W_i, Z_i | γ_{i−1}, w_{i−1}, z_{i−1}, m_i) > Φ_i`, i.e.
`2^{Φ_i} < 4^n ∑_u P(u)²`. The threshold `Φ i ω` may depend on the outcome (through the
history, as in Section 7.2); in Section 7.1 it is the constant `weakThreshold`. With `Φ 0 = 0`,
`E_0` never happens (`not_collisionGrowth_zero`), as in the paper. -/
def CollisionGrowth (H : ℕ → IpPcΩ n r → ι) (Φ : ℕ → IpPcΩ n r → ℝ) (i : ℕ)
    (ω : IpPcΩ n r) : Prop :=
  (2 : ℝ) ^ Φ i ω < collisionAt H i ω

/-- **The event `E'_i`** (Section 7.1): `D∞(A_i, B_i | γ_{i−1}, m_i) > d`, i.e. some pair `p`
has `(n!)² · Q(p) > 2^d` for the law `Q` of `(A_i, B_i)` given `H i`. The paper takes
`d = L_i + n`; here `d ω` is any bound, `c + n` in Section 7.1. -/
def MinEntropyLoss (H : ℕ → IpPcΩ n r → ι) (d : IpPcΩ n r → ℝ) (i : ℕ) (ω : IpPcΩ n r) :
    Prop :=
  ∃ p, (2 : ℝ) ^ d ω < (n.factorial : ℝ) ^ 2 * (permLaw H i ω).prob p

theorem collisionGrowth_iff (H : ℕ → IpPcΩ n r → ι) (Φ : ℕ → IpPcΩ n r → ℝ) (i : ℕ)
    (ω : IpPcΩ n r) : CollisionGrowth H Φ i ω ↔ (2 : ℝ) ^ Φ i ω < collisionAt H i ω :=
  Iff.rfl

theorem minEntropyLoss_iff (H : ℕ → IpPcΩ n r → ι) (d : IpPcΩ n r → ℝ) (i : ℕ)
    (ω : IpPcΩ n r) : MinEntropyLoss H d i ω ↔
      ∃ p, (2 : ℝ) ^ d ω < (n.factorial : ℝ) ^ 2 * (permLaw H i ω).prob p :=
  Iff.rfl

theorem permLaw_congr {H : ℕ → IpPcΩ n r → ι} {i : ℕ} {ω ω' : IpPcΩ n r} (h : H i ω = H i ω') :
    permLaw H i ω = permLaw H i ω' := by
  rw [permLaw, permLaw, condAt_congr h]

theorem collisionAt_congr {H : ℕ → IpPcΩ n r → ι} {i : ℕ} {ω ω' : IpPcΩ n r}
    (h : histGamma H i ω = histGamma H i ω') : collisionAt H i ω = collisionAt H i ω' := by
  rw [collisionAt, collisionAt, condAt_congr h]

/-- The bit vectors `(X, Y)` are uniform: any two values are exchanged by a bijection of Bob's
input. -/
theorem law_ipPcWZ_zero_prob {κ : Type*} (G : IpPcΩ n r → κ) (hG : ∀ ω ω', ω.1 = ω'.1 →
    ω.2.2.2 = ω'.2.2.2 → G ω = G ω') (ω₀ : IpPcΩ n r) (u : (Fin n → Bool) × (Fin n → Bool)) :
    ((condAt G ω₀).law (ipPcWZ 0)).prob u = ((4 : ℝ) ^ n)⁻¹ := by
  rw [law_condAt_prob_eq_inv_card _ ω₀ u]
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    norm_num
  · intro z z'
    let eB : IpPcBob n r ≃ IpPcBob n r :=
      (Equiv.prodAssoc _ _ _).symm.trans
        ((Equiv.prodCongr (Equiv.swap z z') (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
    refine ⟨Equiv.prodCongr (Equiv.refl _) eB, fun ω => hG _ _ rfl rfl, fun ω => ?_⟩
    rfl

/-- **`E_0` never happens** (Section 7.1: "define `E_0 = ∅` to be a never happening event"):
without conditioning, `(W_0, Z_0) = (X, Y)` is uniform, so `4^n ∑ P² = 1 = 2^0`. -/
theorem collisionAt_zero (H : ℕ → IpPcΩ n r → ι) (ω : IpPcΩ n r) : collisionAt H 0 ω = 1 := by
  rw [collisionAt, Finset.sum_congr rfl fun u _ => by
    rw [law_ipPcWZ_zero_prob (histGamma H 0) (fun _ _ _ _ => rfl) ω u]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [← mul_pow]
  norm_num
  field_simp

end Events

/-! ### Lemmas 7.6 and 7.7 for round histories -/

section OneRound

variable {n r : ℕ} {ι : Type*} [DecidableEq ι] {H : ℕ → IpPcΩ n r → ι}

namespace IsRoundHistory

/-- **Identification of `E_i` with the paper's event** (Section 7.1, proof of Lemma 7.6:
"`(A_i, B_i)` is conditionally independent of `(W_{i−1}, Z_{i−1})`"). Given
`(Γ_{i−1}, W_{i−1}, Z_{i−1}, M_i)`, the law of `(W_i, Z_i) = (A_i w_{i−1}, B_i z_{i−1})` is
`Q^{(w_{i−1}, z_{i−1})}`, where `Q` is the law of `(A_i, B_i)` given `(Γ_{i−1}, M_i)` alone:
revealing `(W_{i−1}, Z_{i−1})`, which is the receiver's on the fiber, does not change the law of
the sender's `(A_i, B_i)`. -/
theorem law_ipPcWZ_eq (hH : IsRoundHistory H) {i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r)
    (ω₀ : IpPcΩ n r) :
    (condAt (histGamma H i) ω₀).law (ipPcWZ i) =
      (permLaw H i ω₀).law fun p =>
        (permAct p.1 (ipPcWZ (i - 1) ω₀).1, permAct p.2 (ipPcWZ (i - 1) ω₀).2) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hfib : ∀ ω, histGamma H (k + 1) ω = histGamma H (k + 1) ω₀ →
      ipPcWZ (k + 1) ω = (fun p : Perm (Fin n) × Perm (Fin n) =>
        (permAct p.1 (ipPcWZ k ω₀).1, permAct p.2 (ipPcWZ k ω₀).2)) (ipPcPi (k + 1) ω) := by
    intro ω hω
    simp only [histGamma_succ, Option.some.injEq, Prod.mk.injEq] at hω
    rw [ipPcWZ_succ, hω.2]
  set F := fun p : Perm (Fin n) × Perm (Fin n) =>
    (permAct p.1 (ipPcWZ k ω₀).1, permAct p.2 (ipPcWZ k ω₀).2)
  have hc : (condAt (histGamma H (k + 1)) ω₀).law (fun ω => F (ipPcPi (k + 1) ω)) =
      ((condAt (histGamma H (k + 1)) ω₀).law (ipPcPi (k + 1))).law F :=
    law_comp_eq_law_law _ _ F
  rw [law_condAt_congr hfib, hc, permLaw, law_condAt_eq_of_refines (hH.rectFibers hi hir)
    (refines_histGamma_succ H k)
    (hH.ownedOn_histGamma hi hir) (ownedOn_ipPcPi' _ _) ω₀]

/-- **The previous collision is unchanged by the sender's new data** (Section 7.1, proof of
Lemma 7.6: `H₂(W_{i−1}, Z_{i−1} | γ_{i−1}, m_i) ≥ 2n − Φ_{i−1}`, "additional conditioning does not
change its distribution, due to the rectangle property"). -/
theorem law_prev_eq (hH : IsRoundHistory H) {i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r)
    (ω₀ : IpPcΩ n r) :
    (condAt (H i) ω₀).law (ipPcWZ (i - 1)) =
      (condAt (histGamma H (i - 1)) ω₀).law (ipPcWZ (i - 1)) :=
  law_condAt_eq_of_refines (hH.rectFibers_histGamma (i - 1) (by omega)) (hH.refines hi hir)
    (hH i hi hir).2 (ownedOn_ipPcWZ_histGamma H hi) ω₀

theorem collision_prev_eq (hH : IsRoundHistory H) {i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r)
    (ω₀ : IpPcΩ n r) :
    4 ^ n * ∑ u, ((condAt (H i) ω₀).law (ipPcWZ (i - 1))).prob u ^ 2 =
      collisionAt H (i - 1) ω₀ := by
  rw [hH.law_prev_eq hi hir, collisionAt]

/-- On the fiber of `H i`, the collision of round `i` is a function of `(W_{i−1}, Z_{i−1})`. -/
theorem collisionAt_eq_of_fiber (hH : IsRoundHistory H) {i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r)
    {ω₀ ω : IpPcΩ n r} (h : H i ω = H i ω₀) :
    collisionAt H i ω = 4 ^ n * ∑ v, (((permLaw H i ω₀).law fun p =>
      (permAct p.1 (ipPcWZ (i - 1) ω).1, permAct p.2 (ipPcWZ (i - 1) ω).2)).prob v) ^ 2 := by
  rw [collisionAt, hH.law_ipPcWZ_eq hi hir ω, permLaw_congr h]

/-- **Lemma 7.6 on one fiber** of `H i`: if the previous collision is at most `2^φ` (`¬E_{i−1}`)
and `D∞(A_i, B_i | H i) ≤ d` (`¬E'_i`), then the collision of round `i` exceeds
`2^{φ + (d + 6n)/log₂ n}` with conditional probability at most `2^{−n / log₂ n}`
(`collision_step`). -/
theorem condAt_collisionGrowth_le (hH : IsRoundHistory H) (hn : 2 ≤ n) {i : ℕ} (hi : 1 ≤ i)
    (hir : i ≤ r) (ω₀ : IpPcΩ n r) {φ d θ : ℝ} (hprev : collisionAt H (i - 1) ω₀ ≤ 2 ^ φ)
    (hQ : ∀ p, (n.factorial : ℝ) ^ 2 * (permLaw H i ω₀).prob p ≤ 2 ^ d)
    (hθ : φ + (d + 6 * n) / Real.logb 2 n ≤ θ) :
    (condAt (H i) ω₀).eventMass {ω | (2 : ℝ) ^ θ < collisionAt H i ω} ≤
      (2 : ℝ) ^ (-(n : ℝ) / Real.logb 2 n) := by
  classical
  set Q := permLaw H i ω₀
  set P := (condAt (H i) ω₀).law (ipPcWZ (i - 1))
  have h1 : (condAt (H i) ω₀).eventMass {ω | (2 : ℝ) ^ θ < collisionAt H i ω} =
      P.eventMass {u | (2 : ℝ) ^ θ < 4 ^ n * ∑ v,
        ((Q.law fun p => (permAct p.1 u.1, permAct p.2 u.2)).prob v) ^ 2} := by
    rw [eventMass_law]
    exact eventMass_condAt_congr fun ω hω => by
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hH.collisionAt_eq_of_fiber hi hir hω, Q]
  have hP : (4 : ℝ) ^ n * ∑ u, P.prob u ^ 2 ≤ 2 ^ φ :=
    (hH.collision_prev_eq hi hir ω₀).trans_le hprev
  refine le_trans ?_ (collision_step hn P.prob hP Q hQ)
  rw [h1, eventMass_eq_sum_ite, ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => P.nonneg u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le one_le_two hθ) hu

/-- **Lemma 7.6** for round histories, in the paper's conditional form
`Pr(E_i | ¬E_{i−1}, ¬E'_i) ≤ 2^{−n / log₂ n}`, multiplied out:
`Pr(E_i ∧ (¬E_{i−1} ∧ ¬E'_i)) ≤ 2^{−n / log₂ n} · Pr(¬E_{i−1} ∧ ¬E'_i)`. The thresholds `Φ i ω`
and min-entropy bounds `d ω` may depend on the history: it suffices that `Φ_i`, `Φ_{i−1}` and
`d` are functions of `H i` and that `Φ_i ≥ Φ_{i−1} + (d + 6n)/log₂ n`. -/
theorem prob_collisionGrowth_le_mul (hH : IsRoundHistory H) (hn : 2 ≤ n) {i : ℕ} (hi : 1 ≤ i)
    (hir : i ≤ r) {Φ : ℕ → IpPcΩ n r → ℝ} {d : IpPcΩ n r → ℝ}
    (hmeas : ∀ ω ω', H i ω = H i ω' → Φ i ω = Φ i ω' ∧ Φ (i - 1) ω = Φ (i - 1) ω' ∧ d ω = d ω')
    (hstep : ∀ ω, Φ (i - 1) ω + (d ω + 6 * n) / Real.logb 2 n ≤ Φ i ω) :
    (unif (IpPcΩ n r)).eventMass ({ω | CollisionGrowth H Φ i ω} ∩
        ({ω | ¬CollisionGrowth H Φ (i - 1) ω} ∩ {ω | ¬MinEntropyLoss H d i ω})) ≤
      (2 : ℝ) ^ (-(n : ℝ) / Real.logb 2 n) * (unif (IpPcΩ n r)).eventMass
        ({ω | ¬CollisionGrowth H Φ (i - 1) ω} ∩ {ω | ¬MinEntropyLoss H d i ω}) := by
  refine eventMass_inter_le_mul_of_condAt (H i) ?_ ?_
  · intro ω ω' h hω
    obtain ⟨-, hΦ', hd⟩ := hmeas ω ω' h
    obtain ⟨h1, h2⟩ := hω
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, CollisionGrowth] at h1 ⊢
      rwa [← hΦ', ← collisionAt_congr (hH.refines hi hir ω ω' h)]
    · simp only [Set.mem_ofPred_eq, MinEntropyLoss] at h2 ⊢
      rwa [← hd, ← permLaw_congr h]
  · intro ω₀ hω₀
    obtain ⟨h1, h2⟩ := hω₀
    simp only [Set.mem_ofPred_eq, CollisionGrowth, MinEntropyLoss, not_lt, not_exists] at h1 h2
    rw [eventMass_condAt_congr (T := {ω | (2 : ℝ) ^ Φ i ω₀ < collisionAt H i ω}) fun ω hω => by
      simp only [Set.mem_ofPred_eq, CollisionGrowth, (hmeas ω ω₀ hω).1]]
    exact hH.condAt_collisionGrowth_le hn hi hir ω₀ h1 h2 (hstep ω₀)

/-- **Lemma 7.6** for round histories, in the form used by the chaining:
`Pr(E_i ∧ ¬E_{i−1} ∧ ¬E'_i) ≤ 2^{−n / log₂ n}`. -/
theorem prob_collisionGrowth_le (hH : IsRoundHistory H) (hn : 2 ≤ n) {i : ℕ} (hi : 1 ≤ i)
    (hir : i ≤ r) {Φ : ℕ → IpPcΩ n r → ℝ} {d : IpPcΩ n r → ℝ}
    (hmeas : ∀ ω ω', H i ω = H i ω' → Φ i ω = Φ i ω' ∧ Φ (i - 1) ω = Φ (i - 1) ω' ∧ d ω = d ω')
    (hstep : ∀ ω, Φ (i - 1) ω + (d ω + 6 * n) / Real.logb 2 n ≤ Φ i ω) :
    (unif (IpPcΩ n r)).eventMass ({ω | CollisionGrowth H Φ i ω} ∩
        {ω | ¬CollisionGrowth H Φ (i - 1) ω} ∩ {ω | ¬MinEntropyLoss H d i ω}) ≤
      (2 : ℝ) ^ (-(n : ℝ) / Real.logb 2 n) := by
  rw [Set.inter_assoc]
  refine (hH.prob_collisionGrowth_le_mul hn hi hir hmeas hstep).trans ?_
  have h1 := (unif (IpPcΩ n r)).eventMass_le_one
    ({ω | ¬CollisionGrowth H Φ (i - 1) ω} ∩ {ω | ¬MinEntropyLoss H d i ω})
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / Real.logb 2 n) := by positivity
  nlinarith

end IsRoundHistory

/-- `[o = ⟨w, z⟩ mod 2] = (1 + (−1)^o (−1)^{⟨w, z⟩}) / 2`, with `(−1)^o` for `o : Bool` written
`if o then −1 else 1`. -/
theorem indicator_eq_decide (o : Bool) (x : ZMod 2) :
    (if o = decide (x = 1) then (1 : ℝ) else 0) =
      (1 + (if o then (-1 : ℝ) else 1) * (if x = 0 then (1 : ℝ) else -1)) / 2 := by
  have hx : x = 0 ∨ x = 1 := by
    have : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    exact this x
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases hx with rfl | rfl <;> cases o <;> norm_num [h10, h10.symm]

/-- The output of an `r`-round protocol is the receiver's on the fibers of a history that
determines the `r`-round prefix (Section 7.1, proof of Lemma 7.7: "the receiver of `M_r` has to
output based only on its own input and the full transcript"). -/
theorem ownedOn_run {κ : Type*} {π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool}
    (hπ : π.IsRoundProtocol r) {B : IpPcΩ n r → κ}
    (hB : Refines B fun ω => π.roundPrefix r ω.1 ω.2) :
    OwnedOn B (!ipPcOwner r) fun ω : IpPcΩ n r => π.run ω.1 ω.2 := by
  intro ω ω' hs hBω
  have hpre : π.roundPrefix r ω.1 ω.2 = π.roundPrefix r ω'.1 ω'.2 := hB ω ω' hBω
  obtain ⟨a, b⟩ := ω
  obtain ⟨a', b'⟩ := ω'
  rcases Nat.mod_two_eq_zero_or_one r with hr2 | hr2
  · have ho : (!ipPcOwner r) = false := by simp [ipPcOwner, hr2]
    rw [ho] at hs
    change a = a' at hs
    subst hs
    exact LProtocol.run_eq_of_roundPrefix_eq_of_even hπ hr2 hpre
  · have ho : (!ipPcOwner r) = true := by simp [ipPcOwner, hr2]
    rw [ho] at hs
    change b = b' at hs
    subst hs
    exact LProtocol.run_eq_of_roundPrefix_eq_of_odd hπ hr2 hpre

/-- The answer of `IP∘PC` is `⟨A_r W_{r−1}, B_r Z_{r−1}⟩`. -/
theorem ipPC_value_eq_dot_prev (hr : 1 ≤ r) (ω : IpPcΩ n r) :
    (ipPC n r).value ω.1 ω.2 = decide (Examples.dot (permAct (ipPcPi r ω).1 (ipPcWZ (r - 1) ω).1)
      (permAct (ipPcPi r ω).2 (ipPcWZ (r - 1) ω).2) = 1) := by
  have h := ipPcWZ_succ (r - 1) ω
  rw [Nat.sub_add_cancel hr] at h
  simp only [ipPcWZ, Prod.mk.injEq] at h
  rw [ipPC_value_eq_dot_W_Z, h.1, h.2]
  rfl

namespace IsRoundHistory

/-- **Lemma 7.7 on one fiber** of `H r` (the paper's `(Γ_{r−1}, M_r)`). If the previous
collision is at most `2^φ` (`¬E_{r−1}`) and `D∞(A_r, B_r | H r) ≤ d` (`¬E'_r`), then the
protocol is correct with conditional probability at most
`1/2 + 2^{(−n + φ + (d + 2n)/log₂ n)/2} / 2`. Given `H r`, the output is a function of the
receiver's `(W_{r−1}, Z_{r−1})` and other data, independent of the sender's `(A_r, B_r)`;
Equation (12) and `bias_final` bound the advantage. For `r = 1`, `(W_0, Z_0) = (X, Y)`. -/
theorem condAt_correct_le (hH : IsRoundHistory H) (hn : 2 ≤ n) (hr : 1 ≤ r)
    {π : LProtocol (IpPcAlice n r) (IpPcBob n r) Bool} (hπ : π.IsRoundProtocol r)
    (hHr : Refines (H r) fun ω => π.roundPrefix r ω.1 ω.2) (ω₀ : IpPcΩ n r) {φ d : ℝ}
    (hprev : collisionAt H (r - 1) ω₀ ≤ 2 ^ φ)
    (hQ : ∀ p, (n.factorial : ℝ) ^ 2 * (permLaw H r ω₀).prob p ≤ 2 ^ d) :
    (condAt (H r) ω₀).eventMass {ω | π.run ω.1 ω.2 = (ipPC n r).value ω.1 ω.2} ≤
      1 / 2 + (2 : ℝ) ^ ((-(n : ℝ) + φ + (d + 2 * n) / Real.logb 2 n) / 2) / 2 := by
  classical
  set μ := condAt (H r) ω₀ with hμ
  set Y : IpPcΩ n r → Bool × ((Fin n → Bool) × (Fin n → Bool)) :=
    fun ω => (π.run ω.1 ω.2, ipPcWZ (r - 1) ω) with hYdef
  have hY : OwnedOn (H r) (!ipPcOwner r) Y :=
    (ownedOn_run hπ hHr).pair (hH.ownedOn_ipPcWZ hr le_rfl)
  have hind := law_pair_condAt_eq_prod (hH.rectFibers hr le_rfl) hY (ownedOn_ipPcPi' (H r) r) ω₀
  set J := μ.law Y with hJ
  set Q := permLaw H r ω₀ with hQdef
  set sB : Bool → ℝ := fun o => if o then (-1 : ℝ) else 1 with hsB
  set g : (Fin n → Bool) × (Fin n → Bool) → ℝ := fun u => ∑ p, Q.prob p *
    (if Examples.dot (permAct p.1 u.1) (permAct p.2 u.2) = 0 then (1 : ℝ) else -1) with hg
  set f : (Fin n → Bool) × (Fin n → Bool) → ℝ := fun u => ∑ o, J.prob (o, u) * sB o with hf
  set P := μ.law (ipPcWZ (r - 1)) with hP
  have hPJ : ∀ u, P.prob u = ∑ o, J.prob (o, u) := fun u =>
    law_snd μ (fun ω => π.run ω.1 ω.2) (ipPcWZ (r - 1)) u
  -- the event as a function of `(Y, (A_r, B_r))`
  have hset : {ω : IpPcΩ n r | π.run ω.1 ω.2 = (ipPC n r).value ω.1 ω.2} =
      (fun ω => (Y ω, ipPcPi r ω)) ⁻¹' {x | x.1.1 = decide (Examples.dot
        (permAct x.2.1 x.1.2.1) (permAct x.2.2 x.1.2.2) = 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, ipPC_value_eq_dot_prev hr, Y]
  -- the success probability is `1/2 + (∑ f g) / 2`
  have hsucc : μ.eventMass {ω | π.run ω.1 ω.2 = (ipPC n r).value ω.1 ω.2} =
      1 / 2 + (∑ u, f u * g u) / 2 := by
    have key : ∀ (o : Bool) (x : ZMod 2) (c : ℝ) {_ : Decidable (o = decide (x = 1))},
        (if o = decide (x = 1) then c else 0) =
          c * ((1 + sB o * (if x = 0 then (1 : ℝ) else -1)) / 2) := by
      intro o x c _
      have h := indicator_eq_decide o x
      by_cases hc : o = decide (x = 1)
      · rw [ite_eq_left hc] at h ⊢
        rw [← h]
        ring
      · rw [ite_eq_right hc] at h ⊢
        rw [← h]
        ring
    have hQ' : μ.law (ipPcPi r) = Q := rfl
    rw [hset, ← eventMass_law, hind, hQ', eventMass_eq_sum_ite, Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun p _ => key y.1 _ _).trans ?_
    have hsplit : ∀ (y : Bool × ((Fin n → Bool) × (Fin n → Bool)))
        (p : Perm (Fin n) × Perm (Fin n)),
        (J.prod Q).prob (y, p) * ((1 + sB y.1 * (if Examples.dot (permAct p.1 y.2.1)
          (permAct p.2 y.2.2) = 0 then (1 : ℝ) else -1)) / 2) =
        J.prob y * Q.prob p / 2 + J.prob y * sB y.1 * (Q.prob p * (if Examples.dot
          (permAct p.1 y.2.1) (permAct p.2 y.2.2) = 0 then (1 : ℝ) else -1)) / 2 := by
      intro y p
      rw [prod_prob]
      ring
    simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Q.sum_eq_one,
      mul_one, J.sum_eq_one]
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine congrArg (· / 2) (Finset.sum_congr rfl fun u _ => ?_)
    simp only [hf, hg, Finset.sum_mul]
  have hfP : ∀ u, |f u| ≤ P.prob u := by
    intro u
    rw [hPJ]
    simp only [hf, hsB, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    rw [abs_le]
    constructor <;> nlinarith [J.nonneg (true, u), J.nonneg (false, u)]
  have hf2 : (4 : ℝ) ^ n * ∑ u, f u ^ 2 ≤ 2 ^ φ :=
    calc (4 : ℝ) ^ n * ∑ u, f u ^ 2 ≤ 4 ^ n * ∑ u, P.prob u ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by positivity)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hfP u) 2
      _ = collisionAt H (r - 1) ω₀ := hH.collision_prev_eq hr le_rfl ω₀
      _ ≤ 2 ^ φ := hprev
  have hb := bias_final hn f hf2 Q hQ
  have hfg : ∑ u, f u * g u = ∑ w : Fin n → Bool, ∑ z : Fin n → Bool, f (w, z) * ∑ p, Q.prob p *
      (if Examples.dot (permAct p.1 w) (permAct p.2 z) = 0 then (1 : ℝ) else -1) := by
    rw [Fintype.sum_prod_type]
  rw [hsucc]
  have := (le_abs_self _).trans (hfg ▸ hb)
  linarith

end IsRoundHistory

end OneRound

end CommunicationComplexity.Rounds
