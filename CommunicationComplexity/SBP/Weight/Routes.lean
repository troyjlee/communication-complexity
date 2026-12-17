import CommunicationComplexity.ArthurMerlin.Parity
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Union

/-!
# A sparse certificate for a sum in an abelian group

Route a matrix entry from x to x+d by adding the binary digits of d
in order, modulo n. At each node we record the total and its split
into the part that stays and the part that moves. The dense matrix
exists on the honest random tape only.
-/

namespace CommunicationComplexity.SBP.Weight
open Finset ArthurMerlin.Parity
open scoped Fin.NatCast
noncomputable section

variable {n : ℕ} [NeZero n] {G : Type} [AddCommGroup G]

def shift (i : ℕ) (d : Fin n) : Fin n := ↑(d.val % 2^i)

def jumps (i : ℕ) (d : Fin n) : Prop := d.val / 2^i % 2 = 1

instance (i : ℕ) (d : Fin n) : Decidable (jumps i d) := by unfold jumps; infer_instance

theorem mod_step (x i : ℕ) :
    x % 2^(i+1) = x % 2^i + (if x / 2^i % 2 = 1 then 2^i else 0) := by
  rw [pow_succ]
  have h := Nat.mod_add_div (x % (2^i * 2)) (2^i)
  rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h
  split <;> rename_i he
  · rw [he, mul_one] at h
    exact h.symm
  · rw [show x / 2^i % 2 = 0 by omega, mul_zero] at h
    exact h.symm

theorem shift_step (i : ℕ) (d : Fin n) :
    shift (i+1) d = shift i d + (if jumps i d then (↑(2^i : ℕ) : Fin n) else 0) := by
  unfold shift jumps
  rw [mod_step]
  split <;> simp

abbrev Place (n : ℕ) := ℕ × Fin n

/-- The pair of endpoints of the path through p with displacement d. -/
def ends (p : Place n) (d : Fin n) : Fin n × Fin n :=
  let x := p.2 - shift p.1 d
  (x, x + d)

def view (r : Tape (Fin n) G) (p : Place n) (d : Fin n) :=
  r (ends p d).1 (ends p d).2

def mass (r : Tape (Fin n) G) (i : ℕ) (x : Fin n) : G := ∑ d, view r (i,x) d

def stay (r : Tape (Fin n) G) (i : ℕ) (x : Fin n) : G :=
  ∑ d, if jumps i d then 0 else view r (i,x) d

def move (r : Tape (Fin n) G) (i : ℕ) (x : Fin n) : G :=
  ∑ d, if jumps i d then view r (i,x) d else 0

theorem split_mass (r : Tape (Fin n) G) (i : ℕ) (x : Fin n) :
    mass r i x = stay r i x + move r i x := by
  rw [mass, stay, move, ← sum_add_distrib]
  exact sum_congr rfl fun d _ => by split <;> simp

theorem join_mass (r : Tape (Fin n) G) (i : ℕ) (x : Fin n) :
    mass r (i+1) x = stay r i x + move r i (x - ↑(2^i : ℕ)) := by
  rw [mass, stay, move, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  unfold view ends
  simp only [shift_step]
  split <;> simp [sub_add_eq_sub_sub, sub_right_comm]

theorem ends_mass (r : Tape (Fin n) G) {k : ℕ} (hk : n ≤ 2^k) (x : Fin n) :
    mass r 0 x - mass r k x = div r x := by
  have h₀ : mass r 0 x = ∑ y, r x y := by
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun d => ?_
    simp [view, ends, shift, Nat.mod_one]
  have hk' : mass r k x = ∑ y, r y x := by
    refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun d => ?_
    simp [view, ends, shift, Nat.mod_eq_of_lt (d.isLt.trans_le hk)]
  rw [h₀, hk', div, sum_sub_distrib]

/-- Every observed node lies on exactly n paths as the destination
and displacement vary. Pick a common destination with at most |S|
affected sources. This choice works for every sum in parallel. -/
theorem hub (S : Finset (Place n)) :
    ∃ (h : Fin n) (T : Finset (Fin n)), T.card ≤ S.card ∧
      ∀ p ∈ S, ∀ d, (ends p d).2 = h → (ends p d).1 ∈ T := by
  let bad (h : Fin n) (p : Place n) := univ.filter fun d => (ends p d).2 = h
  have he (p : Place n) : ∑ h, (bad h p).card = n := by
    simp only [bad, card_filter]
    rw [sum_comm]
    simp
  have hc : ∑ h, (∑ p ∈ S, (bad h p).card) ≤ ∑ _h : Fin n, S.card := by
    rw [sum_comm]
    simp [he, mul_comm]
  obtain ⟨h, _, hh⟩ := exists_le_of_sum_le univ_nonempty hc
  refine ⟨h, S.biUnion (fun p => (bad h p).image (fun d => (ends p d).1)),
    card_biUnion_le.trans ((sum_le_sum fun _ _ => card_image_le).trans hh), ?_⟩
  intro p hp d hd
  exact mem_biUnion.mpr ⟨p, hp, mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hd⟩)⟩

/-- Changing the divergences along paths to the chosen hub preserves the
entire view of every probed node, including both outgoing flows. -/
theorem couple (S : Finset (Place n)) :
    ∃ T : Finset (Fin n), T.card ≤ S.card ∧
      ∀ (a b : Fin n → G), ∑ i, a i = 0 → ∑ i, b i = 0 → (∀ i ∈ T, a i = b i) →
        ∃ e : Equiv.Perm (Tape (Fin n) G), ∀ r p, p ∈ S →
          view (flow 0 a r) p = view (flow 0 b (e r)) p := by
  obtain ⟨h, T, ht, hs⟩ := hub S
  refine ⟨T, ht, fun a b ha hb hab => ?_⟩
  let δ := star h (b - a)
  have hd : ArthurMerlin.Parity.div δ = b - a :=
    div_star _ (by simp [Pi.sub_apply, sum_sub_distrib, ha, hb])
  have he (r : Tape (Fin n) G) : flow 0 b (r + δ) = flow 0 a r + δ := by
    have hi : b - ArthurMerlin.Parity.div (r + δ) = a - ArthurMerlin.Parity.div r := by
      rw [div_add, hd]; abel
    rw [flow, hi, flow, add_right_comm]
  refine ⟨Equiv.addRight δ, fun r p hp => ?_⟩
  change view _ p = view (flow 0 b (r + δ)) p
  rw [he]
  funext d
  have hz : δ (ends p d).1 (ends p d).2 = 0 := by
    unfold δ ArthurMerlin.Parity.star
    split
    · rename_i h'
      rw [Pi.sub_apply, hab _ (hs _ hp d h'), sub_self]
    · rfl
  simp only [view, Pi.add_apply, hz, add_zero]

end
end CommunicationComplexity.SBP.Weight
