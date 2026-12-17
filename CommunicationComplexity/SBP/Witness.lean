import CommunicationComplexity.SBP.Basic

/-!
# A relative bound for adaptive SBP queries

A witness gives a pair of distributions on promised inputs to an
intersection. It compares nonnegative functions of a fixed number of
coordinates in each block. The comparison has no additive error, so it
can be summed over arbitrary adaptive leaves even at tiny thresholds.
-/

namespace CommunicationComplexity.SBP

variable {ι : Type*}

abbrev Pair (ι : Type*) := Bits ι × Bits ι

def join (x : Pair ι) : Bits (ι ⊕ ι) := Sum.elim x.1 x.2

/-- A function reads at most `d` fixed bits in each block. -/
def Local (d : ℕ) (g : Pair ι → ℝ) : Prop :=
  ∃ A B : Finset ι, A.card ≤ d ∧ B.card ≤ d ∧
    ∀ x y : Pair ι, (∀ i ∈ A, x.1 i = y.1 i) → (∀ j ∈ B, x.2 j = y.2 j) → g x = g y

theorem Local.mono {d t : ℕ} {g : Pair ι → ℝ} (h : Local d g) (ht : d ≤ t) : Local t g := by
  obtain ⟨A, B, ha, hb, he⟩ := h
  exact ⟨A, B, ha.trans ht, hb.trans ht, he⟩

private theorem Local.branch {d : ℕ} {g : Pair ι → ℝ} (h : Local d g) (i : ι ⊕ ι) (b : Bool) :
    Local (d + 1) (fun x => if join x i = b then g x else 0) := by
  classical
  obtain ⟨A, B, ha, hb, he⟩ := h
  cases i with
  | inl j =>
    refine ⟨insert j A, B, (Finset.card_insert_le _ _).trans (by omega), by omega,
      fun x y hx hy => ?_⟩
    have hj : join x (.inl j) = join y (.inl j) := hx j (Finset.mem_insert_self _ _)
    simp only [hj, he x y (fun k hk => hx k (Finset.mem_insert_of_mem hk)) hy]
  | inr j =>
    refine ⟨A, insert j B, by omega, (Finset.card_insert_le _ _).trans (by omega),
      fun x y hx hy => ?_⟩
    have hj : join x (.inr j) = join y (.inr j) := hy j (Finset.mem_insert_self _ _)
    simp only [hj, he x y hx (fun k hk => hy k (Finset.mem_insert_of_mem hk))]

variable [Fintype ι] [DecidableEq ι]

/-- Witness against SBP on two copies. The factor `C` must be below two. -/
structure Witness (P : QueryProblem ι) (d : ℕ) (C : ℝ) where
  yes : FinDist (Pair ι)
  no : FinDist (Pair ι)
  onYes : ∀ x, yes.prob x ≠ 0 →
    join x ∈ (both P).domain ∧ (both P).value (join x) = true
  onNo : ∀ x, no.prob x ≠ 0 →
    join x ∈ (both P).domain ∧ (both P).value (join x) = false
  compare : ∀ g : Pair ι → ℝ, (∀ x, 0 ≤ g x) → Local d g → mean yes g ≤ C * mean no g

namespace Witness

variable {P : QueryProblem ι} {d : ℕ} {C : ℝ} (W : Witness P d C)

/-- Maintain nonnegative weights on the paths reaching the subtree. This
also handles repeated queries and paths of probability zero. -/
private theorem weighted (T : DTree (ι ⊕ ι) Bool Bool) {k : ℕ} (hk : k + T.depth ≤ d)
    (g : Pair ι → ℝ) (hg : ∀ x, 0 ≤ g x) (hl : Local k g) :
    mean W.yes (fun x => g x * bit (T.eval (join x))) ≤
      C * mean W.no (fun x => g x * bit (T.eval (join x))) := by
  induction T generalizing k g with
  | leaf o =>
    cases o
    · simp [bit, mean_const]
    · simpa [bit] using W.compare g hg (hl.mono (by omega))
  | query i next ih =>
    let w (b : Bool) (x : Pair ι) := if join x i = b then g x else 0
    let f (b : Bool) (x : Pair ι) := w b x * bit ((next b).eval (join x))
    have hb (b : Bool) : mean W.yes (f b) ≤ C * mean W.no (f b) := by
      have ht := DTree.depth_next_lt i next b
      apply ih b (k := k + 1) (by omega) (w b) _ (hl.branch i b)
      intro x
      unfold w
      split
      · exact hg x
      · exact le_rfl
    have eq : (fun x => g x * bit ((DTree.query i next).eval (join x))) =
        fun x => f false x + f true x := by
      funext x
      cases he : join x i <;> simp [f, w, he]
    rw [eq, mean_add, mean_add, mul_add]
    exact add_le_add (hb false) (hb true)

theorem tree (T : DTree (ι ⊕ ι) Bool Bool) (hT : T.depth ≤ d) :
    mean W.yes (fun x => bit (T.eval (join x))) ≤
      C * mean W.no (fun x => bit (T.eval (join x))) := by
  have hl : Local 0 (fun _ : Pair ι => (1 : ℝ)) :=
    ⟨∅, ∅, by simp, by simp, fun _ _ _ _ => rfl⟩
  simpa only [one_mul] using W.weighted T (k := 0) (by omega) _ (fun _ => zero_le_one) hl

include W in
/-- No positive choice of threshold can separate the two laws. -/
theorem lower (h₀ : 0 ≤ C) (h₂ : C < 2) : ¬ HasSBPQuery (both P) d := by
  rintro ⟨α, hα, n, μ, T, ht, hg⟩
  let f (x : Pair ι) (r : Fin n) := bit ((T r).eval (join x))
  have hy : α ≤ mean W.yes (fun x => mean μ (f x)) := by
    rw [← mean_const W.yes α]
    apply mean_mono
    intro x hx
    obtain ⟨hd, he⟩ := W.onYes x hx
    simpa only [gap, he, ite_true] using hg (join x) hd
  have hn : mean W.no (fun x => mean μ (f x)) ≤ α / 2 := by
    rw [← mean_const W.no (α / 2)]
    apply mean_mono
    intro x hx
    obtain ⟨hd, he⟩ := W.onNo x hx
    simpa [gap, he] using hg (join x) hd
  have h : α ≤ C * (α / 2) := by
    refine hy.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hn h₀))
    rw [mean_swap, mean_swap W.no, ← mean_scale]
    exact mean_mono fun r hr => W.tree (T r) (ht r hr)
  nlinarith

end Witness
end CommunicationComplexity.SBP
