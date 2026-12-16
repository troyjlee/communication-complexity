import CommunicationComplexity.ArthurMerlin.LowDegree
import CommunicationComplexity.ArthurMerlin.Rows

/-!
# Honest transcripts and small correlations

Use the original two data laws, including the exceptional outcomes of the no law.
Extend the encoder arbitrarily there. For each low-degree parity test a bounded
simulator on a few data bits has identical expectations under the two laws.
The signed expectation cancels except on the exceptional no outcomes. Averaging
the laws with equal weights pays at most their exceptional probability.
-/

namespace CommunicationComplexity.ArthurMerlin.Rows

open NOF IndexLift

variable {m k l s q D : ℕ}

/-- The raw data, before appending the private computation transcript. -/
abbrev Data (m k : ℕ) := Fin m → Fin k → Bool

/-- An encoder chooses the entire string of data and auxiliary bits. -/
abbrev Encoder (m k l : ℕ) := Data m k → FinDist (Fin l → Bool)

/-- The observation is determined by the entries in `S`. -/
def Reads (S : Finset (Fin m × Fin k)) (h : Data m k → ℝ) : Prop :=
  ∀ u v, (∀ p ∈ S, u p.1 p.2 = v p.1 p.2) → h u = h v

/-- The laws agree on the joint distribution of every set of at most `D` data bits,
expressed by equality of expectations of all observations on the set. -/
def MatchOn (yes no : FinDist (Data m k)) (D : ℕ) : Prop :=
  ∀ S : Finset (Fin m × Fin k), S.card ≤ D → ∀ h, Reads S h →
    ∑ u, yes.prob u * h u = ∑ u, no.prob u * h u

/-- The encoder supplies a passing transcript with the right data on promised inputs. -/
def Layout.Honest (L : Layout (Fin l) m k s q) (E : Encoder m k l) : Prop :=
  ∀ u, promise u → ∀ z, (E u).prob z ≠ 0 → L.bad z = false ∧ L.data z = u

/-- A simulator for each low-degree parity of the encoded bits. The simulator's
bounded extension is defined even on data outside the promise. -/
def Private (E : Encoder m k l) (D : ℕ) : Prop :=
  ∀ T : Finset (Fin l), T.card ≤ D →
    ∃ (S : Finset (Fin m × Fin k)) (h : Data m k → ℝ),
      S.card ≤ D ∧ Reads S h ∧ (∀ u, |h u| ≤ 1) ∧
      ∀ u, promise u → ∑ z, (E u).prob z * chi T z = h u

/-- The no law may have a small exceptional set. -/
def exceptional (m k : ℕ) : Set (Data m k) := {u | ¬ (promise u ∧ full u = false)}

theorem mem_exceptional_iff [NeZero m] (u : Data m k) :
    u ∈ exceptional m k ↔ m < 4 * count u := by
  cases h : full u with
  | false => simp [exceptional, promise, h]
  | true =>
    have hall : ∀ i, hit u i = true := of_decide_eq_true h
    have hm := NeZero.pos m
    have hc : count u = m := by simp [count, hall]
    simp [exceptional, h, hc]
    omega

/-- Mixture with equal probabilities, first choosing the class and then the data. -/
noncomputable def balanced (yes no : FinDist (Data m k)) : FinDist (Data m k) where
  prob u := (yes.prob u + no.prob u) / 2
  nonneg u := div_nonneg (add_nonneg (yes.nonneg u) (no.nonneg u)) (by norm_num)
  sum_eq_one := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, yes.sum_eq_one, no.sum_eq_one]
    norm_num

variable {L : Layout (Fin l) m k s q} {E : Encoder m k l} {yes no : FinDist (Data m k)}

private noncomputable def score (L : Layout (Fin l) m k s q) (E : Encoder m k l)
    (T : Finset (Fin l)) (u : Data m k) : ℝ :=
  ∑ z, (E u).prob z * (sgn (L.answer z) * chi T z)

private theorem score_on_promise (he : L.Honest E) (T : Finset (Fin l)) {u : Data m k}
    (hu : promise u) :
    score L E T u = sgn (full u) * ∑ z, (E u).prob z * chi T z := by
  rw [score, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : (E u).prob z = 0
  · simp [hz]
  obtain ⟨hb, hd⟩ := he u hu z hz
  simp only [Layout.answer, hb, hd, Bool.false_or]
  ring

private theorem abs_score_le (L : Layout (Fin l) m k s q) (E : Encoder m k l)
    (T : Finset (Fin l)) (u : Data m k) : |score L E T u| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, abs_sgn, Walsh.abs_chi, mul_one, abs_of_nonneg ((E u).nonneg _),
    FinDist.sum_eq_one, le_refl]

private theorem signed_sum (L : Layout (Fin l) m k s q) (E : Encoder m k l)
    (yes no : FinDist (Data m k)) (T : Finset (Fin l)) :
    ∑ z, signed L.answer ((balanced yes no).mix E) z * chi T z =
      ((∑ u, yes.prob u * score L E T u) + ∑ u, no.prob u * score L E T u) / 2 := by
  simp only [signed, FinDist.mix_prob, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [score, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [balanced]
  ring

/-- The full probability of exceptional no data bounds each low-degree correlation.
The encoder has no obligations on data outside the promise. -/
theorem abs_correlation_le (he : L.Honest E) (hp : Private E D) (hm : MatchOn yes no D)
    (hy : ∀ u, yes.prob u ≠ 0 → full u = true) (T : Finset (Fin l)) (hT : T.card ≤ D) :
    |∑ z, signed L.answer ((balanced yes no).mix E) z * chi T z| ≤
      no.eventMass (exceptional m k) := by
  classical
  obtain ⟨S, h, hS, hr, hb, hs⟩ := hp T hT
  have hyes : ∑ u, yes.prob u * score L E T u = ∑ u, no.prob u * h u := by
    rw [← hm S hS h hr]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hz : yes.prob u = 0
    · simp [hz]
    have hfull := hy u hz
    have hu : promise u := .inl hfull
    rw [score_on_promise he T hu, hs u hu, hfull]
    simp [sgn]
  rw [signed_sum, hyes, ← Finset.sum_add_distrib, Finset.sum_div, FinDist.eventMass_eq_sum_ite]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [← mul_add, abs_div, abs_two, abs_mul, abs_of_nonneg (no.nonneg u)]
  split_ifs with hu
  · have hle := (abs_add_le (h u) (score L E T u)).trans
      (add_le_add (hb u) (abs_score_le L E T u))
    linarith [mul_le_mul_of_nonneg_left hle (no.nonneg u)]
  · obtain ⟨hv, hf⟩ := not_not.mp (show ¬ ¬ (promise u ∧ full u = false) from hu)
    rw [score_on_promise he T hv, hs u hv, hf]
    simp [sgn]

/-- The cost of deleting all low-degree characters is at most their count times
the tail probability of the original no law. -/
theorem lowMass_le (he : L.Honest E) (hp : Private E D) (hm : MatchOn yes no D)
    (hy : ∀ u, yes.prob u ≠ 0 → full u = true) :
    lowMass D (signed L.answer ((balanced yes no).mix E)) ≤
      (supports l D).card * no.eventMass (exceptional m k) := by
  refine (Finset.sum_le_sum (s := supports l D) (fun T hT =>
    abs_correlation_le he hp hm hy T (Finset.mem_filter.mp hT).2)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

end CommunicationComplexity.ArthurMerlin.Rows
