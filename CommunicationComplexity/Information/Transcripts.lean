import CommunicationComplexity.Probability.MutualInformation

/-!
# Transcripts as random variables

This file is Stage 3 of `INFORMATION_COMPLEXITY_PLAN.md`. It proves two of the pinned targets of
`Information/Interfaces.lean` about the full transcript `fullTranscript π c r x y` of a
public-coin protocol `(μ, π)`: the seed `r` together with the first `c` bits sent on `(x, y)`.

## Main results

* `transcriptRectangle : TranscriptRectangle`: for every public-coin protocol and every cut
  `c`, `Pr_r[fullTranscript π c r x y = τ] = a(x, τ) · b(y, τ)` with `a, b ≥ 0`.
* `infoLeCommunication : InfoLeCommunication`: if every supported seed has depth at most `c`,
  and the inputs `(D, X, Y) ∼ ζ` are drawn independently of the seed, then
  `I((X, Y); T | D) ≤ c` for the full transcript `T`.
* `run_eq_of_fullTranscript_eq`: for a seed of depth at most `c`, the output is a function of
  the full transcript.

Helpers: `Protocol.take_transcript_cross`, the rectangle property of cut transcripts, and
`law_fullTranscript_prob_eq_ite`, the law of the full transcript.

## Route

* **Rectangles.** Cut transcripts have the cross property, by induction on the protocol as for
  `Protocol.transcript_cross`: if `(x, y)` and `(x', y')` have the same first `c` bits, so does
  `(x, y')`. The statement holds for every seed and every `c`, including seeds deeper than `c`.
  The law of the full transcript gives `(r, t)` the mass `μ(r) · 1[cut(r, x, y) = t]`, and by
  the cross property
  `1[cut(r, x, y) = t] = 1[∃ y', cut(r, x, y') = t] · 1[∃ x', cut(r, x', y) = t]`.
* **Information.** Write `T = (R, L)` with `R` the seed and `L` the cut transcript. The chain
  rule gives `I((X, Y); (R, L) | D) = I((X, Y); R | D) + I((X, Y); L | (R, D))`.
  * The first term is `0`: under `μ.prod ζ` the seed is independent of `(D, X, Y)`
    (`condMutualInfo_eq_zero_of_law_eq_prod`).
  * The second is at most `H(L | (R, D))`. For every outcome, `L` lies in the set `S(R)` of
    paths of `π R` cut to `c` bits (`Protocol.transcript_mem_paths`), so
    `H(L | (R, D)) ≤ E log₂ |S(R)|` (`condEntropy_le_of_support`). An outcome of positive
    probability has a supported seed, of depth at most `c`, so `0 < |S(R)| ≤ 2 ^ c`
    (`Protocol.card_paths_le`). Outcomes of probability `0` contribute nothing, so the depth
    hypothesis is used only on supported seeds.

No logarithm is taken of `0`, and nothing is divided by a quantity that may vanish.
-/

namespace CommunicationComplexity

namespace Protocol

variable {X Y O : Type*}

/-- **Rectangle property of cut transcripts.** If `(x, y)` and `(x', y')` have the same first
`c` transcript bits, then so does `(x, y')`. -/
theorem take_transcript_cross (π : Protocol X Y O) (c : ℕ) {x x' : X} {y y' : Y}
    (h : (π.transcript x y).take c = (π.transcript x' y').take c) :
    (π.transcript x y').take c = (π.transcript x y).take c := by
  induction π generalizing c with
  | output o => rfl
  | alice f next ih =>
    cases c with
    | zero => rfl
    | succ c =>
      simp only [transcript, List.take_succ_cons, List.cons.injEq] at h
      simp only [transcript, List.take_succ_cons]
      obtain ⟨h₁, h₂⟩ := h
      rw [← h₁] at h₂
      exact congrArg (f x :: ·) (ih (f x) c h₂)
  | bob g next ih =>
    cases c with
    | zero => rfl
    | succ c =>
      simp only [transcript, List.take_succ_cons, List.cons.injEq] at h
      simp only [transcript, List.take_succ_cons]
      obtain ⟨h₁, h₂⟩ := h
      rw [← h₁] at h₂
      rw [← h₁]
      exact congrArg (g y :: ·) (ih (g y) c h₂)

end Protocol

/-- The law of the full transcript on `(x, y)` gives `(r, t)` the mass `μ(r)` if the first `c`
bits sent under seed `r` are `t`, and `0` otherwise. -/
theorem law_fullTranscript_prob_eq_ite {X Y : Type*} {m : ℕ} (μ : FinDist (Fin m))
    (π : Fin m → Protocol X Y Bool) (c : ℕ) (x : X) (y : Y) (r : Fin m) (t : Transcript c) :
    (μ.law fun r' => fullTranscript π c r' x y).prob (r, t) =
      if ((π r).transcript x y).take c = t.1 then μ.prob r else 0 := by
  rw [FinDist.law_prob, Fintype.sum_eq_single r fun r' hr' =>
    ite_eq_right fun h => hr' (congrArg Prod.fst h)]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · exact congrArg Subtype.val (congrArg Prod.snd h)
  · rw [fullTranscript_eq]
    exact Prod.ext rfl (Subtype.ext h)

/-- **Rectangle property of transcripts.** For every public-coin protocol `(μ, π)` and every
`c`, `Pr_r[fullTranscript π c r x y = τ] = a(x, τ) · b(y, τ)` with `a, b ≥ 0`. Here
`a x (r, t) = μ(r) · 1[∃ y', cut(r, x, y') = t]` and `b y (r, t) = 1[∃ x', cut(r, x', y) = t]`,
where `cut(r, x, y)` is the first `c` bits sent under seed `r`. -/
theorem transcriptRectangle : TranscriptRectangle := by
  intro X Y m c μ π
  classical
  refine ⟨fun x τ =>
      μ.prob τ.1 * if ∃ y', ((π τ.1).transcript x y').take c = τ.2.1 then 1 else 0,
    fun y τ => if ∃ x', ((π τ.1).transcript x' y).take c = τ.2.1 then 1 else 0,
    fun x τ => mul_nonneg (μ.nonneg _) (by split_ifs <;> norm_num),
    fun y τ => by dsimp only; split_ifs <;> norm_num, fun x y τ => ?_⟩
  obtain ⟨r, t⟩ := τ
  rw [law_fullTranscript_prob_eq_ite]
  dsimp only
  by_cases h : ((π r).transcript x y).take c = t.1
  · rw [ite_eq_left h, ite_eq_left ⟨y, h⟩, ite_eq_left ⟨x, h⟩, mul_one, mul_one]
  · rw [ite_eq_right h]
    by_cases ha : ∃ y', ((π r).transcript x y').take c = t.1
    · by_cases hb : ∃ x', ((π r).transcript x' y).take c = t.1
      · obtain ⟨y', hy'⟩ := ha
        obtain ⟨x', hx'⟩ := hb
        exact absurd (((π r).take_transcript_cross c (hy'.trans hx'.symm)).trans hy') h
      · rw [ite_eq_right hb, mul_zero]
    · rw [ite_eq_right ha, mul_zero, zero_mul]

/-- For a seed of depth at most `c`, the output is a function of the full transcript. -/
theorem run_eq_of_fullTranscript_eq {X Y : Type*} {m c : ℕ} (π : Fin m → Protocol X Y Bool)
    {r : Fin m} (hr : (π r).depth ≤ c) {x x' : X} {y y' : Y}
    (h : fullTranscript π c r x y = fullTranscript π c r x' y') :
    (π r).run x y = (π r).run x' y' := by
  have h' := congrArg (fun p : Fin m × Transcript c => (p.2 : List Bool)) h
  simp only [fullTranscript_eq] at h'
  rw [List.take_of_length_le (((π r).length_transcript_le_depth x y).trans hr),
    List.take_of_length_le (((π r).length_transcript_le_depth x' y').trans hr)] at h'
  exact (π r).run_eq_of_transcript_eq h'

/-- **Information is at most communication.** Let `(μ, π)` be a public-coin protocol whose
supported seeds have depth at most `c`, and let the inputs, with an auxiliary variable `D`, be
drawn from `ζ` independently of the seed. Then `I((X, Y); T | D) ≤ c` for the full
transcript `T`. -/
theorem infoLeCommunication : InfoLeCommunication := by
  intro A X Y _ _ _ _ _ _ m c μ π hπ ζ
  -- The chain rule over `T = (R, L)`, with `R` the seed and `L` the cut transcript.
  have hT : FinDist.condMutualInfo (μ.prod ζ) (fun ω => (ω.2.2.1, ω.2.2.2))
      (fun ω => fullTranscript π c ω.1 ω.2.2.1 ω.2.2.2) (fun ω => ω.2.1) =
      FinDist.condMutualInfo (μ.prod ζ) (fun ω => (ω.2.2.1, ω.2.2.2)) (fun ω => ω.1)
        (fun ω => ω.2.1) +
      FinDist.condMutualInfo (μ.prod ζ) (fun ω => (ω.2.2.1, ω.2.2.2))
        (fun ω => (fullTranscript π c ω.1 ω.2.2.1 ω.2.2.2).2) (fun ω => (ω.1, ω.2.1)) := by
    rw [FinDist.condMutualInfo_congr_mid (μ.prod ζ) _ _
      (Y₁ := fun ω => fullTranscript π c ω.1 ω.2.2.1 ω.2.2.2)
      (Y₂ := fun ω => ((fullTranscript π c ω.1 ω.2.2.1 ω.2.2.2).2, ω.1)) Prod.swap Prod.swap
      (fun _ => rfl) (fun _ => rfl)]
    exact FinDist.condMutualInfo_pair _ _ _ _ _
  -- The seed is independent of the inputs and of `D`.
  have hR : FinDist.condMutualInfo (μ.prod ζ) (fun ω => (ω.2.2.1, ω.2.2.2)) (fun ω => ω.1)
      (fun ω => ω.2.1) = 0 := by
    rw [FinDist.condMutualInfo_comm, FinDist.condMutualInfo_congr_right (μ.prod ζ) _ _
      (Z₂ := fun ω => ((), ω.2.1)) Prod.snd (fun d => ((), d)) (fun _ => rfl) (fun _ => rfl)]
    exact FinDist.condMutualInfo_eq_zero_of_law_eq_prod (μ.prod ζ) (fun ω => (ω.1, ω.2))
      (FinDist.law_prod_pair μ ζ) id (fun s => (s.2.1, s.2.2)) (fun _ => ()) (fun s => s.1)
  -- `L` lies in the set `S R` of paths of `π R` cut to `c` bits, for every outcome.
  let S : Fin m → Finset (Transcript c) := fun r =>
    (π r).paths.image fun t => ⟨t.take c, List.length_take_le c t⟩
  have hS : ∀ ω : Fin m × A × X × Y, (μ.prod ζ).prob ω ≠ 0 →
      (fullTranscript π c ω.1 ω.2.2.1 ω.2.2.2).2 ∈ S ω.1 := fun ω _ =>
    Finset.mem_image.2 ⟨_, (π ω.1).transcript_mem_paths ω.2.2.1 ω.2.2.2, rfl⟩
  -- `I((X, Y); L | (R, D)) ≤ H(L | (R, D)) ≤ E log₂ |S R| ≤ c`, using the depth bound only
  -- on outcomes of positive probability.
  have hL : FinDist.condMutualInfo (μ.prod ζ) (fun ω => (ω.2.2.1, ω.2.2.2))
      (fun ω => (fullTranscript π c ω.1 ω.2.2.1 ω.2.2.2).2) (fun ω => (ω.1, ω.2.1)) ≤ c := by
    refine (FinDist.condMutualInfo_le_condEntropy _ _ _ _).trans
      ((FinDist.condEntropy_le_of_support (μ.prod ζ) _ (fun ω => (ω.1, ω.2.1))
        (fun p => S p.1) hS).trans ?_)
    calc ∑ ω, (μ.prod ζ).prob ω * Real.logb 2 (S ω.1).card
        ≤ ∑ ω, (μ.prod ζ).prob ω * c := Finset.sum_le_sum fun ω _ => ?_
      _ = c := by rw [← Finset.sum_mul, (μ.prod ζ).sum_eq_one, one_mul]
    by_cases hω : (μ.prod ζ).prob ω = 0
    · rw [hω, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ ((μ.prod ζ).nonneg ω)
    have hd : (π ω.1).depth ≤ c := hπ ω.1 (left_ne_zero_of_mul (by rwa [← FinDist.prod_prob]))
    have hcard : ((S ω.1).card : ℝ) ≤ 2 ^ c := by
      exact_mod_cast (Finset.card_image_le.trans (π ω.1).card_paths_le).trans
        (Nat.pow_le_pow_right (by norm_num) hd)
    have hpos : (0 : ℝ) < (S ω.1).card := by
      exact_mod_cast Finset.card_pos.2 ⟨_, hS ω hω⟩
    calc Real.logb 2 (S ω.1).card ≤ Real.logb 2 (2 ^ c) :=
          Real.logb_le_logb_of_le one_lt_two hpos hcard
      _ = c := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  rw [hT, hR, zero_add]
  exact hL

end CommunicationComplexity
