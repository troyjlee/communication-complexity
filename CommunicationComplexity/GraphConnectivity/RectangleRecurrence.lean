import CommunicationComplexity.GraphConnectivity.EntropyBound
import CommunicationComplexity.GraphConnectivity.CollisionBound

/-!
# The rectangle recurrence: Lemma 4.3

`maxRect n` is the paper's `M_n`: the largest `|A| · |B|` over finsets `A, B` such that `A × B` is
a 1-rectangle of `BConn n`. `rectLog n = log₂ M_n` is the paper's `S_n`. The maximum is attained
(`exists_maxRect`), and `M_n ≥ 1` (`one_le_maxRect`).

**Lemma 4.3** (`rectLog_recurrence`): for `n ≥ 1`,
`(1 + 1/(4(n+1))) S_{n+1} ≤ S_n + 2 log₂ (n+1) + 4 E(n+1)`.

The proof follows Section 4.1. Take a maximizing rectangle `A × B`, with `|A| ≥ |B|` after
possibly swapping the parties (`IsMonoRect.bconn_swap`), and a uniform `(a, b) ∈ A × B`. For
each vertex `u`, `entropy_law_le_comp_add_fiber` applied to `(a, b) ↦ (a, b_{(u, a u)})` gives
`log₂ (|A||B|) ≤ log₂ (n+1) + S_n + E log₂ |collision fiber|` (`logb_card_mul_card_le`):

* the pairs `(a, b_{(u, a u)})` lie in a union over `v = a u` of the shrunk rectangles
  `A_{(u,v)} × B_{(u,v)}`, each a 1-rectangle of `BConn n` by Lemma 4.4. Hence there are at most
  `(n+1) M_n` of them;
* each collision fiber has at most `|𝒲_{(u, b⁻¹(a u))}(b)| + 1` elements by Lemma 4.5.

Averaging over `u` and applying Lemma 4.6 (`lemma46_bound`) for each `b ∈ B` gives
`S_{n+1} ≤ 2 log₂ (n+1) + S_n − log₂ |A| / (2(n+1)) + 4 E(n+1)`, and `log₂ |A| ≥ S_{n+1}/2`.
The shortcut of a uniform `b` need not be uniform. The fiber bound accounts for this, in place of
the paper's auxiliary label `β`.
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv Real FinDist

open Classical in
/-- `M_n`: the largest `|A| · |B|` over 1-rectangles `A × B` of `BConn n`. -/
noncomputable def maxRect (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Perm (Fin n)) × Finset (Perm (Fin n)))).filter
    fun p => IsMonoRect (BConn n) true (p.1 : Set (Perm (Fin n))) p.2).sup
      fun p => p.1.card * p.2.card

/-- `S_n = log₂ M_n`. -/
noncomputable def rectLog (n : ℕ) : ℝ :=
  logb 2 (maxRect n)

variable {n : ℕ}

theorem card_mul_card_le_maxRect {A B : Finset (Perm (Fin n))}
    (h : IsMonoRect (BConn n) true (A : Set (Perm (Fin n))) B) : A.card * B.card ≤ maxRect n := by
  classical
  unfold maxRect
  exact Finset.le_sup (f := fun p : Finset (Perm (Fin n)) × Finset (Perm (Fin n)) =>
    p.1.card * p.2.card) (Finset.mem_filter.2 ⟨Finset.mem_univ (A, B), h⟩)

/-- The maximum is attained. -/
theorem exists_maxRect (n : ℕ) : ∃ A B : Finset (Perm (Fin n)),
    IsMonoRect (BConn n) true (A : Set (Perm (Fin n))) B ∧ A.card * B.card = maxRect n := by
  classical
  have hne : ((Finset.univ : Finset (Finset (Perm (Fin n)) × Finset (Perm (Fin n)))).filter
      fun p => IsMonoRect (BConn n) true (p.1 : Set (Perm (Fin n))) p.2).Nonempty :=
    ⟨(∅, ∅), Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simpa using IsMonoRect.empty_left (BConn n) true ∅⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup _ hne
    fun p : Finset (Perm (Fin n)) × Finset (Perm (Fin n)) => p.1.card * p.2.card
  refine ⟨p.1, p.2, (Finset.mem_filter.1 hp).2, ?_⟩
  unfold maxRect
  exact hmax.symm

theorem one_le_maxRect (n : ℕ) : 1 ≤ maxRect n := by
  have h : IsMonoRect (BConn n) true (({finRotate n} : Finset (Perm (Fin n))) : Set (Perm (Fin n)))
      ({1} : Finset (Perm (Fin n))) := by
    intro a ha b hb _
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    subst ha hb
    rw [bconn_value_eq_true_iff, inv_one, one_mul]
    exact isFullCycle_finRotate n
  simpa using card_mul_card_le_maxRect h

theorem maxRect_one : maxRect 1 = 1 := by
  obtain ⟨A, B, -, hAB⟩ := exists_maxRect 1
  have hA : A.card ≤ 1 := (Finset.card_le_univ A).trans (by simp)
  have hB : B.card ≤ 1 := (Finset.card_le_univ B).trans (by simp)
  have := one_le_maxRect 1
  rw [← hAB] at this ⊢
  exact le_antisymm (by nlinarith) this

theorem rectLog_one : rectLog 1 = 0 := by
  simp [rectLog, maxRect_one]

/-- **Swapping the parties.** `B × A` is a 1-rectangle whenever `A × B` is, because
`(b⁻¹ a)⁻¹ = a⁻¹ b` is a full cycle exactly when `b⁻¹ a` is. -/
theorem IsMonoRect.bconn_swap {A B : Set (Perm (Fin n))}
    (h : IsMonoRect (BConn n) true A B) : IsMonoRect (BConn n) true B A := by
  intro b hb a ha _
  have := (bconn_value_eq_true_iff a b).1 (h a ha b hb (Set.mem_univ _))
  rw [bconn_value_eq_true_iff, show a⁻¹ * b = (b⁻¹ * a)⁻¹ by group]
  exact isFullCycle_inv_iff.2 this

/-- `shrink u v` is injective on the permutations sending `u` to `v`: the restriction and the
value at `u` determine the permutation. -/
theorem shrink_injOn (u v : Fin (n + 1)) :
    Set.InjOn (shrink u v) {a : Perm (Fin (n + 1)) | a u = v} := by
  intro a ha a' ha' h
  have hs := spliceOut_eq_of_shrink_eq h
  refine Equiv.ext fun x => ?_
  by_cases hx : x = u
  · rw [hx, ha, ha']
  · have := congrArg Subtype.val (Equiv.congr_fun hs ⟨x, hx⟩)
    rwa [spliceOut_apply_of_apply_eq ha, spliceOut_apply_of_apply_eq ha'] at this

/-- **The per-vertex bound.** Let `A × B` be a nonempty 1-rectangle of `BConn (n + 1)`, `n ≥ 1`,
and fix a vertex `u`. Then
`log₂ (|A||B|) ≤ log₂ (n + 1) + S_n + E_{(a,b)} log₂ (|𝒲_{(u, b⁻¹(a u))}(b)| + 1)`. -/
theorem logb_card_mul_card_le (hn : 1 ≤ n) {A B : Finset (Perm (Fin (n + 1)))}
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hR : IsMonoRect (BConn (n + 1)) true (A : Set (Perm (Fin (n + 1)))) B) (u : Fin (n + 1)) :
    logb 2 ((A.card : ℝ) * B.card) ≤ logb 2 ((n : ℝ) + 1) + rectLog n +
      (∑ a ∈ A, ∑ b ∈ B, logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1)) /
        ((A.card : ℝ) * B.card) := by
  classical
  have : Nonempty {a // a ∈ A} := ⟨⟨_, hAne.choose_spec⟩⟩
  have : Nonempty {b // b ∈ B} := ⟨⟨_, hBne.choose_spec⟩⟩
  set μ := unif ({a // a ∈ A} × {b // b ∈ B})
  let Z : {a // a ∈ A} × {b // b ∈ B} → Perm (Fin (n + 1)) × Perm (Fin (n + 1)) :=
    fun ω => (ω.1.1, ω.2.1)
  have hZ : Function.Injective Z := fun ω ω' h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  let F : Perm (Fin (n + 1)) × Perm (Fin (n + 1)) → Perm (Fin (n + 1)) × Perm (Fin n) :=
    fun z => (z.1, shrink u (z.1 u) z.2)
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
  have hB0 : (0 : ℝ) < B.card := by exact_mod_cast hBne.card_pos
  have hM1 := one_le_maxRect n
  have h0 : (μ.law Z).entropy = logb 2 ((A.card : ℝ) * B.card) := by
    rw [entropy_law_unif_of_injective hZ, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    push_cast
    rfl
  have h1 := entropy_law_le_comp_add_fiber μ Z F
  -- The shrunk pairs number at most `(n + 1) M_n`.
  set s := Finset.univ.image (F ∘ Z) with hs
  have hscard : s.card ≤ (n + 1) * maxRect n := by
    have hsub : s ⊆ (Finset.univ : Finset (Fin (n + 1))).biUnion fun v =>
        (A.filter fun a => a u = v) ×ˢ (B.image (shrink u v)) := by
      intro y hy
      obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 hy
      refine Finset.mem_biUnion.2 ⟨ω.1.1 u, Finset.mem_univ _, Finset.mem_product.2 ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.2 ⟨ω.1.2, rfl⟩
      · exact Finset.mem_image.2 ⟨ω.2.1, ω.2.2, rfl⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ v, ((A.filter fun a => a u = v) ×ˢ (B.image (shrink u v))).card
        ≤ ∑ _v : Fin (n + 1), maxRect n := Finset.sum_le_sum fun v _ => by
          have hinj : Set.InjOn (shrink u v)
              ((A.filter fun a => a u = v : Finset _) : Set (Perm (Fin (n + 1)))) :=
            fun a ha a' ha' h => shrink_injOn u v (Finset.mem_filter.1 ha).2
              (Finset.mem_filter.1 ha').2 h
          rw [Finset.card_product, ← Finset.card_image_of_injOn hinj]
          apply card_mul_card_le_maxRect
          have := isMonoRect_shrink hR u v
          convert this using 1
          · ext x
            simp
          · simp
      _ = (n + 1) * maxRect n := by simp
  have h2 : (μ.law (F ∘ Z)).entropy ≤ logb 2 ((n : ℝ) + 1) + rectLog n := by
    have hle := (μ.law (F ∘ Z)).entropy_le_logb_card (s := s)
      fun y hy => mem_image_of_law_prob_ne_zero μ (F ∘ Z) hy
    have hspos : (0 : ℝ) < s.card := by
      exact_mod_cast Finset.card_pos.2 (Finset.image_nonempty.2 Finset.univ_nonempty)
    refine hle.trans ((logb_le_logb_of_le one_lt_two hspos
      (show (s.card : ℝ) ≤ ((n : ℝ) + 1) * maxRect n by exact_mod_cast hscard)).trans ?_)
    rw [logb_mul (by positivity) (by exact_mod_cast (by omega : maxRect n ≠ 0)), rectLog]
  -- Each collision fiber is bounded by Lemma 4.5.
  have h3 : ∀ ω, μ.prob ω *
      logb 2 (Finset.univ.filter fun z => (μ.law Z).prob z ≠ 0 ∧ F z = F (Z ω)).card ≤
      μ.prob ω * logb 2 ((compatibleSet A ω.2.1 u (ω.2.1⁻¹ (ω.1.1 u))).ncard + 1) := by
    intro ω
    refine mul_le_mul_of_nonneg_left ?_ (FinDist.nonneg _ _)
    set fib := Finset.univ.filter fun z => (μ.law Z).prob z ≠ 0 ∧ F z = F (Z ω)
    have hmem : Z ω ∈ fib := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, rfl⟩
      have hpos : 0 < μ.prob ω := by rw [unif_prob]; positivity
      exact (lt_of_lt_of_le hpos (prob_le_law_prob_self μ Z ω)).ne'
    have hfib : fib.card ≤ (B.filter fun b' =>
        shrink u (ω.1.1 u) b' = shrink u (ω.1.1 u) ω.2.1).card := by
      refine Finset.card_le_card_of_injOn Prod.snd (fun z hz => ?_) (fun z hz z' hz' h => ?_)
      · obtain ⟨-, hz0, hzF⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hz)
        obtain ⟨ω', -, rfl⟩ := Finset.mem_image.1 (mem_image_of_law_prob_ne_zero μ Z hz0)
        simp only [F, Z, Prod.mk.injEq] at hzF
        obtain ⟨h1', h2'⟩ := hzF
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨ω'.2.2, ?_⟩)
        rw [h1'] at h2'
        exact h2'
      · have e1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2.2
        have e2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hz')).2.2
        have hz1 : z.1 = z'.1 := (congrArg Prod.fst e1).trans (congrArg Prod.fst e2).symm
        exact Prod.ext hz1 h
    have hcol := card_shrink_fiber_le hR ⟨ω.1.1, ω.1.2, rfl⟩ ω.2.2 (u := u)
    exact logb_le_logb_of_le one_lt_two (by exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩)
      (by exact_mod_cast hfib.trans hcol)
  -- Assemble, converting the expectation into a double sum.
  let g : Perm (Fin (n + 1)) → Perm (Fin (n + 1)) → ℝ := fun a b =>
    logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1)
  have hsum : ∑ ω, μ.prob ω * logb 2 ((compatibleSet A ω.2.1 u (ω.2.1⁻¹ (ω.1.1 u))).ncard + 1) =
      (∑ a ∈ A, ∑ b ∈ B, logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1)) /
        ((A.card : ℝ) * B.card) := by
    have hμ : ∀ ω, μ.prob ω = ((A.card : ℝ) * B.card)⁻¹ := by
      intro ω
      rw [unif_prob, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
      push_cast
      rfl
    change ∑ ω, μ.prob ω * g ω.1.1 ω.2.1 = (∑ a ∈ A, ∑ b ∈ B, g a b) / ((A.card : ℝ) * B.card)
    simp_rw [hμ]
    rw [← Finset.mul_sum, Fintype.sum_prod_type, inv_mul_eq_div]
    congr 1
    rw [Finset.sum_coe_sort A (fun a => ∑ b : {b // b ∈ B}, g a b.1)]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_coe_sort B (g a)
  rw [h0] at h1
  linarith [Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => h3 ω, hsum]

/-- **Lemma 4.3.** For `n ≥ 1`,
`(1 + 1/(4(n+1))) S_{n+1} ≤ S_n + 2 log₂ (n+1) + 4 E(n+1)`. -/
theorem rectLog_recurrence (hn : 1 ≤ n) :
    (1 + 1 / (4 * ((n : ℝ) + 1))) * rectLog (n + 1) ≤
      rectLog n + 2 * logb 2 ((n : ℝ) + 1) + 4 * logLogError (n + 1) := by
  classical
  obtain ⟨A₀, B₀, hR₀, hcard₀⟩ := exists_maxRect (n + 1)
  -- A maximizing rectangle with `|B| ≤ |A|`, swapping the parties if necessary.
  obtain ⟨A, B, hR, hcard, hBA⟩ : ∃ A B : Finset (Perm (Fin (n + 1))),
      IsMonoRect (BConn (n + 1)) true (A : Set (Perm (Fin (n + 1)))) B ∧
        A.card * B.card = maxRect (n + 1) ∧ B.card ≤ A.card := by
    by_cases h : B₀.card ≤ A₀.card
    · exact ⟨A₀, B₀, hR₀, hcard₀, h⟩
    · exact ⟨B₀, A₀, IsMonoRect.bconn_swap hR₀, by rw [mul_comm]; exact hcard₀, by omega⟩
  have hM1 := one_le_maxRect (n + 1)
  have hAc : 0 < A.card := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hcard; omega
  have hBc : 0 < B.card := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hcard; omega
  have hAne : A.Nonempty := Finset.card_pos.1 hAc
  have hBne : B.Nonempty := Finset.card_pos.1 hBc
  have hN0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hAc
  have hB0 : (0 : ℝ) < B.card := by exact_mod_cast hBc
  have hLS : logb 2 ((A.card : ℝ) * B.card) = rectLog (n + 1) := by
    rw [rectLog, ← hcard]
    push_cast
    rfl
  let f : Fin (n + 1) → Perm (Fin (n + 1)) → Perm (Fin (n + 1)) → ℝ := fun u a b =>
    logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1)
  -- Lemma 4.6 for each `b ∈ B`.
  have h46 : ∀ b ∈ B, (∑ u, ∑ a ∈ A, f u a b) ≤ (((n : ℝ) + 1) * A.card) *
      (logb 2 ((n : ℝ) + 1) - logb 2 A.card / (2 * ((n : ℝ) + 1)) +
        4 * logLogError (n + 1)) := by
    intro b hb
    have hfull : ∀ a ∈ A, IsFullCycle (b⁻¹ * a) := fun a ha =>
      (bconn_value_eq_true_iff a b).1 (hR a ha b hb (Set.mem_univ _))
    have := lemma46_bound (n := n + 1) (by omega) hAne hfull
    push_cast at this
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  -- The per-vertex bound, summed over `u`.
  have hper : ∀ u, logb 2 ((A.card : ℝ) * B.card) ≤ logb 2 ((n : ℝ) + 1) + rectLog n +
      (∑ a ∈ A, ∑ b ∈ B, f u a b) / ((A.card : ℝ) * B.card) :=
    fun u => logb_card_mul_card_le hn hAne hBne hR u
  have hswap : ∑ u, ∑ a ∈ A, ∑ b ∈ B, f u a b = ∑ b ∈ B, ∑ u, ∑ a ∈ A, f u a b := by
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
  have hsumX : ∑ u, (∑ a ∈ A, ∑ b ∈ B, f u a b) / ((A.card : ℝ) * B.card) ≤
      ((n : ℝ) + 1) * (logb 2 ((n : ℝ) + 1) - logb 2 A.card / (2 * ((n : ℝ) + 1)) +
        4 * logLogError (n + 1)) := by
    rw [← Finset.sum_div, div_le_iff₀ (by positivity), hswap]
    calc ∑ b ∈ B, ∑ u, ∑ a ∈ A, f u a b
        ≤ ∑ _b ∈ B, (((n : ℝ) + 1) * A.card) *
            (logb 2 ((n : ℝ) + 1) - logb 2 A.card / (2 * ((n : ℝ) + 1)) +
              4 * logLogError (n + 1)) := Finset.sum_le_sum h46
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hLsum := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset (Fin (n + 1)))) => hper u
  rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hLsum
  push_cast at hLsum
  have hL' : logb 2 ((A.card : ℝ) * B.card) ≤ logb 2 ((n : ℝ) + 1) + rectLog n +
      (logb 2 ((n : ℝ) + 1) - logb 2 A.card / (2 * ((n : ℝ) + 1)) + 4 * logLogError (n + 1)) := by
    have h := hLsum.trans (add_le_add le_rfl hsumX)
    have h' : ((n : ℝ) + 1) * logb 2 ((A.card : ℝ) * B.card) ≤ ((n : ℝ) + 1) *
        (logb 2 ((n : ℝ) + 1) + rectLog n + (logb 2 ((n : ℝ) + 1) -
          logb 2 A.card / (2 * ((n : ℝ) + 1)) + 4 * logLogError (n + 1))) := by
      rw [mul_add]
      exact h
    exact le_of_mul_le_mul_left h' hN0
  -- `log₂ |A| ≥ S_{n+1} / 2`, because `|A| ≥ |B|`.
  have hhalf : logb 2 ((A.card : ℝ) * B.card) ≤ 2 * logb 2 A.card := by
    have hle : (A.card : ℝ) * B.card ≤ (A.card : ℝ) * A.card :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hBA) hA0.le
    calc logb 2 ((A.card : ℝ) * B.card) ≤ logb 2 ((A.card : ℝ) * A.card) :=
          logb_le_logb_of_le one_lt_two (by positivity) hle
      _ = 2 * logb 2 A.card := by
          rw [logb_mul hA0.ne' hA0.ne']
          ring
  have hdiv : logb 2 ((A.card : ℝ) * B.card) / (4 * ((n : ℝ) + 1)) ≤
      logb 2 A.card / (2 * ((n : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [← hLS]
  have hexp : (1 + 1 / (4 * ((n : ℝ) + 1))) * logb 2 ((A.card : ℝ) * B.card) =
      logb 2 ((A.card : ℝ) * B.card) + logb 2 ((A.card : ℝ) * B.card) / (4 * ((n : ℝ) + 1)) := by
    ring
  rw [hexp]
  linarith

end CommunicationComplexity.GraphConnectivity
