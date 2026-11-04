import CommunicationComplexity.GraphConnectivity.Coloring
import CommunicationComplexity.GraphConnectivity.Interfaces
import CommunicationComplexity.Probability.Uniform

/-!
# Lemma 4.6

This file proves the target statement `Lemma46` from `Interfaces.lean` with the constant `K = 4`.

Fix `A` and `b` with every `C_a = b⁻¹ a` a full cycle, and take `a ∈ A` uniformly. Choose a
colouring with `exists_coloring`.

1. The tuple `Φ(a)` of outgoing and incoming colours of `C_a` determines `a`
   (`eq_of_colors_eq`). Hence `log₂ |A| = H[Φ]` (`entropy_law_unif_of_injective`).
2. Subadditivity (`entropy_law_pi_le`) bounds `H[Φ]` by the sum of the entropies of the `2n`
   individual colours.
3. Averaging over a uniform vertex (`sum_entropy_le_card_mul_entropy`) bounds each sum by
   `n · H[colour of (U, C U)]`. The incoming colours give the same law, because
   `(v, a) ↦ (C_a⁻¹ v, a)` is a bijection (`law_unif_comp_equiv`).
4. A colour `⟨i, j⟩` has entropy at most `log₂ G + E log₂ t_i` (`entropy_law_sigma_le`). The
   colouring's size bound gives
   `log₂ t_i ≤ log₂ (4n(ln n + 1)) − log₂ (|𝒲_{(u, C u)}| + 1)`.
5. Rearranging gives the lemma. The leftover terms
   `log₂ (⌊log₂ n⌋ + 1) + 2 + log₂ (ln n + 1)` are at most `4 E(n)` (`coloring_error_le`).
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv Real FinDist

/-- The leftover terms of the colouring argument are at most `4 E(n)` for `n ≥ 2`. -/
theorem coloring_error_le {n : ℕ} (hn : 2 ≤ n) :
    logb 2 ((Nat.log 2 n : ℝ) + 1) + 2 + logb 2 (Real.log n + 1) ≤ 4 * logLogError n := by
  set M := logb 2 ((n : ℝ) + 2) with hM
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hM2 : 2 ≤ M := by
    have h4 : logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, logb_pow, logb_self_eq_one one_lt_two]
      norm_num
    rw [← h4]
    exact logb_le_logb_of_le one_lt_two (by norm_num) (by linarith)
  have hlog2 : 0 < Real.log 2 := log_pos one_lt_two
  have hlog2le : Real.log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlogn : 0 ≤ Real.log n := log_nonneg (by linarith)
  have hlogb_le_M : logb 2 n ≤ M := logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  have hA : (Nat.log 2 n : ℝ) + 1 ≤ 2 * M := by
    have := natLog_le_logb n 2
    push_cast at this
    linarith
  have hB : Real.log n + 1 ≤ 2 * M := by
    have : Real.log n ≤ logb 2 n := by
      rw [logb, le_div_iff₀ hlog2]
      exact mul_le_of_le_one_right hlogn hlog2le
    linarith
  have hlog2M : logb 2 (2 * M) = 1 + logb 2 M := by
    rw [logb_mul (by norm_num) (by linarith), logb_self_eq_one one_lt_two]
  have hLL : 0 ≤ logb 2 M := logb_nonneg one_lt_two (by linarith)
  have h1 : logb 2 ((Nat.log 2 n : ℝ) + 1) ≤ 1 + logb 2 M := by
    rw [← hlog2M]
    exact logb_le_logb_of_le one_lt_two (by positivity) hA
  have h2 : logb 2 (Real.log n + 1) ≤ 1 + logb 2 M := by
    rw [← hlog2M]
    exact logb_le_logb_of_le one_lt_two (by positivity) hB
  have hE : logLogError n = 1 + logb 2 M := rfl
  rw [hE]
  linarith

/-- **Lemma 4.6** with `K = 4`, for fixed `n`, `A` and `b`. -/
theorem lemma46_bound {n : ℕ} (hn : 2 ≤ n) {A : Finset (Perm (Fin n))} (hAne : A.Nonempty)
    {b : Perm (Fin n)} (hA : ∀ a ∈ A, IsFullCycle (b⁻¹ * a)) :
    (∑ u : Fin n, ∑ a ∈ A, logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1)) /
        (n * A.card) ≤
      logb 2 n - logb 2 A.card / (2 * n) + 4 * logLogError n := by
  classical
  obtain ⟨t, color, witness, hwit, hsize⟩ := exists_coloring hn A b
  have : Nonempty {a // a ∈ A} := ⟨⟨_, hAne.choose_spec⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  -- Random variables on the uniform probability space `{a // a ∈ A}`.
  let C : {a // a ∈ A} → Perm (Fin n) := fun a => b⁻¹ * a.1
  let Xout : Fin n → {a // a ∈ A} → Σ i : Fin (Nat.log 2 n + 1), Fin (t i) :=
    fun u a => color u (C a u)
  let Yin : Fin n → {a // a ∈ A} → Σ i : Fin (Nat.log 2 n + 1), Fin (t i) :=
    fun v a => color ((C a)⁻¹ v) v
  let Φ : {a // a ∈ A} → (Bool × Fin n → Σ i : Fin (Nat.log 2 n + 1), Fin (t i)) :=
    fun a k => if k.1 then Yin k.2 a else Xout k.2 a
  -- Step 1: the colours determine `a`.
  have hΦ : Function.Injective Φ := by
    intro a a' h
    apply Subtype.ext
    refine eq_of_colors_eq hn hA color witness hwit a.2 a'.2 (fun u => ?_) (fun v => ?_)
    · simpa [Φ, Xout, C] using congrFun h (false, u)
    · simpa [Φ, Yin, C] using congrFun h (true, v)
  have hent : ((unif {a // a ∈ A}).law Φ).entropy = logb 2 A.card := by
    rw [entropy_law_unif_of_injective hΦ, Fintype.card_coe]
  -- Step 2: subadditivity.
  have hsub : logb 2 A.card ≤ ∑ v, ((unif {a // a ∈ A}).law (Yin v)).entropy +
      ∑ u, ((unif {a // a ∈ A}).law (Xout u)).entropy := by
    have := entropy_law_pi_le (unif {a // a ∈ A}) Φ
    rw [Fintype.sum_prod_type, Fintype.sum_bool, hent] at this
    exact this
  -- Step 3: averaging over a uniform vertex; incoming and outgoing colours have the same law.
  have hmixO := sum_entropy_le_card_mul_entropy Xout
  have hmixI := sum_entropy_le_card_mul_entropy Yin
  rw [Fintype.card_fin] at hmixO hmixI
  let σ : Fin n × {a // a ∈ A} ≃ Fin n × {a // a ∈ A} :=
    { toFun := fun p => ((C p.2)⁻¹ p.1, p.2)
      invFun := fun p => (C p.2 p.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hlawI : ((unif (Fin n × {a // a ∈ A})).law fun p => Yin p.1 p.2) =
      (unif (Fin n × {a // a ∈ A})).law fun p => Xout p.1 p.2 := by
    rw [← law_unif_comp_equiv (fun p => Xout p.1 p.2) σ]
    congr 1
    funext p
    simp [σ, Xout, Yin]
  rw [hlawI] at hmixI
  set H := ((unif (Fin n × {a // a ∈ A})).law fun p => Xout p.1 p.2).entropy with hH
  -- Step 4: the entropy of one colour.
  have hsig := entropy_law_sigma_le (unif (Fin n × {a // a ∈ A})) (fun p => Xout p.1 p.2)
  set K4 : ℝ := 4 * n * (Real.log n + 1) with hK4
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 0 ≤ Real.log n := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hK4pos : 0 < K4 := by positivity
  let f : Fin n × {a // a ∈ A} → ℝ := fun p =>
    logb 2 ((compatibleSet A b p.1 (b⁻¹ (p.2.1 p.1))).ncard + 1)
  have hterm : ∀ p : Fin n × {a // a ∈ A}, logb 2 (t (Xout p.1 p.2).1) ≤ logb 2 K4 - f p := by
    intro p
    have hs := hsize p.1 (C p.2 p.1)
    have ht0 : (0 : ℝ) < t (Xout p.1 p.2).1 := by exact_mod_cast Fin.pos (Xout p.1 p.2).2
    have hW0 : (0 : ℝ) < (compatibleSet A b p.1 (C p.2 p.1)).ncard + 1 := by positivity
    have hle : (t (Xout p.1 p.2).1 : ℝ) ≤ K4 / ((compatibleSet A b p.1 (C p.2 p.1)).ncard + 1) :=
      (le_div_iff₀ hW0).2 hs
    calc logb 2 (t (Xout p.1 p.2).1)
        ≤ logb 2 (K4 / ((compatibleSet A b p.1 (C p.2 p.1)).ncard + 1)) :=
          logb_le_logb_of_le one_lt_two ht0 hle
      _ = logb 2 K4 - f p := logb_div hK4pos.ne' hW0.ne'
  have hprob : ∀ p : Fin n × {a // a ∈ A},
      (unif (Fin n × {a // a ∈ A})).prob p = ((n : ℝ) * A.card)⁻¹ := by
    intro p
    rw [unif_prob, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    push_cast
    rfl
  have hsumf : ∑ p : Fin n × {a // a ∈ A}, f p =
      ∑ u : Fin n, ∑ a ∈ A, logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_coe_sort A
      (fun a => logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1))
  set S := ∑ u : Fin n, ∑ a ∈ A, logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1) with hS
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
  have havg : ∑ p, (unif (Fin n × {a // a ∈ A})).prob p * logb 2 (t (Xout p.1 p.2).1) ≤
      logb 2 K4 - S / (n * A.card) := by
    calc ∑ p, (unif (Fin n × {a // a ∈ A})).prob p * logb 2 (t (Xout p.1 p.2).1)
        ≤ ∑ p, (unif (Fin n × {a // a ∈ A})).prob p * (logb 2 K4 - f p) :=
          Finset.sum_le_sum fun p _ =>
            mul_le_mul_of_nonneg_left (hterm p) (FinDist.nonneg _ _)
      _ = logb 2 K4 - S / (n * A.card) := by
          simp only [hprob, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumf]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_coe, nsmul_eq_mul]
          push_cast
          field_simp
  -- Step 5: rearrange.
  have hHle : H ≤ logb 2 ((Nat.log 2 n : ℝ) + 1) + (logb 2 K4 - S / (n * A.card)) := by
    have := hsig.trans (add_le_add_right havg _)
    push_cast at this
    exact this
  have hK4log : logb 2 K4 = 2 + logb 2 n + logb 2 (Real.log n + 1) := by
    have h4 : logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, logb_pow, logb_self_eq_one one_lt_two]
      norm_num
    rw [hK4, logb_mul (by positivity) (by positivity), logb_mul (by norm_num) hn0.ne', h4]
  have htot : logb 2 A.card ≤ 2 * n * H := by linarith
  have hnH : (n : ℝ) * H ≤ n * (logb 2 ((Nat.log 2 n : ℝ) + 1) +
      (logb 2 K4 - S / (n * A.card))) := mul_le_mul_of_nonneg_left hHle hn0.le
  have hkey : logb 2 A.card / (2 * n) ≤
      logb 2 ((Nat.log 2 n : ℝ) + 1) + (logb 2 K4 - S / (n * A.card)) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have herr := coloring_error_le hn
  linarith

/-- **Lemma 4.6**, the target statement of `Interfaces.lean`, with `K = 4`. -/
theorem lemma46 : Lemma46 :=
  ⟨4, by norm_num, fun _ hn _ _ hAne hA => lemma46_bound hn hAne hA⟩

end CommunicationComplexity.GraphConnectivity
