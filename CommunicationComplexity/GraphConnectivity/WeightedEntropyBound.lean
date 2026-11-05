import CommunicationComplexity.GraphConnectivity.EntropyBound
import CommunicationComplexity.GraphConnectivity.RandomizedInterfaces
import CommunicationComplexity.Probability.WeightedAveraging

/-!
# Lemma 4.6 for an arbitrary distribution (footnote 13)

This file proves the target statement `Lemma46Weighted` of `RandomizedInterfaces.lean` with the
constant `K = 4`. Footnote 13 of Zhang's paper applies Lemma 4.6 to a non-uniform distribution
and says that the same proof applies. Here that proof is rerun: it is the proof of
`lemma46_bound` in `EntropyBound.lean`, with an arbitrary distribution `μ` supported in `A` in
place of the uniform distribution on `A`, and `H(μ)` in place of `log₂ |A|`.

## Main results

* `lemma46Weighted_bound`: the bound for fixed `n`, `A`, `b` and `μ`;
* `lemma46Weighted`: the target statement.

## Proof outline

Fix `A` and `b` with every `C_a = b⁻¹ a` a full cycle, and `μ` supported in `A`. Move `μ` to the
subtype `{a // a ∈ A}` (`FinDist.restrictFinset`), which does not change its entropy or its
expectations. Choose a colouring with `exists_coloring`.

1. The tuple `Φ(a)` of outgoing and incoming colours of `C_a` determines `a`
   (`eq_of_colors_eq`). Hence `H(μ) = H[Φ]` (`entropy_law_comp_of_injective`).
2. Subadditivity (`entropy_law_pi_le`) bounds `H[Φ]` by the sum of the entropies of the `2n`
   individual colours.
3. Averaging over a uniform vertex `U` independent of `a ∼ μ`
   (`sum_entropy_le_card_mul_entropy_prod`) bounds each sum by `n · H[colour of (U, C U)]`. The
   incoming colours give the same law, because `(v, a) ↦ (C_a⁻¹ v, a)` is a bijection that does
   not change `a` (`law_unif_comp_equiv_prod`).
4. A colour `⟨i, j⟩` has entropy at most `log₂ G + E log₂ t_i` (`entropy_law_sigma_le`). The
   colouring's size bound gives
   `log₂ t_i ≤ log₂ (4n(ln n + 1)) − log₂ (|𝒲_{(u, C u)}| + 1)`, and the expectation of the last
   term over `(U, a)` is the left side of the lemma.
5. Rearranging gives the lemma. The leftover terms
   `log₂ (⌊log₂ n⌋ + 1) + 2 + log₂ (ln n + 1)` are at most `4 E(n)` (`coloring_error_le`).
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv Real FinDist

/-- **Lemma 4.6 for an arbitrary distribution supported in `A`**, with `K = 4`, for fixed `n`,
`A`, `b` and `μ`. -/
theorem lemma46Weighted_bound {n : ℕ} (hn : 2 ≤ n) {A : Finset (Perm (Fin n))} {b : Perm (Fin n)}
    (hA : ∀ a ∈ A, IsFullCycle (b⁻¹ * a)) {μ : FinDist (Perm (Fin n))}
    (hμ : ∀ a, μ.prob a ≠ 0 → a ∈ A) :
    (∑ u : Fin n, ∑ a, μ.prob a * Real.logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1)) / n ≤
      Real.logb 2 n - μ.entropy / (2 * n) + 4 * logLogError n := by
  classical
  obtain ⟨t, color, witness, hwit, hsize⟩ := exists_coloring hn A b
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  -- The probability space `{a // a ∈ A}`, carrying `μ`.
  set ρ := μ.restrictFinset A hμ
  -- Random variables on it.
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
  have hent : (ρ.law Φ).entropy = μ.entropy := by
    calc (ρ.law Φ).entropy = (ρ.law (Φ ∘ id)).entropy := rfl
      _ = (ρ.law id).entropy := entropy_law_comp_of_injective ρ id hΦ
      _ = ρ.entropy := by rw [law_id]
      _ = μ.entropy := entropy_restrictFinset μ A hμ
  -- Step 2: subadditivity.
  have hsub : μ.entropy ≤ ∑ v, (ρ.law (Yin v)).entropy + ∑ u, (ρ.law (Xout u)).entropy := by
    have := entropy_law_pi_le ρ Φ
    rw [Fintype.sum_prod_type, Fintype.sum_bool, hent] at this
    exact this
  -- Step 3: averaging over a uniform vertex; incoming and outgoing colours have the same law.
  have hmixO := sum_entropy_le_card_mul_entropy_prod ρ Xout
  have hmixI := sum_entropy_le_card_mul_entropy_prod ρ Yin
  rw [Fintype.card_fin] at hmixO hmixI
  let σ : Fin n × {a // a ∈ A} ≃ Fin n × {a // a ∈ A} :=
    { toFun := fun p => ((C p.2)⁻¹ p.1, p.2)
      invFun := fun p => (C p.2 p.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hlawI : (((unif (Fin n)).prod ρ).law fun p => Yin p.1 p.2) =
      ((unif (Fin n)).prod ρ).law fun p => Xout p.1 p.2 := by
    rw [← law_unif_comp_equiv_prod ρ (fun p => Xout p.1 p.2) σ fun _ => rfl]
    congr 1
    funext p
    simp [σ, Xout, Yin]
  rw [hlawI] at hmixI
  set P := (unif (Fin n)).prod ρ with hP
  set H := (P.law fun p => Xout p.1 p.2).entropy
  -- Step 4: the entropy of one colour.
  have hsig := entropy_law_sigma_le P (fun p => Xout p.1 p.2)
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
  set S := ∑ u : Fin n, ∑ a, μ.prob a * logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1)
  -- The expectation of `f` over `(U, a)` is the left side of the lemma.
  have hsumf : ∑ p, P.prob p * f p = S / n := by
    have hrow : ∀ u : Fin n, ∑ a : {a // a ∈ A}, P.prob (u, a) * f (u, a) =
        (n : ℝ)⁻¹ * ∑ a, μ.prob a * logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1) := by
      intro u
      rw [← sum_restrictFinset_mul μ A hμ
        (fun a => logb 2 ((compatibleSet A b u (b⁻¹ (a u))).ncard + 1)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hP, prod_prob, unif_prob, Fintype.card_fin, mul_assoc]
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun u _ => hrow u, ← Finset.mul_sum,
      inv_mul_eq_div]
  have havg : ∑ p, P.prob p * logb 2 (t (Xout p.1 p.2).1) ≤ logb 2 K4 - S / n := by
    calc ∑ p, P.prob p * logb 2 (t (Xout p.1 p.2).1)
        ≤ ∑ p, P.prob p * (logb 2 K4 - f p) :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hterm p) (P.nonneg p)
      _ = logb 2 K4 - S / n := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_eq_one, one_mul,
            hsumf]
  -- Step 5: rearrange.
  have hHle : H ≤ logb 2 ((Nat.log 2 n : ℝ) + 1) + (logb 2 K4 - S / n) := by
    have := hsig.trans (add_le_add_right havg _)
    push_cast at this
    exact this
  have hK4log : logb 2 K4 = 2 + logb 2 n + logb 2 (Real.log n + 1) := by
    have h4 : logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, logb_pow, logb_self_eq_one one_lt_two]
      norm_num
    rw [hK4, logb_mul (by positivity) (by positivity), logb_mul (by norm_num) hn0.ne', h4]
  have htot : μ.entropy ≤ 2 * n * H := by linarith
  have hkey : μ.entropy / (2 * n) ≤ H := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have herr := coloring_error_le hn
  linarith

/-- **Lemma 4.6 for an arbitrary distribution** (footnote 13), the target statement of
`RandomizedInterfaces.lean`, with `K = 4`. -/
theorem lemma46Weighted : Lemma46Weighted :=
  ⟨4, by norm_num, fun _ hn _ _ hA _ hμ => lemma46Weighted_bound hn hA hμ⟩

end CommunicationComplexity.GraphConnectivity
