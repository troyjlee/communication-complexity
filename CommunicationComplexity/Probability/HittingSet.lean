import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Hitting tuples

This is plan §4.D, part 1. Let `F` be a family of at most `m` subsets of `Fin N`, each of size at
least `k > 0`, and let `t ≥ (N / k)(ln m + 1)`. Then some `t`-tuple of points meets every set in
`F`. A tuple misses a fixed set `S` in `(N - |S|)^t ≤ (N - k)^t` of the `N^t` cases. Summing
over `F`, the tuples missing some set number at most `m (N - k)^t`. Finally
`m (1 - k/N)^t ≤ m e^{-kt/N} ≤ e^{-1} < 1`. This counting argument needs no probability theory
and no Chernoff bound.
-/

namespace CommunicationComplexity

open Real

/-- **Hitting tuples.** Let `F` be a family of at most `m` subsets of `Fin N`, with `N > 0`,
each of size at least `k > 0`. If `t ≥ (N / k)(ln m + 1)`, some `w : Fin t → Fin N` has a point
in every set of `F`. -/
theorem exists_hitting_tuple {N t m k : ℕ} (hN : 0 < N) (F : Finset (Finset (Fin N)))
    (hFm : F.card ≤ m) (hk : 0 < k) (hFk : ∀ S ∈ F, k ≤ S.card)
    (ht : (N : ℝ) / k * (Real.log m + 1) ≤ t) :
    ∃ w : Fin t → Fin N, ∀ S ∈ F, ∃ j, w j ∈ S := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨S₀, hS₀⟩
  · exact ⟨fun _ => ⟨0, hN⟩, by simp⟩
  have hkN : k ≤ N := (hFk S₀ hS₀).trans (by simpa using Finset.card_le_univ S₀)
  have hm : 1 ≤ m := (Finset.card_pos.2 ⟨S₀, hS₀⟩).trans_le hFm
  -- Tuples missing some set of `F`.
  set bad := Finset.univ.filter fun w : Fin t → Fin N => ∃ S ∈ F, ∀ j, w j ∉ S
  have hbad : bad ⊆ F.biUnion fun S => Fintype.piFinset fun _ => Sᶜ := by
    intro w hw
    obtain ⟨S, hS, hmiss⟩ := (Finset.mem_filter.1 hw).2
    exact Finset.mem_biUnion.2 ⟨S, hS, Fintype.mem_piFinset.2 fun j => Finset.mem_compl.2 (hmiss j)⟩
  have hcard_bad : bad.card ≤ m * (N - k) ^ t := by
    calc bad.card ≤ (F.biUnion fun S => Fintype.piFinset fun _ => Sᶜ).card :=
          Finset.card_le_card hbad
      _ ≤ ∑ S ∈ F, (Fintype.piFinset fun _ : Fin t => Sᶜ).card := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ F, (N - k) ^ t := Finset.sum_le_sum fun S hS => by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.card_compl, Fintype.card_fin]
          exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (hFk S hS) N) t
      _ = F.card * (N - k) ^ t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m * (N - k) ^ t := Nat.mul_le_mul_right _ hFm
  -- The analytic estimate `m (N - k)^t < N^t`.
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hx0 : 0 ≤ 1 - (k : ℝ) / N := by
    rw [sub_nonneg, div_le_one hNr]
    exact_mod_cast hkN
  have hexp : (1 - (k : ℝ) / N) ^ t ≤ exp (-(t * ((k : ℝ) / N))) := by
    rw [show -(t * ((k : ℝ) / N)) = (t : ℝ) * (-((k : ℝ) / N)) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hx0 (by linarith [add_one_le_exp (-((k : ℝ) / N))]) t
  have hkt : Real.log m + 1 ≤ t * ((k : ℝ) / N) := by
    have := mul_le_mul_of_nonneg_right ht (div_pos hkr hNr).le
    have e : (N : ℝ) / k * (Real.log m + 1) * (k / N) = Real.log m + 1 := by
      field_simp
    rwa [e] at this
  have hsmall : (m : ℝ) * (1 - (k : ℝ) / N) ^ t < 1 := by
    calc (m : ℝ) * (1 - (k : ℝ) / N) ^ t ≤ m * exp (-(t * ((k : ℝ) / N))) :=
          mul_le_mul_of_nonneg_left hexp hmr.le
      _ ≤ m * exp (-(Real.log m + 1)) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg hkt)) hmr.le
      _ = exp (-1) := by
          rw [neg_add, exp_add, exp_neg (Real.log m), exp_log hmr, ← mul_assoc,
            mul_inv_cancel₀ hmr.ne', one_mul]
      _ < 1 := by
          rw [← exp_zero]
          exact exp_lt_exp.2 (by norm_num)
  have hreal : (m : ℝ) * ((N - k : ℕ) : ℝ) ^ t < (N : ℝ) ^ t := by
    rw [Nat.cast_sub hkN]
    have hfac : ((N : ℝ) - k) ^ t = (N : ℝ) ^ t * (1 - (k : ℝ) / N) ^ t := by
      rw [← mul_pow, mul_sub, mul_one, mul_div_cancel₀ _ hNr.ne']
    rw [hfac, ← mul_assoc, mul_comm (m : ℝ), mul_assoc]
    exact mul_lt_of_lt_one_right (pow_pos hNr t) hsmall
  have hlt : bad.card < (Finset.univ : Finset (Fin t → Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have : ((m * (N - k) ^ t : ℕ) : ℝ) < ((N ^ t : ℕ) : ℝ) := by push_cast; exact hreal
    exact hcard_bad.trans_lt (by exact_mod_cast this)
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨w, fun S hS => ?_⟩
  by_contra hmiss
  push Not at hmiss
  exact hw (Finset.mem_filter.2 ⟨Finset.mem_univ w, S, hS, hmiss⟩)

end CommunicationComplexity
