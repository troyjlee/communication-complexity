import CommunicationComplexity.NOF.DisjRand.StatTails
import CommunicationComplexity.NOF.DisjRand.PartOneInterfaces

/-!
# [She13] Theorem 4.12: `λ_{k,m} = λ^i_1 + λ^i_2 + λ^i_3`

Stage 7 of `NOF_DISJ_RAND_PLAN.md` (§2.2.2, §4 Stage 7). Source: [She13] A. Sherstov,
*Communication lower bounds using directional derivatives*, STOC 2013 (ECCC TR13-005),
pp. 43–44. Proves the pinned `LambdaDecomposition` (`NOF/DisjRand/PartOneInterfaces.lean`) with
the explicit constant `c = 1/1024` (`St.lambdaDecomposition_explicit`).

The files of Stage 7:

* `NOF/DisjRand/LamCount.lean`: multinomial counts, histograms of row selections, the top-row
  marginal of `μ_{k,m}` (`St.muTop_eq`).
* `NOF/DisjRand/LamHist.lean`, `LamLaw.lean`: [She13] Proposition 4.4 on histograms (`St.lam_eq`,
  `St.lamA_eq`, `St.lamB_eq`: pattern counts with laws `hypBeta`), `St.sum_lam`.
* `NOF/DisjRand/NuHist.lean`: [She13] Proposition 4.5 (`St.nu_eq_sum_nuP` with `St.Pof`), the
  pattern-count form of `ν` (`St.nuA_eq`, `St.nuB_eq`: laws `hypAlpha`), `St.sum_nu`.
* `NOF/DisjRand/StatL1.lean`: [She13] Lemma 4.9, `‖λ − ν^i‖₁ ≤ √(27 · 2^k / m)` (`St.lemma49`).
* `NOF/DisjRand/StatTails.lean`: [She13] Lemmas 4.10–4.11, bad mass `≤ 2^{k+1} e^{−α² m / 24}`
  for `8 ≤ α m` (`St.lemma410`, `St.lemma411`).

## The proof (with the case split [She13] omits, outline §9 item 5)

Let `c = 1/1024`.

* If `c α² m ≤ k`, then `2^k / 2^{c α² m} ≥ 1`: take no conical part, `λ₂ = 0` and `λ₃ = λ`
  (`‖λ‖₁ = 1`, `St.sum_lam`). This covers every small `m` (in particular `m = 1`).
* Otherwise `α² m > 1024 k ≥ 2048`, so `α m ≥ 8` and `m ≥ 2`. Write
  `ν^i = Σ_{J,J'} w(J, J') ν^i_{P(J,J')}` (Proposition 4.5) and split the `(J, J')` by `St.GoodJ`;
  for good ones `ν^i_{P(J,J')} ∈ 𝒢` (`St.inG_Pof`, through Proposition 4.7 `P1.inG_iff`).
  Take `λ₁ = Σ_{good} w ν_{P(J,J')}` (indexed by `Fin N` through `Finset.equivFin`),
  `λ₃ = λ · 1_{bad}` and `λ₂ = λ · 1_{good} − λ₁`. Then `λ₂` is supported on good pairs (both
  terms are), and `λ₂ = (λ − ν) − λ₃ + ν^{bad}`, so
  `‖λ₂‖₁ ≤ √(27 · 2^k / m) + 2 · 2^{k+1} e^{−α² m/24}` by Lemmas 4.9–4.11. Finally
  `27 ≤ 1/c` and `4 e^{−α² m / 24} 2^{c α² m} ≤ 1` for `α² m ≥ 2048` (`St.exp_tail_le`).
-/

namespace CommunicationComplexity.NOF.DisjRand

open Finset

namespace St

open P1

variable {k : ℕ}

/-- **Good `(J, J')` give members of `𝒢`**: [She13] Lemma 4.11 (i), through Proposition 4.7. -/
theorem inG_Pof (hk : 2 ≤ k) (i : Bool) {α : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hpm : mPrime α m + 1 ≤ m) (hp1 : 1 ≤ mPrime α m) (J : Col (k - 1) → Fin (2 * m))
    (J' : Col (k - 1) → Fin m) (hg : GoodJ k α m J J') :
    InG i k m α (Pof i k m (fun z => J z) (fun z => J' z)) := by
  have hk1 : 1 ≤ k := by omega
  have hJ : ∀ z, (J z : ℕ) ≤ 2 * m - 1 := fun z => by have := (J z).isLt; omega
  have hJ' : ∀ z, (J' z : ℕ) ≤ m - 1 := fun z => by have := (J' z).isLt; omega
  obtain ⟨hgA, hgB⟩ := hg
  rw [inG_iff hk]
  refine ⟨fun b₁ b₂ => ⟨?_, ?_⟩, fun z => ?_, fun z => ?_, fun z => ?_, fun j hj z => ?_⟩
  · rw [← nuCountA_eq_nuHistA hk i b₁ b₂ hJ _]
    exact size_nuCountA hk1 hm b₁ b₂ hJ
  · rw [← nuCountB_eq_nuHistB hk i b₁ b₂ _ hJ']
    exact size_nuCountB hk1 i hm b₁ b₂ hJ'
  · by_cases hz : z = allOnes (k - 1)
    · simp [Pof, hcube', hz]
    · have h := hgA z hz
      unfold badJA at h
      simp only [Pof, hcube', hz, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        ↓reduceIte, mul_one]
      omega
  · by_cases hz : z = allOnes (k - 1)
    · simp [Pof, hcube', hz]
    · have h := hgA z hz
      unfold badJA at h
      simp only [Pof, hcube', hz, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, ↓reduceIte, mul_one]
      omega
  · by_cases hz : z = allOnes (k - 1)
    · simp only [Pof, hcube, Pi.smul_apply, smul_eq_mul, mul_one]
      simp [hz]
      omega
    · have h := hgA z hz
      unfold badJA at h
      simp only [Pof, hcube, Pi.smul_apply, smul_eq_mul, mul_one]
      simp [hz]
      omega
  · have h := hgB z
    unfold badJB at h
    have hj' : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
      rcases j with ⟨j, hj8⟩
      simp only [Fin.ext_iff] at hj ⊢
      omega
    rcases hj' with rfl | rfl | rfl | rfl <;> simp [Pof, hcube] <;> (try split_ifs) <;> omega

/-- The exponential comparison of the conical branch: `4 e^{−x/24} ≤ 2^{−x/1024}` for
`x ≥ 2048`. -/
theorem exp_tail_le {x : ℝ} (hx : 2048 ≤ x) :
    4 * Real.exp (-(x / 24)) * (2 : ℝ) ^ (1 / 1024 * x) ≤ 1 := by
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h2 : (2 : ℝ) ^ (1 / 1024 * x) ≤ Real.exp (1 / 1024 * x) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    nlinarith
  have h3 : Real.exp (-(x / 24)) * Real.exp (1 / 1024 * x) ≤ Real.exp (-81) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have h4 : 4 * Real.exp (-81) ≤ 1 := by
    have h5 : (82 : ℝ) ≤ Real.exp 81 := by
      have := Real.add_one_le_exp (81 : ℝ); linarith
    have h6 : Real.exp (-81) * Real.exp 81 = 1 := by rw [← Real.exp_add]; simp
    have h7 : 0 < Real.exp (-81) := Real.exp_pos _
    nlinarith
  calc 4 * Real.exp (-(x / 24)) * (2 : ℝ) ^ (1 / 1024 * x)
      ≤ 4 * Real.exp (-(x / 24)) * Real.exp (1 / 1024 * x) := by
        gcongr
    _ = 4 * (Real.exp (-(x / 24)) * Real.exp (1 / 1024 * x)) := by ring
    _ ≤ 4 * Real.exp (-81) := by gcongr
    _ ≤ 1 := h4

/-- **[She13] Theorem 4.12 with `c = 1/1024`.** -/
theorem lambdaDecomposition_explicit {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k m : ℕ} (hk : 2 ≤ k)
    (hm : 1 ≤ m) (i : Bool) :
    ∃ (N : ℕ) (w : Fin N → ℝ) (P : Fin N → Fin 8 → Col (k - 1) → ℕ)
      (lam₂ lam₃ : LamSpace k m → ℝ),
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ 1 ∧
      (∀ j, InG i k m α (P j) ∧ P j 0 (allOnes (k - 1)) = 0 ∧
        P j 1 (allOnes (k - 1)) = 0 ∧ P j 3 (allOnes (k - 1)) = 0) ∧
      (∀ x, lam₂ x ≠ 0 → IsGood k m α x) ∧
      ∑ x, |lam₂ x| ≤ Real.sqrt (2 ^ k / (1 / 1024 * m)) +
        2 ^ k / (2 : ℝ) ^ (1 / 1024 * α ^ 2 * m) ∧
      ∑ x, |lam₃ x| ≤ 2 ^ k / (2 : ℝ) ^ (1 / 1024 * α ^ 2 * m) ∧
      ∀ x, lam k m x = ∑ j, w j * nuP i k m (P j) x + lam₂ x + lam₃ x := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (1 / 1024 * α ^ 2 * m) := Real.rpow_pos_of_pos (by norm_num) _
  have hRHSpos : (0 : ℝ) < 2 ^ k / (2 : ℝ) ^ (1 / 1024 * α ^ 2 * m) := by positivity
  by_cases hsmall : 1 / 1024 * α ^ 2 * m ≤ k
  · -- the trivial branch
    have hle : (2 : ℝ) ^ (1 / 1024 * α ^ 2 * m) ≤ (2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast 2 k]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hsmall
    have hone : (1 : ℝ) ≤ 2 ^ k / (2 : ℝ) ^ (1 / 1024 * α ^ 2 * m) := by
      rw [one_le_div hpowpos]; exact hle
    refine ⟨0, Fin.elim0, Fin.elim0, fun _ => 0, lam k m, fun j => j.elim0, by simp,
      fun j => j.elim0, fun x hx => absurd rfl hx, ?_, ?_, fun x => by simp⟩
    · simp only [abs_zero, Finset.sum_const_zero]
      positivity
    · rw [Finset.sum_congr rfl fun x _ => abs_of_nonneg (lam_nonneg x), sum_lam hk1 hm]
      exact hone
  · -- the conical branch
    push Not at hsmall
    have hx : (2048 : ℝ) ≤ α ^ 2 * m := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hαm : 8 ≤ α * m := by
      have : α ^ 2 * m ≤ α * m := by
        have : α ^ 2 ≤ α := by nlinarith
        nlinarith
      linarith
    have hm2 : 2 ≤ m := by
      have : (2 : ℝ) ≤ m := by nlinarith
      exact_mod_cast this
    have hpm := mPrime_add_one_le hα0 hα1 hαm
    have hp1 := one_le_mPrime hα1 hm
    set Gs : Finset ((Col (k - 1) → Fin (2 * m)) × (Col (k - 1) → Fin m)) :=
      univ.filter (fun p => GoodJ k α m p.1 p.2) with hGs
    set eJ : Fin Gs.card → (Col (k - 1) → Fin (2 * m)) × (Col (k - 1) → Fin m) :=
      fun j => (Gs.equivFin.symm j).1 with heJ
    have hsumG : ∀ F : (Col (k - 1) → Fin (2 * m)) × (Col (k - 1) → Fin m) → ℝ,
        ∑ j, F (eJ j) = ∑ J, ∑ J', if GoodJ k α m J J' then F (J, J') else 0 := by
      intro F
      rw [Equiv.sum_comp Gs.equivFin.symm (fun x => F x.1), Finset.sum_coe_sort Gs F, hGs,
        Finset.sum_filter, Fintype.sum_prod_type]
    have hmemG : ∀ j, GoodJ k α m (eJ j).1 (eJ j).2 := fun j =>
      (Finset.mem_filter.mp (Gs.equivFin.symm j).2).2
    set w : Fin Gs.card → ℝ := fun j => wJ k m (eJ j).1 (eJ j).2 with hw
    set P : Fin Gs.card → Fin 8 → Col (k - 1) → ℕ :=
      fun j => Pof i k m (fun z => (eJ j).1 z) (fun z => (eJ j).2 z) with hP
    have hInG : ∀ j, InG i k m α (P j) := fun j =>
      inG_Pof hk i hm hpm hp1 (eJ j).1 (eJ j).2 (hmemG j)
    set lam₁ : LamSpace k m → ℝ := fun x => ∑ j, w j * nuP i k m (P j) x with hlam₁
    set lam₃ : LamSpace k m → ℝ := fun x => if IsGood k m α x then 0 else lam k m x with hlam₃
    set lam₂ : LamSpace k m → ℝ := fun x => (if IsGood k m α x then lam k m x else 0) - lam₁ x
      with hlam₂
    set nub : LamSpace k m → ℝ := fun x => ∑ J, ∑ J', if GoodJ k α m J J' then 0 else
      wJ k m J J' * nuP i k m (Pof i k m (fun z => J z) (fun z => J' z)) x with hnub
    have hnu : ∀ x, nu i k m x = lam₁ x + nub x := by
      intro x
      have h1 : lam₁ x = ∑ J, ∑ J', if GoodJ k α m J J' then
          wJ k m J J' * nuP i k m (Pof i k m (fun z => J z) (fun z => J' z)) x else 0 :=
        hsumG (fun p => wJ k m p.1 p.2 * nuP i k m (Pof i k m (fun z => p.1 z)
          (fun z => p.2 z)) x)
      rw [nu_eq_sum_nuP hk i x, h1, hnub]
      beta_reduce
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J' _ => ?_
      split_ifs <;> simp
    have hlam₂eq : ∀ x, lam₂ x = (lam k m x - nu i k m x) - lam₃ x + nub x := by
      intro x
      rw [hnu x, hlam₂, hlam₃]
      beta_reduce
      split_ifs <;> ring
    -- bounds
    have h49 := lemma49 hk i hm2
    have h410 := lemma410 hk1 hα0 hα1 hαm (univ.filter fun x => ¬ IsGood k m α x)
      (fun x hx => (mem_filter.mp hx).2)
    have h411 := lemma411 hk1 hα0 hα1 hαm (k := k)
    have hlam₃sum : ∑ x, |lam₃ x| = ∑ x ∈ univ.filter (fun x => ¬ IsGood k m α x), lam k m x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hlam₃]
      beta_reduce
      split_ifs <;> simp [abs_of_nonneg (lam_nonneg x)]
    have hnubsum : ∑ x, |nub x| ≤
        ∑ J : Col (k - 1) → Fin (2 * m), ∑ J' : Col (k - 1) → Fin m,
          (if GoodJ k α m J J' then 0 else wJ k m J J') := by
      have hnn : ∀ x, 0 ≤ nub x := fun x => Finset.sum_nonneg fun J _ =>
        Finset.sum_nonneg fun J' _ => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (wJ_nonneg _ _ _ _) (nuP_nonneg _ _ _)
      rw [Finset.sum_congr rfl fun x _ => abs_of_nonneg (hnn x), hnub]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun J _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun J' _ => ?_
      split_ifs
      · simp
      · rw [← Finset.mul_sum]
        have hsz : ∀ b₁ b₂, size (nuHistA k (Pof i k m (fun z => J z) (fun z => J' z)) b₁ b₂) =
            gammaLen k (2 * m) ∧
            size (nuHistB i k (Pof i k m (fun z => J z) (fun z => J' z)) b₁ b₂) = bLen k m := by
          intro b₁ b₂
          refine ⟨?_, ?_⟩
          · rw [← nuCountA_eq_nuHistA hk i b₁ b₂ (fun z => by have := (J z).isLt; omega) _]
            exact size_nuCountA hk1 hm b₁ b₂ (fun z => by have := (J z).isLt; omega)
          · rw [← nuCountB_eq_nuHistB hk i b₁ b₂ _ (fun z => by have := (J' z).isLt; omega)]
            exact size_nuCountB hk1 i hm b₁ b₂ (fun z => by have := (J' z).isLt; omega)
        rw [sum_nuP hsz, mul_one]
    have hexp := exp_tail_le hx
    have hkey : 2 ^ (k + 1) * Real.exp (-(α ^ 2 * m / 24)) * 2 ≤
        2 ^ k / (2 : ℝ) ^ (1 / 1024 * α ^ 2 * m) := by
      rw [le_div_iff₀ hpowpos, show (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k by ring]
      have h2k : (0 : ℝ) < 2 ^ k := by positivity
      have : (1 / 1024 * α ^ 2 * m : ℝ) = 1 / 1024 * (α ^ 2 * m) := by ring
      rw [this]
      rw [show (α ^ 2 * m / 24 : ℝ) = (α ^ 2 * m) / 24 by ring] at hexp ⊢
      nlinarith
    have hexpos : 0 ≤ 2 ^ (k + 1) * Real.exp (-(α ^ 2 * m / 24)) := by positivity
    have hsqrt : Real.sqrt (27 * 2 ^ k / m) ≤ Real.sqrt (2 ^ k / (1 / 1024 * m)) := by
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ 2 ^ k * m := by positivity
      nlinarith
    refine ⟨Gs.card, w, P, lam₂, lam₃, fun j => wJ_nonneg _ _ _ _, ?_, fun j =>
      ⟨hInG j, Pof_allOnes i k m _ _⟩, ?_, ?_, ?_, ?_⟩
    · -- `Σ w ≤ 1`
      rw [hw, hsumG (fun p => wJ k m p.1 p.2)]
      calc ∑ J, ∑ J', (if GoodJ k α m J J' then wJ k m J J' else 0)
          ≤ ∑ J : Col (k - 1) → Fin (2 * m), ∑ J' : Col (k - 1) → Fin m, wJ k m J J' :=
            Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun J' _ => by
              split_ifs
              · exact le_rfl
              · exact wJ_nonneg _ _ _ _
        _ = 1 := sum_wJ k m hm
    · -- support of `λ₂`
      intro x hx
      by_contra hbad
      apply hx
      rw [hlam₂, hlam₁]
      simp only [hbad, ↓reduceIte, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := (hInG j).2 x
      by_cases h0 : nuP i k m (P j) x = 0
      · rw [h0, mul_zero]
      · exact absurd (this h0) hbad
    · -- `‖λ₂‖₁`
      calc ∑ x, |lam₂ x|
          ≤ ∑ x, (|lam k m x - nu i k m x| + |lam₃ x| + |nub x|) :=
            Finset.sum_le_sum fun x _ => by
              rw [hlam₂eq x]
              calc |lam k m x - nu i k m x - lam₃ x + nub x|
                  ≤ |lam k m x - nu i k m x - lam₃ x| + |nub x| := abs_add_le _ _
                _ ≤ |lam k m x - nu i k m x| + |lam₃ x| + |nub x| := by
                    gcongr; exact abs_sub _ _
        _ = ∑ x, |lam k m x - nu i k m x| + ∑ x, |lam₃ x| + ∑ x, |nub x| := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ Real.sqrt (27 * 2 ^ k / m) + 2 ^ (k + 1) * Real.exp (-(α ^ 2 * m / 24)) +
              2 ^ (k + 1) * Real.exp (-(α ^ 2 * m / 24)) := by
            rw [hlam₃sum]
            gcongr
            exact hnubsum.trans h411
        _ ≤ Real.sqrt (2 ^ k / (1 / 1024 * m)) + 2 ^ k / (2 : ℝ) ^ (1 / 1024 * α ^ 2 * m) := by
            linarith
    · -- `‖λ₃‖₁`
      rw [hlam₃sum]
      linarith
    · -- the decomposition
      intro x
      show lam k m x = lam₁ x + lam₂ x + lam₃ x
      rw [hlam₂, hlam₃]
      beta_reduce
      split_ifs <;> ring

end St

end CommunicationComplexity.NOF.DisjRand

namespace CommunicationComplexity.NOF

/-- **[She13] Theorem 4.12** (`LambdaDecomposition`, with the case split [She13] omits), with
`c = 1/1024`: see `DisjRand.St.lambdaDecomposition_explicit`. -/
theorem lambdaDecomposition : LambdaDecomposition :=
  ⟨1 / 1024, by norm_num, fun _ hα0 hα1 _ _ hk hm i =>
    DisjRand.St.lambdaDecomposition_explicit hα0 hα1 hk hm i⟩

end CommunicationComplexity.NOF
