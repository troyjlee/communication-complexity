import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialCoverId

/-!
# Counting ordered covers by type

For the cover identity (Luo, §3.3, lines 424–426 of the source: "two input sets of sizes
`a, b` with intersection `h` give denominator `(a-h)!(b-h)!h!`, hence exactly
`s!/((a-h)!(b-h)!h!)` ordered covers"): the ordered covers `I ∪ J = [s]` with
`|I ∩ J| = h`, `|I \ J| = m`, `|J \ I| = m'` number `s!/(h! m! m'!)` (`card_coversHM`), via the
bijection `(I, J) ↦ (I \ J, I ∩ J)` onto pairs of disjoint sets of sizes `m` and `h`.
`card_fiber` restricts this to the covers of `coverSumLe` (both input orders in `[1, D]`).
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Initial

open Finset

theorem cover_cards {s : ℕ} (I J : Finset (Fin s)) (hIJ : I ∪ J = univ) :
    I.card = (I \ J).card + (I ∩ J).card ∧ J.card = (J \ I).card + (I ∩ J).card ∧
      s = (I \ J).card + (J \ I).card + (I ∩ J).card := by
  have h1 := card_sdiff_add_card_inter I J
  have h2 := card_sdiff_add_card_inter J I
  rw [inter_comm J I] at h2
  have h3 := card_union_add_card_inter I J
  rw [hIJ, card_univ, Fintype.card_fin] at h3
  omega

theorem ne_empty_iff_one_le_card {s : ℕ} (I : Finset (Fin s)) : I ≠ ∅ ↔ 1 ≤ I.card := by
  rw [← nonempty_iff_ne_empty, ← card_pos]
  omega

/-- Ordered covers `I ∪ J = [s]` with `|I ∩ J| = h` and `|I \ J| = m`. -/
def coversHM (s h m : ℕ) : Finset (Finset (Fin s) × Finset (Fin s)) :=
  univ.filter (fun IJ => IJ.1 ∪ IJ.2 = univ ∧ (IJ.1 ∩ IJ.2).card = h ∧ (IJ.1 \ IJ.2).card = m)

/-- **The number of ordered covers of a given type**: `|coversHM| · h! m! m'! = s!` for
`s = h + m + m'`. -/
theorem card_coversHM (h m m' : ℕ) :
    (coversHM (h + m + m') h m).card * (h.factorial * m.factorial * m'.factorial) =
      (h + m + m').factorial := by
  set s := h + m + m' with hs
  have hcard : (coversHM s h m).card =
      ((powersetCard m (univ : Finset (Fin s))).sigma
        (fun K => powersetCard h (univ \ K))).card := by
    symm
    apply Finset.card_nbij' (fun KL => (KL.1 ∪ KL.2, univ \ KL.1))
      (fun IJ => (⟨IJ.1 \ IJ.2, IJ.1 ∩ IJ.2⟩ : Σ _ : Finset (Fin s), Finset (Fin s)))
    · rintro ⟨K, L⟩ hKL
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powersetCard, subset_univ,
        true_and] at hKL
      obtain ⟨hK, hLK, hL⟩ := hKL
      have hd : ∀ r ∈ L, r ∉ K := fun r hr => (mem_sdiff.mp (hLK hr)).2
      have e1 : (K ∪ L) ∩ (univ \ K) = L := by
        ext r; have := hd r; simp only [mem_inter, mem_union, mem_sdiff, mem_univ, true_and]
        tauto
      have e2 : (K ∪ L) \ (univ \ K) = K := by
        ext r; have := hd r; simp only [mem_union, mem_sdiff, mem_univ, true_and, not_not]
        tauto
      simp only [coversHM, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, e1, e2, hK, hL,
        and_true]
      ext r; simp only [mem_union, mem_sdiff, mem_univ, true_and]; tauto
    · rintro ⟨I, J⟩ hIJ
      simp only [coversHM, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hIJ
      obtain ⟨-, hh, hm⟩ := hIJ
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powersetCard, subset_univ,
        true_and, hm, hh, and_true]
      intro r hr
      simp only [mem_inter] at hr
      simp [hr.2]
    · rintro ⟨K, L⟩ hKL
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powersetCard, subset_univ,
        true_and] at hKL
      obtain ⟨-, hLK, -⟩ := hKL
      have hd : ∀ r ∈ L, r ∉ K := fun r hr => (mem_sdiff.mp (hLK hr)).2
      simp only [Sigma.mk.injEq, heq_eq_eq]
      constructor
      · ext r; have := hd r; simp only [mem_union, mem_sdiff, mem_univ, true_and, not_not]
        tauto
      · ext r; have := hd r; simp only [mem_inter, mem_union, mem_sdiff, mem_univ, true_and]
        tauto
    · rintro ⟨I, J⟩ hIJ
      simp only [coversHM, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hIJ
      obtain ⟨hu, -, -⟩ := hIJ
      have hr : ∀ r, r ∈ I ∨ r ∈ J := fun r => mem_union.mp (hu ▸ mem_univ r)
      simp only [Prod.mk.injEq]
      constructor
      · ext r; simp only [mem_union, mem_sdiff, mem_inter]; tauto
      · ext r; have := hr r; simp only [mem_sdiff, mem_univ, true_and, not_and, not_not]
        tauto
  have hsig : ((powersetCard m (univ : Finset (Fin s))).sigma
      (fun K => powersetCard h (univ \ K))).card = s.choose m * (s - m).choose h := by
    rw [card_sigma]
    rw [sum_congr rfl (g := fun _ => (s - m).choose h) fun K hK => by
      rw [mem_powersetCard] at hK
      rw [card_powersetCard, ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin, hK.2]]
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hcard, hsig]
  have e1 := Nat.choose_mul_factorial_mul_factorial (n := h + m') (k := h) (by omega)
  have e2 := Nat.choose_mul_factorial_mul_factorial (n := s) (k := m) (by omega)
  rw [show h + m' - h = m' by omega] at e1
  rw [show s - m = h + m' by omega] at e2 ⊢
  rw [← e2, ← e1]
  ring

/-- The type `(|I ∩ J|, |I \ J|, |J \ I|)` of an ordered pair of sets. -/
def ctype {s : ℕ} (IJ : Finset (Fin s) × Finset (Fin s)) : ℕ × ℕ × ℕ :=
  ((IJ.1 ∩ IJ.2).card, (IJ.1 \ IJ.2).card, (IJ.2 \ IJ.1).card)

/-- Both input orders `m + h` and `m' + h` of the type `(h, m, m')` lie in `[1, D]`. -/
abbrev condT (D : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  1 ≤ t.2.1 + t.1 ∧ t.2.1 + t.1 ≤ D ∧ 1 ≤ t.2.2 + t.1 ∧ t.2.2 + t.1 ≤ D

/-- The covers of `coverSumLe` of a given type: `s!/(h! m! m'!)` of them if `s = h + m + m'`
and both input orders lie in `[1, D]`, none otherwise. -/
theorem card_fiber (D s : ℕ) (t : ℕ × ℕ × ℕ) :
    (((covers s).filter (fun IJ => IJ.1.card ≤ D ∧ IJ.2.card ≤ D)).filter
      (fun IJ => ctype IJ = t)).card =
      if t.1 + t.2.1 + t.2.2 = s ∧ condT D t then (coversHM s t.1 t.2.1).card else 0 := by
  obtain ⟨h, m, m'⟩ := t
  split_ifs with hP
  · congr 1
    ext ⟨I, J⟩
    simp only [covers, coversHM, mem_filter, mem_univ, true_and, ctype, Prod.mk.injEq,
      ne_empty_iff_one_le_card]
    constructor
    · rintro ⟨⟨⟨-, -, hu⟩, -, -⟩, hh, hm, -⟩
      exact ⟨hu, hh, hm⟩
    · rintro ⟨hu, hh, hm⟩
      obtain ⟨cI, cJ, cs⟩ := cover_cards I J hu
      obtain ⟨hs, c1, c2, c3, c4⟩ := hP
      simp only at hs c1 c2 c3 c4
      refine ⟨⟨⟨by omega, by omega, hu⟩, by omega, by omega⟩, hh, hm, by omega⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨I, J⟩ hIJ hty
    simp only [covers, mem_filter, mem_univ, true_and, ne_empty_iff_one_le_card] at hIJ
    simp only [ctype, Prod.mk.injEq] at hty
    obtain ⟨⟨hI, hJ, hu⟩, hID, hJD⟩ := hIJ
    obtain ⟨cI, cJ, cs⟩ := cover_cards I J hu
    obtain ⟨hh, hm, hm'⟩ := hty
    exact hP ⟨by simp only; omega, by simp only; omega, by simp only; omega,
      by simp only; omega, by simp only; omega⟩

end CommunicationComplexity.SubpolyRank.Heat.Initial
