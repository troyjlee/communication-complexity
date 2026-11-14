import CommunicationComplexity.NOF.DisjRand.LamCount
import CommunicationComplexity.NOF.DisjRand.Analytic

/-!
# `λ_{k,m}` on histograms ([She13] Proposition 4.4)

Stage 7 of `NOF_DISJ_RAND_PLAN.md` (§2.2.1–2, §4 Stage 7). Source: [She13] A. Sherstov,
*Communication lower bounds using directional derivatives*, STOC 2013 (ECCC TR13-005), pp. 34–36
(Algorithms 1–2, Propositions 4.3–4.4). Helpers live in `CommunicationComplexity.NOF.DisjRand.St`.

`P1.lam k m` is defined (Stage 5) as [She13]'s conditional product
`μ(view₁ x) μ(view₂ x) / μ_top(view₁ x)`. Here we derive its law on histograms from that
definition (not assuming Algorithm 2):

* `lam_eq` (from `muTop_eq`): `λ(x) = ¼ Σ_{f,f'} lamA f f' x.1 · lamB f f' x.2`, where
  `lamA f f' X = arrW(gammaHist f)(view₁ X) · arrW(gammaHist f')(view₂ X) · |arrSet topA|` and
  likewise `lamB`: the bits `f` (of `view₁`) and `f'` (of `view₂`) are independent and uniform,
  and given them `A` and `B` are independent.
* **Pattern counts.** Given `f, f'`, the histogram of a `λ` sample is determined, in each block of
  columns with top `z`, by one number `c z` ([She13] Lemma 4.9, the occurrences of (4.16)):
  - for `z ≠ 1^{k−1}` in `A` and every `z` in `B`, `c z` counts the pattern `(e_z, e'_z)`
    (`e_z = eBit f z`); the block is `regVal s e_z e'_z (c z)` with `s = 2m` (`A`) or `s = m`
    (`B`): `c` at `(e_z, e'_z)`, `c − 1` at `(ē_z, ē'_z)` and `s + 1 − c` at the two mixed
    patterns (the row sums are `s + [x = e_z]` and the block has `2s + 1` columns);
  - for `z = 1^{k−1}` in `A`, `c z ∈ {0, 1}` counts the pattern `(1, 1)` (`oneVal`).
  `GA f f' c`, `GB f f' c` are these histograms.
* **The law of the pattern counts** (`lamA_eq`, `lamB_eq`, in `NOF/DisjRand/LamLaw.lean`):
  `lamA f f' X = Σ_c (∏_z qLA f f' z (c z)) · arrW (GA f f' c) X` over
  `c : Col (k − 1) → Fin (2m + 2)`, with `qLA = hypBeta (2m − 1)` for `z ≠ 1^{k−1}` and the
  two-point law `qOne` (`1` w.p. `1/(2m+1)` when `f = f' = 1`, else `0`) at `1^{k−1}`; and
  `lamB f f' Y = Σ_c (∏_z hypBeta (m − 1) (c z)) · arrW (GB f f' c) Y`. So the counts are
  independent across blocks, each the overlap law of two uniform subsets (Algorithm 2).
  The proof is one generic lemma (`L_eq_sum`): with the multinomial count
  (`card_arrSet_eq`) the weight of a histogram is a product over `z` of factorial ratios
  (`ratio_eq`); a histogram has the marginals `f, f'` iff it is `G c` for an in-range `c`
  (`reg_of_marg`, `one_of_marg`), and then the block ratios are the laws (`reg_ratio`,
  `one_ratio`).
* `sum_lam` (`LamLaw.lean`): `λ_{k,m}` is a probability distribution (`k ≥ 1`, `m ≥ 1`).

Natural subtraction in `regVal` and `oneVal` is evaluated only in range (`1 ≤ c ≤ s + 1`,
resp. `c ≤ [f ∧ f']`): out of range the block law is `0`, and the lemmas carry the range
hypotheses.
-/

namespace CommunicationComplexity.NOF.DisjRand

open Finset

namespace St

open P1

variable {k : ℕ}

/-! ### The `A` and `B` factors of `λ_{k,m}` -/

/-- The `A` factor of `λ_{k,m}` given the bits `f` (of `view₁`) and `f'` (of `view₂`). -/
noncomputable def lamA (k m : ℕ) (f f' : Bool) (X : Fin (k + 1) → Fin (gammaLen k (2 * m)) → Bool) :
    ℝ :=
  arrW (gammaHist k (2 * m) f) (view₁ X) * arrW (gammaHist k (2 * m) f') (view₂ X) *
    ((arrSet (gammaLen k (2 * m)) (topA k m)).card : ℝ)

theorem lamA_def (k m : ℕ) (f f' : Bool) (X : Fin (k + 1) → Fin (gammaLen k (2 * m)) → Bool) :
    lamA k m f f' X = arrW (gammaHist k (2 * m) f) (view₁ X) *
      arrW (gammaHist k (2 * m) f') (view₂ X) *
      ((arrSet (gammaLen k (2 * m)) (topA k m)).card : ℝ) :=
  rfl

/-- The `B` factor of `λ_{k,m}` given the bits `f, f'`. -/
noncomputable def lamB (k m : ℕ) (f f' : Bool) (Y : Fin (k + 1) → Fin (bLen k m) → Bool) : ℝ :=
  arrW (bHist k m f) (view₁ Y) * arrW (bHist k m f') (view₂ Y) *
    ((arrSet (bLen k m) (topB k m)).card : ℝ)

theorem lamB_def (k m : ℕ) (f f' : Bool) (Y : Fin (k + 1) → Fin (bLen k m) → Bool) :
    lamB k m f f' Y = arrW (bHist k m f) (view₁ Y) * arrW (bHist k m f') (view₂ Y) *
      ((arrSet (bLen k m) (topB k m)).card : ℝ) :=
  rfl

theorem arrW_eq_zero_of_top {N : ℕ} (hk : 1 ≤ k) {h : Col k → ℕ} {g : Col (k - 1) → ℕ}
    (hg : topMarg h = g) {X : Fin k → Fin N → Bool} (hX : hist (rowsTop X) ≠ g) :
    arrW h X = 0 := by
  refine arrW_eq_zero fun hh => hX ?_
  rw [hist_rowsTop hk, hh, hg]

/-- **`λ_{k,m}` given its two bits** (from the definition of `lam` as a conditional product and
`muTop_eq`): `λ(x) = ¼ Σ_{f,f'} lamA f f' x.1 · lamB f f' x.2`. -/
theorem lam_eq (hk : 1 ≤ k) {m : ℕ} (x : LamSpace k m) :
    lam k m x = ∑ f : Bool, ∑ f' : Bool, lamA k m f f' x.1 * lamB k m f f' x.2 / 4 := by
  obtain ⟨X, Y⟩ := x
  simp only [lam, muTop_eq hk]
  by_cases hA : hist (rowsTop (view₁ X)) = topA k m
  · by_cases hB : hist (rowsTop (view₁ Y)) = topB k m
    · have cA : 0 < (arrSet (gammaLen k (2 * m)) (topA k m)).card :=
        Finset.card_pos.mpr ⟨_, mem_arrSet.mpr hA⟩
      have cB : 0 < (arrSet (bLen k m) (topB k m)).card :=
        Finset.card_pos.mpr ⟨_, mem_arrSet.mpr hB⟩
      have cA' : (0 : ℝ) < (arrSet (gammaLen k (2 * m)) (topA k m)).card := by exact_mod_cast cA
      have cB' : (0 : ℝ) < (arrSet (bLen k m) (topB k m)).card := by exact_mod_cast cB
      have hpos : 0 < arrW (topA k m) (rowsTop (view₁ X)) *
          arrW (topB k m) (rowsTop (view₁ Y)) := by
        simp only [arrW, hA, hB, ↓reduceIte]; positivity
      rw [ite_eq_left hpos]
      simp only [arrW, hA, hB, ↓reduceIte, mu, lamA, lamB, Fintype.sum_bool]
      field_simp
      ring
    · have hpos : ¬ 0 < arrW (topA k m) (rowsTop (view₁ X)) *
          arrW (topB k m) (rowsTop (view₁ Y)) := by
        rw [arrW_eq_zero hB]; simp
      rw [ite_eq_right hpos]
      symm
      refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun f' _ => ?_
      rw [lamB, arrW_eq_zero_of_top hk (topMarg_bHist hk m f) hB]
      ring
  · have hpos : ¬ 0 < arrW (topA k m) (rowsTop (view₁ X)) *
        arrW (topB k m) (rowsTop (view₁ Y)) := by
      rw [arrW_eq_zero hA]; simp
    rw [ite_eq_right hpos]
    symm
    refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun f' _ => ?_
    rw [lamA, arrW_eq_zero_of_top hk (topMarg_gammaHist hk m f) hA]
    ring

/-! ### The multinomial ratio -/

/-- **The weight of a histogram under the conditional product**, by the multinomial count:
`|arrSet g| · |arrSet H| / (|arrSet h₁| |arrSet h₂|)` is a product over `z` of factorial ratios
(`g = topMarg h₁`; all four histograms have size `N`). -/
theorem ratio_eq (hk : 1 ≤ k) {N : ℕ} {h₁ h₂ : Col k → ℕ} {H : Col (k + 1) → ℕ}
    (hs₁ : size h₁ = N) (hs₂ : size h₂ = N) (hsH : size H = N) :
    ((arrSet N (topMarg h₁)).card : ℝ) * (arrSet N H).card /
        ((arrSet N h₁).card * (arrSet N h₂).card) =
      ∏ z, (∏ e, ((h₁ (col2 z e)).factorial : ℝ)) * (∏ e, ((h₂ (col2 z e)).factorial : ℝ)) /
        (((topMarg h₁ z).factorial : ℝ) * ∏ e, ∏ e', ((H (colOf z e e')).factorial : ℝ)) := by
  have hsg : size (topMarg h₁) = N := by rw [size_topMarg hk, hs₁]
  rw [card_arrSet_eq hsg, card_arrSet_eq hsH, card_arrSet_eq hs₁, card_arrSet_eq hs₂,
    Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← prod_col hk (fun u => ((h₁ u).factorial : ℝ)),
    ← prod_col hk (fun u => ((h₂ u).factorial : ℝ)),
    ← prod_col3 hk (fun v => ((H v).factorial : ℝ))]
  have p1 : (0 : ℝ) < ∏ u, ((h₁ u).factorial : ℝ) :=
    Finset.prod_pos fun _ _ => by exact_mod_cast Nat.factorial_pos _
  have p2 : (0 : ℝ) < ∏ u, ((h₂ u).factorial : ℝ) :=
    Finset.prod_pos fun _ _ => by exact_mod_cast Nat.factorial_pos _
  have p3 : (0 : ℝ) < ∏ v, ((H v).factorial : ℝ) :=
    Finset.prod_pos fun _ _ => by exact_mod_cast Nat.factorial_pos _
  have p4 : (0 : ℝ) < ∏ z, ((topMarg h₁ z).factorial : ℝ) :=
    Finset.prod_pos fun _ _ => by exact_mod_cast Nat.factorial_pos _
  have p5 : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  field_simp

/-! ### The generic pattern-count lemma -/

theorem alg_aux {a b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    1 / b * (1 / c) * a = a * d / (b * c) * (1 / d) := by
  field_simp

section Generic

/-- The histogram on `Col (k + 1)` with block values `bv z (c z)` above each `z`. -/
def Gof (bv : Col (k - 1) → ℕ → Bool → Bool → ℕ) (c : Col (k - 1) → ℕ) (v : Col (k + 1)) : ℕ :=
  bv (topC v) (c (topC v)) (rowA v) (rowB v)

theorem Gof_def (bv : Col (k - 1) → ℕ → Bool → Bool → ℕ) (c : Col (k - 1) → ℕ) (v : Col (k + 1)) :
    Gof bv c v = bv (topC v) (c (topC v)) (rowA v) (rowB v) :=
  rfl

theorem Gof_colOf (hk : 1 ≤ k) (bv : Col (k - 1) → ℕ → Bool → Bool → ℕ) (c : Col (k - 1) → ℕ)
    (z : Col (k - 1)) (x y : Bool) : Gof bv c (colOf z x y) = bv z (c z) x y := by
  simp [Gof, topC_colOf, rowA_colOf, rowB_colOf hk]

variable {N R : ℕ} (h₁ h₂ : Col k → ℕ) (bv : Col (k - 1) → ℕ → Bool → Bool → ℕ)
  (q : Col (k - 1) → ℕ → ℝ) (Rg : Col (k - 1) → ℕ → Prop) (px py : Col (k - 1) → Bool)

/-- `H` has the marginals `h₁` (rows `0..k−1`) and `h₂` (rows `0..k−2, k`). -/
def Cons (H : Col (k + 1) → ℕ) : Prop :=
  (∀ z x, ∑ y, H (colOf z x y) = h₁ (col2 z x)) ∧ (∀ z y, ∑ x, H (colOf z x y) = h₂ (col2 z y))

theorem cons_hist_iff (hk : 1 ≤ k) (X : Fin (k + 1) → Fin N → Bool) :
    Cons h₁ h₂ (hist X) ↔ hist (view₁ X) = h₁ ∧ hist (view₂ X) = h₂ := by
  constructor
  · rintro ⟨c1, c2⟩
    exact ⟨funext_col2 hk fun z x => by rw [hist_view₁ hk, c1],
      funext_col2 hk fun z y => by rw [hist_view₂ hk, c2]⟩
  · rintro ⟨c1, c2⟩
    exact ⟨fun z x => by rw [← hist_view₁ hk, c1], fun z y => by rw [← hist_view₂ hk, c2]⟩

/-- The hypotheses on a family of block values `bv`, block laws `q` and ranges `Rg` under which a
conditional product is the pattern-count mixture (`L_eq_sum`). -/
structure BlockData : Prop where
  q_ne : ∀ z j, q z j ≠ 0 → Rg z j
  lt : ∀ z j, Rg z j → j < R
  cons : ∀ z j, Rg z j →
    (∀ x, ∑ y, bv z j x y = h₁ (col2 z x)) ∧ (∀ y, ∑ x, bv z j x y = h₂ (col2 z y))
  marg : ∀ z (a : Bool → Bool → ℕ), (∀ x, ∑ y, a x y = h₁ (col2 z x)) →
    (∀ y, ∑ x, a x y = h₂ (col2 z y)) →
    Rg z (a (px z) (py z)) ∧ ∀ x y, a x y = bv z (a (px z) (py z)) x y
  read : ∀ z j, bv z j (px z) (py z) = j
  ratio : ∀ z j, Rg z j →
    (∏ e, ((h₁ (col2 z e)).factorial : ℝ)) * (∏ e, ((h₂ (col2 z e)).factorial : ℝ)) /
      (((topMarg h₁ z).factorial : ℝ) * ∏ e, ∏ e', ((bv z j e e').factorial : ℝ)) = q z j

variable {h₁ h₂ bv q Rg px py}

theorem cons_Gof (hk : 1 ≤ k) (hD : BlockData (R := R) h₁ h₂ bv q Rg px py)
    {c : Col (k - 1) → ℕ} (hc : ∀ z, Rg z (c z)) : Cons h₁ h₂ (Gof bv c) :=
  ⟨fun z x => by simp only [Gof_colOf hk]; exact (hD.cons z _ (hc z)).1 x,
    fun z y => by simp only [Gof_colOf hk]; exact (hD.cons z _ (hc z)).2 y⟩

theorem size_Gof (hk : 1 ≤ k) (hD : BlockData (R := R) h₁ h₂ bv q Rg px py)
    {c : Col (k - 1) → ℕ} (hc : ∀ z, Rg z (c z)) : size (Gof bv c) = size h₁ := by
  have h := (cons_Gof hk hD hc).1
  unfold size
  rw [sum_col3 hk, sum_col hk]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => h z x

/-- **The pattern-count form of a conditional product.** Under `BlockData`,
`arrW h₁ (view₁ X) · arrW h₂ (view₂ X) · |arrSet (topMarg h₁)| = Σ_c (∏_z q z (c z)) · arrW (G c) X`
with `G c = Gof bv c`, the sum over `c : Col (k − 1) → Fin R`. -/
theorem L_eq_sum (hk : 1 ≤ k) (hs₁ : size h₁ = N) (hs₂ : size h₂ = N)
    (hD : BlockData (R := R) h₁ h₂ bv q Rg px py) (X : Fin (k + 1) → Fin N → Bool) :
    arrW h₁ (view₁ X) * arrW h₂ (view₂ X) * ((arrSet N (topMarg h₁)).card : ℝ) =
      ∑ c : Col (k - 1) → Fin R, (∏ z, q z (c z)) * arrW (Gof bv fun z => (c z : ℕ)) X := by
  set H := hist X with hH
  by_cases hcons : Cons h₁ h₂ H
  · obtain ⟨hv1, hv2⟩ := (cons_hist_iff h₁ h₂ hk X).mp hcons
    set c₀ : Col (k - 1) → ℕ := fun z => H (colOf z (px z) (py z)) with hc₀
    have hm : ∀ z, Rg z (c₀ z) ∧ ∀ x y, H (colOf z x y) = bv z (c₀ z) x y := fun z =>
      hD.marg z (fun x y => H (colOf z x y)) (hcons.1 z) (hcons.2 z)
    have hHG : H = Gof bv c₀ := funext_col3 hk fun z x y => by
      rw [Gof_colOf hk]; exact (hm z).2 x y
    let c₀' : Col (k - 1) → Fin R := fun z => ⟨c₀ z, hD.lt z _ (hm z).1⟩
    rw [Finset.sum_eq_single c₀']
    · have hG : (Gof bv fun z => ((c₀' z : Fin R) : ℕ)) = H := hHG.symm
      rw [hG]
      have hq : ∏ z, q z (c₀' z) = ∏ z, (∏ e, ((h₁ (col2 z e)).factorial : ℝ)) *
          (∏ e, ((h₂ (col2 z e)).factorial : ℝ)) /
            (((topMarg h₁ z).factorial : ℝ) * ∏ e, ∏ e', ((H (colOf z e e')).factorial : ℝ)) := by
        refine Finset.prod_congr rfl fun z _ => ?_
        rw [← hD.ratio z _ (hm z).1]
        simp only [(hm z).2]
      have hW : arrW H X = 1 / ((arrSet N H).card : ℝ) := by rw [arrW, ite_eq_left hH.symm]
      have hW1 : arrW h₁ (view₁ X) = 1 / ((arrSet N h₁).card : ℝ) := by
        rw [arrW, ite_eq_left hv1]
      have hW2 : arrW h₂ (view₂ X) = 1 / ((arrSet N h₂).card : ℝ) := by
        rw [arrW, ite_eq_left hv2]
      rw [hW, hW1, hW2, hq, ← ratio_eq hk hs₁ hs₂ (by rw [hH, sum_hist])]
      have c1 : (0 : ℝ) < (arrSet N (hist X)).card := by
        exact_mod_cast card_arrSet_pos (sum_hist X)
      have c2 : (0 : ℝ) < (arrSet N h₁).card := by exact_mod_cast card_arrSet_pos hs₁
      have c3 : (0 : ℝ) < (arrSet N h₂).card := by exact_mod_cast card_arrSet_pos hs₂
      rw [hH]
      exact alg_aux c2 c3 c1
    · intro c _ hc
      refine mul_eq_zero_of_right _ (arrW_eq_zero fun hX => hc ?_)
      funext z
      apply Fin.ext
      show (c z : ℕ) = c₀ z
      rw [hc₀]
      simp only
      rw [hH, hX, Gof_colOf hk, hD.read]
    · intro h; exact absurd (mem_univ _) h
  · have hL : arrW h₁ (view₁ X) * arrW h₂ (view₂ X) = 0 := by
      by_cases h1 : hist (view₁ X) = h₁
      · by_cases h2 : hist (view₂ X) = h₂
        · exact absurd ((cons_hist_iff h₁ h₂ hk X).mpr ⟨h1, h2⟩) hcons
        · rw [arrW_eq_zero h2, mul_zero]
      · rw [arrW_eq_zero h1, zero_mul]
    rw [hL, zero_mul]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hq : ∏ z, q z (c z) = 0
    · rw [hq, zero_mul]
    · have hc : ∀ z, Rg z (c z) := fun z =>
        hD.q_ne z _ fun h0 => hq (Finset.prod_eq_zero (mem_univ z) h0)
      refine mul_eq_zero_of_right _ (arrW_eq_zero fun hX => hcons ?_)
      rw [hH, hX]
      exact cons_Gof hk hD hc

/-- The total mass of the pattern-count mixture: `∏_z Σ_j q z j`. -/
theorem sum_L (hk : 1 ≤ k) (hs₁ : size h₁ = N) (hs₂ : size h₂ = N)
    (hD : BlockData (R := R) h₁ h₂ bv q Rg px py) :
    ∑ X : Fin (k + 1) → Fin N → Bool,
        arrW h₁ (view₁ X) * arrW h₂ (view₂ X) * ((arrSet N (topMarg h₁)).card : ℝ) =
      ∏ z, ∑ j : Fin R, q z j := by
  simp only [L_eq_sum hk hs₁ hs₂ hD]
  rw [Finset.sum_comm]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, sum_arrW]
  by_cases hq : ∏ z, q z (c z) = 0
  · rw [hq, zero_mul]
  · have hc : ∀ z, Rg z (c z) := fun z =>
      hD.q_ne z _ fun h0 => hq (Finset.prod_eq_zero (mem_univ z) h0)
    rw [size_Gof hk hD hc, hs₁, ite_eq_left rfl, mul_one]

end Generic

/-! ### Regular blocks -/

/-- A regular block (`z ≠ 1^{k−1}` in `A`, every `z` in `B`) with pattern count `j` of
`(e₀, e₀')`: `j` at `(e₀, e₀')`, `j − 1` at `(ē₀, ē₀')`, `s + 1 − j` at the mixed patterns
(meaningful for `1 ≤ j ≤ s + 1`). -/
def regVal (s : ℕ) (e₀ e₀' : Bool) (j : ℕ) (x y : Bool) : ℕ :=
  if x = e₀ ∧ y = e₀' then j else if x ≠ e₀ ∧ y ≠ e₀' then j - 1 else s + 1 - j

theorem regVal_def (s : ℕ) (e₀ e₀' : Bool) (j : ℕ) (x y : Bool) :
    regVal s e₀ e₀' j x y =
      if x = e₀ ∧ y = e₀' then j else if x ≠ e₀ ∧ y ≠ e₀' then j - 1 else s + 1 - j :=
  rfl

theorem regVal_read (s : ℕ) (e₀ e₀' : Bool) (j : ℕ) : regVal s e₀ e₀' j e₀ e₀' = j := by
  simp [regVal]

theorem regVal_cons {s j : ℕ} (e₀ e₀' : Bool) (h1 : 1 ≤ j) (h2 : j ≤ s + 1) :
    (∀ x, ∑ y, regVal s e₀ e₀' j x y = (if x = e₀ then 1 else 0) + s) ∧
      (∀ y, ∑ x, regVal s e₀ e₀' j x y = (if y = e₀' then 1 else 0) + s) := by
  constructor <;> intro x <;> simp only [Fintype.sum_bool, regVal] <;>
    cases x <;> cases e₀ <;> cases e₀' <;> simp <;> omega

theorem reg_of_marg {s : ℕ} {e₀ e₀' : Bool} {a : Bool → Bool → ℕ}
    (h1 : ∀ x, ∑ y, a x y = (if x = e₀ then 1 else 0) + s)
    (h2 : ∀ y, ∑ x, a x y = (if y = e₀' then 1 else 0) + s) :
    (1 ≤ a e₀ e₀' ∧ a e₀ e₀' ≤ s + 1) ∧ ∀ x y, a x y = regVal s e₀ e₀' (a e₀ e₀') x y := by
  have a1 := h1 true
  have a2 := h1 false
  have a3 := h2 true
  have a4 := h2 false
  simp only [Fintype.sum_bool] at a1 a2 a3 a4
  cases e₀ <;> cases e₀' <;> simp at a1 a2 a3 a4 <;>
    refine ⟨⟨by omega, by omega⟩, fun x y => ?_⟩ <;> cases x <;> cases y <;> simp [regVal] <;>
    omega

theorem prod_row_fact (s : ℕ) (e₀ : Bool) :
    ∏ x : Bool, ((((if x = e₀ then 1 else 0) + s).factorial : ℕ) : ℝ) =
      ((s + 1).factorial : ℝ) * (s.factorial : ℝ) := by
  cases e₀ <;> simp [add_comm, mul_comm]

theorem prod_regVal_fact {s j : ℕ} (e₀ e₀' : Bool) :
    ∏ x : Bool, ∏ y : Bool, ((regVal s e₀ e₀' j x y).factorial : ℝ) =
      (j.factorial : ℝ) * ((j - 1).factorial : ℝ) * ((s + 1 - j).factorial : ℝ) ^ 2 := by
  cases e₀ <;> cases e₀' <;> simp [regVal] <;> ring

/-- The block ratio of a regular block is `hypBeta (s − 1)`. -/
theorem reg_ratio {s j : ℕ} (hs : 1 ≤ s) (h1 : 1 ≤ j) (h2 : j ≤ s + 1) :
    ((s + 1).factorial : ℝ) * (s.factorial : ℝ) * (((s + 1).factorial : ℝ) * (s.factorial : ℝ)) /
        (((2 * s + 1).factorial : ℝ) *
          ((j.factorial : ℝ) * ((j - 1).factorial : ℝ) * ((s + 1 - j).factorial : ℝ) ^ 2)) =
      hypBeta (s - 1) j := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hi : i ≤ t + 1 := by omega
  rw [hypBeta, ite_eq_left (by omega)]
  simp only [Nat.add_sub_cancel]
  rw [Nat.cast_choose ℝ (show i + 1 ≤ t + 2 by omega), Nat.cast_choose ℝ hi,
    Nat.cast_choose ℝ (show t + 1 ≤ 2 * t + 3 by omega)]
  have e1 : t + 2 - (i + 1) = t + 1 - i := by omega
  have e2 : 2 * t + 3 - (t + 1) = t + 2 := by omega
  have e4 : 2 * (t + 1) + 1 = 2 * t + 3 := by ring
  rw [e1, e2, e4, show t + 1 + 1 = t + 2 by ring]
  have f1 : (0 : ℝ) < ((t + 1 - i).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have f2 : (0 : ℝ) < ((i + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have f3 : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have f4 : (0 : ℝ) < ((t + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have f5 : (0 : ℝ) < ((t + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have f6 : (0 : ℝ) < ((2 * t + 3).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  field_simp

/-! ### The block `z = 1^{k−1}` of `A` -/

/-- The block `z = 1^{k−1}` of `A` with `j` patterns `(1, 1)`: rows `a = [0^{2m} f]` and
`a' = [0^{2m} f']` (meaningful for `j ≤ [f ∧ f']`). -/
def oneVal (m : ℕ) (f f' : Bool) (j : ℕ) : Bool → Bool → ℕ
  | true, true => j
  | true, false => f.toNat - j
  | false, true => f'.toNat - j
  | false, false => 2 * m + 1 + j - f.toNat - f'.toNat

theorem oneVal_def (m : ℕ) (f f' : Bool) (j : ℕ) (x y : Bool) :
    oneVal m f f' j x y = match x, y with
      | true, true => j
      | true, false => f.toNat - j
      | false, true => f'.toNat - j
      | false, false => 2 * m + 1 + j - f.toNat - f'.toNat :=
  rfl

/-- The law of the pattern count of the block `1^{k−1}` under `λ`: `1` with probability
`1/(2m+1)` if `f = f' = 1`, and `0` otherwise. -/
noncomputable def qOne (m : ℕ) (f f' : Bool) (j : ℕ) : ℝ :=
  if f = true ∧ f' = true then
    (if j = 0 then (2 * m : ℝ) / (2 * m + 1) else if j = 1 then 1 / (2 * m + 1) else 0)
  else if j = 0 then 1 else 0

theorem qOne_def (m : ℕ) (f f' : Bool) (j : ℕ) :
    qOne m f f' j = if f = true ∧ f' = true then
      (if j = 0 then (2 * m : ℝ) / (2 * m + 1) else if j = 1 then 1 / (2 * m + 1) else 0)
    else if j = 0 then 1 else 0 :=
  rfl

/-- The row sums of the block `1^{k−1}`. -/
def oneRow (m : ℕ) (f x : Bool) : ℕ := (if x = f then 1 else 0) + (if x = true then 0 else 2 * m)

theorem oneRow_def (m : ℕ) (f x : Bool) :
    oneRow m f x = (if x = f then 1 else 0) + (if x = true then 0 else 2 * m) :=
  rfl

theorem oneVal_cons {m j : ℕ} (hm : 1 ≤ m) {f f' : Bool} (hj : j ≤ (f && f').toNat) :
    (∀ x, ∑ y, oneVal m f f' j x y = oneRow m f x) ∧
      (∀ y, ∑ x, oneVal m f f' j x y = oneRow m f' y) := by
  constructor <;> intro x <;> simp only [Fintype.sum_bool, oneVal, oneRow] <;>
    cases x <;> cases f <;> cases f' <;> simp at hj ⊢ <;> omega

theorem one_of_marg {m : ℕ} {f f' : Bool} {a : Bool → Bool → ℕ}
    (h1 : ∀ x, ∑ y, a x y = oneRow m f x) (h2 : ∀ y, ∑ x, a x y = oneRow m f' y) :
    a true true ≤ (f && f').toNat ∧ ∀ x y, a x y = oneVal m f f' (a true true) x y := by
  have a1 := h1 true
  have a2 := h1 false
  have a3 := h2 true
  have a4 := h2 false
  simp only [Fintype.sum_bool, oneRow] at a1 a2 a3 a4
  cases f <;> cases f' <;> simp at a1 a2 a3 a4 <;>
    refine ⟨by simp; omega, fun x y => ?_⟩ <;> cases x <;> cases y <;> simp [oneVal] <;> omega

/-- The block ratio of the block `1^{k−1}` is the two-point law `qOne`. -/
theorem one_ratio {m j : ℕ} (hm : 1 ≤ m) {f f' : Bool} (hj : j ≤ (f && f').toNat) :
    (∏ e, ((oneRow m f e).factorial : ℝ)) * (∏ e, ((oneRow m f' e).factorial : ℝ)) /
        (((2 * m + 1).factorial : ℝ) * ∏ e, ∏ e', ((oneVal m f f' j e e').factorial : ℝ)) =
      qOne m f f' j := by
  have F1 : ((2 * m).factorial : ℝ) = 2 * m * ((2 * m - 1).factorial : ℝ) := by
    conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega]
    rw [Nat.factorial_succ]
    push_cast [Nat.cast_sub (show 1 ≤ 2 * m by omega)]
    ring
  have F2 : ((2 * m + 1).factorial : ℝ) = (2 * m + 1) * ((2 * m).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have P1 : (0 : ℝ) < ((2 * m - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have r1 : ∀ b : Bool, oneRow m b true = b.toNat := fun b => by cases b <;> rfl
  have r2 : ∀ b : Bool, oneRow m b false = 2 * m + (!b).toNat := fun b => by
    cases b <;> simp [oneRow, add_comm]
  simp only [Fintype.prod_bool, r1, r2]
  cases f <;> cases f' <;> simp only [Bool.toNat_true, Bool.toNat_false, Bool.and_self,
    Bool.and_false, Bool.false_and, nonpos_iff_eq_zero, Bool.not_true, Bool.not_false,
    add_zero] at hj ⊢
  · subst hj
    have w : oneVal m false false 0 false false = 2 * m + 1 := by simp [oneVal]
    rw [w]
    simp only [oneVal, qOne]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, Bool.false_eq_true, false_and,
      ↓reduceIte, Bool.toNat_false]
    rw [F2]
    field_simp
  · subst hj
    have w : oneVal m false true 0 false false = 2 * m := by simp [oneVal]
    rw [w]
    simp only [oneVal, qOne]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, Bool.false_eq_true, false_and,
      ↓reduceIte, Bool.toNat_false, Bool.toNat_true, Nat.sub_zero, Nat.factorial_one]
    rw [F2]
    field_simp
  · subst hj
    have w : oneVal m true false 0 false false = 2 * m := by simp [oneVal]
    rw [w]
    simp only [oneVal, qOne]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, Bool.false_eq_true, and_false,
      ↓reduceIte, Bool.toNat_false, Bool.toNat_true, Nat.sub_zero, Nat.factorial_one]
    rw [F2]
    field_simp
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · have w : oneVal m true true 0 false false = 2 * m - 1 := by simp [oneVal]
      rw [w]
      simp only [oneVal, qOne]
      simp only [Nat.factorial_zero, Nat.cast_one, and_self,
        ↓reduceIte, Bool.toNat_true, Nat.sub_zero, Nat.factorial_one]
      rw [F2, F1]
      field_simp
    · have w : oneVal m true true 1 false false = 2 * m := by simp [oneVal]
      rw [w]
      simp only [oneVal, qOne]
      simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, and_self,
        ↓reduceIte, Bool.toNat_true, Nat.factorial_one, one_ne_zero]
      rw [F2]
      field_simp
end St

end CommunicationComplexity.NOF.DisjRand
