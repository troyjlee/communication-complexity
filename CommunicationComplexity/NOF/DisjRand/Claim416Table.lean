import CommunicationComplexity.NOF.DisjRand.Claim416Split

/-!
# [She13] Claim 4.16, Step II: the table of p. 54 and the block lemma

Stage 9b of `NOF_DISJ_RAND_PLAN.md` (§2.2 item 4, §4 Stage 9). Source: [She13] A. Sherstov,
*Communication lower bounds using directional derivatives*, STOC 2013 (ECCC TR13-005), proof of
Claim 4.16, Step II (pp. 53–54, the table and the DISJ identity) and Step III ((4.45)–(4.59)).

## The table

For `a = (t, z)` in `Y` and bits `b' : AIdx Z' → Bool`, write `M_{zc} = T_{k−1}` or `F_{k−1}`
according to the bit `b'(t, zc)` (`C416.mH`). [She13]'s `(M_1, M_2)` of Definition 4.6 is
`(M_{z1}, M_{z0})` for even `|z|` and `(M_{z0}, M_{z1})` for odd `|z|`. Every block of the matrices
of `ν^{PARITY(z)}_{k,P}` is then a "description" (`C416.BD`: nothing, one `M_{zc}` or `M̄_{zc}`, or
`M_{z0} + M_{z1}` or its bar; value `C416.bdVal`) plus a fixed `P` block (`P_1, …, P_8` are
`P 0, …, P 7`):

| block | `A` | `B`, `z` even | `B`, `z` odd |
| --- | --- | --- | --- |
| `10` | `M_1 + P_1` | `M_{z1} + P_5` | `M̄_{z1} + P_5` |
| `01` | `M_2 + P_2` | `M_{z0} + P_6` | `M̄_{z0} + P_6` |
| `00` | `M̄_1 + M̄_2 + P_3` | `M̄_{z0} + M̄_{z1} + P_7` | `P_7` |
| `11` | `P_4` | `P_8` | `M_{z0} + M_{z1} + P_8` |

(`C416.blk_nuHistA_Y`, `C416.blk_nuHistB_Y`, with the descriptions `C416.descA`, `C416.descB`).
The **DISJ identity** (`C416.disjSign_view₁_of_hist`, `C416.disjSign_view₂_of_hist`): on the
support, `DISJ[A; a] = DISJ(M_1)` and `DISJ[A; a'] = DISJ(M_2)`, because `P_1, P_2, P_4` have no
all-ones column.

## The block lemma ([She13] Step III, (4.45)–(4.59))

`C416.cfgH` are the histograms of the encoded list of a *configuration*: pairs drawn from
`ν^{PARITY(z)}_{k,P_a}` at the vertices of `Y` (given the bits `b'`) and fixed pairs `x₀ a`
elsewhere. **`C416.exists_blockSrc`**: every block `f = (e, ε, ε')` of every entry is
`src f + fix f` for all `b'`, where the *source* is nothing or one entry of the encoding over
`Z'` (`P1.encHist (k − 1) m' Z' b'`), optionally barred (`C416.srcH`), and `fix f` is a fixed
histogram. The fixed parts are nonnegative because of Proposition 4.7 (`P1.inG_iff`) for the
`ν`'s and goodness of the fixed pairs at the neighbours of `Y` (a vertex of `Y` has no bad
neighbour); the identities hold in `ℕ`-valued histograms, with every subtraction justified by an
inequality. The sources used: `A'_w = M_w + 2m' H'` (`C416.exists_src_one`, one `M`, using
`2m' H ≥ 2m' H'` and `2m' H ≥ 2m' H̄'`, [She13] (4.56)), the pair `[z0 z1]` (two `M`'s of one
vertex), and the pairs `[zc z'c]`, `[z̄c z'c]` for two neighbours in `Y` (`C416.exists_src_pair`;
neighbours have opposite parity, so the descriptions are compatible, `C416.compat_descB`).

Helpers live in `CommunicationComplexity.NOF.DisjRand.C416`.
-/

namespace CommunicationComplexity.NOF.DisjRand.C416

open Finset P1

/-! ### The optional bar -/

section OptBar

variable {j : ℕ}

/-- `h` or its bar `h̄`. -/
def optBar : Bool → (Col j → ℕ) → Col j → ℕ
  | false, h => h
  | true, h => barH h

@[simp] theorem optBar_false (h : Col j → ℕ) : optBar false h = h :=
  rfl

@[simp] theorem optBar_true (h : Col j → ℕ) : optBar true h = barH h :=
  rfl

theorem optBar_add (br : Bool) (h₁ h₂ : Col j → ℕ) :
    optBar br (h₁ + h₂) = optBar br h₁ + optBar br h₂ := by
  cases br <;> rfl

theorem optBar_smul (br : Bool) (c : ℕ) (h : Col j → ℕ) : optBar br (c • h) = c • optBar br h := by
  cases br <;> rfl

theorem optBar_smul_hcube (br : Bool) (c : ℕ) : optBar br (c • hcube j) = c • hcube j := by
  cases br <;> rfl

theorem optBar_zero (br : Bool) : optBar br (0 : Col j → ℕ) = 0 := by
  cases br <;> rfl

theorem barH_optBar (br : Bool) (h : Col j → ℕ) : barH (optBar br h) = optBar (!br) h := by
  cases br <;> simp

theorem optBar_mono (br : Bool) {h h' : Col j → ℕ} (hh : h ≤ h') : optBar br h ≤ optBar br h' := by
  cases br
  · exact hh
  · exact fun v => hh (colBar v)

theorem optBar_hcube'_le (br : Bool) : optBar br (hcube' j) ≤ hcube j := by
  intro v
  cases br <;> simp only [optBar, barH, hcube', hcube] <;> split_ifs <;> simp

/-- The lower bound `2m' • H` dominates `2m' • H'` and `2m' • H̄'`. -/
theorem smul_optBar_hcube'_le (br : Bool) (c : ℕ) {Q : Col j → ℕ} (hQ : c • hcube j ≤ Q) :
    c • optBar br (hcube' j) ≤ Q := fun v =>
  (Nat.mul_le_mul_left c (optBar_hcube'_le br v)).trans (hQ v)

theorem optBar_smul_hcube_le (br : Bool) (c : ℕ) {Q : Col j → ℕ} (hQ : c • hcube j ≤ Q) :
    c • hcube j ≤ optBar br Q := by
  rw [← optBar_smul_hcube br]
  exact optBar_mono br hQ

end OptBar

/-! ### Block descriptions -/

/-- The random part of a block of a `ν` sample at a vertex of `Y`: nothing, one `M_c` (barred if
`br`), or `M_0 + M_1` (barred if `br`). -/
inductive BD
  | none
  | one (c br : Bool)
  | two (br : Bool)
  deriving DecidableEq

/-- The description of the bar of a block. -/
def BD.bar : BD → BD
  | .none => .none
  | .one c br => .one c (!br)
  | .two br => .two (!br)

/-- The description of the optionally barred block. -/
def BD.optBar : Bool → BD → BD
  | false, D => D
  | true, D => D.bar

/-- Two descriptions that can be fed by one source entry of the encoding over `Z'`. -/
def compat : BD → BD → Bool
  | .one c _, .one c' _ => c == c'
  | .two _, .none => true
  | .none, .two _ => true
  | .none, .none => true
  | _, _ => false

/-- The descriptions of the blocks `10, 01, 00, 11` of the `A` matrix of `ν^{par}_{k,P}`, with
`(M_1, M_2) = (M_{!par}, M_{par})`. -/
def descA (par : Bool) : Bool → Bool → BD
  | true, false => .one (!par) false
  | false, true => .one par false
  | false, false => .two true
  | true, true => .none

/-- The descriptions of the blocks of the `B` matrix of `ν^{par}_{k,P}`. -/
def descB (par : Bool) : Bool → Bool → BD
  | true, false => .one true par
  | false, true => .one false par
  | false, false => if par then .none else .two true
  | true, true => if par then .two false else .none

/-- The index of the fixed `P` block of the `A` matrix (`P_1, …, P_4` are `P 0, …, P 3`). -/
def jA : Bool → Bool → Fin 8
  | true, false => 0
  | false, true => 1
  | false, false => 2
  | true, true => 3

/-- The index of the fixed `P` block of the `B` matrix (`P_5, …, P_8` are `P 4, …, P 7`). -/
def jB : Bool → Bool → Fin 8
  | true, false => 4
  | false, true => 5
  | false, false => 6
  | true, true => 7

theorem four_le_jB (ε ε' : Bool) : 4 ≤ (jB ε ε').val := by
  cases ε <;> cases ε' <;> decide

/-- Neighbours have opposite parity, so the `B` descriptions of two neighbouring vertices of `Y`
(the first one optionally barred) are compatible. -/
theorem compat_descB (par br ε ε' : Bool) :
    compat ((descB par ε ε').optBar br) (descB (!par) ε ε') = true := by
  cases par <;> cases br <;> cases ε <;> cases ε' <;> rfl

theorem descA_one {par ε ε' c br : Bool} (h : descA par ε ε' = .one c br) :
    br = false ∧ (jA ε ε' = 0 ∨ jA ε ε' = 1) := by
  cases par <;> cases ε <;> cases ε' <;> simp_all [descA, jA]

theorem descA_two {par ε ε' br : Bool} (h : descA par ε ε' = .two br) : jA ε ε' = 2 := by
  cases par <;> cases ε <;> cases ε' <;> simp_all [descA, jA]

/-! ### Values of the descriptions -/

variable {k d n : ℕ} {Z : Fin n → Finset (Fin d → Bool)} {ι : AIdx Z → Fin 3}

/-- `M_{zc}` for `a = (t, z)` in `Y`: `T_{k−1}` or `F_{k−1}` according to the bit `b'(t, zc)`. -/
def mH (k : ℕ) (b' : AIdx (Zp ι) → Bool) (a : YSub ι) (c : Bool) : Col (k - 1) → ℕ :=
  tfHist (k - 1) (b' (wc a c))

theorem mH_def (k : ℕ) (b' : AIdx (Zp ι) → Bool) (a : YSub ι) (c : Bool) :
    mH k b' a c = tfHist (k - 1) (b' (wc a c)) :=
  rfl

/-- The value of a description at `a ∈ Y` given the bits `b'`. -/
def bdVal (k : ℕ) (b' : AIdx (Zp ι) → Bool) (a : YSub ι) : BD → Col (k - 1) → ℕ
  | .none => 0
  | .one c br => optBar br (mH k b' a c)
  | .two br => optBar br (mH k b' a false + mH k b' a true)

theorem bdVal_optBar (b' : AIdx (Zp ι) → Bool) (a : YSub ι) (br : Bool) (D : BD) :
    bdVal k b' a (D.optBar br) = optBar br (bdVal k b' a D) := by
  cases br
  · rfl
  · cases D <;> simp only [BD.optBar, BD.bar, bdVal, optBar_true, barH_optBar]
    rfl

theorem blk_nuHistA (hk : 1 ≤ k) (P : Fin 8 → Col (k - 1) → ℕ) (b₁ b₂ ε ε' : Bool) :
    blk (nuHistA k P b₁ b₂) ε ε' = fun z => nuValA k P b₁ b₂ z ε ε' := by
  funext z
  simp only [blk, nuHistA, topC_colOf, rowA_colOf, rowB_colOf hk]

theorem blk_nuHistB (hk : 1 ≤ k) (i : Bool) (P : Fin 8 → Col (k - 1) → ℕ) (b₁ b₂ ε ε' : Bool) :
    blk (nuHistB i k P b₁ b₂) ε ε' = fun z => nuValB k P b₁ b₂ z i ε ε' := by
  funext z
  simp only [blk, nuHistB, topC_colOf, rowA_colOf, rowB_colOf hk]

/-- **The `A` column of the table** ([She13] p. 54). -/
theorem blk_nuHistA_Y (hk : 1 ≤ k) (P : Fin 8 → Col (k - 1) → ℕ) (b' : AIdx (Zp ι) → Bool)
    (a : YSub ι) (ε ε' : Bool) :
    blk (nuHistA k P (b' (wc a (!parity a.1.2.1))) (b' (wc a (parity a.1.2.1)))) ε ε' =
      bdVal k b' a (descA (parity a.1.2.1) ε ε') + P (jA ε ε') := by
  rw [blk_nuHistA hk]
  funext z
  cases parity a.1.2.1 <;> cases ε <;> cases ε' <;>
    simp only [nuValA, descA, bdVal, jA, mH, optBar_false, optBar_true, barH_add, Pi.add_apply,
      Pi.zero_apply, Bool.not_false, Bool.not_true, zero_add]
  all_goals ring

/-- **The `B` columns of the table** ([She13] p. 54): `ν⁰` for even `|z|`, `ν¹` for odd `|z|`. -/
theorem blk_nuHistB_Y (hk : 1 ≤ k) (P : Fin 8 → Col (k - 1) → ℕ) (b' : AIdx (Zp ι) → Bool)
    (a : YSub ι) (ε ε' : Bool) :
    blk (nuHistB (parity a.1.2.1) k P (b' (wc a (!parity a.1.2.1)))
      (b' (wc a (parity a.1.2.1)))) ε ε' =
      bdVal k b' a (descB (parity a.1.2.1) ε ε') + P (jB ε ε') := by
  rw [blk_nuHistB hk]
  funext z
  cases parity a.1.2.1 <;> cases ε <;> cases ε' <;>
    simp only [nuValB, descB, bdVal, jB, mH, optBar_false, optBar_true, barH_add, Pi.add_apply,
      Pi.zero_apply, Bool.not_false, Bool.not_true, zero_add, ite_true, ite_false,
      Bool.false_eq_true]
  all_goals ring

/-! ### The DISJ identity -/

/-- `DISJ[A; a]` from the histogram of `[A; a; a']`: an all-ones column in rows `0, …, k − 1`. -/
theorem disjSign_view₁ (hk : 1 ≤ k) {N : ℕ} (X : Fin (k + 1) → Fin N → Bool) :
    disjSign (view₁ X) = if 0 < hist X (colOf (allOnes (k - 1)) true false) +
      hist X (colOf (allOnes (k - 1)) true true) then 1 else -1 := by
  unfold disjSign
  congr 1
  apply propext
  constructor
  · rintro ⟨u, hu⟩
    have hv : (fun p => X p u) = colOf (allOnes (k - 1)) true (X (Fin.last k) u) := by
      funext p
      simp only [colOf, allOnes]
      split_ifs with h1 h2
      · exact hu ⟨p.val, by omega⟩
      · exact hu ⟨p.val, by omega⟩
      · congr 1; ext; simp only [Fin.val_last]; omega
    have hpos : 0 < hist X (colOf (allOnes (k - 1)) true (X (Fin.last k) u)) :=
      Finset.card_pos.mpr ⟨u, by simp only [mem_filter, mem_univ, true_and]; exact hv⟩
    cases h : X (Fin.last k) u <;> rw [h] at hpos <;> omega
  · intro hpos
    have : ∃ e', 0 < hist X (colOf (allOnes (k - 1)) true e') := by
      by_contra hc
      push Not at hc
      have h1 := hc false
      have h2 := hc true
      omega
    obtain ⟨e', he'⟩ := this
    obtain ⟨u, hu⟩ := Finset.card_pos.mp he'
    simp only [mem_filter, mem_univ, true_and] at hu
    refine ⟨u, fun p => ?_⟩
    have := congrFun hu p.castSucc
    simp only [view₁]
    rw [this]
    simp only [colOf, allOnes, Fin.val_castSucc]
    split_ifs with h1 h2 <;> first | rfl | omega

/-- `DISJ[A; a']` from the histogram of `[A; a; a']`: an all-ones column in rows `0, …, k − 2`
and `k`. -/
theorem disjSign_view₂ (hk : 1 ≤ k) {N : ℕ} (X : Fin (k + 1) → Fin N → Bool) :
    disjSign (view₂ X) = if 0 < hist X (colOf (allOnes (k - 1)) false true) +
      hist X (colOf (allOnes (k - 1)) true true) then 1 else -1 := by
  unfold disjSign
  congr 1
  apply propext
  constructor
  · rintro ⟨u, hu⟩
    have hv : (fun p => X p u) = colOf (allOnes (k - 1)) (X ⟨k - 1, by omega⟩ u) true := by
      funext p
      simp only [colOf, allOnes]
      split_ifs with h1 h2
      · have := hu ⟨p.val, by omega⟩
        simp only [view₂] at this
        rw [ite_eq_right (by omega)] at this
        exact this
      · congr 1; ext; simp only; omega
      · have := hu ⟨k - 1, by omega⟩
        simp only [view₂] at this
        rw [ite_eq_left (Nat.sub_add_cancel (by omega : 1 ≤ k))] at this
        rw [show p = Fin.last k from Fin.ext (by simp only [Fin.val_last]; omega)]
        exact this
    have hpos : 0 < hist X (colOf (allOnes (k - 1)) (X ⟨k - 1, by omega⟩ u) true) :=
      Finset.card_pos.mpr ⟨u, by simp only [mem_filter, mem_univ, true_and]; exact hv⟩
    cases h : X ⟨k - 1, by omega⟩ u <;> rw [h] at hpos <;> omega
  · intro hpos
    have : ∃ e, 0 < hist X (colOf (allOnes (k - 1)) e true) := by
      by_contra hc
      push Not at hc
      have h1 := hc false
      have h2 := hc true
      omega
    obtain ⟨e, he⟩ := this
    obtain ⟨u, hu⟩ := Finset.card_pos.mp he
    simp only [mem_filter, mem_univ, true_and] at hu
    refine ⟨u, fun p => ?_⟩
    simp only [view₂]
    split_ifs with hp
    · rw [congrFun hu (Fin.last k)]
      simp only [colOf, allOnes, Fin.val_last]
      split_ifs <;> first | rfl | omega
    · rw [congrFun hu p.castSucc]
      simp only [colOf, allOnes, Fin.val_castSucc]
      split_ifs <;> first | rfl | omega

/-- **The DISJ identity** for `[A; a]` ([She13] p. 54): on the support of the `A` matrix of
`ν_{k,P}` given `(M_1, M_2)`, `DISJ[A; a] = DISJ(M_1)` when `P_1, P_4` have no all-ones
column. -/
theorem disjSign_view₁_of_hist (hk : 1 ≤ k) {N : ℕ} {X : Fin (k + 1) → Fin N → Bool}
    {P : Fin 8 → Col (k - 1) → ℕ} {b₁ b₂ : Bool} (hX : hist X = nuHistA k P b₁ b₂)
    (h0 : P 0 (allOnes (k - 1)) = 0) (h3 : P 3 (allOnes (k - 1)) = 0) :
    disjSign (view₁ X) = bitSign b₁ := by
  rw [disjSign_view₁ hk, hX]
  simp only [nuHistA, topC_colOf, rowA_colOf, rowB_colOf hk, nuValA, h0, h3, tfHist_allOnes,
    add_zero, bitSign]
  cases b₁ <;> simp

/-- **The DISJ identity** for `[A; a']`: `DISJ[A; a'] = DISJ(M_2)` when `P_2, P_4` have no
all-ones column. -/
theorem disjSign_view₂_of_hist (hk : 1 ≤ k) {N : ℕ} {X : Fin (k + 1) → Fin N → Bool}
    {P : Fin 8 → Col (k - 1) → ℕ} {b₁ b₂ : Bool} (hX : hist X = nuHistA k P b₁ b₂)
    (h1 : P 1 (allOnes (k - 1)) = 0) (h3 : P 3 (allOnes (k - 1)) = 0) :
    disjSign (view₂ X) = bitSign b₂ := by
  rw [disjSign_view₂ hk, hX]
  simp only [nuHistA, topC_colOf, rowA_colOf, rowB_colOf hk, nuValA, h1, h3, tfHist_allOnes,
    add_zero, bitSign]
  cases b₂ <;> simp

theorem abs_disjSign {r N : ℕ} (y : Fin r → Fin N → Bool) : |disjSign y| = 1 := by
  unfold disjSign
  split_ifs <;> norm_num

/-! ### Sources: entries of the encoding over `Z'` -/

/-- **A source**: nothing (`none`), or an entry `e'` of the encoding over `Z'`, barred if
`br` (`some (e', br)`), as a histogram given the bits `b'` of `Z'`. -/
def srcH (k m' : ℕ) (ι : AIdx Z → Fin 3) (o : Option (EIdx (Zp ι) × Bool))
    (b' : AIdx (Zp ι) → Bool) : Col (k - 1) → ℕ :=
  match o with
  | none => 0
  | some p => optBar p.2 (encHist (k - 1) m' (Zp ι) b' p.1)

theorem srcH_none (k m' : ℕ) (ι : AIdx Z → Fin 3) (b' : AIdx (Zp ι) → Bool) :
    srcH k m' ι none b' = 0 :=
  rfl

theorem srcH_some (k m' : ℕ) (ι : AIdx Z → Fin 3) (p : EIdx (Zp ι) × Bool)
    (b' : AIdx (Zp ι) → Bool) :
    srcH k m' ι (some p) b' = optBar p.2 (encHist (k - 1) m' (Zp ι) b' p.1) :=
  rfl

/-- The pair entry `[w w']` (`br = false`) or `[w̄ w']` (`br = true`) of the encoding over `Z'`,
for neighbours `w = (t, v)`, `w' = (t, v')` of `Z'_t`. -/
def pairE {t : Fin n} (v v' : {x // x ∈ Zp ι t}) (h : HAdj v.1 v'.1) (br : Bool) :
    EIdx (Zp ι) :=
  .inr (⟨t, ⟨(v, v'), h⟩⟩, br)

theorem pairE_def {t : Fin n} (v v' : {x // x ∈ Zp ι t}) (h : HAdj v.1 v'.1) (br : Bool) :
    pairE v v' h br = .inr (⟨t, ⟨(v, v'), h⟩⟩, br) :=
  rfl

/-- **Sources for one vertex of `Y`** ([She13] (4.45)–(4.48), (4.53)–(4.59)): one `M_c` (barred
or not) comes from `A'_{zc} = M_{zc} + 2m' H'`, optionally barred, when the fixed part dominates
`2m' H'` (resp. `2m' H̄'`); `M_0 + M_1` comes from the pair `[z0 z1]`, optionally barred, when
the fixed part dominates `2m' H`. -/
theorem exists_src_one (m' : ℕ) (a : YSub ι) (D : BD) (Q : Col (k - 1) → ℕ)
    (h1 : ∀ c br, D = .one c br → (2 * m') • optBar br (hcube' (k - 1)) ≤ Q)
    (h2 : ∀ br, D = .two br → (2 * m') • hcube (k - 1) ≤ Q) :
    ∃ (o : Option (EIdx (Zp ι) × Bool)) (F : Col (k - 1) → ℕ),
      ∀ b', bdVal k b' a D + Q = srcH k m' ι o b' + F := by
  cases D with
  | none => exact ⟨none, Q, fun b' => rfl⟩
  | one c br =>
    refine ⟨some (.inl (wc a c), br), Q - (2 * m') • optBar br (hcube' (k - 1)), fun b' => ?_⟩
    funext v
    have hv := h1 c br rfl v
    simp only [bdVal, srcH, mH, encHist, encH, gammaHist_eq, optBar_add, optBar_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hv ⊢
    omega
  | two br =>
    refine ⟨some (pairE (zc a false) (zc a true) (hAdj_cons_flip a.1.2.1 false) false, br),
      Q - (2 * m') • hcube (k - 1), fun b' => ?_⟩
    funext v
    have hv := h2 br rfl v
    simp only [bdVal, srcH, mH, pairE, encHist, encH, bHist, optBar_add, optBar_smul_hcube,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcube] at hv ⊢
    have hw0 : (⟨a.1.1, zc a false⟩ : AIdx (Zp ι)) = wc a false := rfl
    have hw1 : (⟨a.1.1, zc a true⟩ : AIdx (Zp ι)) = wc a true := rfl
    simp only [BIdx.fst, BIdx.snd, hw0, hw1]
    omega

/-- The neighbours `zc ~ z'c` of `Z'` for a pair `q = (z, z')` of neighbours in `Y`. -/
theorem hAdj_zc (q : BIdx Z) (h1 : IsY ι q.fst) (h2 : IsY ι q.snd) (c : Bool) :
    HAdj (zc ⟨q.fst, h1⟩ c).1 (zc ⟨q.snd, h2⟩ c).1 :=
  (hAdj_cons_same c).mpr q.2.2

/-- **Sources for two neighbours in `Y`** ([She13] (4.50)–(4.52)): `M_{zc} + M_{z'c}` comes from
`[zc z'c]`, `M̄_{zc} + M̄_{z'c}` from its bar, `M̄_{zc} + M_{z'c}` from `[z̄c z'c]` and
`M_{zc} + M̄_{z'c}` from `[z̄'c zc]`; `M_0 + M_1` of one end comes from its `[z0 z1]`. -/
theorem exists_src_pair (m' : ℕ) (q : BIdx Z) (h1 : IsY ι q.fst) (h2 : IsY ι q.snd) (D D' : BD)
    (hc : compat D D' = true) (Q : Col (k - 1) → ℕ) (hQ : (2 * m') • hcube (k - 1) ≤ Q) :
    ∃ (o : Option (EIdx (Zp ι) × Bool)) (F : Col (k - 1) → ℕ),
      ∀ b', bdVal k b' ⟨q.fst, h1⟩ D + bdVal k b' ⟨q.snd, h2⟩ D' + Q = srcH k m' ι o b' + F := by
  have hpair : ∀ (o : Option (EIdx (Zp ι) × Bool)) (F : Col (k - 1) → ℕ),
      (∀ b', bdVal k b' ⟨q.fst, h1⟩ D + bdVal k b' ⟨q.snd, h2⟩ D' + Q =
        srcH k m' ι o b' + F) →
      ∃ (o : Option (EIdx (Zp ι) × Bool)) (F : Col (k - 1) → ℕ),
        ∀ b', bdVal k b' ⟨q.fst, h1⟩ D + bdVal k b' ⟨q.snd, h2⟩ D' + Q =
          srcH k m' ι o b' + F := fun o F h => ⟨o, F, h⟩
  cases D with
  | none =>
    cases D' with
    | none => exact ⟨none, Q, fun b' => rfl⟩
    | one c br => simp [compat] at hc
    | two br =>
      obtain ⟨o, F, h⟩ := exists_src_one (k := k) m' ⟨q.snd, h2⟩ (.two br) Q
        (fun _ _ h => by simp at h) (fun _ _ => hQ)
      exact ⟨o, F, fun b' => by rw [← h b']; simp only [bdVal, zero_add]⟩
  | two br =>
    cases D' with
    | none =>
      obtain ⟨o, F, h⟩ := exists_src_one (k := k) m' ⟨q.fst, h1⟩ (.two br) Q
        (fun _ _ h => by simp at h) (fun _ _ => hQ)
      exact ⟨o, F, fun b' => by rw [← h b']; simp only [bdVal, add_zero]⟩
    | one c br' => simp [compat] at hc
    | two br' => simp [compat] at hc
  | one c br =>
    cases D' with
    | none => simp [compat] at hc
    | two br' => simp [compat] at hc
    | one c' br' =>
      obtain rfl : c = c' := by simpa [compat] using hc
      have hQv : ∀ v, 2 * m' ≤ Q v := fun v => by simpa [hcube] using hQ v
      cases br <;> cases br'
      · refine hpair (some (pairE (zc ⟨q.fst, h1⟩ c) (zc ⟨q.snd, h2⟩ c) (hAdj_zc q h1 h2 c) false,
          false)) (Q - (2 * m') • hcube (k - 1)) fun b' => ?_
        funext v
        have := hQv v
        simp only [bdVal, srcH, mH, pairE, encHist, encH, bHist, BIdx.fst, BIdx.snd, wc,
          optBar_false, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcube]
        omega
      · refine hpair (some (pairE (zc ⟨q.snd, h2⟩ c) (zc ⟨q.fst, h1⟩ c)
          (hAdj_symm (hAdj_zc q h1 h2 c)) true, false)) (Q - (2 * m') • hcube (k - 1))
          fun b' => ?_
        funext v
        have := hQv v
        simp only [bdVal, srcH, mH, pairE, encHist, encH, bHist, BIdx.fst, BIdx.snd, wc,
          optBar_false, optBar_true, barH_add, barH_smul_hcube, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, hcube]
        omega
      · refine hpair (some (pairE (zc ⟨q.fst, h1⟩ c) (zc ⟨q.snd, h2⟩ c) (hAdj_zc q h1 h2 c) true,
          false)) (Q - (2 * m') • hcube (k - 1)) fun b' => ?_
        funext v
        have := hQv v
        simp only [bdVal, srcH, mH, pairE, encHist, encH, bHist, BIdx.fst, BIdx.snd, wc,
          optBar_false, optBar_true, barH_add, barH_smul_hcube, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, hcube]
        omega
      · refine hpair (some (pairE (zc ⟨q.fst, h1⟩ c) (zc ⟨q.snd, h2⟩ c) (hAdj_zc q h1 h2 c) false,
          true)) (Q - (2 * m') • hcube (k - 1)) fun b' => ?_
        funext v
        have := hQv v
        simp only [bdVal, srcH, mH, pairE, encHist, encH, bHist, BIdx.fst, BIdx.snd, wc,
          optBar_true, barH_add, barH_smul_hcube, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, hcube]
        omega

/-! ### The configuration and the block lemma -/

theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

variable {m : ℕ}

/-- The `A` histograms of a **configuration**: at `a ∈ Y`, the `A` matrix of `ν^{PARITY(z)}_{k,P_a}`
given `(M_1, M_2)` read off the bits `b'` of `Z'`; elsewhere the fixed pair `x₀ a`. -/
def cfgA (k : ℕ) (ι : AIdx Z → Fin 3) (P : AIdx Z → Fin 8 → Col (k - 1) → ℕ)
    (x₀ : AIdx Z → LamSpace k m) (b' : AIdx (Zp ι) → Bool) (a : AIdx Z) : Col (k + 1) → ℕ :=
  if h : IsY ι a then
    nuHistA k (P a) (b' (wc ⟨a, h⟩ (!parity a.2.1))) (b' (wc ⟨a, h⟩ (parity a.2.1)))
  else hist (x₀ a).1

theorem cfgA_def (k : ℕ) (ι : AIdx Z → Fin 3) (P : AIdx Z → Fin 8 → Col (k - 1) → ℕ)
    (x₀ : AIdx Z → LamSpace k m) (b' : AIdx (Zp ι) → Bool) (a : AIdx Z) :
    cfgA k ι P x₀ b' a = if h : IsY ι a then
      nuHistA k (P a) (b' (wc ⟨a, h⟩ (!parity a.2.1))) (b' (wc ⟨a, h⟩ (parity a.2.1)))
    else hist (x₀ a).1 :=
  rfl

/-- The `B` histograms of a configuration. -/
def cfgB (k : ℕ) (ι : AIdx Z → Fin 3) (P : AIdx Z → Fin 8 → Col (k - 1) → ℕ)
    (x₀ : AIdx Z → LamSpace k m) (b' : AIdx (Zp ι) → Bool) (a : AIdx Z) : Col (k + 1) → ℕ :=
  if h : IsY ι a then
    nuHistB (parity a.2.1) k (P a) (b' (wc ⟨a, h⟩ (!parity a.2.1)))
      (b' (wc ⟨a, h⟩ (parity a.2.1)))
  else hist (x₀ a).2

theorem cfgB_def (k : ℕ) (ι : AIdx Z → Fin 3) (P : AIdx Z → Fin 8 → Col (k - 1) → ℕ)
    (x₀ : AIdx Z → LamSpace k m) (b' : AIdx (Zp ι) → Bool) (a : AIdx Z) :
    cfgB k ι P x₀ b' a = if h : IsY ι a then
      nuHistB (parity a.2.1) k (P a) (b' (wc ⟨a, h⟩ (!parity a.2.1)))
        (b' (wc ⟨a, h⟩ (parity a.2.1)))
    else hist (x₀ a).2 :=
  rfl

/-- The histograms of the encoded list of a configuration, given the bits `b'` of `Z'`. -/
def cfgH (k : ℕ) (ι : AIdx Z → Fin 3) (P : AIdx Z → Fin 8 → Col (k - 1) → ℕ)
    (x₀ : AIdx Z → LamSpace k m) (b' : AIdx (Zp ι) → Bool) : EIdx Z → Col (k + 1) → ℕ :=
  encH Z (cfgA k ι P x₀ b') (cfgB k ι P x₀ b')

theorem cfgH_def (k : ℕ) (ι : AIdx Z → Fin 3) (P : AIdx Z → Fin 8 → Col (k - 1) → ℕ)
    (x₀ : AIdx Z → LamSpace k m) (b' : AIdx (Zp ι) → Bool) :
    cfgH k ι P x₀ b' = encH Z (cfgA k ι P x₀ b') (cfgB k ι P x₀ b') :=
  rfl

variable {P : AIdx Z → Fin 8 → Col (k - 1) → ℕ} {x₀ : AIdx Z → LamSpace k m}

theorem blk_cfgA_Y (hk : 1 ≤ k) (b' : AIdx (Zp ι) → Bool) {a : AIdx Z} (h : IsY ι a)
    (ε ε' : Bool) :
    blk (cfgA k ι P x₀ b' a) ε ε' =
      bdVal k b' ⟨a, h⟩ (descA (parity a.2.1) ε ε') + P a (jA ε ε') := by
  rw [cfgA, dite_eq_left h]
  exact blk_nuHistA_Y hk (P a) b' ⟨a, h⟩ ε ε'

theorem blk_cfgA_not (b' : AIdx (Zp ι) → Bool) {a : AIdx Z} (h : ¬IsY ι a) (ε ε' : Bool) :
    blk (cfgA k ι P x₀ b' a) ε ε' = blk (hist (x₀ a).1) ε ε' := by
  rw [cfgA, dite_eq_right h]

theorem blk_cfgB_Y (hk : 1 ≤ k) (b' : AIdx (Zp ι) → Bool) {a : AIdx Z} (h : IsY ι a)
    (ε ε' : Bool) :
    blk (cfgB k ι P x₀ b' a) ε ε' =
      bdVal k b' ⟨a, h⟩ (descB (parity a.2.1) ε ε') + P a (jB ε ε') := by
  rw [cfgB, dite_eq_left h]
  exact blk_nuHistB_Y hk (P a) b' ⟨a, h⟩ ε ε'

theorem blk_cfgB_not (b' : AIdx (Zp ι) → Bool) {a : AIdx Z} (h : ¬IsY ι a) (ε ε' : Bool) :
    blk (cfgB k ι P x₀ b' a) ε ε' = blk (hist (x₀ a).2) ε ε' := by
  rw [cfgB, dite_eq_right h]

/-- The blocks of the pair entries `[B_z B_{z'}]` and `[B̄_z B_{z'}]` (`k ≥ 2`, so the bar is on a
top row). -/
theorem blk_cfgH_inr (hk : 2 ≤ k) (b' : AIdx (Zp ι) → Bool) (q : BIdx Z) (br ε ε' : Bool) :
    blk (cfgH k ι P x₀ b' (.inr (q, br))) ε ε' =
      optBar br (blk (cfgB k ι P x₀ b' q.fst) ε ε') + blk (cfgB k ι P x₀ b' q.snd) ε ε' := by
  cases br
  · rfl
  · simp only [cfgH, encH, blk_add, blk_barH hk, optBar_true]

/-- A good pair has every `B` block `≥ m' • H_{k−1}`. -/
theorem smul_hcube_le_blk_of_good {α : ℝ} {x : LamSpace k m} (hx : IsGood k m α x)
    (ε ε' : Bool) : mPrime α m • hcube (k - 1) ≤ blk (hist x.2) ε ε' := fun z => by
  have := hx.2 (colOf z ε ε')
  simpa [hcube, blk] using this

/-- **The block lemma** ([She13] Steps II–III, (4.45)–(4.59)): every block `(e, ε, ε')` of every
entry of the encoded list of a configuration is, for all bits `b'` of `Z'`, a source (nothing, or
an optionally barred entry of the encoding over `Z'` with `m' = ⌈(1 − α) m / 2⌉`) plus a fixed
histogram. -/
theorem exists_blockSrc (hk : 2 ≤ k) {α : ℝ}
    (hP : ∀ a, IsY ι a → InG (parity a.2.1) k m α (P a))
    (hx : ∀ a, ¬IsY ι a → ι a ≠ 2 → IsGood k m α (x₀ a)) (f : EIdx Z × Bool × Bool) :
    ∃ (o : Option (EIdx (Zp ι) × Bool)) (F : Col (k - 1) → ℕ),
      ∀ b', blk (cfgH k ι P x₀ b' f.1) f.2.1 f.2.2 = srcH k (mPrime α m) ι o b' + F := by
  obtain ⟨e, ε, ε'⟩ := f
  have hk1 : 1 ≤ k := by omega
  set m' := mPrime α m with hm'
  have hPb : ∀ a, IsY ι a → (2 * m') • hcube' (k - 1) ≤ P a 0 ∧
      (2 * m') • hcube' (k - 1) ≤ P a 1 ∧ (2 * m') • hcube (k - 1) ≤ P a 2 ∧
      ∀ j : Fin 8, 4 ≤ j.val → m' • hcube (k - 1) ≤ P a j :=
    fun a h => ((inG_iff hk _ m α (P a)).mp (hP a h)).2
  have h2m : ∀ Q : Col (k - 1) → ℕ, (2 * m') • hcube (k - 1) ≤ Q → ∀ (D : BD) (c br : Bool),
      D = .one c br → (2 * m') • optBar br (hcube' (k - 1)) ≤ Q := fun Q hQ _ _ br _ =>
    smul_optBar_hcube'_le br _ hQ
  have hsum : ∀ Q Q' : Col (k - 1) → ℕ, m' • hcube (k - 1) ≤ Q → m' • hcube (k - 1) ≤ Q' →
      (2 * m') • hcube (k - 1) ≤ Q + Q' := fun Q Q' hQ hQ' v => by
    have h1 := hQ v
    have h2 := hQ' v
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h1 h2 ⊢
    nlinarith
  rcases e with a | ⟨q, br₀⟩
  · by_cases h : IsY ι a
    · obtain ⟨o, F, hF⟩ := exists_src_one (k := k) m' ⟨a, h⟩ (descA (parity a.2.1) ε ε')
        (P a (jA ε ε')) (fun c br hD => by
          obtain ⟨rfl, hj⟩ := descA_one hD
          rcases hj with hj | hj <;> rw [hj, optBar_false]
          · exact (hPb a h).1
          · exact (hPb a h).2.1) (fun br hD => by rw [descA_two hD]; exact (hPb a h).2.2.1)
      exact ⟨o, F, fun b' => by rw [← hF b']; exact blk_cfgA_Y hk1 b' h ε ε'⟩
    · exact ⟨none, blk (hist (x₀ a).1) ε ε', fun b' => by
        rw [srcH_none, zero_add]; exact blk_cfgA_not b' h ε ε'⟩
  · have hPj : ∀ a, IsY ι a → m' • hcube (k - 1) ≤ P a (jB ε ε') :=
      fun a h => (hPb a h).2.2.2 _ (four_le_jB ε ε')
    by_cases h1 : IsY ι q.fst <;> by_cases h2 : IsY ι q.snd
    · have hpar : parity q.snd.2.1 = !parity q.fst.2.1 :=
        bool_eq_not_of_ne (parity_ne_of_hAdj q.2.2)
      obtain ⟨o, F, hF⟩ := exists_src_pair (k := k) m' q h1 h2
        ((descB (parity q.fst.2.1) ε ε').optBar br₀) (descB (parity q.snd.2.1) ε ε')
        (by rw [hpar]; exact compat_descB _ _ _ _)
        (optBar br₀ (P q.fst (jB ε ε')) + P q.snd (jB ε ε'))
        (hsum _ _ (optBar_smul_hcube_le br₀ _ (hPj _ h1)) (hPj _ h2))
      refine ⟨o, F, fun b' => ?_⟩
      rw [← hF b', blk_cfgH_inr hk, blk_cfgB_Y hk1 b' h1, blk_cfgB_Y hk1 b' h2, optBar_add,
        bdVal_optBar]
      abel
    · have hg : IsGood k m α (x₀ q.snd) := hx q.snd h2 (h1.2 q.snd rfl q.2.2)
      obtain ⟨o, F, hF⟩ := exists_src_one (k := k) m' ⟨q.fst, h1⟩
        ((descB (parity q.fst.2.1) ε ε').optBar br₀)
        (optBar br₀ (P q.fst (jB ε ε')) + blk (hist (x₀ q.snd).2) ε ε')
        (h2m _ (hsum _ _ (optBar_smul_hcube_le br₀ _ (hPj _ h1))
          (smul_hcube_le_blk_of_good hg ε ε')) _)
        (fun _ _ => hsum _ _ (optBar_smul_hcube_le br₀ _ (hPj _ h1))
          (smul_hcube_le_blk_of_good hg ε ε'))
      refine ⟨o, F, fun b' => ?_⟩
      rw [← hF b', blk_cfgH_inr hk, blk_cfgB_Y hk1 b' h1, blk_cfgB_not b' h2, optBar_add,
        bdVal_optBar]
      abel
    · have hg : IsGood k m α (x₀ q.fst) := hx q.fst h1 (h2.2 q.fst rfl (hAdj_symm q.2.2))
      obtain ⟨o, F, hF⟩ := exists_src_one (k := k) m' ⟨q.snd, h2⟩ (descB (parity q.snd.2.1) ε ε')
        (optBar br₀ (blk (hist (x₀ q.fst).2) ε ε') + P q.snd (jB ε ε'))
        (h2m _ (hsum _ _ (optBar_smul_hcube_le br₀ _ (smul_hcube_le_blk_of_good hg ε ε'))
          (hPj _ h2)) _)
        (fun _ _ => hsum _ _ (optBar_smul_hcube_le br₀ _ (smul_hcube_le_blk_of_good hg ε ε'))
          (hPj _ h2))
      refine ⟨o, F, fun b' => ?_⟩
      rw [← hF b', blk_cfgH_inr hk, blk_cfgB_not b' h1, blk_cfgB_Y hk1 b' h2]
      abel
    · exact ⟨none, optBar br₀ (blk (hist (x₀ q.fst).2) ε ε') + blk (hist (x₀ q.snd).2) ε ε',
        fun b' => by rw [srcH_none, zero_add, blk_cfgH_inr hk, blk_cfgB_not b' h1,
          blk_cfgB_not b' h2]⟩

end CommunicationComplexity.NOF.DisjRand.C416
