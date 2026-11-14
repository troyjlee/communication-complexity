import CommunicationComplexity
import CommunicationComplexityChecks.DisjRandPartOne

/-!
# Sanity checks for [She13] Claim 4.16 (Stage 9b of `NOF_DISJ_RAND_PLAN.md`)

These examples test `NOF/DisjRand/Claim416Reduce.lean`, `Claim416Split.lean`,
`Claim416Table.lean` and `Claim416.lean`:

* **the table of Step II** ([She13] p. 54) at `k = 2` on the concrete `P₀` of Stage 5's checks
  (`ν^i_{2,P₀} ∈ 𝒢^i_{2,4,1/2}`), for both parities and all bits, against the block counts of the
  `(k+1)`-row histograms (`decide`), with one block evaluated to explicit numbers; and the general
  table lemmas `C416.blk_nuHistA_Y`, `C416.blk_nuHistB_Y` instantiated;
* **the DISJ identity** at `k = 2`: the all-ones test on the histograms of `ν_{2,P₀}` is the bit
  (`decide`), and `C416.disjSign_view₁_of_hist` on a matrix with that histogram;
* **the count (4.37)** on `Z = {0,1}^2` with one bad vertex `00`: `Y = {11}`, and
  `|Y| = 1 ≥ 4 − 0 − 3 · 1`; `|Z'| = 2 |Y| = 2`; with every vertex bad, `Y = Z' = ∅`;
* **parity and adjacency**: hypercube neighbours have opposite parity (`d = 2`, `decide`);
  `zc ~ z'c` iff `z ~ z'`, and `z0 ~ z1`, in `{0,1}^3` (`decide`);
* **`claim416` instantiated, not vacuously**: at `k = 2`, `m = 4`, `α = 1/2`, `d = 0`, one vertex
  with `ι = 0` and `λ = ν^{PARITY}_{2,P₀}` (`s = 1`), the hypotheses hold with `M = 0` (as
  `Γ(1, ·) = 0`), so the claim gives `⟨Φ, λ⟩ ≤ 0` for every admissible `χ''`, e.g. `univ`; and
  with every vertex bad, `λ = 0`, `s = 0`, `M = 1` (Stage 5's satisfiability check).
-/

namespace CommunicationComplexityChecks.DisjRandClaim416

open CommunicationComplexity CommunicationComplexity.NOF CommunicationComplexity.NOF.DisjRand
  CommunicationComplexity.NOF.DisjRand.P1 CommunicationComplexity.NOF.DisjRand.C416 Finset
  CommunicationComplexityChecks.DisjRandPartOne

/-! ### The table of Step II at `k = 2` -/

/-- [She13] p. 54, the `A` column and the `B` column for even `|z|` (`ν⁰`): with `b₀, b₁` the
bits of `M_{z0}, M_{z1}`, `(M_1, M_2) = (M_{z1}, M_{z0})`. -/
example : ∀ b₀ b₁ : Bool,
    blk (nuHistA 2 P₀ b₁ b₀) true false = tfHist 1 b₁ + P₀ 0 ∧
    blk (nuHistA 2 P₀ b₁ b₀) false true = tfHist 1 b₀ + P₀ 1 ∧
    blk (nuHistA 2 P₀ b₁ b₀) false false = barH (tfHist 1 b₀) + barH (tfHist 1 b₁) + P₀ 2 ∧
    blk (nuHistA 2 P₀ b₁ b₀) true true = P₀ 3 ∧
    blk (nuHistB false 2 P₀ b₁ b₀) true false = tfHist 1 b₁ + P₀ 4 ∧
    blk (nuHistB false 2 P₀ b₁ b₀) false true = tfHist 1 b₀ + P₀ 5 ∧
    blk (nuHistB false 2 P₀ b₁ b₀) false false =
      barH (tfHist 1 b₀) + barH (tfHist 1 b₁) + P₀ 6 ∧
    blk (nuHistB false 2 P₀ b₁ b₀) true true = P₀ 7 := by
  decide

/-- [She13] p. 54, odd `|z|` (`ν¹`): `(M_1, M_2) = (M_{z0}, M_{z1})`. -/
example : ∀ b₀ b₁ : Bool,
    blk (nuHistA 2 P₀ b₀ b₁) true false = tfHist 1 b₀ + P₀ 0 ∧
    blk (nuHistA 2 P₀ b₀ b₁) false true = tfHist 1 b₁ + P₀ 1 ∧
    blk (nuHistA 2 P₀ b₀ b₁) false false = barH (tfHist 1 b₀) + barH (tfHist 1 b₁) + P₀ 2 ∧
    blk (nuHistA 2 P₀ b₀ b₁) true true = P₀ 3 ∧
    blk (nuHistB true 2 P₀ b₀ b₁) true false = barH (tfHist 1 b₁) + P₀ 4 ∧
    blk (nuHistB true 2 P₀ b₀ b₁) false true = barH (tfHist 1 b₀) + P₀ 5 ∧
    blk (nuHistB true 2 P₀ b₀ b₁) false false = P₀ 6 ∧
    blk (nuHistB true 2 P₀ b₀ b₁) true true = tfHist 1 b₀ + tfHist 1 b₁ + P₀ 7 := by
  decide

/-- One block as explicit numbers: for odd `|z|`, `B^{11} = M_{z0} M_{z1} P_8` holds both columns
of `{0,1}^1` once (`T_1 ∪ F_1`) plus `P_8 = 4 · H_1`. -/
example : blk (nuHistB true 2 P₀ false true) true true = fun _ => 5 := by
  decide

/-- The general table lemma, instantiated at `k = 2`. -/
example {d n : ℕ} {Z : Fin n → Finset (Fin d → Bool)} {ι : AIdx Z → Fin 3}
    (b' : AIdx (Zp ι) → Bool) (a : YSub ι) (ε ε' : Bool) :
    blk (nuHistB (parity a.1.2.1) 2 P₀ (b' (wc a (!parity a.1.2.1)))
      (b' (wc a (parity a.1.2.1)))) ε ε' =
      bdVal 2 b' a (descB (parity a.1.2.1) ε ε') + P₀ (jB ε ε') :=
  blk_nuHistB_Y (k := 2) (by norm_num) P₀ b' a ε ε'

/-! ### The DISJ identity at `k = 2` -/

/-- On the histograms of `ν_{2,P₀}`, the all-ones test of `[A; a]` (columns `(1, 1, ·)`) is `b₁`
and that of `[A; a']` (columns `(1, ·, 1)`) is `b₂`. -/
example : ∀ b₁ b₂ : Bool,
    (0 < nuHistA 2 P₀ b₁ b₂ (colOf (allOnes 1) true false) +
      nuHistA 2 P₀ b₁ b₂ (colOf (allOnes 1) true true) ↔ b₁ = true) ∧
    (0 < nuHistA 2 P₀ b₁ b₂ (colOf (allOnes 1) false true) +
      nuHistA 2 P₀ b₁ b₂ (colOf (allOnes 1) true true) ↔ b₂ = true) := by
  decide +kernel

/-- `DISJ[A; a] = DISJ(M_1) = 1` for an `A` matrix of `ν_{2,P₀}` with `M_1 = T_1`. -/
example (X : Fin 3 → Fin (gammaLen 2 (2 * 4)) → Bool) (hX : hist X = nuHistA 2 P₀ true false) :
    disjSign (view₁ X) = 1 ∧ disjSign (view₂ X) = -1 := by
  rw [disjSign_view₁_of_hist (by norm_num) hX (by decide) (by decide),
    disjSign_view₂_of_hist (by norm_num) hX (by decide) (by decide)]
  simp [bitSign]

/-- Such matrices exist (the hypothesis above is satisfiable): the matrices with histogram
`nuHistA 2 P₀ true false` (`P1.mem_arrSet`) form a nonempty set. -/
example : (arrSet (gammaLen 2 (2 * 4)) (nuHistA 2 P₀ true false)).Nonempty :=
  arrSet_nonempty ((sizes_P₀ false) true false).1

/-! ### The count (4.37), `Y` and `Z'` -/

/-- `Z = {0,1}^2` (one index `t`). -/
def Zc : Fin 1 → Finset (Fin 2 → Bool) := fun _ => univ

/-- The vertex `00` is bad, the others good. -/
def ιc : AIdx Zc → Fin 3 := fun a => if a.2.1 = ![false, false] then 2 else 0

/-- `Y = {11}`: `01` and `10` are neighbours of the bad vertex `00`. -/
example : Yt ιc 0 = {![true, true]} := by
  decide

/-- (4.37): `|Y_t| ≥ |Z_t| − i_t − (d + 1) j_t = 4 − 0 − 3 · 1 = 1`, with equality here. -/
example : (Zc 0).card - (univ.filter fun a : AIdx Zc => a.1 = 0 ∧ ιc a = 1).card -
    (2 + 1) * (univ.filter fun a : AIdx Zc => a.1 = 0 ∧ ιc a = 2).card = 1 ∧
    (Yt ιc 0).card = 1 := by
  decide

example : (Zc 0).card - (univ.filter fun a : AIdx Zc => a.1 = 0 ∧ ιc a = 1).card -
    (2 + 1) * (univ.filter fun a : AIdx Zc => a.1 = 0 ∧ ιc a = 2).card ≤ (Yt ιc 0).card :=
  card_sub_le_card_Yt ιc 0

/-- `Z'_t = Y_t × {0, 1} = {011, 111}` and `|Z'_t| = 2 |Y_t|`. -/
example : Zp ιc 0 = {![false, true, true], ![true, true, true]} ∧ (Zp ιc 0).card = 2 := by
  decide

example : (Zp ιc 0).card = 2 * (Yt ιc 0).card := card_Zp ιc 0

/-- With every vertex bad, `Y = Z' = ∅` (the edge case `Γ(·, ·, ·, 0) = 1`). -/
example : Yt (fun _ : AIdx Zc => (2 : Fin 3)) 0 = ∅ ∧
    Zp (fun _ : AIdx Zc => (2 : Fin 3)) 0 = ∅ := by
  decide

/-! ### Parity and adjacency -/

/-- Hypercube neighbours have opposite parity (`d = 2`, all pairs). -/
example : ∀ z z' : Fin 2 → Bool, HAdj z z' → parity z ≠ parity z' := by
  decide

example {d : ℕ} {z z' : Fin d → Bool} (h : HAdj z z') : parity z ≠ parity z' :=
  parity_ne_of_hAdj h

/-- Adjacency in `Z'`: `zc ~ z'c` iff `z ~ z'`, and `z0 ~ z1` (`d = 2`). -/
example : ∀ (c : Bool) (z z' : Fin 2 → Bool),
    (HAdj (Fin.cons c z : Fin 3 → Bool) (Fin.cons c z') ↔ HAdj z z') ∧
    HAdj (Fin.cons false z : Fin 3 → Bool) (Fin.cons true z) := by
  decide

/-- A vertex of `{0,1}^2` has `2` neighbours. -/
example : (univ.filter fun z' : Fin 2 → Bool => HAdj ![false, false] z').card = 2 := by
  decide

/-! ### `claim416` instantiated -/

theorem P₀_allOnes : P₀ 0 (allOnes 1) = 0 ∧ P₀ 1 (allOnes 1) = 0 ∧ P₀ 3 (allOnes 1) = 0 := by
  decide

/-- The instance: `k = 2`, `m = 4`, `α = 1/2`, `d = 0`, one vertex with `ι = 0`, and
`λ = ν^{PARITY}_{2,P₀}` with `s = 1`. All hypotheses of `Claim416` hold with `M = 0` (since
`Γ(1, ·) = 0` once `ℓ' ≠ 0`, and `ℓ' ≥ 2`), so the claim says `⟨Φ, λ⟩ ≤ 0`. -/
theorem phiInner_P₀_le (χ : Set (LInp (2 + 1) (encWidth 2 4 (Z0 1)))) (hχ : IsCylSlices χ) :
    phiInner 2 4 0 (Z0 1) χ (fun a => nuP (parity a.2.1) 2 4 P₀) ≤ 0 := by
  have h := claim416 (1 / 2) (by norm_num) (by norm_num) 2 4 0 1 le_rfl (by norm_num) (Z0 1) χ hχ
    (fun _ => 0) (fun a => nuP (parity a.2.1) 2 4 P₀) (fun _ => 1)
    (fun a _ => ⟨1, fun _ => 1, fun _ => P₀, fun _ => zero_le_one, by simp,
      fun _ => ⟨inG_P₀ _, P₀_allOnes⟩, fun x => by simp⟩)
    (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide)) 0
    (fun ℓ' hℓ' _ => by
      have h0 : ℓ' 0 ≠ 0 := by
        have := hℓ' 0
        simp only [Fin.isValue, Z0, card_univ] at this
        have h1 : (univ.filter fun a : AIdx (Z0 1) => a.1 = 0 ∧ (0 : Fin 3) = 1) = ∅ :=
          filter_eq_empty_iff.mpr fun _ _ h => absurd h.2 (by decide)
        have h2 : (univ.filter fun a : AIdx (Z0 1) => a.1 = 0 ∧ (0 : Fin 3) = 2) = ∅ :=
          filter_eq_empty_iff.mpr fun _ _ h => absurd h.2 (by decide)
        rw [h1, h2] at this
        simp at this
        omega
      exact le_of_eq (Gamma_one_eq_zero _ _ ⟨0, h0⟩))
  simpa using h

/-- `univ` is an admissible `χ''`, so the instance above is not vacuous. -/
example : phiInner 2 4 0 (Z0 1) Set.univ (fun a => nuP (parity a.2.1) 2 4 P₀) ≤ 0 :=
  phiInner_P₀_le Set.univ fun _ _ => by simpa using isCylIntersection_univ

/-- With every vertex bad, `λ = 0`, `s = 0` and `M = 1`, the claim gives `⟨Φ, 0⟩ ≤ 0`. -/
example (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (k m d n : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (Z : Fin n → Finset (Fin d → Bool)) :
    phiInner k m d Z Set.univ (fun _ _ => 0) ≤ (∏ _a : AIdx Z, (0 : ℝ)) * 1 :=
  claim416 α hα0 hα1 k m d n hk hm Z Set.univ (fun _ _ => by simpa using isCylIntersection_univ)
    (fun _ => 2) (fun _ _ => 0) (fun _ => 0) (fun _ h => absurd h (by decide))
    (fun _ h => absurd h (by decide)) (fun _ _ => by simp) 1
    (fun ℓ' _ _ => Gamma_le_one _ _ _ ℓ')

end CommunicationComplexityChecks.DisjRandClaim416
