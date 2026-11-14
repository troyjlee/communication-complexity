import CommunicationComplexity.NOF.DisjRand.Hist

/-!
# The quantity `Γ` of [She13] §4.3

Stage 5 of `NOF_DISJ_RAND_PLAN.md` (§2.2.3). Source: [She13] A. Sherstov, *Communication lower
bounds using directional derivatives*, STOC 2013 (ECCC TR13-005), §4.3, pp. 46–47.

## [She13]'s definition

Fix `d` and `Z_1, …, Z_n ⊆ {0,1}^d`. For matrix pairs `(A_{t,z}, B_{t,z})` (`t < n`, `z ∈ Z_t`),
`enc(…, A_{t,z}, B_{t,z}, …)` is the list of (i) the `A_{t,z}`; (ii) the concatenations
`[B_{t,z} B_{t,z'}]` for all ordered pairs `z, z' ∈ Z_t` with `|z ⊕ z'| = 1`; (iii) the matrices
`[B̄_{t,z} B_{t,z'}]` for the same pairs, where `B̄_{t,z}` is `B_{t,z}` with its first row
complemented (only `B_{t,z}` is barred, [She13] p. 46). `σ · enc` permutes the columns of every
entry of the list independently and uniformly. Then
`Γ(k, m, d, Z) = max_χ |𝔼_{(A_{t,z}, B_{t,z}) ∼ μ_{k,m}} 𝔼_σ χ(σ · enc) ∏_{t,z} DISJ(A_{t,z})|`
(the pairs i.i.d.) over `k`-dimensional cylinder intersections `χ`, and
`Γ(k, m, d, ℓ) = max_{|Z_t| = ℓ_t} Γ(k, m, d, Z)` for `ℓ_t ≤ 2^d`.

## The formal definition and why it is [She13]'s

`μ_{k,m}` draws a bit `b` (`M = T_k` iff `b = true`) and then `A = [M H'_{k,2m}]^↻`,
`B = [M H_{k,m}]^↻`. Given the bits `b_{t,z}` of all pairs, the column histogram of every entry of
`enc` is determined: `A_{t,z}` has `gammaHist k (2m) b_{t,z}`, `[B_{t,z} B_{t,z'}]` has
`bHist k m b_{t,z} + bHist k m b_{t,z'}`, and `[B̄_{t,z} B_{t,z'}]` has
`barH (bHist k m b_{t,z}) + bHist k m b_{t,z'}`. A uniform
column permutation of a matrix depends only on its histogram, and `σ` permutes the entries
independently, so given the bits, `σ · enc` is a list of *independent uniform arrangements* of
these histograms (`P1.listArrW (P1.encHist k m Z b)`), whatever the correlations between the
entries before `σ` (the same `B_{t,z}` occurs in several entries). Moreover
`DISJ(A_{t,z}) = 1` iff `A_{t,z}` has an all-ones column iff `b_{t,z} = true` (`P1.bitSign`). The
bits are independent and uniform, so
`𝔼 𝔼_σ χ(σ · enc) ∏ DISJ(A_{t,z}) = Σ_b ∏_{t,z} (DISJ(b_{t,z}) / 2) · Pr[σ · enc ∈ χ | b]`,
which is `P1.corr k m d Z χ`. The library's convention `b = true ⟺ T_k ⟺ disjSign = 1` is used
throughout ([She13] pp. 33 and 46 disagree on which class is "true"; only the balance matters).

* `P1.HAdj z z'`: `|z ⊕ z'| = 1`. `P1.AIdx Z` indexes the `A` entries (`(t, z)` with `z ∈ Z t`),
  `P1.BIdx Z` the ordered neighbour pairs, and `P1.EIdx Z = AIdx Z ⊕ BIdx Z × Bool` the entries of
  `enc` (`inr (q, true)` is `[B̄_{t,z} B_{t,z'}]`). `P1.encWidth k m Z` gives the widths
  `gammaLen k (2m)` and `2 bLen k m`; the encoded list is one input of type
  `P1.LInp k (P1.encWidth k m Z)`, so `IsCylIntersection` applies unchanged.
* `P1.encH Z hA hB`: the histograms of `enc` given histograms `hA, hB` of the `A_{t,z}`, `B_{t,z}`
  (for any number of rows; Stage 9 uses it with `k + 1` rows). `P1.encHist k m Z b` is the case of
  `μ_{k,m}` samples with bits `b`.
* `P1.corr k m d Z C` and `P1.gammaZ k m d Z = ⨆_{C cyl.} |corr k m d Z C|`: `Γ(k, m, d, Z)`.
* `DisjRand.Gamma k m d ℓ`: `⨆ over Z with |Z t| = ℓ t` of `gammaZ`, and `0` when some
  `ℓ t > 2^d` (the maximum over the empty set; explicit `if`). Both suprema are maxima over finite
  nonempty index types (`∅` and `univ` are cylinder intersections).

## Results

* `Gamma_def`, `Gamma_nonneg`, `Gamma_le_one`, `Gamma_of_lt`;
* `Gamma_one_eq_zero` ([She13] Lemma 4.15, base case): for one player a cylinder intersection is
  `∅` or everything, and `Σ_b ∏ DISJ(b)/2 = 0` once there is a pair;
* `Gamma_zero`: `Γ = 1` when every `ℓ_t = 0` (the empty list);
* `abs_sum_le_Gamma` ([She13] (4.30)): at `d = 0`, `ℓ = (1, …, 1)` the list is `(A_1, …, A_n)`
  and `γ = π_{k,2m}` is the first marginal of `μ_{k,m}`, so the correlation of a cylinder
  intersection of the block game with `∏ disjSign` is at most `Γ(k, m, 0, 1, …, 1)`. The block
  game's input is moved to the encoded list along the column bijection
  `Fin n × Fin (gammaLen k (2m)) ≃ LCol (encWidth k m Z₀)` (a row-wise relabeling).
* The API used by later stages: `P1.abs_corr_le_gammaZ`, `P1.gammaZ_le_of`,
  `P1.gammaZ_le_Gamma`, `P1.Gamma_le_of`, `P1.abs_corr_le_Gamma`, `P1.abs_corr_le_one`,
  `P1.size_encHist`.

Helpers live in `CommunicationComplexity.NOF.DisjRand.P1`.
-/

namespace CommunicationComplexity.NOF.DisjRand

open Finset

namespace P1

variable {k m d n : ℕ}

/-! ### The encoded list -/

/-- Hypercube adjacency `|z ⊕ z'| = 1`. -/
def HAdj {d : ℕ} (z z' : Fin d → Bool) : Prop :=
  (univ.filter fun i => z i ≠ z' i).card = 1

theorem HAdj_def {d : ℕ} (z z' : Fin d → Bool) :
    HAdj z z' = ((univ.filter fun i => z i ≠ z' i).card = 1) :=
  rfl

instance {d : ℕ} : DecidableRel (HAdj (d := d)) :=
  fun _ _ => inferInstanceAs (Decidable (_ = _))

/-- The `A` entries of `enc`: the pairs `(t, z)` with `z ∈ Z t`. -/
abbrev AIdx (Z : Fin n → Finset (Fin d → Bool)) := Σ t : Fin n, {z // z ∈ Z t}

/-- The concatenations `[B_{t,z} B_{t,z'}]` of `enc`: ordered neighbours `z, z'` in `Z t`. -/
abbrev BIdx (Z : Fin n → Finset (Fin d → Bool)) :=
  Σ t : Fin n, {q : {z // z ∈ Z t} × {z // z ∈ Z t} // HAdj q.1.1 q.2.1}

/-- The entries of `enc`: `inl a` is `A_a`, `inr (q, false)` is `[B_{t,z} B_{t,z'}]` and
`inr (q, true)` is `[B̄_{t,z} B_{t,z'}]` (the first row of `B_{t,z}` complemented). -/
abbrev EIdx (Z : Fin n → Finset (Fin d → Bool)) := AIdx Z ⊕ BIdx Z × Bool

/-- Registered so that instance search for the list types stays small. -/
instance instDecidableEqBIdx (Z : Fin n → Finset (Fin d → Bool)) : DecidableEq (BIdx Z) :=
  inferInstance

/-- Registered so that instance search for the list types stays small. -/
instance instDecidableEqEIdx (Z : Fin n → Finset (Fin d → Bool)) : DecidableEq (EIdx Z) :=
  inferInstance

/-- The first end `(t, z)` of a pair of neighbours. -/
def BIdx.fst {Z : Fin n → Finset (Fin d → Bool)} (q : BIdx Z) : AIdx Z := ⟨q.1, q.2.1.1⟩

theorem BIdx.fst_def {Z : Fin n → Finset (Fin d → Bool)} (q : BIdx Z) :
    q.fst = ⟨q.1, q.2.1.1⟩ :=
  rfl

/-- The second end `(t, z')` of a pair of neighbours. -/
def BIdx.snd {Z : Fin n → Finset (Fin d → Bool)} (q : BIdx Z) : AIdx Z := ⟨q.1, q.2.1.2⟩

theorem BIdx.snd_def {Z : Fin n → Finset (Fin d → Bool)} (q : BIdx Z) :
    q.snd = ⟨q.1, q.2.1.2⟩ :=
  rfl

/-- The widths of the entries of `enc` for `μ_{k,m}` samples: `|A| = 2^{k−1} + 2m (2^k − 1)` and
`|[B B']| = 2 (2^{k−1} + m 2^k)`. -/
def encWidth (k m : ℕ) (Z : Fin n → Finset (Fin d → Bool)) : EIdx Z → ℕ
  | .inl _ => gammaLen k (2 * m)
  | .inr _ => 2 * bLen k m

theorem encWidth_def (k m : ℕ) (Z : Fin n → Finset (Fin d → Bool)) (e : EIdx Z) :
    encWidth k m Z e = match e with
      | .inl _ => gammaLen k (2 * m)
      | .inr _ => 2 * bLen k m :=
  rfl

/-- The histograms of the entries of `enc`, given the histograms `hA a`, `hB a` of the pair at
`a = (t, z)`: `A_a`; `[B_a B_{a'}]`; and `[B̄_a B_{a'}]` (only `B_a` is barred, [She13] p. 46
(iii)). Any number `r` of rows. -/
def encH {r : ℕ} (Z : Fin n → Finset (Fin d → Bool)) (hA hB : AIdx Z → Col r → ℕ) :
    EIdx Z → Col r → ℕ
  | .inl a => hA a
  | .inr (q, false) => hB q.fst + hB q.snd
  | .inr (q, true) => barH (hB q.fst) + hB q.snd

theorem encH_def {r : ℕ} (Z : Fin n → Finset (Fin d → Bool)) (hA hB : AIdx Z → Col r → ℕ)
    (e : EIdx Z) : encH Z hA hB e = match e with
      | .inl a => hA a
      | .inr (q, false) => hB q.fst + hB q.snd
      | .inr (q, true) => barH (hB q.fst) + hB q.snd :=
  rfl

/-- The histograms of `enc` for `μ_{k,m}` samples whose bits are `b`. -/
def encHist (k m : ℕ) (Z : Fin n → Finset (Fin d → Bool)) (b : AIdx Z → Bool) :
    EIdx Z → Col k → ℕ :=
  encH Z (fun a => gammaHist k (2 * m) (b a)) (fun a => bHist k m (b a))

theorem encHist_def (k m : ℕ) (Z : Fin n → Finset (Fin d → Bool)) (b : AIdx Z → Bool) :
    encHist k m Z b = encH Z (fun a => gammaHist k (2 * m) (b a)) (fun a => bHist k m (b a)) :=
  rfl

/-- Every entry of `enc` has the histogram size of its width (`k ≥ 1`). -/
theorem size_encHist (hk : 1 ≤ k) (Z : Fin n → Finset (Fin d → Bool)) (b : AIdx Z → Bool) :
    ∀ e, size (encHist k m Z b e) = encWidth k m Z e
  | .inl a => size_gammaHist hk _ _
  | .inr (q, false) => by
    simp only [encHist, encH, encWidth, size_add, size_bHist hk]; ring
  | .inr (q, true) => by
    simp only [encHist, encH, encWidth, size_add, size_barH, size_bHist hk]; ring

/-- `DISJ` of a sample of `γ` or `μ` with bit `b`: `1` if `b = true` (an all-ones column), else
`−1`. -/
def bitSign (b : Bool) : ℝ := if b then 1 else -1

theorem bitSign_def (b : Bool) : bitSign b = if b then 1 else -1 :=
  rfl

theorem abs_bitSign (b : Bool) : |bitSign b| = 1 := by
  cases b <;> simp [bitSign]

theorem sum_bitSign : ∑ b : Bool, bitSign b / 2 = 0 := by
  norm_num [bitSign]

/-! ### `Γ(k, m, d, Z)` -/

/-- **The correlation in `Γ(k, m, d, Z)`**: `𝔼 𝔼_σ χ(σ · enc) ∏_{t,z} DISJ(A_{t,z})`, written as a
sum over the bits `b` of the pairs (each with probability `1/2`) of `∏ DISJ(b_{t,z})` times the
probability that independent uniform arrangements of the entries' histograms lie in `C`. -/
noncomputable def corr (k m d : ℕ) {n : ℕ} (Z : Fin n → Finset (Fin d → Bool))
    (C : Set (LInp k (encWidth k m Z))) : ℝ :=
  ∑ b : AIdx Z → Bool, (∏ a, bitSign (b a) / 2) *
    ∑ x, C.indicator (listArrW (encHist k m Z b)) x

theorem corr_def (k m d : ℕ) {n : ℕ} (Z : Fin n → Finset (Fin d → Bool))
    (C : Set (LInp k (encWidth k m Z))) :
    corr k m d Z C = ∑ b : AIdx Z → Bool, (∏ a, bitSign (b a) / 2) *
      ∑ x, C.indicator (listArrW (encHist k m Z b)) x :=
  rfl

/-- **`Γ(k, m, d, Z_1, …, Z_n)`**: the largest `|corr|` over `k`-dimensional cylinder
intersections of the encoded list. -/
noncomputable def gammaZ (k m d : ℕ) {n : ℕ} (Z : Fin n → Finset (Fin d → Bool)) : ℝ :=
  ⨆ C : {C : Set (LInp k (encWidth k m Z)) // IsCylIntersection C}, |corr k m d Z C.1|

theorem gammaZ_def (k m d : ℕ) {n : ℕ} (Z : Fin n → Finset (Fin d → Bool)) :
    gammaZ k m d Z =
      ⨆ C : {C : Set (LInp k (encWidth k m Z)) // IsCylIntersection C}, |corr k m d Z C.1| :=
  rfl

end P1

/-- **[She13]'s `Γ(k, m, d, ℓ_1, …, ℓ_n)`** (§4.3, p. 47): the largest `Γ(k, m, d, Z)` over
`Z_t ⊆ {0,1}^d` with `|Z_t| = ℓ_t`, and `0` when some `ℓ_t > 2^d` (no such `Z`). See the module
docstring for why `P1.gammaZ` is [She13]'s `Γ(k, m, d, Z)`. -/
noncomputable def Gamma (k m d : ℕ) {n : ℕ} (ℓ : Fin n → ℕ) : ℝ :=
  if ∀ t, ℓ t ≤ 2 ^ d then
    ⨆ Z : {Z : Fin n → Finset (Fin d → Bool) // ∀ t, (Z t).card = ℓ t}, P1.gammaZ k m d Z.1
  else 0

theorem Gamma_def (k m d : ℕ) {n : ℕ} (ℓ : Fin n → ℕ) :
    Gamma k m d ℓ = if ∀ t, ℓ t ≤ 2 ^ d then
      ⨆ Z : {Z : Fin n → Finset (Fin d → Bool) // ∀ t, (Z t).card = ℓ t}, P1.gammaZ k m d Z.1
    else 0 :=
  rfl

namespace P1

variable {k m d n : ℕ}

/-! ### Bounds on `corr` and the API of `gammaZ` and `Gamma` -/

/-- `|corr| ≤ 1`: the signs have modulus `1` and the probabilities are at most `1`. -/
theorem abs_corr_le_one (Z : Fin n → Finset (Fin d → Bool)) (C : Set (LInp k (encWidth k m Z))) :
    |corr k m d Z C| ≤ 1 := by
  unfold corr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ b : AIdx Z → Bool, |(∏ a, bitSign (b a) / 2) *
      ∑ x, C.indicator (listArrW (encHist k m Z b)) x| ≤ ∏ _a : AIdx Z, (1 / 2 : ℝ) := by
    intro b
    rw [abs_mul, Finset.abs_prod]
    have hp : ∏ a, |bitSign (b a) / 2| = ∏ _a : AIdx Z, (1 / 2 : ℝ) :=
      Finset.prod_congr rfl fun a _ => by rw [abs_div, abs_bitSign]; norm_num
    rw [hp]
    have hs0 : 0 ≤ ∑ x, C.indicator (listArrW (encHist k m Z b)) x :=
      Finset.sum_nonneg fun x _ => Set.indicator_nonneg (fun x _ => listArrW_nonneg _ x) x
    have hs1 : ∑ x, C.indicator (listArrW (encHist k m Z b)) x ≤ 1 :=
      (Finset.sum_le_sum fun x _ => Set.indicator_le_self' (fun x _ => listArrW_nonneg _ x) x
        ).trans (sum_listArrW_le_one _)
    rw [abs_of_nonneg hs0]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => by norm_num) hs1
  refine (Finset.sum_le_sum fun b _ => h1 b).trans (le_of_eq ?_)
  calc ∑ _b : AIdx Z → Bool, ∏ _a : AIdx Z, (1 / 2 : ℝ)
      = ∏ _a : AIdx Z, ∑ _b : Bool, (1 / 2 : ℝ) :=
        (Fintype.prod_sum fun (_ : AIdx Z) (_ : Bool) => (1 / 2 : ℝ)).symm
    _ = 1 := by simp only [Fintype.sum_bool]; norm_num

/-- `Γ(k, m, d, Z)` bounds the correlation of every cylinder intersection. -/
theorem abs_corr_le_gammaZ (Z : Fin n → Finset (Fin d → Bool))
    {C : Set (LInp k (encWidth k m Z))} (hC : IsCylIntersection C) :
    |corr k m d Z C| ≤ gammaZ k m d Z :=
  le_ciSup (f := fun C : {C : Set (LInp k (encWidth k m Z)) // IsCylIntersection C} =>
    |corr k m d Z C.1|) (Finite.bddAbove_range _) ⟨C, hC⟩

/-- `Γ(k, m, d, Z)` is the least nonnegative bound on the correlations. -/
theorem gammaZ_le_of (Z : Fin n → Finset (Fin d → Bool)) {B : ℝ}
    (h : ∀ C : Set (LInp k (encWidth k m Z)), IsCylIntersection C → |corr k m d Z C| ≤ B)
    (hB : 0 ≤ B) : gammaZ k m d Z ≤ B :=
  Real.iSup_le (fun C => h C.1 C.2) hB

theorem gammaZ_nonneg (Z : Fin n → Finset (Fin d → Bool)) : 0 ≤ gammaZ k m d Z :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem gammaZ_le_one (Z : Fin n → Finset (Fin d → Bool)) : gammaZ k m d Z ≤ 1 :=
  gammaZ_le_of Z (fun C _ => abs_corr_le_one Z C) zero_le_one

/-- `Γ(k, m, d, ℓ)` bounds `Γ(k, m, d, Z)` for every admissible `Z`. -/
theorem gammaZ_le_Gamma {ℓ : Fin n → ℕ} {Z : Fin n → Finset (Fin d → Bool)}
    (hZ : ∀ t, (Z t).card = ℓ t) : gammaZ k m d Z ≤ Gamma k m d ℓ := by
  have hℓ : ∀ t, ℓ t ≤ 2 ^ d := fun t => by
    rw [← hZ t]
    exact (Finset.card_le_univ _).trans (by simp)
  simp only [Gamma, hℓ, implies_true, ↓reduceIte]
  exact le_ciSup (f := fun Z : {Z : Fin n → Finset (Fin d → Bool) // ∀ t, (Z t).card = ℓ t} =>
    gammaZ k m d Z.1) (Finite.bddAbove_range _) ⟨Z, hZ⟩

/-- `Γ(k, m, d, ℓ)` bounds the correlation of every cylinder intersection for every admissible
`Z`. -/
theorem abs_corr_le_Gamma {ℓ : Fin n → ℕ} {Z : Fin n → Finset (Fin d → Bool)}
    (hZ : ∀ t, (Z t).card = ℓ t) {C : Set (LInp k (encWidth k m Z))}
    (hC : IsCylIntersection C) : |corr k m d Z C| ≤ Gamma k m d ℓ :=
  (abs_corr_le_gammaZ Z hC).trans (gammaZ_le_Gamma hZ)

/-- `Γ(k, m, d, ℓ)` is the least nonnegative bound on the correlations over admissible `Z`. -/
theorem Gamma_le_of {ℓ : Fin n → ℕ} {B : ℝ}
    (h : ∀ Z : Fin n → Finset (Fin d → Bool), (∀ t, (Z t).card = ℓ t) →
      ∀ C : Set (LInp k (encWidth k m Z)), IsCylIntersection C → |corr k m d Z C| ≤ B)
    (hB : 0 ≤ B) : Gamma k m d ℓ ≤ B := by
  rw [Gamma]
  split_ifs
  · exact Real.iSup_le (fun Z => gammaZ_le_of Z.1 (h Z.1 Z.2) hB) hB
  · exact hB

/-! ### One player -/

theorem corr_empty (Z : Fin n → Finset (Fin d → Bool)) :
    corr k m d Z (∅ : Set (LInp k (encWidth k m Z))) = 0 := by
  simp [corr]

/-- On the whole input space the correlation is `Σ_b ∏ DISJ(b)/2 = ∏_{t,z} 0` (`k ≥ 1`). -/
theorem corr_univ (hk : 1 ≤ k) (Z : Fin n → Finset (Fin d → Bool)) :
    corr k m d Z (Set.univ : Set (LInp k (encWidth k m Z))) =
      ∏ _a : AIdx Z, ∑ b : Bool, bitSign b / 2 := by
  unfold corr
  simp only [Set.indicator_univ, sum_listArrW (size_encHist hk Z _), mul_one]
  exact (Fintype.prod_sum (fun (_ : AIdx Z) (b : Bool) => bitSign b / 2)).symm

end P1

/-! ### The required theorems -/

open P1

theorem Gamma_nonneg (k m d : ℕ) {n : ℕ} (ℓ : Fin n → ℕ) : 0 ≤ Gamma k m d ℓ := by
  rw [Gamma]
  split_ifs
  · exact Real.iSup_nonneg fun Z => gammaZ_nonneg Z.1
  · exact le_rfl

theorem Gamma_le_one (k m d : ℕ) {n : ℕ} (ℓ : Fin n → ℕ) : Gamma k m d ℓ ≤ 1 :=
  Gamma_le_of (fun Z _ C _ => abs_corr_le_one Z C) zero_le_one

theorem Gamma_of_lt {k m d n : ℕ} {ℓ : Fin n → ℕ} (h : ∃ t, 2 ^ d < ℓ t) : Gamma k m d ℓ = 0 := by
  obtain ⟨t, ht⟩ := h
  have : ¬ ∀ t, ℓ t ≤ 2 ^ d := fun h' => absurd (h' t) (not_le.mpr ht)
  simp only [Gamma, this, ↓reduceIte]

/-- [She13] Lemma 4.15, base case: a 1-dimensional cylinder intersection is `∅` or everything. -/
theorem Gamma_one_eq_zero (m d : ℕ) {n : ℕ} {ℓ : Fin n → ℕ} (h : ∃ t, ℓ t ≠ 0) :
    Gamma 1 m d ℓ = 0 := by
  refine le_antisymm (Gamma_le_of (fun Z hZ C hC => ?_) le_rfl) (Gamma_nonneg _ _ _ _)
  obtain ⟨t, ht⟩ := h
  obtain ⟨z, hz⟩ : (Z t).Nonempty := Finset.card_pos.mp (by rw [hZ t]; omega)
  rcases isCylIntersection_one hC with rfl | rfl
  · rw [P1.corr_empty, abs_zero]
  · rw [P1.corr_univ le_rfl, sum_bitSign, Finset.prod_eq_zero (mem_univ ⟨t, z, hz⟩) rfl,
      abs_zero]

/-- **The empty list**: when every `ℓ_t = 0`, `enc` is empty, the only input lies in every
nonempty cylinder intersection, and `Γ = 1` ([She13] Lemma 4.15, "1 otherwise"). -/
theorem Gamma_zero (k m d : ℕ) {n : ℕ} : Gamma k m d (fun _ : Fin n => 0) = 1 := by
  refine le_antisymm (Gamma_le_one _ _ _ _) ?_
  have hZ : ∀ t : Fin n, ((fun _ => ∅ : Fin n → Finset (Fin d → Bool)) t).card = 0 :=
    fun _ => Finset.card_empty
  refine le_of_eq_of_le ?_ (P1.abs_corr_le_Gamma hZ isCylIntersection_univ)
  have hA : IsEmpty (AIdx (fun _ => ∅ : Fin n → Finset (Fin d → Bool))) :=
    ⟨fun a => (Finset.notMem_empty _ a.2.2).elim⟩
  have hB : IsEmpty (BIdx (fun _ => ∅ : Fin n → Finset (Fin d → Bool))) :=
    ⟨fun q => (Finset.notMem_empty _ q.2.1.1.2).elim⟩
  simp [P1.corr, listArrW]

/-! ### (4.30): the block game at `d = 0` -/

namespace P1

/-- At `d = 0`, `Z_t = {0,1}^0` (one point) for every `t`. -/
def Z0 (n : ℕ) : Fin n → Finset (Fin 0 → Bool) := fun _ => univ

theorem Z0_def (n : ℕ) : Z0 n = fun _ => univ :=
  rfl

theorem card_Z0 (n : ℕ) (t : Fin n) : (Z0 n t).card = 1 := by
  simp [Z0]

/-- At `d = 0` there are no neighbours, so `enc` has no `B` entries. -/
instance isEmpty_BIdx_Z0 (n : ℕ) : IsEmpty (BIdx (Z0 n)) :=
  ⟨fun q => by have := q.2.2; simp [HAdj] at this⟩

/-- At `d = 0` the `A` entries are indexed by `t` alone. -/
def aIdx0Equiv (n : ℕ) : AIdx (Z0 n) ≃ Fin n where
  toFun a := a.1
  invFun t := ⟨t, ⟨fun i => i.elim0, mem_univ _⟩⟩
  left_inv a := by
    obtain ⟨t, z, hz⟩ := a
    obtain rfl : z = fun i => i.elim0 := funext fun i => i.elim0
    rfl
  right_inv _ := rfl

/-- At `d = 0` the columns of `enc` are those of the block game: entry `(t, ·)`'s column `u` is
block `t`'s column `u`. -/
def col0Equiv (k m n : ℕ) :
    LCol (encWidth k m (Z0 n)) ≃ Fin n × Fin (gammaLen k (2 * m)) where
  toFun c := match c with
    | ⟨.inl a, u⟩ => (a.1, u)
    | ⟨.inr q, _⟩ => isEmptyElim q.1
  invFun c := ⟨.inl ((aIdx0Equiv n).symm c.1), c.2⟩
  left_inv c := by
    rcases c with ⟨(⟨t, z, hz⟩ | q), u⟩
    · obtain rfl : z = fun i => i.elim0 := funext fun i => i.elim0
      rfl
    · exact isEmptyElim q.1
  right_inv _ := rfl

theorem col0Equiv_symm_apply (k m n : ℕ) (a : AIdx (Z0 n)) (u : Fin (gammaLen k (2 * m))) :
    (col0Equiv k m n).symm (a.1, u) = ⟨.inl a, u⟩ := by
  obtain ⟨t, z, hz⟩ := a
  obtain rfl : z = fun i => i.elim0 := funext fun i => i.elim0
  rfl

/-- `γ · DISJ` of one block as an average over its bit. -/
theorem gamma_mul_disjSign (k t : ℕ) (y : Fin k → Fin (gammaLen k t) → Bool) :
    gamma k t y * disjSign y = ∑ β : Bool, bitSign β / 2 * arrW (gammaHist k t β) y := by
  rw [gamma_eq_arrW, Fintype.sum_bool]
  by_cases h1 : hist y = gammaHist k t true
  · have h2 : hist y ≠ gammaHist k t false := h1 ▸ gammaHist_true_ne_false k t
    rw [arrW_eq_zero h2, disjSign_of_hist h1]
    simp only [bitSign, ↓reduceIte]; ring
  · by_cases h2 : hist y = gammaHist k t false
    · rw [arrW_eq_zero h1, disjSign_of_hist h2]
      simp only [bitSign, Bool.false_eq_true, ↓reduceIte]; ring
    · rw [arrW_eq_zero h1, arrW_eq_zero h2]; ring

/-- At `d = 0`, `corr` is the correlation of the block game. -/
theorem corr_Z0 {k m n : ℕ} (C : Set (Fin k → Fin n × Fin (gammaLen k (2 * m)) → Bool)) :
    corr k m 0 (Z0 n) ((fun y p c => y p ((col0Equiv k m n).symm c)) ⁻¹' C) =
      ∑ x, C.indicator (fun x => (∏ i, gamma k (2 * m) (block x i)) *
        ∏ i, disjSign (block x i)) x := by
  classical
  set e := col0Equiv k m n
  let Y : LInp k (encWidth k m (Z0 n)) ≃ (Fin k → Fin n × Fin (gammaLen k (2 * m)) → Bool) :=
    Equiv.piCongrRight fun _ => Equiv.arrowCongr e (Equiv.refl Bool)
  have hY : ∀ y p c, Y y p c = y p (e.symm c) := fun _ _ _ => rfl
  -- the list weight is the product of the block weights
  have hL : ∀ (b : AIdx (Z0 n) → Bool) (y : LInp k (encWidth k m (Z0 n))),
      listArrW (encHist k m (Z0 n) b) y =
        ∏ t, arrW (gammaHist k (2 * m) (b ((aIdx0Equiv n).symm t))) (block (Y y) t) := by
    intro b y
    unfold listArrW
    have h0 : ∏ q : BIdx (Z0 n) × Bool, arrW (encHist k m (Z0 n) b (.inr q)) (entry y (.inr q)) =
        1 := Fintype.prod_empty _
    rw [Fintype.prod_sum_type, h0, mul_one]
    refine Fintype.prod_equiv (aIdx0Equiv n) _ _ fun a => ?_
    have hb : (aIdx0Equiv n).symm (aIdx0Equiv n a) = a := (aIdx0Equiv n).symm_apply_apply a
    rw [hb]
    congr 1
    funext p u
    simp only [entry, block, hY]
    exact congrArg (y p) (col0Equiv_symm_apply k m n a u).symm
  -- the left side, expanded over the bits of the blocks
  have hx : ∀ x : Fin k → Fin n × Fin (gammaLen k (2 * m)) → Bool,
      C.indicator (fun x => (∏ i, gamma k (2 * m) (block x i)) * ∏ i, disjSign (block x i)) x =
        ∑ β : Fin n → Bool, (∏ t, bitSign (β t) / 2) *
          C.indicator (fun x => ∏ t, arrW (gammaHist k (2 * m) (β t)) (block x t)) x := by
    intro x
    by_cases hxC : x ∈ C
    · simp only [Set.indicator_of_mem hxC, ← Finset.prod_mul_distrib, gamma_mul_disjSign]
      rw [Fintype.prod_sum]
    · simp [Set.indicator_of_notMem hxC]
  rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_comm]
  simp only [← Finset.mul_sum]
  unfold corr
  refine Fintype.sum_equiv (Equiv.arrowCongr (aIdx0Equiv n) (Equiv.refl Bool)) _ _ fun b => ?_
  congr 1
  · exact Fintype.prod_equiv (aIdx0Equiv n) _ _ fun a => by
      simp [Equiv.arrowCongr_apply]
  · refine Fintype.sum_equiv Y _ _ fun y => ?_
    simp only [Set.indicator, Set.mem_preimage]
    split_ifs with h1 h2 h2
    · rw [hL]; rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl

end P1

/-- [She13] (4.30): the left side of Corollary 4.19 for `π_{k,2m} = γ` is at most
`Γ(k, m, 0, 1, …, 1)`. -/
theorem abs_sum_le_Gamma {k m n : ℕ} (_hk : 2 ≤ k)
    (C : Set (Fin k → Fin n × Fin (gammaLen k (2 * m)) → Bool)) (hC : IsCylIntersection C) :
    |∑ x, C.indicator (fun x => (∏ i, gamma k (2 * m) (block x i)) *
      ∏ i, disjSign (block x i)) x| ≤ Gamma k m 0 (fun _ : Fin n => 1) := by
  rw [← P1.corr_Z0 C]
  exact P1.abs_corr_le_Gamma (P1.card_Z0 n)
    (isCylIntersection_preimage_rowwise
      (fun (_ : Fin k) (r : P1.LCol (P1.encWidth k m (P1.Z0 n)) → Bool) c =>
        r ((P1.col0Equiv k m n).symm c)) hC)

end CommunicationComplexity.NOF.DisjRand
