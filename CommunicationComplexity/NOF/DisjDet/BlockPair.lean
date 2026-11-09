import CommunicationComplexity.NOF.DisjDet.Interfaces

/-!
# The per-block estimate

Stage 3 of `NOF_DISJ_DET_PLAN.md` (route §2.5): `blockPairEstimate : BlockPairEstimate`, the
per-block inequality [RY15] Appendix B, (10)–(13), of the Rao–Yehudayoff induction. Fix `p + 1`
constrained players `some 0, …, some p`, the free player `none`, and a block `B` of size `ℓ`.
Write `𝒱 = blockValid B` (all sets inside `B`, exactly one common element `c(x)`),
`w(x) = restCommon x B`, `S₀ = x (some 0)`, `A(x) = firstChoices x B`, `M = 2^{p+1} − 1`, and
`Z = [common x B ≠ common (withFirst x s) B]`. The claim is
`ℓ Σ_{x ∈ 𝒱} Σ_{s ∈ A(x)} pairFactor / |A(x)| ≤ M² |𝒱|`.

## Splitting the sum (`blockPairEstimate`)

`pairFactor / |A| = f₀ + (2^p − 1)² (f₁ + f₁') / 2`, where `f₀ = [Z = 0] / |A|`,
`f₁ = [Z = 1] / (|Q| |A|)` and `f₁'` is `f₁` with `Q' = B ∩ (s ∖ S₀)` for
`Q = B ∩ (S₀ ∖ s)`. The map `(x, s) ↦ (withFirst x s, x (some 0))` is an involution of the
summed pairs (`sum_swap`); it fixes `A` (`firstChoices_withFirst`) and `Z` and swaps `Q` and
`Q'`, so the `f₁'` part equals the `f₁` part. Hence the sum is `W₀ + (2^p − 1)² W₁`.

## One configuration (`sum_same_div`, `sum_diff_div_le`)

For `x ∈ 𝒱` the replacements are `s = insert c' P` with `c' ∈ w` and `P ⊆ B ∖ w`
(`sum_firstChoices_decomp`, via `sum_firstChoices` and `sum_filter_card_inter_eq_one`), so
`|A(x)| = |w| 2^{|B ∖ w|}` (`card_firstChoices`). The common element of `withFirst x s` is `c'`,
so `Z = 0` exactly when `c' = c(x)`:
* the `f₀` part of `x` is `2^{|B ∖ w|} / |A(x)| = 1 / |w(x)|`;
* for `c' ≠ c(x)`, `Q = insert c(x) (T ∖ P)` with `T = (S₀ ∩ B) ∖ w` (`card_Q`), and the
  binomial bound `(|T| + 1) Σ_{P ⊆ D} 1/(|T ∖ P| + 1) ≤ 2 · 2^{|D|}` for `T ⊆ D`
  (`card_add_one_mul_sum_sdiff_le`, from `(t + 1) C(t, m) = C(t + 1, m + 1) (m + 1)`) gives
  `Σ_{s} f₁ ≤ 2 / |S₀ ∩ B|`, since `|S₀ ∩ B| = |T| + 1`.

## The global counts (`transport`)

Let `𝒩 = noCommon B` be the configurations inside `B` with no common element. For a set `P` of
membership vectors containing the full ones (`fullVec`), changing the vector of `c(x)` to a
vector of `P ∖ fullVec` is a bijection from triples `(x ∈ 𝒱, c(x), v)` onto triples
`(y ∈ 𝒩, c ∈ posIn y B P, a ∈ fullVec)`, and it preserves `posIn · B P`. So
`|P ∖ fullVec| Σ_{x ∈ 𝒱} φ(posIn x B P) = |fullVec| Σ_{y ∈ 𝒩} Σ_{c ∈ posIn y B P} φ(posIn y B P)`.
Three choices of `P`, with `|fullVec| = 2`:
* all vectors: `ℓ |𝒩| = M |𝒱|` (`card_mul_card_noCommon`);
* `restVec` (coordinates `some 1, …, some p` true; `posIn = w`): `Σ_{x ∈ 𝒱} 1/|w(x)| ≤ |𝒩|`
  (`sum_inv_card_restCommon_le`), which is (12) as `ℓ W₀ ≤ M |𝒱|`;
* `firstVec` (coordinate `some 0` true; `posIn = S₀ ∩ B`):
  `(2^p − 1) Σ_{x ∈ 𝒱} 1/|S₀ ∩ B| ≤ |𝒩|` (`sum_inv_card_first_le`), which with the
  per-configuration bound is (13) as `(2^p − 1) ℓ W₁ ≤ 2 M |𝒱|`.

Together, `ℓ W ≤ M |𝒱| + 2 (2^p − 1) M |𝒱| = M² |𝒱|`. This replaces the joint law (14) of the
plan's §2.5 by the transport bijection and the per-configuration bound. Nothing divides by
`2^p − 1`, so `p = 0` needs no special case; divisions are by `|A(x)|`, `|w(x)|`, `|S₀ ∩ B|` and
`|Q|` only where they are proved positive, and `B = ∅` gives `𝒱 = ∅`.

Source: [RY15] A. Rao and A. Yehudayoff, *Simplified lower bounds on the multiparty
communication complexity of disjointness*, CCC 2015 (ECCC TR14-060, revision 1, Appendix B).
-/

namespace CommunicationComplexity.NOF.DisjDet.BlockPair

open Finset
open scoped BigOperators

variable {U : Type}

/-! ### Basic facts -/

theorem mem_blockValid [Fintype U] [DecidableEq U] {q : ℕ} (B : Finset U) (x : Inp q U) :
    x ∈ (blockValid B : Finset (Inp q U)) ↔
      (∀ u, u ∉ B → ∀ j, x j u = false) ∧ (common x B).card = 1 := by
  rw [blockValid_def, mem_validSet]
  simp

theorem mem_common {q : ℕ} (x : Inp q U) (B : Finset U) (u : U) :
    u ∈ common x B ↔ u ∈ B ∧ ∀ j : Fin q, x (some j) u = true := by
  rw [common_def, mem_filter]

theorem mem_restCommon {p : ℕ} (x : Inp (p + 1) U) (B : Finset U) (u : U) :
    u ∈ restCommon x B ↔ u ∈ B ∧ ∀ j : Fin p, x (some j.succ) u = true := by
  rw [restCommon_def, mem_filter]

theorem restCommon_subset {p : ℕ} (x : Inp (p + 1) U) (B : Finset U) :
    restCommon x B ⊆ B := by
  rw [restCommon_def]
  exact filter_subset _ _

/-- A common element is an element of `restCommon` in player `some 0`'s set. -/
theorem mem_common_iff_restCommon {p : ℕ} (x : Inp (p + 1) U) (B : Finset U) (u : U) :
    u ∈ common x B ↔ x (some 0) u = true ∧ u ∈ restCommon x B := by
  rw [mem_common, mem_restCommon, Fin.forall_fin_succ]
  tauto

theorem withFirst_zero {p : ℕ} (x : Inp (p + 1) U) (s : U → Bool) :
    withFirst x s (some 0) = s := by
  rw [withFirst_def, Function.update_self]

theorem withFirst_succ {p : ℕ} (x : Inp (p + 1) U) (s : U → Bool) (j : Fin p) :
    withFirst x s (some j.succ) = x (some j.succ) := by
  rw [withFirst_def, Function.update_of_ne (by simp [Fin.succ_ne_zero])]

theorem withFirst_withFirst {p : ℕ} (x : Inp (p + 1) U) (s s' : U → Bool) :
    withFirst (withFirst x s) s' = withFirst x s' := by
  rw [withFirst_def, withFirst_def, withFirst_def, Function.update_idem]

theorem withFirst_self {p : ℕ} (x : Inp (p + 1) U) : withFirst x (x (some 0)) = x := by
  rw [withFirst_def, Function.update_eq_self]

/-- `restCommon` ignores player `some 0`. -/
theorem restCommon_withFirst {p : ℕ} (x : Inp (p + 1) U) (s : U → Bool) (B : Finset U) :
    restCommon (withFirst x s) B = restCommon x B := by
  ext u
  simp only [mem_restCommon, withFirst_succ]

theorem mem_common_withFirst {p : ℕ} (x : Inp (p + 1) U) (s : U → Bool) (B : Finset U)
    (u : U) : u ∈ common (withFirst x s) B ↔ s u = true ∧ u ∈ restCommon x B := by
  rw [mem_common_iff_restCommon, withFirst_zero, restCommon_withFirst]

/-- `firstChoices` ignores player `some 0`. -/
theorem firstChoices_withFirst [Fintype U] [DecidableEq U] {p : ℕ} (x : Inp (p + 1) U)
    (s : U → Bool) (B : Finset U) : firstChoices (withFirst x s) B = firstChoices x B := by
  ext s'
  rw [mem_firstChoices, mem_firstChoices, withFirst_withFirst]

/-- A one-element `common` is the singleton of any of its elements. -/
theorem common_eq_singleton {q : ℕ} {x : Inp q U} {B : Finset U} {c : U}
    (h1 : (common x B).card = 1) (hc : c ∈ common x B) : common x B = {c} := by
  obtain ⟨a, ha⟩ := card_eq_one.mp h1
  rw [ha, mem_singleton] at hc
  rw [ha, hc]

/-! ### Membership vectors and the transport lemma -/

/-- The membership vector of `u`: which players' sets contain `u`. -/
def vec {q : ℕ} (x : Inp q U) (u : U) : Option (Fin q) → Bool := fun j => x j u

/-- `x` with the membership vector of `c` replaced by `v`. -/
def upd [DecidableEq U] {q : ℕ} (x : Inp q U) (c : U) (v : Option (Fin q) → Bool) :
    Inp q U :=
  fun j u => if u = c then v j else x j u

/-- The membership vectors with every constrained coordinate `true`. -/
def fullVec (q : ℕ) : Finset (Option (Fin q) → Bool) :=
  univ.filter fun v => ∀ j : Fin q, v (some j) = true

/-- The configurations supported in `B` with no common element. -/
def noCommon [Fintype U] [DecidableEq U] {q : ℕ} (B : Finset U) : Finset (Inp q U) :=
  univ.filter fun y => (∀ u, u ∉ B → ∀ j, y j u = false) ∧ common y B = ∅

/-- The elements of `B` whose membership vector lies in `P`. -/
def posIn {q : ℕ} (x : Inp q U) (B : Finset U) (P : Finset (Option (Fin q) → Bool)) :
    Finset U :=
  B.filter fun u => vec x u ∈ P

theorem mem_fullVec {q : ℕ} (v : Option (Fin q) → Bool) :
    v ∈ fullVec q ↔ ∀ j : Fin q, v (some j) = true := by
  rw [fullVec, mem_filter]
  simp

theorem mem_common_vec {q : ℕ} (x : Inp q U) (B : Finset U) (u : U) :
    u ∈ common x B ↔ u ∈ B ∧ vec x u ∈ fullVec q := by
  rw [mem_common, mem_fullVec]
  rfl

theorem vec_upd [DecidableEq U] {q : ℕ} (x : Inp q U) (c : U) (v : Option (Fin q) → Bool)
    (u : U) : vec (upd x c v) u = if u = c then v else vec x u := by
  funext j
  by_cases h : u = c <;> simp [vec, upd, h]

theorem vec_upd_self [DecidableEq U] {q : ℕ} (x : Inp q U) (c : U)
    (v : Option (Fin q) → Bool) : vec (upd x c v) c = v := by
  rw [vec_upd, ite_eq_left rfl]

theorem upd_upd_vec [DecidableEq U] {q : ℕ} (x : Inp q U) (c : U)
    (v : Option (Fin q) → Bool) : upd (upd x c v) c (vec x c) = x := by
  funext j u
  by_cases h : u = c
  · subst h; simp [upd, vec]
  · simp [upd, h]

theorem upd_supported [DecidableEq U] {q : ℕ} {x : Inp q U} {B : Finset U} {c : U}
    (hx : ∀ u, u ∉ B → ∀ j, x j u = false) (hc : c ∈ B) (v : Option (Fin q) → Bool) :
    ∀ u, u ∉ B → ∀ j, upd x c v j u = false := by
  intro u hu j
  have huc : u ≠ c := fun h => hu (h ▸ hc)
  simp only [upd, huc, ite_false]
  exact hx u hu j

/-- **Transport.** For `fullVec q ⊆ P`, replacing the membership vector of the common element
of a valid configuration by a vector of `P ∖ fullVec q` is a bijection
`(x, c(x), v) ↦ (upd x c(x) v, c(x), vec x c(x))` onto the triples `(y, c, a)` with `y` without
common element, `c ∈ posIn y B P` and `a ∈ fullVec q`; its inverse has the same form. It
preserves `posIn · B P`. -/
theorem transport [Fintype U] [DecidableEq U] {q : ℕ} (B : Finset U)
    (P : Finset (Option (Fin q) → Bool)) (hP : fullVec q ⊆ P) (φ : Finset U → ℝ) :
    ((P \ fullVec q).card : ℝ) *
        ∑ x ∈ (blockValid B : Finset (Inp q U)), φ (posIn x B P) =
      ((fullVec q).card : ℝ) *
        ∑ y ∈ (noCommon B : Finset (Inp q U)), ∑ _c ∈ posIn y B P, φ (posIn y B P) := by
  have hL : ((P \ fullVec q).card : ℝ) *
      ∑ x ∈ (blockValid B : Finset (Inp q U)), φ (posIn x B P) =
      ∑ x ∈ (blockValid B : Finset (Inp q U)),
        ∑ _z ∈ common x B ×ˢ (P \ fullVec q), φ (posIn x B P) := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_const, card_product, ((mem_blockValid B x).mp hx).2, one_mul, nsmul_eq_mul]
  have hR : ((fullVec q).card : ℝ) *
      ∑ y ∈ (noCommon B : Finset (Inp q U)), ∑ _c ∈ posIn y B P, φ (posIn y B P) =
      ∑ y ∈ (noCommon B : Finset (Inp q U)),
        ∑ _z ∈ posIn y B P ×ˢ fullVec q, φ (posIn y B P) := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_const, sum_const, card_product, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  rw [hL, hR, sum_sigma', sum_sigma']
  refine sum_nbij' (fun z => ⟨upd z.1 z.2.1 z.2.2, (z.2.1, vec z.1 z.2.1)⟩)
    (fun z => ⟨upd z.1 z.2.1 z.2.2, (z.2.1, vec z.1 z.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · -- the forward map lands among the triples `(y, c, a)`
    rintro ⟨x, c, v⟩ hz
    simp only [mem_sigma, mem_product, mem_sdiff] at hz
    obtain ⟨hx, hc, hvP, hvF⟩ := hz
    obtain ⟨hxs, hx1⟩ := (mem_blockValid B x).mp hx
    have hcs := common_eq_singleton hx1 hc
    have hcB := (mem_common_vec x B c).mp hc
    simp only [mem_sigma, mem_product, noCommon, mem_filter, mem_univ, true_and]
    refine ⟨⟨upd_supported hxs hcB.1 v, ?_⟩, ?_, hcB.2⟩
    · rw [eq_empty_iff_forall_notMem]
      intro u hu
      rw [mem_common_vec, vec_upd] at hu
      by_cases huc : u = c
      · rw [ite_eq_left huc] at hu; exact hvF hu.2
      · rw [ite_eq_right huc] at hu
        have : u ∈ common x B := (mem_common_vec x B u).mpr hu
        rw [hcs, mem_singleton] at this
        exact huc this
    · rw [posIn, mem_filter, vec_upd_self]; exact ⟨hcB.1, hvP⟩
  · -- the backward map lands among the triples `(x, c(x), v)`
    rintro ⟨y, c, a⟩ hz
    simp only [mem_sigma, mem_product, noCommon, mem_filter, mem_univ, true_and] at hz
    obtain ⟨⟨hys, hy0⟩, hc, ha⟩ := hz
    rw [posIn, mem_filter] at hc
    have hcom : common (upd y c a) B = {c} := by
      ext u
      rw [mem_common_vec, vec_upd, mem_singleton]
      by_cases huc : u = c
      · subst huc; simp [hc.1, ha]
      · rw [ite_eq_right huc]
        simp only [huc, iff_false, not_and]
        intro huB hu
        have : u ∈ common y B := (mem_common_vec y B u).mpr ⟨huB, hu⟩
        rw [hy0] at this
        exact notMem_empty u this
    simp only [mem_sigma, mem_product, mem_sdiff]
    refine ⟨(mem_blockValid B _).mpr ⟨upd_supported hys hc.1 a, by rw [hcom, card_singleton]⟩,
      by rw [hcom]; exact mem_singleton_self c, hc.2, fun hF => ?_⟩
    have : c ∈ common y B := (mem_common_vec y B c).mpr ⟨hc.1, hF⟩
    rw [hy0] at this
    exact notMem_empty c this
  · rintro ⟨x, c, v⟩ _
    simp [upd_upd_vec, vec_upd_self]
  · rintro ⟨y, c, a⟩ _
    simp [upd_upd_vec, vec_upd_self]
  · -- the weight is preserved
    rintro ⟨x, c, v⟩ hz
    simp only [mem_sigma, mem_product, mem_sdiff] at hz
    obtain ⟨_, hc, hvP, _⟩ := hz
    have hcF := ((mem_common_vec x B c).mp hc).2
    congr 1
    ext u
    rw [posIn, posIn, mem_filter, mem_filter, vec_upd]
    by_cases huc : u = c
    · subst huc; simp [hvP, hP hcF]
    · rw [ite_eq_right huc]

/-! ### Counting membership vectors -/

/-- The vectors whose coordinates `some 1, …, some p` are `true`. -/
def restVec (p : ℕ) : Finset (Option (Fin (p + 1)) → Bool) :=
  univ.filter fun v => ∀ j : Fin p, v (some j.succ) = true

/-- The vectors whose coordinate `some 0` is `true`. -/
def firstVec (p : ℕ) : Finset (Option (Fin (p + 1)) → Bool) :=
  univ.filter fun v => v (some 0) = true

/-- Two full vectors: the free coordinate is arbitrary. -/
theorem card_fullVec (q : ℕ) : (fullVec q).card = 2 := by
  have h : fullVec q = (univ : Finset Bool).image fun b j => Option.elim j b fun _ => true := by
    ext v
    rw [mem_fullVec, mem_image]
    constructor
    · intro h
      refine ⟨v none, mem_univ _, funext fun j => ?_⟩
      cases j with
      | none => rfl
      | some j => exact (h j).symm
    · rintro ⟨b, -, rfl⟩ j
      rfl
  rw [h, card_image_of_injective _ fun b b' hb => congrFun hb none]
  rfl

theorem card_univ_vec (p : ℕ) :
    (univ : Finset (Option (Fin (p + 1)) → Bool)).card = 2 ^ (p + 2) := by
  simp

theorem fullVec_subset_restVec (p : ℕ) : fullVec (p + 1) ⊆ restVec p := by
  intro v hv
  rw [mem_fullVec] at hv
  rw [restVec, mem_filter]
  exact ⟨mem_univ _, fun j => hv j.succ⟩

theorem fullVec_subset_firstVec (p : ℕ) : fullVec (p + 1) ⊆ firstVec p := by
  intro v hv
  rw [mem_fullVec] at hv
  rw [firstVec, mem_filter]
  exact ⟨mem_univ _, hv 0⟩

/-- Half of the vectors have coordinate `some 0` true (flip that coordinate). -/
theorem card_firstVec (p : ℕ) : (firstVec p).card = 2 ^ (p + 1) := by
  have hflip : (firstVec p).card =
      ((univ : Finset (Option (Fin (p + 1)) → Bool)).filter
        fun v => ¬ v (some 0) = true).card := by
    refine card_nbij' (fun v => Function.update v (some 0) false)
      (fun v => Function.update v (some 0) true) ?_ ?_ ?_ ?_
    · intro v _; simp
    · intro v _; simp [firstVec]
    · intro v hv
      rw [mem_coe, firstVec, mem_filter] at hv
      simp [Function.update_idem, ← hv.2]
    · intro v hv
      rw [mem_coe, mem_filter, Bool.not_eq_true] at hv
      simp [Function.update_idem, ← hv.2]
  have h := card_filter_add_card_filter_not
    (s := (univ : Finset (Option (Fin (p + 1)) → Bool))) (fun v => v (some 0) = true)
  rw [card_univ_vec, ← firstVec, ← hflip] at h
  rw [pow_succ] at h ⊢
  omega

/-- `|restVec p ∖ fullVec| = |fullVec|`: set coordinate `some 0` to `false`. -/
theorem card_restVec_sdiff (p : ℕ) :
    (restVec p \ fullVec (p + 1)).card = (fullVec (p + 1)).card := by
  symm
  refine card_nbij' (fun v => Function.update v (some 0) false)
    (fun v => Function.update v (some 0) true) ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_coe, mem_fullVec] at hv
    rw [mem_coe, mem_sdiff, restVec, mem_filter, mem_fullVec]
    refine ⟨⟨mem_univ _, fun j => ?_⟩, fun h => ?_⟩
    · dsimp only
      rw [Function.update_of_ne (by simp [Fin.succ_ne_zero])]; exact hv j.succ
    · have := h 0
      simp at this
  · intro v hv
    rw [mem_coe, mem_sdiff, restVec, mem_filter, mem_fullVec] at hv
    rw [mem_coe, mem_fullVec]
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · dsimp only
      rw [Function.update_of_ne (by simp [Fin.succ_ne_zero])]; exact hv.1.2 j
  · intro v hv
    rw [mem_coe, mem_fullVec] at hv
    simp [Function.update_idem, ← hv 0]
  · intro v hv
    rw [mem_coe, mem_sdiff, restVec, mem_filter, mem_fullVec] at hv
    have h0 : v (some 0) = false := by
      by_contra h
      rw [Bool.not_eq_false] at h
      exact hv.2 fun j => Fin.cases h (fun j => hv.1.2 j) j
    simp [Function.update_idem, ← h0]

/-- `|firstVec p ∖ fullVec| = (2^p − 1) |fullVec|`. -/
theorem card_firstVec_sdiff (p : ℕ) :
    ((firstVec p \ fullVec (p + 1)).card : ℝ) =
      ((2 : ℝ) ^ p - 1) * (fullVec (p + 1)).card := by
  have h := card_sdiff_add_card_eq_card (fullVec_subset_firstVec p)
  rw [card_firstVec, card_fullVec] at h
  rw [card_fullVec]
  have h' : ((firstVec p \ fullVec (p + 1)).card : ℝ) + 2 = 2 ^ (p + 1) := by
    exact_mod_cast h
  rw [pow_succ] at h'
  push_cast
  linarith

/-- `|vectors ∖ fullVec| = (2^{p+1} − 1) |fullVec|`. -/
theorem card_univ_sdiff (p : ℕ) :
    (((univ : Finset (Option (Fin (p + 1)) → Bool)) \ fullVec (p + 1)).card : ℝ) =
      ((2 : ℝ) ^ (p + 1) - 1) * (fullVec (p + 1)).card := by
  have h := card_sdiff_add_card_eq_card (subset_univ (fullVec (p + 1)))
  rw [card_univ_vec, card_fullVec] at h
  rw [card_fullVec]
  have h' : (((univ : Finset (Option (Fin (p + 1)) → Bool)) \ fullVec (p + 1)).card : ℝ) + 2 =
      2 ^ (p + 2) := by exact_mod_cast h
  rw [pow_succ, pow_succ] at h'
  rw [pow_succ]
  push_cast
  linarith

/-! ### The global counts -/

theorem posIn_restVec {p : ℕ} (x : Inp (p + 1) U) (B : Finset U) :
    posIn x B (restVec p) = restCommon x B := by
  ext u
  simp [posIn, restVec, vec, mem_restCommon]

theorem posIn_firstVec {p : ℕ} (x : Inp (p + 1) U) (B : Finset U) :
    posIn x B (firstVec p) = B.filter fun u => x (some 0) u = true := by
  ext u
  simp [posIn, firstVec, vec]

theorem posIn_univ {q : ℕ} (x : Inp q U) (B : Finset U) : posIn x B univ = B := by
  ext u
  simp [posIn]

/-- Each inner sum `Σ_{c ∈ X} 1/|X|` is `0` (for `X = ∅`) or `1`. -/
theorem sum_sum_inv_card_le {α : Type} (N : Finset α) (X : α → Finset U) :
    ∑ y ∈ N, ∑ _c ∈ X y, 1 / ((X y).card : ℝ) ≤ N.card := by
  have hN : (N.card : ℝ) = ∑ _y ∈ N, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
  rw [hN]
  refine sum_le_sum fun y _ => ?_
  rcases (X y).eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
    exact zero_le_one
  · have h0 : ((X y).card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
    rw [sum_const, nsmul_eq_mul, mul_one_div_cancel h0]

/-- `ℓ |𝒩| = (2^{p+1} − 1) |𝒱|`, where `𝒩 = noCommon B`. -/
theorem card_mul_card_noCommon [Fintype U] [DecidableEq U] (p : ℕ) (B : Finset U) :
    (B.card : ℝ) * ((noCommon B : Finset (Inp (p + 1) U)).card : ℝ) =
      ((2 : ℝ) ^ (p + 1) - 1) * ((blockValid B : Finset (Inp (p + 1) U)).card : ℝ) := by
  have h := transport (q := p + 1) B univ (subset_univ _) fun _ => (1 : ℝ)
  simp only [posIn_univ, sum_const, nsmul_eq_mul, mul_one, card_univ_sdiff] at h
  have hf : ((fullVec (p + 1)).card : ℝ) ≠ 0 := by rw [card_fullVec]; norm_num
  apply mul_left_cancel₀ hf
  linear_combination -h

/-- **(12), the count**: `Σ_{x ∈ 𝒱} 1/|w(x)| ≤ |𝒩|`. -/
theorem sum_inv_card_restCommon_le [Fintype U] [DecidableEq U] (p : ℕ) (B : Finset U) :
    ∑ x ∈ (blockValid B : Finset (Inp (p + 1) U)), 1 / ((restCommon x B).card : ℝ) ≤
      ((noCommon B : Finset (Inp (p + 1) U)).card : ℝ) := by
  have h := transport (q := p + 1) B (restVec p) (fullVec_subset_restVec p)
    fun X => 1 / (X.card : ℝ)
  simp only [posIn_restVec, card_restVec_sdiff] at h
  have hf : ((fullVec (p + 1)).card : ℝ) ≠ 0 := by rw [card_fullVec]; norm_num
  rw [mul_left_cancel₀ hf h]
  exact sum_sum_inv_card_le _ _

/-- **(13), the count**: `(2^p − 1) Σ_{x ∈ 𝒱} 1/|S₀(x) ∩ B| ≤ |𝒩|`. -/
theorem sum_inv_card_first_le [Fintype U] [DecidableEq U] (p : ℕ) (B : Finset U) :
    ((2 : ℝ) ^ p - 1) * ∑ x ∈ (blockValid B : Finset (Inp (p + 1) U)),
        1 / ((B.filter fun u => x (some 0) u = true).card : ℝ) ≤
      ((noCommon B : Finset (Inp (p + 1) U)).card : ℝ) := by
  have h := transport (q := p + 1) B (firstVec p) (fullVec_subset_firstVec p)
    fun X => 1 / (X.card : ℝ)
  simp only [posIn_firstVec, card_firstVec_sdiff] at h
  have hf : (0 : ℝ) < (fullVec (p + 1)).card := by rw [card_fullVec]; norm_num
  have hle := sum_sum_inv_card_le (noCommon B : Finset (Inp (p + 1) U))
    fun y => B.filter fun u => y (some 0) u = true
  have h' : (fullVec (p + 1)).card * (((2 : ℝ) ^ p - 1) *
      ∑ x ∈ (blockValid B : Finset (Inp (p + 1) U)),
        1 / ((B.filter fun u => x (some 0) u = true).card : ℝ)) ≤
      (fullVec (p + 1)).card * ((noCommon B : Finset (Inp (p + 1) U)).card : ℝ) := by
    rw [← mul_assoc, mul_comm _ ((2 : ℝ) ^ p - 1), h]
    exact mul_le_mul_of_nonneg_left hle hf.le
  exact le_of_mul_le_mul_left h' hf

/-! ### Subsets of a block -/

/-- The indicator function of a finset. -/
def ind [DecidableEq U] (T : Finset U) : U → Bool := fun u => decide (u ∈ T)

theorem ind_filter [DecidableEq U] {B : Finset U} {s : U → Bool}
    (hs : ∀ u, u ∉ B → s u = false) : ind (B.filter fun u => s u = true) = s := by
  funext u
  by_cases hu : u ∈ B
  · by_cases h : s u = true <;> simp [ind, hu, h]
  · simp [ind, hu, hs u hu]

theorem filter_ind [DecidableEq U] {B T : Finset U} (hT : T ⊆ B) :
    (B.filter fun u => ind T u = true) = T := by
  ext u
  simp only [mem_filter, ind, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩

theorem common_withFirst_ind [DecidableEq U] {p : ℕ} (x : Inp (p + 1) U) (B T : Finset U) :
    common (withFirst x (ind T)) B = T ∩ restCommon x B := by
  ext u
  rw [mem_common_withFirst, mem_inter]
  simp [ind]

/-- Sums over `firstChoices x B` are sums over the subsets `T ⊆ B` meeting `restCommon x B` in
exactly one point. -/
theorem sum_firstChoices [Fintype U] [DecidableEq U] {p : ℕ} (x : Inp (p + 1) U)
    (B : Finset U) (g : (U → Bool) → ℝ) :
    ∑ s ∈ firstChoices x B, g s =
      ∑ T ∈ B.powerset.filter (fun T => (T ∩ restCommon x B).card = 1), g (ind T) := by
  refine sum_nbij' (fun s => B.filter fun u => s u = true) ind ?_ ?_ ?_ ?_ ?_
  · intro s hs
    rw [mem_firstChoices] at hs
    rw [mem_filter, mem_powerset]
    refine ⟨filter_subset _ _, ?_⟩
    rw [← hs.2, ← common_withFirst_ind, ind_filter hs.1]
  · intro T hT
    rw [mem_filter, mem_powerset] at hT
    rw [mem_firstChoices, common_withFirst_ind]
    refine ⟨fun u hu => ?_, hT.2⟩
    simp only [ind, decide_eq_false_iff_not]
    exact fun h => hu (hT.1 h)
  · intro s hs
    exact ind_filter ((mem_firstChoices x B s).mp hs).1
  · intro T hT
    exact filter_ind (mem_powerset.mp (mem_filter.mp hT).1)
  · intro s hs
    rw [ind_filter ((mem_firstChoices x B s).mp hs).1]

theorem insert_inter_eq [DecidableEq U] {B w P : Finset U} {c : U} (hc : c ∈ w)
    (hP : P ⊆ B \ w) : insert c P ∩ w = {c} := by
  ext u
  simp only [mem_inter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h | h, hw⟩
    · exact h
    · exact absurd hw (mem_sdiff.mp (hP h)).2
  · rintro rfl
    exact ⟨Or.inl rfl, hc⟩

theorem insert_sdiff_eq [DecidableEq U] {B w P : Finset U} {c : U} (hc : c ∈ w)
    (hP : P ⊆ B \ w) : insert c P \ w = P := by
  ext u
  simp only [mem_sdiff, mem_insert]
  constructor
  · rintro ⟨h | h, hw⟩
    · exact absurd (h ▸ hc) hw
    · exact h
  · intro h
    exact ⟨Or.inr h, (mem_sdiff.mp (hP h)).2⟩

/-- The subsets of `B` meeting `w ⊆ B` in exactly one point are the sets `insert c P` with
`c ∈ w` and `P ⊆ B ∖ w`. -/
theorem sum_filter_card_inter_eq_one [DecidableEq U] (B w : Finset U) (hw : w ⊆ B)
    (F : Finset U → ℝ) :
    ∑ T ∈ B.powerset.filter (fun T => (T ∩ w).card = 1), F T =
      ∑ c ∈ w, ∑ P ∈ (B \ w).powerset, F (insert c P) := by
  rw [← sum_product']
  symm
  refine sum_bij (fun z _ => insert z.1 z.2) ?_ ?_ ?_ ?_
  · rintro ⟨c, P⟩ hz
    rw [mem_product, mem_powerset] at hz
    rw [mem_filter, mem_powerset, insert_inter_eq hz.1 hz.2, card_singleton]
    exact ⟨insert_subset (hw hz.1) (hz.2.trans sdiff_subset), rfl⟩
  · rintro ⟨c, P⟩ hz ⟨c', P'⟩ hz' h
    rw [mem_product, mem_powerset] at hz hz'
    have h1 := congrArg (· ∩ w) h
    have h2 := congrArg (· \ w) h
    simp only [insert_inter_eq hz.1 hz.2, insert_inter_eq hz'.1 hz'.2,
      insert_sdiff_eq hz.1 hz.2, insert_sdiff_eq hz'.1 hz'.2, singleton_inj] at h1 h2
    rw [h1, h2]
  · intro T hT
    rw [mem_filter, mem_powerset] at hT
    obtain ⟨c, hc⟩ := card_eq_one.mp hT.2
    have hcT : c ∈ T ∩ w := by rw [hc]; exact mem_singleton_self c
    refine ⟨(c, T \ w), ?_, ?_⟩
    · rw [mem_product, mem_powerset]
      exact ⟨(mem_inter.mp hcT).2, sdiff_subset_sdiff hT.1 le_rfl⟩
    · ext u
      simp only [mem_insert, mem_sdiff]
      constructor
      · rintro (rfl | h)
        · exact (mem_inter.mp hcT).1
        · exact h.1
      · intro hu
        by_cases huw : u ∈ w
        · left
          have : u ∈ T ∩ w := mem_inter.mpr ⟨hu, huw⟩
          rwa [hc, mem_singleton] at this
        · exact Or.inr ⟨hu, huw⟩
  · intro z _
    rfl

/-- The subsets of a disjoint union split into a subset of each part. -/
theorem sum_powerset_union [DecidableEq U] (X Y : Finset U) (h : Disjoint X Y)
    (F : Finset U → ℝ) :
    ∑ P ∈ (X ∪ Y).powerset, F P =
      ∑ P₁ ∈ X.powerset, ∑ P₂ ∈ Y.powerset, F (P₁ ∪ P₂) := by
  rw [← sum_product']
  have hsplit : ∀ P ⊆ X ∪ Y, P ∩ X ∪ P ∩ Y = P := fun P hP => by
    rw [← inter_union_distrib_left, inter_eq_left.mpr hP]
  refine sum_nbij' (fun P => (P ∩ X, P ∩ Y)) (fun z => z.1 ∪ z.2) ?_ ?_ ?_ ?_ ?_
  · intro P _
    rw [mem_product, mem_powerset, mem_powerset]
    exact ⟨inter_subset_right, inter_subset_right⟩
  · rintro ⟨P₁, P₂⟩ hz
    rw [mem_product, mem_powerset, mem_powerset] at hz
    rw [mem_powerset]
    exact union_subset_union hz.1 hz.2
  · intro P hP
    exact hsplit P (mem_powerset.mp hP)
  · rintro ⟨P₁, P₂⟩ hz
    rw [mem_product, mem_powerset, mem_powerset] at hz
    have h1 : (P₁ ∪ P₂) ∩ X = P₁ := by
      rw [union_inter_distrib_right, inter_eq_left.mpr hz.1,
        disjoint_iff_inter_eq_empty.mp (h.symm.mono_left hz.2), union_empty]
    have h2 : (P₁ ∪ P₂) ∩ Y = P₂ := by
      rw [union_inter_distrib_right, inter_eq_left.mpr hz.2,
        disjoint_iff_inter_eq_empty.mp (h.mono_left hz.1), empty_union]
    simp only [h1, h2]
  · intro P hP
    simp only [hsplit P (mem_powerset.mp hP)]

/-- Complementation is a bijection of `T.powerset`. -/
theorem sum_powerset_sdiff [DecidableEq U] (T : Finset U) (h : Finset U → ℝ) :
    ∑ P ∈ T.powerset, h (T \ P) = ∑ R ∈ T.powerset, h R := by
  refine sum_nbij' (fun P => T \ P) (fun R => T \ R) ?_ ?_ ?_ ?_ ?_
  · intro P _; exact mem_powerset.mpr sdiff_subset
  · intro R _; exact mem_powerset.mpr sdiff_subset
  · intro P hP; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hP)
  · intro R hR; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hR)
  · intro P _; rfl

/-- `(t + 1) Σ_{R ⊆ T} 1/(|R| + 1) ≤ 2^{t+1}` for `t = |T|`, from
`(t + 1) C(t, m) = C(t + 1, m + 1) (m + 1)`. -/
theorem card_add_one_mul_sum_le (T : Finset U) :
    ((T.card : ℝ) + 1) * ∑ R ∈ T.powerset, 1 / ((R.card : ℝ) + 1) ≤ 2 ^ (T.card + 1) := by
  rw [sum_powerset_apply_card (fun m => 1 / ((m : ℝ) + 1)), mul_sum]
  have hterm : ∀ m ∈ range (T.card + 1),
      ((T.card : ℝ) + 1) * ((T.card.choose m) • (1 / ((m : ℝ) + 1))) =
        ((T.card + 1).choose (m + 1) : ℝ) := by
    intro m _
    have h' : ((T.card : ℝ) + 1) * (T.card.choose m : ℝ) =
        ((T.card + 1).choose (m + 1) : ℝ) * ((m : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq T.card m
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [nsmul_eq_mul, ← mul_assoc, h', mul_assoc, mul_one_div_cancel hm, mul_one]
  rw [sum_congr rfl hterm]
  have hs := Nat.sum_range_choose (T.card + 1)
  rw [sum_range_succ', Nat.choose_zero_right] at hs
  have hs' : (∑ m ∈ range (T.card + 1), ((T.card + 1).choose (m + 1) : ℝ)) + 1 =
      2 ^ (T.card + 1) := by exact_mod_cast hs
  linarith

/-- **The binomial bound**: for `T₀ ⊆ D`,
`(|T₀| + 1) Σ_{P ⊆ D} 1/(|T₀ ∖ P| + 1) ≤ 2 · 2^{|D|}`. -/
theorem card_add_one_mul_sum_sdiff_le [DecidableEq U] (T₀ D : Finset U) (h : T₀ ⊆ D) :
    ((T₀.card : ℝ) + 1) * ∑ P ∈ D.powerset, 1 / (((T₀ \ P).card : ℝ) + 1) ≤
      2 * 2 ^ D.card := by
  have hsplit : ∑ P ∈ D.powerset, 1 / (((T₀ \ P).card : ℝ) + 1) =
      2 ^ (D \ T₀).card * ∑ R ∈ T₀.powerset, 1 / ((R.card : ℝ) + 1) := by
    conv_lhs => rw [← union_sdiff_of_subset h]
    rw [sum_powerset_union _ _ disjoint_sdiff]
    have hin : ∀ P₁ ∈ T₀.powerset, ∑ P₂ ∈ (D \ T₀).powerset,
        1 / (((T₀ \ (P₁ ∪ P₂)).card : ℝ) + 1) =
        2 ^ (D \ T₀).card * (1 / (((T₀ \ P₁).card : ℝ) + 1)) := by
      intro P₁ _
      have heq : ∀ P₂ ∈ (D \ T₀).powerset, T₀ \ (P₁ ∪ P₂) = T₀ \ P₁ := by
        intro P₂ hP₂
        rw [mem_powerset] at hP₂
        ext u
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hu, hn⟩
          exact ⟨hu, fun h' => hn (Or.inl h')⟩
        · rintro ⟨hu, hn⟩
          refine ⟨hu, ?_⟩
          rintro (h' | h')
          · exact hn h'
          · exact (mem_sdiff.mp (hP₂ h')).2 hu
      rw [sum_congr rfl fun P₂ hP₂ => by rw [heq P₂ hP₂], sum_const, card_powerset,
        nsmul_eq_mul]
      push_cast
      ring
    rw [sum_congr rfl hin, ← mul_sum, sum_powerset_sdiff T₀ fun R => 1 / ((R.card : ℝ) + 1)]
  rw [hsplit]
  have hb := card_add_one_mul_sum_le T₀
  have hcard : (D \ T₀).card + T₀.card = D.card := card_sdiff_add_card_eq_card h
  calc ((T₀.card : ℝ) + 1) * (2 ^ (D \ T₀).card * ∑ R ∈ T₀.powerset, 1 / ((R.card : ℝ) + 1))
      = 2 ^ (D \ T₀).card * (((T₀.card : ℝ) + 1) *
          ∑ R ∈ T₀.powerset, 1 / ((R.card : ℝ) + 1)) := by ring
    _ ≤ 2 ^ (D \ T₀).card * 2 ^ (T₀.card + 1) := by gcongr
    _ = 2 * 2 ^ D.card := by rw [← hcard, ← pow_add]; ring

/-! ### The sums over replacements, for one valid configuration -/

/-- `firstChoices x B` is parametrized by `c' ∈ w` and `P ⊆ B ∖ w`, with `w = restCommon x B`:
the replacement is `insert c' P`. -/
theorem sum_firstChoices_decomp [Fintype U] [DecidableEq U] {p : ℕ} (x : Inp (p + 1) U)
    (B : Finset U) (g : (U → Bool) → ℝ) :
    ∑ s ∈ firstChoices x B, g s =
      ∑ c' ∈ restCommon x B, ∑ P ∈ (B \ restCommon x B).powerset, g (ind (insert c' P)) := by
  rw [sum_firstChoices, sum_filter_card_inter_eq_one B _ (restCommon_subset x B)]

/-- `|A(x)| = |w| 2^{|B ∖ w|}`. -/
theorem card_firstChoices [Fintype U] [DecidableEq U] {p : ℕ} (x : Inp (p + 1) U)
    (B : Finset U) :
    ((firstChoices x B).card : ℝ) =
      (restCommon x B).card * 2 ^ (B \ restCommon x B).card := by
  have h := sum_firstChoices_decomp x B fun _ => (1 : ℝ)
  simp only [sum_const, card_powerset, nsmul_eq_mul, mul_one] at h
  rw [h]
  push_cast
  ring

theorem mem_restCommon_of_common {p : ℕ} {x : Inp (p + 1) U} {B : Finset U} {c : U}
    (hc : common x B = {c}) : c ∈ restCommon x B ∧ x (some 0) c = true := by
  have h : c ∈ common x B := by rw [hc]; exact mem_singleton_self c
  rw [mem_common_iff_restCommon] at h
  exact ⟨h.2, h.1⟩

theorem common_withFirst_insert [DecidableEq U] {p : ℕ} (x : Inp (p + 1) U) (B P : Finset U)
    {c' : U} (hc' : c' ∈ restCommon x B) (hP : P ∈ (B \ restCommon x B).powerset) :
    common (withFirst x (ind (insert c' P))) B = {c'} := by
  rw [common_withFirst_ind, insert_inter_eq hc' (mem_powerset.mp hP)]

/-- The number of replacements keeping the common element `c` is `2^{|B ∖ w|}`. -/
theorem sum_firstChoices_same [Fintype U] [DecidableEq U] {p : ℕ} {x : Inp (p + 1) U}
    {B : Finset U} {c : U} (hc : common x B = {c}) :
    ∑ s ∈ firstChoices x B, (if common x B = common (withFirst x s) B then (1 : ℝ) else 0) =
      2 ^ (B \ restCommon x B).card := by
  rw [sum_firstChoices_decomp]
  have h : ∀ c' ∈ restCommon x B, ∑ P ∈ (B \ restCommon x B).powerset,
      (if common x B = common (withFirst x (ind (insert c' P))) B then (1 : ℝ) else 0) =
      if c = c' then (2 : ℝ) ^ (B \ restCommon x B).card else 0 := by
    intro c' hc'
    have hP' : ∀ P ∈ (B \ restCommon x B).powerset,
        (if common x B = common (withFirst x (ind (insert c' P))) B then (1 : ℝ) else 0) =
          if c = c' then 1 else 0 := fun P hP => by
      simp only [common_withFirst_insert x B P hc' hP, hc, singleton_inj]
    rw [sum_congr rfl hP']
    by_cases h : c = c' <;> simp [h]
  rw [sum_congr rfl h, sum_ite_eq, ite_eq_left (mem_restCommon_of_common hc).1]

theorem filter_first_ind [DecidableEq U] {p : ℕ} (x : Inp (p + 1) U) (B T : Finset U) :
    (B.filter fun u => x (some 0) u = true ∧ ind T u = false) =
      (B.filter fun u => x (some 0) u = true) \ T := by
  ext u
  simp only [mem_filter, mem_sdiff, ind, decide_eq_false_iff_not]
  tauto

theorem filter_first_inter_restCommon [DecidableEq U] {p : ℕ} (x : Inp (p + 1) U)
    (B : Finset U) :
    (B.filter fun u => x (some 0) u = true) ∩ restCommon x B = common x B := by
  ext u
  rw [mem_inter, mem_filter, mem_common_iff_restCommon]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨restCommon_subset x B h.2, h.1⟩, h.2⟩⟩

/-- For `c' ≠ c`, with `S = S₀ ∩ B`: `S ∖ insert c' P = insert c ((S ∖ w) ∖ P)`, so this `Q`
has `|(S ∖ w) ∖ P| + 1` elements. -/
theorem card_Q [DecidableEq U] {p : ℕ} {x : Inp (p + 1) U} {B : Finset U} {c c' : U}
    (hc : common x B = {c}) (hc' : c' ∈ restCommon x B) (hne : c ≠ c') {P : Finset U}
    (hP : P ∈ (B \ restCommon x B).powerset) :
    ((B.filter fun u => x (some 0) u = true) \ insert c' P).card =
      (((B.filter fun u => x (some 0) u = true) \ restCommon x B) \ P).card + 1 := by
  rw [mem_powerset] at hP
  obtain ⟨hcw, hc0⟩ := mem_restCommon_of_common hc
  have hcB := restCommon_subset x B hcw
  have heq : (B.filter fun u => x (some 0) u = true) \ insert c' P =
      insert c (((B.filter fun u => x (some 0) u = true) \ restCommon x B) \ P) := by
    ext u
    simp only [mem_sdiff, mem_insert, mem_filter]
    constructor
    · rintro ⟨⟨huB, hu0⟩, hn⟩
      by_cases huw : u ∈ restCommon x B
      · left
        have : u ∈ common x B := (mem_common_iff_restCommon x B u).mpr ⟨hu0, huw⟩
        rwa [hc, mem_singleton] at this
      · exact Or.inr ⟨⟨⟨huB, hu0⟩, huw⟩, fun h => hn (Or.inr h)⟩
    · rintro (rfl | ⟨⟨⟨huB, hu0⟩, huw⟩, huP⟩)
      · refine ⟨⟨hcB, hc0⟩, ?_⟩
        rintro (h | h)
        · exact hne h
        · exact (mem_sdiff.mp (hP h)).2 hcw
      · refine ⟨⟨huB, hu0⟩, ?_⟩
        rintro (rfl | h)
        · exact huw hc'
        · exact huP h
  rw [heq, card_insert_of_notMem]
  intro h
  exact (mem_sdiff.mp (mem_sdiff.mp h).1).2 hcw

/-- The `Z = 1` part of the sum over replacements, before dividing by `|A(x)|`. -/
theorem sum_firstChoices_diff_le [Fintype U] [DecidableEq U] {p : ℕ} {x : Inp (p + 1) U}
    {B : Finset U} {c : U} (hc : common x B = {c}) :
    ∑ s ∈ firstChoices x B, (if common x B = common (withFirst x s) B then 0 else
        1 / ((B.filter fun u => x (some 0) u = true ∧ s u = false).card : ℝ)) ≤
      (restCommon x B).card * ∑ P ∈ (B \ restCommon x B).powerset,
        1 / (((((B.filter fun u => x (some 0) u = true) \ restCommon x B) \ P).card : ℝ) +
          1) := by
  rw [sum_firstChoices_decomp]
  have hR : ((restCommon x B).card : ℝ) * ∑ P ∈ (B \ restCommon x B).powerset,
        1 / (((((B.filter fun u => x (some 0) u = true) \ restCommon x B) \ P).card : ℝ) +
          1) =
      ∑ _c' ∈ restCommon x B, ∑ P ∈ (B \ restCommon x B).powerset,
        1 / (((((B.filter fun u => x (some 0) u = true) \ restCommon x B) \ P).card : ℝ) +
          1) := by
    rw [sum_const, nsmul_eq_mul]
  rw [hR]
  refine sum_le_sum fun c' hc' => sum_le_sum fun P hP => ?_
  simp only [common_withFirst_insert x B P hc' hP, hc, singleton_inj]
  by_cases h : c = c'
  · rw [ite_eq_left h]
    positivity
  · rw [ite_eq_right h, filter_first_ind, card_Q hc hc' h hP]
    push_cast
    exact le_rfl

/-- **(12), one configuration**: `Σ_{s ∈ A(x), Z = 0} 1/|A(x)| = 1/|w(x)|`. -/
theorem sum_same_div [Fintype U] [DecidableEq U] {p : ℕ} {x : Inp (p + 1) U}
    {B : Finset U} {c : U} (hc : common x B = {c}) :
    ∑ s ∈ firstChoices x B, (if common x B = common (withFirst x s) B then (1 : ℝ) else 0) /
        ((firstChoices x B).card : ℝ) = 1 / ((restCommon x B).card : ℝ) := by
  rw [← sum_div, sum_firstChoices_same hc, card_firstChoices]
  have hw : ((restCommon x B).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨c, (mem_restCommon_of_common hc).1⟩).ne'
  have h2 : (2 : ℝ) ^ (B \ restCommon x B).card ≠ 0 := by positivity
  field_simp

/-- **(13), one configuration**: `Σ_{s ∈ A(x), Z = 1} 1/(|Q| |A(x)|) ≤ 2/|S₀ ∩ B|`. -/
theorem sum_diff_div_le [Fintype U] [DecidableEq U] {p : ℕ} {x : Inp (p + 1) U}
    {B : Finset U} {c : U} (hc : common x B = {c}) :
    ∑ s ∈ firstChoices x B, (if common x B = common (withFirst x s) B then 0 else
        1 / ((B.filter fun u => x (some 0) u = true ∧ s u = false).card : ℝ)) /
        ((firstChoices x B).card : ℝ) ≤
      2 / ((B.filter fun u => x (some 0) u = true).card : ℝ) := by
  set S := B.filter fun u => x (some 0) u = true with hS
  set w := restCommon x B with hw
  rw [← sum_div, card_firstChoices]
  have h1 := sum_firstChoices_diff_le hc
  rw [← hS, ← hw] at h1
  have hT : S \ w ⊆ B \ w := sdiff_subset_sdiff (filter_subset _ _) le_rfl
  have h2 := card_add_one_mul_sum_sdiff_le (S \ w) (B \ w) hT
  have hScard : (S.card : ℝ) = ((S \ w).card : ℝ) + 1 := by
    have h := card_sdiff_add_card_inter S w
    rw [hS, hw, filter_first_inter_restCommon, hc, card_singleton] at h
    rw [hS, hw]
    exact_mod_cast h.symm
  have hwpos : (0 : ℝ) < w.card := by
    exact_mod_cast card_pos.mpr ⟨c, (mem_restCommon_of_common hc).1⟩
  have h2pos : (0 : ℝ) < 2 ^ (B \ w).card := by positivity
  have hSpos : (0 : ℝ) < S.card := by rw [hScard]; positivity
  rw [div_le_div_iff₀ (mul_pos hwpos h2pos) hSpos, hScard]
  set sP := ∑ P ∈ (B \ w).powerset, 1 / ((((S \ w) \ P).card : ℝ) + 1)
  have ht : (0 : ℝ) ≤ ((S \ w).card : ℝ) + 1 := by positivity
  calc (∑ s ∈ firstChoices x B, (if common x B = common (withFirst x s) B then 0 else
          1 / ((B.filter fun u => x (some 0) u = true ∧ s u = false).card : ℝ))) *
          (((S \ w).card : ℝ) + 1)
      ≤ (w.card * sP) * (((S \ w).card : ℝ) + 1) := mul_le_mul_of_nonneg_right h1 ht
    _ = w.card * ((((S \ w).card : ℝ) + 1) * sP) := by ring
    _ ≤ w.card * (2 * 2 ^ (B \ w).card) := mul_le_mul_of_nonneg_left h2 hwpos.le
    _ = 2 * (w.card * 2 ^ (B \ w).card) := by ring

/-! ### Symmetry -/

/-- On a valid configuration, player `some 0`'s own set is a valid replacement. -/
theorem self_mem_firstChoices [Fintype U] [DecidableEq U] {p : ℕ} {B : Finset U}
    {x : Inp (p + 1) U} (hx : x ∈ (blockValid B : Finset (Inp (p + 1) U))) :
    x (some 0) ∈ firstChoices x B := by
  rw [mem_blockValid] at hx
  rw [mem_firstChoices, withFirst_self]
  exact ⟨fun u hu => hx.1 u hu (some 0), hx.2⟩

theorem withFirst_mem_blockValid [Fintype U] [DecidableEq U] {p : ℕ} {B : Finset U}
    {x : Inp (p + 1) U} (hx : x ∈ (blockValid B : Finset (Inp (p + 1) U))) {s : U → Bool}
    (hs : s ∈ firstChoices x B) :
    withFirst x s ∈ (blockValid B : Finset (Inp (p + 1) U)) := by
  rw [mem_blockValid] at hx ⊢
  rw [mem_firstChoices] at hs
  refine ⟨fun u hu j => ?_, hs.2⟩
  rw [withFirst_def, Function.update_apply]
  by_cases hj : j = some 0
  · rw [ite_eq_left hj]; exact hs.1 u hu
  · rw [ite_eq_right hj]; exact hx.1 u hu j

/-- **Symmetry**: `(x, s) ↦ (withFirst x s, x (some 0))` is an involution of the pairs
`x ∈ 𝒱`, `s ∈ A(x)`. -/
theorem sum_swap [Fintype U] [DecidableEq U] {p : ℕ} (B : Finset U)
    (F : Inp (p + 1) U → (U → Bool) → ℝ) :
    ∑ x ∈ (blockValid B : Finset (Inp (p + 1) U)), ∑ s ∈ firstChoices x B, F x s =
      ∑ x ∈ (blockValid B : Finset (Inp (p + 1) U)), ∑ s ∈ firstChoices x B,
        F (withFirst x s) (x (some 0)) := by
  rw [sum_sigma', sum_sigma']
  have hmaps : ∀ z ∈ (blockValid B : Finset (Inp (p + 1) U)).sigma (firstChoices · B),
      (⟨withFirst z.1 z.2, z.1 (some 0)⟩ : (_ : Inp (p + 1) U) × (U → Bool)) ∈
        (blockValid B : Finset (Inp (p + 1) U)).sigma (firstChoices · B) := by
    rintro ⟨x, s⟩ hz
    rw [mem_sigma] at hz ⊢
    refine ⟨withFirst_mem_blockValid hz.1 hz.2, ?_⟩
    rw [firstChoices_withFirst]
    exact self_mem_firstChoices hz.1
  refine sum_nbij' (fun z => ⟨withFirst z.1 z.2, z.1 (some 0)⟩)
    (fun z => ⟨withFirst z.1 z.2, z.1 (some 0)⟩) hmaps hmaps ?_ ?_ ?_
  · rintro ⟨x, s⟩ _
    simp only [withFirst_withFirst, withFirst_self, withFirst_zero]
  · rintro ⟨x, s⟩ _
    simp only [withFirst_withFirst, withFirst_self, withFirst_zero]
  · rintro ⟨x, s⟩ _
    simp only [withFirst_withFirst, withFirst_self, withFirst_zero]

end CommunicationComplexity.NOF.DisjDet.BlockPair

namespace CommunicationComplexity.NOF

open Finset DisjDet DisjDet.BlockPair
open scoped BigOperators

/-- **The per-block estimate** ([RY15] Appendix B, inequalities (10)–(13)): for `p + 1`
constrained players and a block `B` of size `ℓ`,
`ℓ Σ_{x ∈ 𝒱} Σ_{s ∈ A(x)} pairFactor p B x s / |A(x)| ≤ (2^{p+1} − 1)² |𝒱|`, with
`𝒱 = blockValid B` and `A(x) = firstChoices x B`. The sum splits as `W₀ + (2^p − 1)² W₁`
(`sum_swap`), with `ℓ W₀ ≤ (2^{p+1} − 1) |𝒱|` (`sum_same_div`, `sum_inv_card_restCommon_le`)
and `(2^p − 1) ℓ W₁ ≤ 2 (2^{p+1} − 1) |𝒱|` (`sum_diff_div_le`, `sum_inv_card_first_le`), both
through `ℓ |noCommon B| = (2^{p+1} − 1) |𝒱|` (`card_mul_card_noCommon`). -/
theorem blockPairEstimate : BlockPairEstimate := by
  intro p U _ _ B
  set V := (blockValid B : Finset (Inp (p + 1) U)) with hV
  set N := (noCommon B : Finset (Inp (p + 1) U)) with hN
  set K : ℝ := ((2 : ℝ) ^ p - 1) ^ 2 with hK
  -- the three parts of the weighted sum
  set f₀ : Inp (p + 1) U → (U → Bool) → ℝ := fun x s =>
    (if common x B = common (withFirst x s) B then (1 : ℝ) else 0) /
      ((firstChoices x B).card : ℝ) with hf₀
  set f₁ : Inp (p + 1) U → (U → Bool) → ℝ := fun x s =>
    (if common x B = common (withFirst x s) B then 0 else
      1 / ((B.filter fun u => x (some 0) u = true ∧ s u = false).card : ℝ)) /
      ((firstChoices x B).card : ℝ) with hf₁
  set f₁' : Inp (p + 1) U → (U → Bool) → ℝ := fun x s =>
    (if common x B = common (withFirst x s) B then 0 else
      1 / ((B.filter fun u => s u = true ∧ x (some 0) u = false).card : ℝ)) /
      ((firstChoices x B).card : ℝ) with hf₁'
  have hsplit : ∀ x s, pairFactor p B x s / ((firstChoices x B).card : ℝ) =
      f₀ x s + K / 2 * (f₁ x s + f₁' x s) := by
    intro x s
    simp only [hf₀, hf₁, hf₁', pairFactor_def, hK]
    by_cases h : common x B = common (withFirst x s) B
    · simp only [ite_eq_left h]; ring
    · simp only [ite_eq_right h]; ring
  -- symmetry: the `Q'` part equals the `Q` part
  have hsym : ∑ x ∈ V, ∑ s ∈ firstChoices x B, f₁' x s =
      ∑ x ∈ V, ∑ s ∈ firstChoices x B, f₁ x s := by
    rw [sum_swap B f₁]
    refine sum_congr rfl fun x _ => sum_congr rfl fun s _ => ?_
    simp only [hf₁, hf₁', withFirst_withFirst, withFirst_self, withFirst_zero,
      firstChoices_withFirst, eq_comm]
  have hW : ∑ x ∈ V, ∑ s ∈ firstChoices x B,
      pairFactor p B x s / ((firstChoices x B).card : ℝ) =
      ∑ x ∈ V, ∑ s ∈ firstChoices x B, f₀ x s +
        K * ∑ x ∈ V, ∑ s ∈ firstChoices x B, f₁ x s := by
    simp only [hsplit, sum_add_distrib, ← mul_sum, hsym]
    ring
  -- each configuration
  have h₀ : ∑ x ∈ V, ∑ s ∈ firstChoices x B, f₀ x s =
      ∑ x ∈ V, 1 / ((restCommon x B).card : ℝ) := by
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨c, hc⟩ := card_eq_one.mp ((mem_blockValid B x).mp hx).2
    exact sum_same_div hc
  have h₁ : ∑ x ∈ V, ∑ s ∈ firstChoices x B, f₁ x s ≤
      2 * ∑ x ∈ V, 1 / ((B.filter fun u => x (some 0) u = true).card : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨c, hc⟩ := card_eq_one.mp ((mem_blockValid B x).mp hx).2
    rw [← mul_div_assoc, mul_one]
    exact sum_diff_div_le hc
  -- the global counts
  have hG1 := sum_inv_card_restCommon_le p B
  have hG2 := sum_inv_card_first_le p B
  have hG3 := card_mul_card_noCommon p B
  rw [← hV, ← hN] at hG1 hG2 hG3
  rw [hW, h₀]
  set W₀ := ∑ x ∈ V, 1 / ((restCommon x B).card : ℝ)
  set W₁ := ∑ x ∈ V, ∑ s ∈ firstChoices x B, f₁ x s
  set T := ∑ x ∈ V, 1 / ((B.filter fun u => x (some 0) u = true).card : ℝ)
  have hk : (0 : ℝ) ≤ 2 ^ p - 1 := by
    have : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    linarith
  have hℓ : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have e1 : (B.card : ℝ) * W₀ ≤ B.card * N.card := mul_le_mul_of_nonneg_left hG1 hℓ
  have e2 : (B.card : ℝ) * K * W₁ ≤ B.card * K * (2 * T) :=
    mul_le_mul_of_nonneg_left h₁ (by positivity)
  have e3 : 2 * (B.card : ℝ) * (2 ^ p - 1) * ((2 ^ p - 1) * T) ≤
      2 * (B.card : ℝ) * (2 ^ p - 1) * N.card :=
    mul_le_mul_of_nonneg_left hG2 (by positivity)
  have hM : (2 : ℝ) ^ (p + 1) - 1 = 1 + 2 * (2 ^ p - 1) := by rw [pow_succ]; ring
  calc (B.card : ℝ) * (W₀ + K * W₁)
      = B.card * W₀ + B.card * K * W₁ := by ring
    _ ≤ B.card * N.card + B.card * K * (2 * T) := add_le_add e1 e2
    _ = B.card * N.card + 2 * (B.card : ℝ) * (2 ^ p - 1) * ((2 ^ p - 1) * T) := by
        rw [hK]; ring
    _ ≤ B.card * N.card + 2 * (B.card : ℝ) * (2 ^ p - 1) * N.card := by linarith
    _ = (1 + 2 * (2 ^ p - 1)) * (B.card * N.card) := by ring
    _ = ((2 : ℝ) ^ (p + 1) - 1) ^ 2 * V.card := by rw [hG3, ← hM]; ring

end CommunicationComplexity.NOF
