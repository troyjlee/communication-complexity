import CommunicationComplexity.NOF.DisjDet.Blocks
import CommunicationComplexity.NOF.DisjDet.BlockPair

/-!
# The block discrepancy bound

Stage 4 of `NOF_DISJ_DET_PLAN.md` (route §2.1–§2.4): `disjBlockDiscBound_of` derives
`DisjBlockDiscBound` ([She12] Theorem 4.2; [RY15] Appendix B, inequality (7)) from the per-block
estimate `BlockPairEstimate` (proved in `NOF/DisjDet/BlockPair.lean`; Stage 6 combines the two).
The proof is the induction of [RY15] Appendix B on the number `p` of constrained players;
`Disc.BoundAt p` is the bound at `p`. Write `V = validSet B y`, `σ = blockSign B`,
`A(x) = globalChoices B y x` (the replacements for player `some 0`'s set) and
`x^s = withFirst x s`.

## Base case (`boundAt_zero`)

With only the free player, a cylinder intersection is `∅` or everything
(`isCylIntersection_zero`). With no block, `σ ≡ 1` and both sides are `|V|²`; otherwise
`Σ_V σ = 0` (`sum_validSet_blockSign`). The right side `|V|² (2^0 − 1)^{2|I|}` is `≥ 0`.

## Induction step (`boundAt_succ`)

1. *Cauchy–Schwarz* (`sq_sum_le`, [RY15] (8), plan §2.1): `C = S₀ ∩ R`
   (`isCylIntersection_split`) and
   `(Σ_V 1_C σ)² ≤ |V| Σ_{x ∈ V} Σ_{s ∈ A(x)} L(x, s) / |A(x)|`, where
   `L(x, s) = 1_R(x) 1_R(x^s) σ(x) σ(x^s)` (`pairL`).
2. *Decomposition* (`sum_pairL_le`, [RY15] (9), plan §2.3): the right side is at most the same
   sum of `∏ᵢ pairFactor p (B i) x s`. The summed pairs (`pairs`) are grouped by `classKey`:
   player `some 0`'s set `a`, the replacement `s`, the pattern `Z` (`zPat`: the blocks on which
   the common element moves) and the normal form (`normal`) of `z = drop x`, which forgets `z`
   on `D = ⋃_{Zᵢ} (Qᵢ ∪ Q'ᵢ)`, with `Qᵢ = Bᵢ ∩ (a ∖ s)` and `Q'ᵢ = Bᵢ ∩ (s ∖ a)` (`qSet`).
   * **Key lemma** (`fiber_eq_image`): the class of a summed pair `(x, s)` is exactly
     `{(insert0 a z', s) : z' ∈ validSet B' o}`, where the blocks `B' = newBlocks B a s Z`,
     indexed by `{i // Zᵢ} × Bool`, are the `Qᵢ` and `Q'ᵢ`, and `o` is the normal form of
     `drop x`. The inclusions are `drop_mem_of_classKey_eq` and `mem_pairs_of_mem_validSet`. The
     core is `common_insert0_eq`: on a block with `Zᵢ = 1` no element of `Bᵢ ∩ a ∩ s` is common
     to the other players (it would be common to both `x` and `x^s`), so the common parts of
     `x` and `x^s` on `Bᵢ` are those of `z'` on `Qᵢ` and on `Q'ᵢ`.
   * On a class, `|A|` is constant (`card_globalChoices_insert0`, from Stage 3's
     `card_firstChoices` and `card_common_split`), `∏ᵢ pairFactor` is constant
     (`pairFactor_congr`), and `L(insert0 a z', s) = 1_{C'}(z') σ'(z')` (`pairL_eq`,
     `blockSign_mul_blockSign`) for the cylinder intersection `C' = cylPair R a s` and the sign
     `σ'` of the smaller instance.
   * `class_bound`: the inductive hypothesis on the smaller instance and
     `((2^p − 1)² (1/q + 1/q')/2)² q q' ≥ (2^p − 1)⁴` (`amgm_block`, [RY15] (10)) bound the sum
     over a class by `|validSet B' o| ∏ᵢ pairFactor`; squares are compared, so no square root is
     taken. `fiber_le` divides by the constant `|A| > 0`, and `sum_pairL_le` sums over the
     classes (`Finset.sum_fiberwise_of_maps_to`).
3. *Factorization* ([RY15] (11), plan §2.4): `sum_pairs_prod` turns the sum of `∏ᵢ pairFactor`
   into the product of the per-block sums of `BlockPairEstimate`, and `card_validSet` gives
   `|V| = ∏ᵢ |blockValid (B i)|`.

No division by zero occurs: `|A(x)| > 0` on `V` (`self_mem_globalChoices`), and on a class every
`Qᵢ` and `Q'ᵢ` is nonempty because `validSet B' o` contains `drop x` (`drop_mem_self`).

Sources: [RY15] A. Rao and A. Yehudayoff, *Simplified lower bounds on the multiparty
communication complexity of disjointness*, CCC 2015 (ECCC TR14-060, revision 1, Appendix B);
[She12] A. Sherstov, *The multiparty communication complexity of set disjointness*, STOC 2012.
Helpers live in the namespace `DisjDet.Disc`.
-/

namespace CommunicationComplexity.NOF

open Finset
open scoped BigOperators

namespace DisjDet.Disc

variable {p : ℕ} {U I : Type}

/-! ### Definitions -/

/-- The bound of `DisjBlockDiscBound` at `p` constrained players. -/
def BoundAt (p : ℕ) : Prop :=
  ∀ {U I : Type} [Fintype U] [DecidableEq U] [Fintype I] (B : I → Finset U)
    (y : Inp p U) (C : Set (Inp p U)),
    Pairwise (fun i i' => Disjoint (B i) (B i')) → IsCylIntersection C →
      (∑ x ∈ validSet B y, C.indicator (blockSign B) x) ^ 2 * ∏ i, ((B i).card : ℝ) ≤
        ((validSet B y).card : ℝ) ^ 2 * ((2 : ℝ) ^ p - 1) ^ (2 * Fintype.card I)

/-- `DisjBlockDiscBound` is the bound at every `p`. -/
theorem disjBlockDiscBound_iff_forall : DisjBlockDiscBound ↔ ∀ p, BoundAt p :=
  Iff.rfl

/-- `T ∩ (a ∖ s)`: with `a` player `some 0`'s set and `s` its replacement, this is `Q`; with the
roles exchanged it is `Q'`. -/
def qSet (T : Finset U) (a s : U → Bool) : Finset U :=
  T.filter fun u => a u = true ∧ s u = false

/-- The pattern `Z` of a pair `(x, s)`: the blocks on which the common element moves when player
`some 0`'s set is replaced by `s`. -/
def zPat [DecidableEq U] (B : I → Finset U) (x : Inp (p + 1) U) (s : U → Bool) : I → Bool :=
  fun i => decide (common x (B i) ≠ common (withFirst x s) (B i))

/-- The blocks of the smaller instance: `Qᵢ = qSet (B i) a s` (index `(i, false)`) and
`Q'ᵢ = qSet (B i) s a` (index `(i, true)`) for the blocks `i` with `Z i = true`. -/
def newBlocks (B : I → Finset U) (a s : U → Bool) (Z : I → Bool) :
    {i // Z i = true} × Bool → Finset U :=
  fun ib => if ib.2 = true then qSet (B ib.1) s a else qSet (B ib.1) a s

/-- Membership in `D = ⋃_{Zᵢ} (Qᵢ ∪ Q'ᵢ)`, the union of the new blocks. -/
abbrev InD (B : I → Finset U) (a s : U → Bool) (Z : I → Bool) (u : U) : Prop :=
  ∃ i, Z i = true ∧ u ∈ B i ∧ a u ≠ s u

/-- The normal form of the other players' inputs `z`: set to `false` on `D`. Two inputs have the
same normal form exactly when they agree off `D`. -/
def normal [Fintype I] [DecidableEq U] (B : I → Finset U) (a s : U → Bool) (Z : I → Bool)
    (z : Inp p U) : Inp p U :=
  fun j u => if InD B a s Z u then false else z j u

/-- A class of pairs: player `some 0`'s set `a`, the replacement `s`, the pattern `Z` and the
normal form `o` of the other players' inputs. -/
structure ClassKey (p : ℕ) (U I : Type) where
  /-- Player `some 0`'s set. -/
  a : U → Bool
  /-- The replacement for player `some 0`'s set. -/
  s : U → Bool
  /-- The pattern of blocks on which the common element moves. -/
  Z : I → Bool
  /-- The normal form of the other players' inputs. -/
  o : Inp p U

/-- Classes are compared componentwise. -/
instance [Fintype U] [DecidableEq U] [Fintype I] : DecidableEq (ClassKey p U I) := fun k k' =>
  decidable_of_iff (k.a = k'.a ∧ k.s = k'.s ∧ k.Z = k'.Z ∧ k.o = k'.o) (by
    cases k
    cases k'
    simp)

/-- The class of a pair `(x, s)`: player `some 0`'s set, the replacement, the pattern `Z` and the
normal form of the other players' inputs. -/
def classKey [Fintype I] [DecidableEq U] (B : I → Finset U) (x : Inp (p + 1) U)
    (s : U → Bool) : ClassKey p U I :=
  ⟨x (some 0), s, zPat B x s, normal B (x (some 0)) s (zPat B x s) (drop x)⟩

/-- The summed pairs: `x ∈ validSet B y` and `s ∈ globalChoices B y x`. It is irreducible, so
that elaboration never evaluates it on concrete instances; use `mem_pairs`. -/
@[irreducible] def pairs [Fintype U] [DecidableEq U] [Fintype I] (B : I → Finset U)
    (y : Inp (p + 1) U) : Finset (Inp (p + 1) U × (U → Bool)) :=
  (validSet B y ×ˢ univ).filter fun xs => xs.2 ∈ globalChoices B y xs.1

/-- The cylinder intersection `C'` of the smaller game: the other players' inputs `z` with both
`insert0 a z` and `insert0 s z` in `R`. -/
def cylPair (R : Set (Inp (p + 1) U)) (a s : U → Bool) : Set (Inp p U) :=
  {z | insert0 a z ∈ R ∧ insert0 s z ∈ R}

/-- The summand `L(x, s) = 1_R(x) 1_R(x^s) σ(x) σ(x^s)` produced by Cauchy–Schwarz. -/
noncomputable def pairL [Fintype I] (B : I → Finset U) (R : Set (Inp (p + 1) U))
    (x : Inp (p + 1) U) (s : U → Bool) : ℝ :=
  R.indicator (blockSign B) x * R.indicator (blockSign B) (withFirst x s)

/-- The factor `(2^p − 1)² (1/|Q| + 1/|Q'|) / 2` of a block with `Z = 1`. -/
noncomputable def qFactor (p : ℕ) (T : Finset U) (a s : U → Bool) : ℝ :=
  ((2 : ℝ) ^ p - 1) ^ 2 * (1 / ((qSet T a s).card : ℝ) + 1 / ((qSet T s a).card : ℝ)) / 2

/-- The sign of one block: `1` if some element lies in every player's set, `-1` otherwise. -/
noncomputable def sg {q : ℕ} (T : Finset U) (w : Inp q U) : ℝ :=
  if ∃ u ∈ T, ∀ j, w j u = true then 1 else -1

/-! ### Basic facts -/

theorem blockSign_eq_prod_sg [Fintype I] {q : ℕ} (B : I → Finset U) (w : Inp q U) :
    blockSign B w = ∏ i, sg (B i) w :=
  rfl

theorem mem_qSet {T : Finset U} {a s : U → Bool} {u : U} :
    u ∈ qSet T a s ↔ u ∈ T ∧ a u = true ∧ s u = false := by
  rw [qSet, mem_filter]

theorem qSet_subset (T : Finset U) (a s : U → Bool) : qSet T a s ⊆ T :=
  filter_subset _ _

theorem disjoint_qSet (T T' : Finset U) (a s : U → Bool) :
    Disjoint (qSet T a s) (qSet T' s a) := by
  rw [disjoint_left]
  intro u hu hu'
  rw [mem_qSet] at hu hu'
  rw [hu.2.2] at hu'
  exact Bool.false_ne_true hu'.2.1

theorem mem_common_insert0 {a : U → Bool} {z : Inp p U} {T : Finset U} {u : U} :
    u ∈ common (insert0 a z) T ↔ a u = true ∧ u ∈ common z T := by
  rw [BlockPair.mem_common, BlockPair.mem_common, Fin.forall_fin_succ]
  simp only [insert0_some_zero, Blocks.insert0_some_succ]
  tauto

theorem restCommon_insert0 (a : U → Bool) (z : Inp p U) (T : Finset U) :
    restCommon (insert0 a z) T = common z T := by
  ext u
  rw [BlockPair.mem_restCommon, BlockPair.mem_common]
  simp only [Blocks.insert0_some_succ]

theorem withFirst_insert0 (a s : U → Bool) (z : Inp p U) :
    withFirst (insert0 a z) s = insert0 s z := by
  rw [withFirst_eq_insert0, drop_insert0]

theorem insert0_congr_at {a : U → Bool} {z z' : Inp p U} {u : U} (h : ∀ j, z' j u = z j u) :
    ∀ j, insert0 a z' j u = insert0 a z j u := by
  intro j
  cases j with
  | none => exact h none
  | some j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ k => exact h (some k)

theorem common_congr_of {q : ℕ} {z z' : Inp q U} {T : Finset U}
    (h : ∀ u ∈ T, ∀ j, z' j u = z j u) : common z' T = common z T :=
  Blocks.common_congr fun j u hu => h u hu (some j)

theorem common_insert0_congr {a : U → Bool} {z z' : Inp p U} {T : Finset U}
    (h : ∀ u ∈ T, ∀ j, z' j u = z j u) : common (insert0 a z') T = common (insert0 a z) T :=
  common_congr_of fun u hu => insert0_congr_at (h u hu)

theorem card_common_le {q : ℕ} (w : Inp q U) (T : Finset U) : (common w T).card ≤ T.card := by
  rw [common_def]
  exact card_filter_le _ _

/-- Some element of `T` lies in every player's set exactly when the free player holds some common
element. -/
theorem exists_all_iff_common {q : ℕ} (w : Inp q U) (T : Finset U) :
    (∃ u ∈ T, ∀ j, w j u = true) ↔ ∃ u ∈ common w T, w none u = true := by
  constructor
  · rintro ⟨u, huT, hu⟩
    exact ⟨u, (BlockPair.mem_common w T u).mpr ⟨huT, fun j => hu (some j)⟩, hu none⟩
  · rintro ⟨u, hu, hn⟩
    obtain ⟨huT, hall⟩ := (BlockPair.mem_common w T u).mp hu
    refine ⟨u, huT, fun j => ?_⟩
    cases j with
    | none => exact hn
    | some j => exact hall j

theorem sg_congr {q q' : ℕ} {T T' : Finset U} {w : Inp q U} {w' : Inp q' U}
    (hc : common w T = common w' T') (hn : w none = w' none) : sg T w = sg T' w' := by
  unfold sg
  exact if_congr (by rw [exists_all_iff_common, exists_all_iff_common, hc, hn]) rfl rfl

theorem sg_mul_self {q : ℕ} (T : Finset U) (w : Inp q U) : sg T w * sg T w = 1 := by
  unfold sg
  split_ifs <;> norm_num

theorem zPat_eq_true [DecidableEq U] {B : I → Finset U} {x : Inp (p + 1) U} {s : U → Bool}
    {i : I} : zPat B x s i = true ↔ common x (B i) ≠ common (withFirst x s) (B i) := by
  simp [zPat]

theorem zPat_eq_false [DecidableEq U] {B : I → Finset U} {x : Inp (p + 1) U} {s : U → Bool}
    {i : I} : zPat B x s i = false ↔ common x (B i) = common (withFirst x s) (B i) := by
  simp [zPat]

theorem newBlocks_true (B : I → Finset U) (a s : U → Bool) (Z : I → Bool) (i : {i // Z i = true}) :
    newBlocks B a s Z (i, true) = qSet (B i) s a :=
  rfl

theorem newBlocks_false (B : I → Finset U) (a s : U → Bool) (Z : I → Bool)
    (i : {i // Z i = true}) : newBlocks B a s Z (i, false) = qSet (B i) a s :=
  rfl

theorem newBlocks_subset (B : I → Finset U) (a s : U → Bool) (Z : I → Bool)
    (ib : {i // Z i = true} × Bool) : newBlocks B a s Z ib ⊆ B ib.1 := by
  obtain ⟨i, b⟩ := ib
  cases b
  · exact qSet_subset _ _ _
  · exact qSet_subset _ _ _

/-- The new blocks are pairwise disjoint. -/
theorem newBlocks_pairwise {B : I → Finset U} (hB : Pairwise fun i i' => Disjoint (B i) (B i'))
    (a s : U → Bool) (Z : I → Bool) :
    Pairwise fun ib ib' => Disjoint (newBlocks B a s Z ib) (newBlocks B a s Z ib') := by
  rintro ⟨i, b⟩ ⟨i', b'⟩ hne
  by_cases hii : i = i'
  · subst hii
    have hb : b ≠ b' := fun h => hne (by rw [h])
    cases b <;> cases b'
    · exact absurd rfl hb
    · exact disjoint_qSet _ _ _ _
    · exact disjoint_qSet _ _ _ _
    · exact absurd rfl hb
  · exact Disjoint.mono (newBlocks_subset B a s Z (i, b)) (newBlocks_subset B a s Z (i', b'))
      (hB fun h => hii (Subtype.ext h))

theorem not_inD_of_eq {B : I → Finset U} {a s : U → Bool} {Z : I → Bool} {u : U}
    (h : a u = s u) : ¬ InD B a s Z u :=
  fun ⟨_, _, _, hne⟩ => hne h

theorem not_inD_of_false {B : I → Finset U} (hB : Pairwise fun i i' => Disjoint (B i) (B i'))
    {a s : U → Bool} {Z : I → Bool} {i : I} {u : U} (hZ : Z i = false) (hu : u ∈ B i) :
    ¬ InD B a s Z u := by
  rintro ⟨k, hk, huk, -⟩
  have hki : k ≠ i := by
    rintro rfl
    rw [hZ] at hk
    exact Bool.false_ne_true hk
  exact disjoint_left.mp (hB hki) huk hu

theorem not_inD_of_not_mem {B : I → Finset U} {a s : U → Bool} {Z : I → Bool} {u : U}
    (hu : ∀ i, u ∉ B i) : ¬ InD B a s Z u :=
  fun ⟨i, _, hui, _⟩ => hu i hui

theorem inD_of_mem_newBlocks {B : I → Finset U} {a s : U → Bool} {Z : I → Bool} {u : U}
    {ib : {i // Z i = true} × Bool} (h : u ∈ newBlocks B a s Z ib) : InD B a s Z u := by
  obtain ⟨⟨i, hi⟩, b⟩ := ib
  cases b
  · rw [newBlocks_false, mem_qSet] at h
    exact ⟨i, hi, h.1, by rw [h.2.1, h.2.2]; decide⟩
  · rw [newBlocks_true, mem_qSet] at h
    exact ⟨i, hi, h.1, by rw [h.2.1, h.2.2]; decide⟩

theorem exists_mem_newBlocks {B : I → Finset U} {a s : U → Bool} {Z : I → Bool} {u : U}
    (h : InD B a s Z u) : ∃ ib, u ∈ newBlocks B a s Z ib := by
  obtain ⟨i, hi, hu, hne⟩ := h
  cases ha : a u
  · have hs : s u = true := by
      rw [ha] at hne
      cases hsu : s u
      · exact absurd hsu.symm hne
      · rfl
    exact ⟨(⟨i, hi⟩, true), by rw [newBlocks_true, mem_qSet]; exact ⟨hu, hs, ha⟩⟩
  · have hs : s u = false := by
      rw [ha] at hne
      cases hsu : s u
      · rfl
      · exact absurd hsu.symm hne
    exact ⟨(⟨i, hi⟩, false), by rw [newBlocks_false, mem_qSet]; exact ⟨hu, ha, hs⟩⟩

theorem mem_pairs [Fintype U] [DecidableEq U] [Fintype I] {B : I → Finset U}
    {y : Inp (p + 1) U} {xs : Inp (p + 1) U × (U → Bool)} :
    xs ∈ pairs B y ↔ xs.1 ∈ validSet B y ∧ xs.2 ∈ globalChoices B y xs.1 := by
  simp [pairs]

/-! ### One block of a pair with `Z = 1` -/

/-- **The block analysis.** Let `insert0 a z` and `insert0 s z` have different, one-element
common parts on `T`, and let `z'` agree with `z` on the elements of `T` where `a = s`. Then the
common part of `insert0 a z'` on `T` is the common part of `z'` on `Q = T ∩ (a ∖ s)`: no element
of `T ∩ a ∩ s` is common to `z'`, since it would be common to `z` and hence equal to both common
elements. -/
theorem common_insert0_eq {a s : U → Bool} {z z' : Inp p U} {T : Finset U}
    (h1 : (common (insert0 a z) T).card = 1) (h2 : (common (insert0 s z) T).card = 1)
    (hne : common (insert0 a z) T ≠ common (insert0 s z) T)
    (hag : ∀ u ∈ T, a u = s u → ∀ j, z' j u = z j u) :
    common (insert0 a z') T = common z' (qSet T a s) := by
  ext u
  rw [mem_common_insert0, BlockPair.mem_common, BlockPair.mem_common, mem_qSet]
  constructor
  · rintro ⟨ha, huT, hall⟩
    refine ⟨⟨huT, ha, ?_⟩, hall⟩
    cases hsu : s u
    · rfl
    · exfalso
      have hagu := hag u huT (ha.trans hsu.symm)
      have hz : u ∈ common z T :=
        (BlockPair.mem_common z T u).mpr ⟨huT, fun j => (hagu (some j)) ▸ hall j⟩
      have hu1 : u ∈ common (insert0 a z) T := mem_common_insert0.mpr ⟨ha, hz⟩
      have hu2 : u ∈ common (insert0 s z) T := mem_common_insert0.mpr ⟨hsu, hz⟩
      exact hne ((BlockPair.common_eq_singleton h1 hu1).trans
        (BlockPair.common_eq_singleton h2 hu2).symm)
  · rintro ⟨⟨huT, ha, -⟩, hall⟩
    exact ⟨ha, huT, hall⟩

/-- The block analysis for a pair `(x, s)` with `Z = 1` on `T`: both common parts are read on
`Q` and `Q'`. -/
theorem common_pair {x : Inp (p + 1) U} {s : U → Bool} {T : Finset U}
    (hx : (common x T).card = 1) (hs : (common (withFirst x s) T).card = 1)
    (hne : common x T ≠ common (withFirst x s) T) {z' : Inp p U}
    (hag : ∀ u ∈ T, x (some 0) u = s u → ∀ j, z' j u = drop x j u) :
    common (insert0 (x (some 0)) z') T = common z' (qSet T (x (some 0)) s) ∧
      common (insert0 s z') T = common z' (qSet T s (x (some 0))) := by
  have e1 : common (insert0 (x (some 0)) (drop x)) T = common x T := by rw [insert0_drop]
  have e2 : common (insert0 s (drop x)) T = common (withFirst x s) T := by
    rw [withFirst_eq_insert0]
  constructor
  · refine common_insert0_eq (by rw [e1]; exact hx) (by rw [e2]; exact hs)
      (by rw [e1, e2]; exact hne) hag
  · refine common_insert0_eq (by rw [e2]; exact hs) (by rw [e1]; exact hx)
      (by rw [e1, e2]; exact hne.symm) fun u hu h => hag u hu h.symm

/-- The common part on `T` splits into the parts on `T ∩ {a = s}`, `Q` and `Q'`. -/
theorem card_common_split {q : ℕ} (w : Inp q U) (T : Finset U) (a s : U → Bool) :
    (common w T).card = (common w (T.filter fun u => a u = s u)).card +
      (common w (qSet T a s)).card + (common w (qSet T s a)).card := by
  have h1 := card_filter_add_card_filter_not (s := common w T) (fun u => a u = s u)
  have h2 := card_filter_add_card_filter_not
    (s := (common w T).filter fun u => ¬ a u = s u) (fun u => a u = true)
  have e1 : (common w T).filter (fun u => a u = s u) =
      common w (T.filter fun u => a u = s u) := by
    ext u
    simp only [mem_filter, BlockPair.mem_common]
    tauto
  have e2 : ((common w T).filter fun u => ¬ a u = s u).filter (fun u => a u = true) =
      common w (qSet T a s) := by
    ext u
    simp only [mem_filter, BlockPair.mem_common, mem_qSet]
    cases a u <;> cases s u <;> simp
  have e3 : ((common w T).filter fun u => ¬ a u = s u).filter (fun u => ¬ a u = true) =
      common w (qSet T s a) := by
    ext u
    simp only [mem_filter, BlockPair.mem_common, mem_qSet]
    cases a u <;> cases s u <;> simp
  rw [e1] at h1
  rw [e2, e3] at h2
  omega

/-- Two one-element common parts on disjoint sets are different. -/
theorem common_ne_of_disjoint {q : ℕ} {w : Inp q U} {T T' : Finset U}
    (h : (common w T).card = 1) (hT : Disjoint T T') : common w T ≠ common w T' := by
  intro he
  obtain ⟨c, hc⟩ := card_eq_one.mp h
  have hc1 : c ∈ common w T := by rw [hc]; exact mem_singleton_self c
  have hc2 : c ∈ common w T' := by rw [← he]; exact hc1
  exact disjoint_left.mp hT ((BlockPair.mem_common w T c).mp hc1).1
    ((BlockPair.mem_common w T' c).mp hc2).1

/-! ### The class of a pair (plan §2.3) -/

section ClassStructure

variable [Fintype U] [DecidableEq U] [Fintype I]

/-- A valid input of the smaller instance agrees with `z` off `D`. -/
theorem agree_of_mem_validSet {B : I → Finset U} {a s : U → Bool} {Z : I → Bool}
    {z z' : Inp p U} (h : z' ∈ validSet (newBlocks B a s Z) (normal B a s Z z)) :
    ∀ u, ¬ InD B a s Z u → ∀ j, z' j u = z j u := by
  intro u hu j
  rw [((mem_validSet _ _ _).mp h).1 u (fun ib hib => hu (inD_of_mem_newBlocks hib)) j]
  exact ite_eq_right hu

/-- **The representative belongs to its class's `validSet`.** For a summed pair `(x, s)`,
`drop x` is a valid input of the smaller instance: on `Qᵢ` and `Q'ᵢ` its common parts are those
of `x` and of `x^s` on `Bᵢ`. -/
theorem drop_mem_self {B : I → Finset U} {y x : Inp (p + 1) U} {s : U → Bool}
    (hxs : (x, s) ∈ pairs B y) :
    drop x ∈ validSet (newBlocks B (x (some 0)) s (zPat B x s))
      (normal B (x (some 0)) s (zPat B x s) (drop x)) := by
  obtain ⟨hxV, hsA⟩ := mem_pairs.mp hxs
  have hx1 := ((mem_validSet _ _ _).mp hxV).2
  have hs1 := ((Blocks.mem_globalChoices _ _ _ _).mp hsA).2
  rw [mem_validSet]
  refine ⟨fun u hu j => ?_, fun ib => ?_⟩
  · have hnd : ¬ InD B (x (some 0)) s (zPat B x s) u := fun h => by
      obtain ⟨ib, hib⟩ := exists_mem_newBlocks h
      exact hu ib hib
    exact (ite_eq_right hnd).symm
  · obtain ⟨⟨i, hi⟩, b⟩ := ib
    have hc := common_pair (hx1 i) (hs1 i) (zPat_eq_true.mp hi) (z' := drop x)
      fun _ _ _ _ => rfl
    rw [insert0_drop, ← withFirst_eq_insert0] at hc
    cases b
    · rw [newBlocks_false, ← hc.1]
      exact hx1 i
    · rw [newBlocks_true, ← hc.2]
      exact hs1 i

/-- **Key lemma, inclusion `⊆`.** A summed pair in the class of `(x, s)` is
`(insert0 (x (some 0)) z', s)` with `z'` valid for the smaller instance. -/
theorem drop_mem_of_classKey_eq {B : I → Finset U} {y x x' : Inp (p + 1) U} {s s' : U → Bool}
    (hxs' : (x', s') ∈ pairs B y) (hk : classKey B x' s' = classKey B x s) :
    x' (some 0) = x (some 0) ∧ s' = s ∧
      drop x' ∈ validSet (newBlocks B (x (some 0)) s (zPat B x s))
        (normal B (x (some 0)) s (zPat B x s) (drop x)) := by
  simp only [classKey, ClassKey.mk.injEq] at hk
  obtain ⟨h0, rfl, hZ, hn⟩ := hk
  refine ⟨h0, rfl, ?_⟩
  rw [← hn, ← h0, ← hZ]
  exact drop_mem_self hxs'

/-- **Key lemma, inclusion `⊇`.** For a summed pair `(x, s)` and a valid input `z'` of the
smaller instance, `(insert0 (x (some 0)) z', s)` is a summed pair in the class of `(x, s)`. Off
`D` nothing changes; on a block with `Zᵢ = 0` nothing changes; on a block with `Zᵢ = 1` the
common parts of `x'` and `x'^s` are those of `z'` on `Qᵢ` and `Q'ᵢ`, of size `1` each and
different. -/
theorem mem_pairs_of_mem_validSet {B : I → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) {y x : Inp (p + 1) U} {s : U → Bool}
    (hxs : (x, s) ∈ pairs B y) {z' : Inp p U}
    (hz' : z' ∈ validSet (newBlocks B (x (some 0)) s (zPat B x s))
      (normal B (x (some 0)) s (zPat B x s) (drop x))) :
    (insert0 (x (some 0)) z', s) ∈ pairs B y ∧
      classKey B (insert0 (x (some 0)) z') s = classKey B x s := by
  obtain ⟨hxV, hsA⟩ := mem_pairs.mp hxs
  have hx1 := ((mem_validSet _ _ _).mp hxV).2
  have hs1 := ((Blocks.mem_globalChoices _ _ _ _).mp hsA).2
  have hag := agree_of_mem_validSet hz'
  have hval := ((mem_validSet _ _ _).mp hz').2
  have hF : ∀ i, zPat B x s i = false →
      common (insert0 (x (some 0)) z') (B i) = common x (B i) ∧
        common (insert0 s z') (B i) = common (withFirst x s) (B i) := by
    intro i hi
    have hagi : ∀ u ∈ B i, ∀ j, z' j u = drop x j u := fun u hu =>
      hag u (not_inD_of_false hB hi hu)
    refine ⟨?_, ?_⟩
    · conv_rhs => rw [← insert0_drop x]
      exact common_insert0_congr hagi
    · rw [withFirst_eq_insert0]
      exact common_insert0_congr hagi
  have hT : ∀ i, zPat B x s i = true →
      common (insert0 (x (some 0)) z') (B i) = common z' (qSet (B i) (x (some 0)) s) ∧
        common (insert0 s z') (B i) = common z' (qSet (B i) s (x (some 0))) := fun i hi =>
    common_pair (hx1 i) (hs1 i) (zPat_eq_true.mp hi) fun u _ h => hag u (not_inD_of_eq h)
  have hx'V : insert0 (x (some 0)) z' ∈ validSet B y := by
    rw [mem_validSet]
    refine ⟨fun u hu j => ?_, fun i => ?_⟩
    · rw [insert0_congr_at (hag u (not_inD_of_not_mem hu)), insert0_drop]
      exact ((mem_validSet _ _ _).mp hxV).1 u hu j
    · cases hi : zPat B x s i
      · rw [(hF i hi).1]
        exact hx1 i
      · rw [(hT i hi).1]
        exact hval (⟨i, hi⟩, false)
  have hsA' : s ∈ globalChoices B y (insert0 (x (some 0)) z') := by
    rw [Blocks.mem_globalChoices]
    refine ⟨((Blocks.mem_globalChoices _ _ _ _).mp hsA).1, fun i => ?_⟩
    rw [withFirst_insert0]
    cases hi : zPat B x s i
    · rw [(hF i hi).2]
      exact hs1 i
    · rw [(hT i hi).2]
      exact hval (⟨i, hi⟩, true)
  have hZ' : zPat B (insert0 (x (some 0)) z') s = zPat B x s := by
    funext i
    cases hi : zPat B x s i
    · rw [zPat_eq_false, withFirst_insert0, (hF i hi).1, (hF i hi).2]
      exact zPat_eq_false.mp hi
    · rw [zPat_eq_true, withFirst_insert0, (hT i hi).1, (hT i hi).2]
      exact common_ne_of_disjoint (hval (⟨i, hi⟩, false)) (disjoint_qSet _ _ _ _)
  refine ⟨mem_pairs.mpr ⟨hx'V, hsA'⟩, ?_⟩
  simp only [classKey, insert0_some_zero, drop_insert0, hZ', ClassKey.mk.injEq, true_and]
  funext j u
  simp only [normal]
  split_ifs with h
  · rfl
  · exact hag u h j

/-- **The key lemma** (plan §2.3): the summed pairs in the class of a summed pair `(x, s)` are
exactly the pairs `(insert0 (x (some 0)) z', s)` with `z'` a valid input of the smaller instance
(blocks `newBlocks`, default the normal form of `drop x`). -/
theorem fiber_eq_image {B : I → Finset U} (hB : Pairwise fun i i' => Disjoint (B i) (B i'))
    {y x : Inp (p + 1) U} {s : U → Bool} (hxs : (x, s) ∈ pairs B y) :
    (pairs B y).filter (fun xs : Inp (p + 1) U × (U → Bool) =>
        classKey B xs.1 xs.2 = classKey B x s) =
      (validSet (newBlocks B (x (some 0)) s (zPat B x s))
        (normal B (x (some 0)) s (zPat B x s) (drop x))).image
          fun z' => (insert0 (x (some 0)) z', s) := by
  ext ⟨x', s'⟩
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨hxs', hk⟩
    obtain ⟨h0, hs, hv⟩ := drop_mem_of_classKey_eq hxs' hk
    refine ⟨drop x', hv, ?_⟩
    rw [← h0, insert0_drop, hs]
  · rintro ⟨z', hz', he⟩
    rw [← he]
    exact mem_pairs_of_mem_validSet hB hxs hz'

end ClassStructure

/-! ### One class: weights, factors and signs -/

section OneClass

/-- `|firstChoices x T| = |w| 2^{|T ∖ w|}` depends only on `|w|`, `w = restCommon x T`. -/
theorem card_firstChoices_eq [Fintype U] [DecidableEq U] {x x' : Inp (p + 1) U} {T : Finset U}
    (h : (restCommon x' T).card = (restCommon x T).card) :
    (firstChoices x' T).card = (firstChoices x T).card := by
  have h1 := BlockPair.card_firstChoices x' T
  have h2 := BlockPair.card_firstChoices x T
  rw [card_sdiff_of_subset (BlockPair.restCommon_subset x' T)] at h1
  rw [card_sdiff_of_subset (BlockPair.restCommon_subset x T)] at h2
  have h3 : ((firstChoices x' T).card : ℝ) = (firstChoices x T).card := by rw [h1, h2, h]
  exact_mod_cast h3

/-- **The weight `|A|` is constant on a class.** On a block with `Zᵢ = 0` nothing changes; on a
block with `Zᵢ = 1`, `|common z' Bᵢ| = |common z' (Bᵢ ∩ {a = s})| + 1 + 1` for every valid `z'`
of the smaller instance. -/
theorem card_globalChoices_insert0 [Fintype U] [DecidableEq U] [Fintype I] {B : I → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) {y x : Inp (p + 1) U} {s : U → Bool}
    (hxs : (x, s) ∈ pairs B y) {z' : Inp p U}
    (hz' : z' ∈ validSet (newBlocks B (x (some 0)) s (zPat B x s))
      (normal B (x (some 0)) s (zPat B x s) (drop x))) :
    (globalChoices B y (insert0 (x (some 0)) z')).card = (globalChoices B y x).card := by
  have hag := agree_of_mem_validSet hz'
  have hval := ((mem_validSet _ _ _).mp hz').2
  have hval0 := ((mem_validSet _ _ _).mp (drop_mem_self hxs)).2
  rw [card_globalChoices hB, card_globalChoices hB]
  refine prod_congr rfl fun i _ => card_firstChoices_eq ?_
  conv_rhs => rw [← insert0_drop x]
  rw [restCommon_insert0, restCommon_insert0]
  cases hi : zPat B x s i
  · rw [common_congr_of fun u hu => hag u (not_inD_of_false hB hi hu)]
  · rw [card_common_split z' (B i) (x (some 0)) s,
      card_common_split (drop x) (B i) (x (some 0)) s,
      common_congr_of fun u hu => hag u (not_inD_of_eq (mem_filter.mp hu).2)]
    have e1 := hval (⟨i, hi⟩, false)
    have e2 := hval (⟨i, hi⟩, true)
    have e3 := hval0 (⟨i, hi⟩, false)
    have e4 := hval0 (⟨i, hi⟩, true)
    rw [newBlocks_false] at e1 e3
    rw [newBlocks_true] at e2 e4
    rw [e1, e2, e3, e4]

/-- `pairFactor` depends only on player `some 0`'s set, the replacement and the pattern. -/
theorem pairFactor_congr [DecidableEq U] {B : I → Finset U} {x x' : Inp (p + 1) U}
    {s : U → Bool} {i : I}
    (h0 : x' (some 0) = x (some 0)) (hZ : zPat B x' s i = zPat B x s i) :
    pairFactor p (B i) x' s = pairFactor p (B i) x s := by
  have hc : common x' (B i) = common (withFirst x' s) (B i) ↔
      common x (B i) = common (withFirst x s) (B i) := by
    rw [← zPat_eq_false, ← zPat_eq_false, hZ]
  rw [pairFactor_def, pairFactor_def, h0]
  exact if_congr hc rfl rfl

/-- **The signs** (plan §2.2): for a summed pair, `σ(x) σ(x^s)` is the sign of the smaller
instance at `drop x`. A block with `Zᵢ = 0` contributes `(±1)² = 1`; a block with `Zᵢ = 1`
contributes the signs of `Qᵢ` and `Q'ᵢ`. -/
theorem blockSign_mul_blockSign [DecidableEq U] [Fintype I] {B : I → Finset U}
    {x : Inp (p + 1) U} {s : U → Bool}
    (hx1 : ∀ i, (common x (B i)).card = 1)
    (hs1 : ∀ i, (common (withFirst x s) (B i)).card = 1) :
    blockSign B x * blockSign B (withFirst x s) =
      blockSign (newBlocks B (x (some 0)) s (zPat B x s)) (drop x) := by
  have hn : x none = withFirst x s none := by
    rw [withFirst_def, Function.update_of_ne (by simp)]
  have hblock : ∀ i, sg (B i) x * sg (B i) (withFirst x s) =
      if zPat B x s i = true then
        sg (qSet (B i) (x (some 0)) s) (drop x) * sg (qSet (B i) s (x (some 0))) (drop x)
      else 1 := by
    intro i
    cases hi : zPat B x s i
    · rw [sg_congr (zPat_eq_false.mp hi) hn, sg_mul_self]
      rfl
    · have hc := common_pair (hx1 i) (hs1 i) (zPat_eq_true.mp hi) (z' := drop x)
        fun _ _ _ _ => rfl
      rw [insert0_drop, ← withFirst_eq_insert0] at hc
      rw [sg_congr hc.1 rfl, sg_congr hc.2 hn.symm]
      rfl
  calc blockSign B x * blockSign B (withFirst x s)
      = ∏ i, if zPat B x s i = true then
          sg (qSet (B i) (x (some 0)) s) (drop x) * sg (qSet (B i) s (x (some 0))) (drop x)
        else 1 := by
        rw [blockSign_eq_prod_sg, blockSign_eq_prod_sg, ← prod_mul_distrib]
        exact prod_congr rfl fun i _ => hblock i
    _ = ∏ i ∈ univ.filter fun i => zPat B x s i = true,
          sg (qSet (B i) (x (some 0)) s) (drop x) * sg (qSet (B i) s (x (some 0))) (drop x) :=
        (prod_filter _ _).symm
    _ = ∏ i : {i // zPat B x s i = true},
          sg (qSet (B i) (x (some 0)) s) (drop x) * sg (qSet (B i) s (x (some 0))) (drop x) :=
        prod_subtype _ (by simp) _
    _ = blockSign (newBlocks B (x (some 0)) s (zPat B x s)) (drop x) := by
        rw [blockSign_eq_prod_sg, Fintype.prod_prod_type]
        refine prod_congr rfl fun i _ => ?_
        rw [Fintype.prod_bool, newBlocks_true, newBlocks_false, mul_comm]

/-- **The summand on a class** (plan §2.3): `L(x, s) = 1_{C'}(z) σ'(z)` with `z = drop x`, `C'`
the cylinder intersection `cylPair R (x (some 0)) s` and `σ'` the sign of the smaller
instance. -/
theorem pairL_eq [DecidableEq U] [Fintype I] {B : I → Finset U} {R : Set (Inp (p + 1) U)}
    {x : Inp (p + 1) U} {s : U → Bool} (hx1 : ∀ i, (common x (B i)).card = 1)
    (hs1 : ∀ i, (common (withFirst x s) (B i)).card = 1) :
    pairL B R x s = (cylPair R (x (some 0)) s).indicator
      (blockSign (newBlocks B (x (some 0)) s (zPat B x s))) (drop x) := by
  have hmem : drop x ∈ cylPair R (x (some 0)) s ↔ x ∈ R ∧ withFirst x s ∈ R := by
    change insert0 (x (some 0)) (drop x) ∈ R ∧ insert0 s (drop x) ∈ R ↔ _
    rw [insert0_drop, ← withFirst_eq_insert0]
  have hsg := blockSign_mul_blockSign hx1 hs1
  unfold pairL
  by_cases h1 : x ∈ R
  · by_cases h2 : withFirst x s ∈ R
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
        Set.indicator_of_mem (hmem.mpr ⟨h1, h2⟩), hsg]
    · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem fun h => h2 (hmem.mp h).2,
        mul_zero]
  · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem fun h => h1 (hmem.mp h).1,
      zero_mul]

/-- `pairFactor ≥ 0`. -/
theorem pairFactor_nonneg [DecidableEq U] (p : ℕ) (T : Finset U) (x : Inp (p + 1) U)
    (s : U → Bool) : 0 ≤ pairFactor p T x s := by
  rw [pairFactor_def]
  split_ifs
  · exact zero_le_one
  · positivity

/-- `∏ᵢ pairFactor` is the product of `qFactor` over the blocks with `Zᵢ = 1`. -/
theorem prod_pairFactor_eq [DecidableEq U] [Fintype I] {B : I → Finset U} {x : Inp (p + 1) U}
    {s : U → Bool} :
    ∏ i, pairFactor p (B i) x s =
      ∏ i : {i // zPat B x s i = true}, qFactor p (B i) (x (some 0)) s := by
  calc ∏ i, pairFactor p (B i) x s
      = ∏ i, if zPat B x s i = true then qFactor p (B i) (x (some 0)) s else 1 := by
        refine prod_congr rfl fun i _ => ?_
        cases hi : zPat B x s i
        · rw [pairFactor_def, ite_eq_left (zPat_eq_false.mp hi)]
          rfl
        · rw [pairFactor_def, ite_eq_right (zPat_eq_true.mp hi)]
          rfl
    _ = ∏ i ∈ univ.filter fun i => zPat B x s i = true, qFactor p (B i) (x (some 0)) s :=
        (prod_filter _ _).symm
    _ = ∏ i : {i // zPat B x s i = true}, qFactor p (B i) (x (some 0)) s :=
        prod_subtype _ (by simp) _

end OneClass

/-! ### The bound on one class -/

/-- `√(qq') ≤ (q + q')/2`, squared: `m⁴ ≤ (m² (1/q + 1/q')/2)² q' q` ([RY15] (10)). -/
theorem amgm_block {m q q' : ℝ} (hq : 0 < q) (hq' : 0 < q') :
    m ^ 4 ≤ (m ^ 2 * (1 / q + 1 / q') / 2) ^ 2 * (q' * q) := by
  have h : (m ^ 2 * (1 / q + 1 / q') / 2) ^ 2 * (q' * q) - m ^ 4 =
      m ^ 4 * (q - q') ^ 2 / (4 * q * q') := by
    field_simp
    ring
  have h2 : 0 ≤ m ^ 4 * (q - q') ^ 2 / (4 * q * q') := by positivity
  linarith

section ClassBound

variable [Fintype U] [DecidableEq U] [Fintype I]

/-- **The bound on one class** (plan §2.3): the inductive hypothesis on the smaller instance
(`p` constrained players, blocks `Qᵢ`, `Q'ᵢ` for `Zᵢ = 1`, default the normal form of `drop x`,
cylinder intersection `cylPair R (x (some 0)) s`) and `√(|Qᵢ| |Q'ᵢ|) ≥ 2/(1/|Qᵢ| + 1/|Q'ᵢ|)` give
`Σ_{validSet B' o} 1_{C'} σ' ≤ |validSet B' o| ∏ᵢ pairFactor p (B i) x s`. The comparison is of
squares, so no square root is taken. -/
theorem class_bound (ih : BoundAt p) {B : I → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) {y x : Inp (p + 1) U} {s : U → Bool}
    (hxs : (x, s) ∈ pairs B y) {R : Set (Inp (p + 1) U)}
    (hC' : IsCylIntersection (cylPair R (x (some 0)) s)) :
    ∑ z' ∈ validSet (newBlocks B (x (some 0)) s (zPat B x s))
        (normal B (x (some 0)) s (zPat B x s) (drop x)),
      (cylPair R (x (some 0)) s).indicator
        (blockSign (newBlocks B (x (some 0)) s (zPat B x s))) z' ≤
    ((validSet (newBlocks B (x (some 0)) s (zPat B x s))
        (normal B (x (some 0)) s (zPat B x s) (drop x))).card : ℝ) *
      ∏ i, pairFactor p (B i) x s := by
  have hrep := drop_mem_self hxs
  have hIH := ih (newBlocks B (x (some 0)) s (zPat B x s))
    (normal B (x (some 0)) s (zPat B x s) (drop x)) (cylPair R (x (some 0)) s)
    (newBlocks_pairwise hB (x (some 0)) s (zPat B x s)) hC'
  set T := ∑ z' ∈ validSet (newBlocks B (x (some 0)) s (zPat B x s))
      (normal B (x (some 0)) s (zPat B x s) (drop x)),
    (cylPair R (x (some 0)) s).indicator
      (blockSign (newBlocks B (x (some 0)) s (zPat B x s))) z' with hT
  set N := ((validSet (newBlocks B (x (some 0)) s (zPat B x s))
      (normal B (x (some 0)) s (zPat B x s) (drop x))).card : ℝ) with hN
  set Φ := ∏ i, pairFactor p (B i) x s with hΦ
  set P := ∏ ib, ((newBlocks B (x (some 0)) s (zPat B x s) ib).card : ℝ) with hP
  have hpos : ∀ ib, (0 : ℝ) < (newBlocks B (x (some 0)) s (zPat B x s) ib).card := fun ib => by
    have h1 := ((mem_validSet _ _ _).mp hrep).2 ib
    have h2 := card_common_le (drop x) (newBlocks B (x (some 0)) s (zPat B x s) ib)
    exact_mod_cast (by omega : 0 < (newBlocks B (x (some 0)) s (zPat B x s) ib).card)
  have hΦ0 : 0 ≤ Φ := prod_nonneg fun i _ => pairFactor_nonneg p (B i) x s
  have hPpos : 0 < P := prod_pos fun ib _ => hpos ib
  have hprod : P = ∏ i : {i // zPat B x s i = true},
      (((qSet (B i) s (x (some 0))).card : ℝ) * ((qSet (B i) (x (some 0)) s).card : ℝ)) := by
    rw [hP, Fintype.prod_prod_type]
    exact prod_congr rfl fun i _ => Fintype.prod_bool _
  have hM : ((2 : ℝ) ^ p - 1) ^ (2 * Fintype.card ({i // zPat B x s i = true} × Bool)) ≤
      Φ ^ 2 * P := by
    rw [hΦ, prod_pairFactor_eq, hprod, ← prod_pow, ← prod_mul_distrib, Fintype.card_prod,
      Fintype.card_bool,
      show 2 * (Fintype.card {i // zPat B x s i = true} * 2) =
        4 * Fintype.card {i // zPat B x s i = true} by ring,
      pow_mul, ← card_univ, ← prod_const]
    exact prod_le_prod₀ (fun i _ => by positivity) fun i _ =>
      amgm_block (hpos (i, false)) (hpos (i, true))
  have hsq : T ^ 2 ≤ (N * Φ) ^ 2 := by
    have h1 : T ^ 2 * P ≤ (N * Φ) ^ 2 * P :=
      calc T ^ 2 * P
          ≤ N ^ 2 * ((2 : ℝ) ^ p - 1) ^ (2 * Fintype.card ({i // zPat B x s i = true} × Bool)) :=
            hIH
        _ ≤ N ^ 2 * (Φ ^ 2 * P) := mul_le_mul_of_nonneg_left hM (sq_nonneg N)
        _ = (N * Φ) ^ 2 * P := by ring
    exact le_of_mul_le_mul_right h1 hPpos
  exact (le_abs_self T).trans (abs_le_of_sq_le_sq hsq (mul_nonneg (Nat.cast_nonneg _) hΦ0))

end ClassBound

/-! ### Regrouping by classes -/

section Regrouping

variable [Fintype U] [DecidableEq U] [Fintype I]

/-- **The decomposition on one class**: the weighted sum of `L` over the class of `(x, s)` is at
most the weighted sum of `∏ᵢ pairFactor`. On the class, `|A|` and `∏ᵢ pairFactor` are constant,
and `L` is `1_{C'} σ'` of the smaller instance (`fiber_eq_image`, `pairL_eq`,
`card_globalChoices_insert0`); `class_bound` compares the sums. -/
theorem fiber_le (ih : BoundAt p) {B : I → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) {y : Inp (p + 1) U}
    {R : Set (Inp (p + 1) U)} (hcyl : ∀ a b : U → Bool, IsCylIntersection (cylPair R a b))
    {x : Inp (p + 1) U} {s : U → Bool} (hxs : (x, s) ∈ pairs B y) :
    ∑ xs ∈ (pairs B y).filter (fun xs : Inp (p + 1) U × (U → Bool) =>
        classKey B xs.1 xs.2 = classKey B x s),
      pairL B R xs.1 xs.2 / ((globalChoices B y xs.1).card : ℝ) ≤
    ∑ xs ∈ (pairs B y).filter (fun xs : Inp (p + 1) U × (U → Bool) =>
        classKey B xs.1 xs.2 = classKey B x s),
      (∏ i, pairFactor p (B i) xs.1 xs.2) / ((globalChoices B y xs.1).card : ℝ) := by
  have hinj : Set.InjOn (fun z' : Inp p U => (insert0 (x (some 0)) z', s))
      (validSet (newBlocks B (x (some 0)) s (zPat B x s))
        (normal B (x (some 0)) s (zPat B x s) (drop x))) := fun z₁ _ z₂ _ h => by
    simpa using congrArg (fun xs : Inp (p + 1) U × (U → Bool) => drop xs.1) h
  rw [fiber_eq_image hB hxs, sum_image hinj, sum_image hinj]
  have hA : (0 : ℝ) < (globalChoices B y x).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x (some 0), self_mem_globalChoices (mem_pairs.mp hxs).1⟩)
  have hZ' : ∀ z' ∈ validSet (newBlocks B (x (some 0)) s (zPat B x s))
      (normal B (x (some 0)) s (zPat B x s) (drop x)),
      zPat B (insert0 (x (some 0)) z') s = zPat B x s := fun z' hz' => by
    have hk := (mem_pairs_of_mem_validSet hB hxs hz').2
    simp only [classKey, ClassKey.mk.injEq] at hk
    exact hk.2.2.1
  have hL : ∀ z' ∈ validSet (newBlocks B (x (some 0)) s (zPat B x s))
      (normal B (x (some 0)) s (zPat B x s) (drop x)),
      pairL B R (insert0 (x (some 0)) z') s /
          ((globalChoices B y (insert0 (x (some 0)) z')).card : ℝ) =
        (cylPair R (x (some 0)) s).indicator
          (blockSign (newBlocks B (x (some 0)) s (zPat B x s))) z' /
          ((globalChoices B y x).card : ℝ) := fun z' hz' => by
    obtain ⟨hxV', hsA'⟩ : insert0 (x (some 0)) z' ∈ validSet B y ∧
        s ∈ globalChoices B y (insert0 (x (some 0)) z') :=
      mem_pairs.mp (mem_pairs_of_mem_validSet hB hxs hz').1
    rw [card_globalChoices_insert0 hB hxs hz',
      pairL_eq ((mem_validSet _ _ _).mp hxV').2 ((Blocks.mem_globalChoices _ _ _ _).mp hsA').2,
      insert0_some_zero, drop_insert0, hZ' z' hz']
  have hR : ∀ z' ∈ validSet (newBlocks B (x (some 0)) s (zPat B x s))
      (normal B (x (some 0)) s (zPat B x s) (drop x)),
      (∏ i, pairFactor p (B i) (insert0 (x (some 0)) z') s) /
          ((globalChoices B y (insert0 (x (some 0)) z')).card : ℝ) =
        (∏ i, pairFactor p (B i) x s) / ((globalChoices B y x).card : ℝ) := fun z' hz' => by
    rw [card_globalChoices_insert0 hB hxs hz',
      prod_congr rfl fun i _ => pairFactor_congr (insert0_some_zero _ _) (congrFun (hZ' z' hz') i)]
  calc ∑ z' ∈ validSet (newBlocks B (x (some 0)) s (zPat B x s))
          (normal B (x (some 0)) s (zPat B x s) (drop x)),
        pairL B R (insert0 (x (some 0)) z') s /
          ((globalChoices B y (insert0 (x (some 0)) z')).card : ℝ)
      = ∑ z' ∈ validSet (newBlocks B (x (some 0)) s (zPat B x s))
          (normal B (x (some 0)) s (zPat B x s) (drop x)),
        (cylPair R (x (some 0)) s).indicator
          (blockSign (newBlocks B (x (some 0)) s (zPat B x s))) z' /
          ((globalChoices B y x).card : ℝ) := sum_congr rfl hL
    _ = (∑ z' ∈ validSet (newBlocks B (x (some 0)) s (zPat B x s))
          (normal B (x (some 0)) s (zPat B x s) (drop x)),
        (cylPair R (x (some 0)) s).indicator
          (blockSign (newBlocks B (x (some 0)) s (zPat B x s))) z') /
          ((globalChoices B y x).card : ℝ) := (sum_div _ _ _).symm
    _ ≤ (((validSet (newBlocks B (x (some 0)) s (zPat B x s))
          (normal B (x (some 0)) s (zPat B x s) (drop x))).card : ℝ) *
          ∏ i, pairFactor p (B i) x s) / ((globalChoices B y x).card : ℝ) :=
        (div_le_div_iff_of_pos_right hA).mpr (class_bound ih hB hxs (hcyl _ _))
    _ = ∑ z' ∈ validSet (newBlocks B (x (some 0)) s (zPat B x s))
          (normal B (x (some 0)) s (zPat B x s) (drop x)),
        (∏ i, pairFactor p (B i) x s) / ((globalChoices B y x).card : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_div_assoc]
    _ = _ := (sum_congr rfl hR).symm

/-- **The decomposition** ([RY15] (9), plan §2.3):
`Σ_{x ∈ V} Σ_{s ∈ A(x)} L(x, s) / |A(x)| ≤ Σ_{x ∈ V} Σ_{s ∈ A(x)} ∏ᵢ pairFactor / |A(x)|`,
by regrouping the summed pairs into classes (`Finset.sum_fiberwise_of_maps_to`) and `fiber_le`
on each class. -/
theorem sum_pairL_le (ih : BoundAt p) {B : I → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (y : Inp (p + 1) U)
    {R : Set (Inp (p + 1) U)} (hcyl : ∀ a b : U → Bool, IsCylIntersection (cylPair R a b)) :
    ∑ x ∈ validSet B y, ∑ s ∈ globalChoices B y x,
        pairL B R x s / ((globalChoices B y x).card : ℝ) ≤
      ∑ x ∈ validSet B y, ∑ s ∈ globalChoices B y x,
        (∏ i, pairFactor p (B i) x s) / ((globalChoices B y x).card : ℝ) := by
  have e : ∀ F : Inp (p + 1) U → (U → Bool) → ℝ,
      ∑ x ∈ validSet B y, ∑ s ∈ globalChoices B y x, F x s = ∑ xs ∈ pairs B y, F xs.1 xs.2 :=
    fun F => (sum_finset_product' (pairs B y) _ _ fun _ => mem_pairs).symm
  have hmap : ∀ xs ∈ pairs B y, classKey B xs.1 xs.2 ∈
      (pairs B y).image fun xs : Inp (p + 1) U × (U → Bool) => classKey B xs.1 xs.2 :=
    fun xs h => mem_image_of_mem _ h
  rw [e, e]
  calc ∑ xs ∈ pairs B y, pairL B R xs.1 xs.2 / ((globalChoices B y xs.1).card : ℝ)
      = ∑ k ∈ (pairs B y).image fun xs : Inp (p + 1) U × (U → Bool) => classKey B xs.1 xs.2,
          ∑ xs ∈ (pairs B y).filter (fun xs : Inp (p + 1) U × (U → Bool) =>
            classKey B xs.1 xs.2 = k),
          pairL B R xs.1 xs.2 / ((globalChoices B y xs.1).card : ℝ) :=
        (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ k ∈ (pairs B y).image fun xs : Inp (p + 1) U × (U → Bool) => classKey B xs.1 xs.2,
          ∑ xs ∈ (pairs B y).filter (fun xs : Inp (p + 1) U × (U → Bool) =>
            classKey B xs.1 xs.2 = k),
          (∏ i, pairFactor p (B i) xs.1 xs.2) / ((globalChoices B y xs.1).card : ℝ) := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨⟨x, s⟩, hxs, rfl⟩ := mem_image.mp hk
        exact fiber_le ih hB hcyl hxs
    _ = _ := sum_fiberwise_of_maps_to hmap _

end Regrouping

/-! ### Cauchy–Schwarz over player `some 0` (plan §2.1) -/

/-- **Cauchy–Schwarz** ([RY15] (8)): with `C = S₀ ∩ R` and `S₀` blind to player `some 0`,
`(Σ_{x ∈ V} 1_C σ)² ≤ |V| · Σ_{x ∈ V} Σ_{s ∈ A(x)} L(x, s) / |A(x)|`. Group by `z = drop x`
(`sum_validSet_eq_sum_drop`); the fibers `A(insert0 y₀ z)` are nonempty, and `1_{S₀}` is a
weight in `[0, 1]` constant on each fiber (`sq_sum_fiber_le`). -/
theorem sq_sum_le [Fintype U] [DecidableEq U] [Fintype I] {B : I → Finset U}
    (y : Inp (p + 1) U) {C R : Set (Inp (p + 1) U)} {S₀ : Set (Inp p U)}
    (hCR : ∀ x, x ∈ C ↔ drop x ∈ S₀ ∧ x ∈ R) :
    (∑ x ∈ validSet B y, C.indicator (blockSign B) x) ^ 2 ≤
      ((validSet B y).card : ℝ) * ∑ x ∈ validSet B y, ∑ s ∈ globalChoices B y x,
        pairL B R x s / ((globalChoices B y x).card : ℝ) := by
  classical
  have hFw : ∀ (z : Inp p U) (s : U → Bool),
      globalChoices B y (insert0 s z) = globalChoices B y (insert0 (y (some 0)) z) :=
    fun z s => by rw [← withFirst_insert0 (y (some 0)) s z, globalChoices_withFirst]
  have hind : ∀ (z : Inp p U) (s : U → Bool), C.indicator (blockSign B) (insert0 s z) =
      (if z ∈ S₀ then (1 : ℝ) else 0) * R.indicator (blockSign B) (insert0 s z) := by
    intro z s
    by_cases h0 : z ∈ S₀
    · by_cases h1 : insert0 s z ∈ R
      · rw [Set.indicator_of_mem ((hCR _).mpr ⟨by rw [drop_insert0]; exact h0, h1⟩),
          Set.indicator_of_mem h1, ite_eq_left h0, one_mul]
      · rw [Set.indicator_of_notMem fun h => h1 ((hCR _).mp h).2, Set.indicator_of_notMem h1,
          mul_zero]
    · rw [Set.indicator_of_notMem fun h => h0 (by simpa using ((hCR _).mp h).1),
        ite_eq_right h0, zero_mul]
  have hFne : ∀ z ∈ (validSet B y).image drop,
      (globalChoices B y (insert0 (y (some 0)) z)).Nonempty := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    refine ⟨x (some 0), ?_⟩
    rw [← withFirst_eq_insert0, globalChoices_withFirst]
    exact self_mem_globalChoices hx
  have hcs := sq_sum_fiber_le ((validSet B y).image drop)
    (fun z => globalChoices B y (insert0 (y (some 0)) z)) (fun z => if z ∈ S₀ then (1 : ℝ) else 0)
    (fun z s => R.indicator (blockSign B) (insert0 s z))
    (fun z _ => by split_ifs <;> norm_num) hFne
  have h1 : ∑ x ∈ validSet B y, C.indicator (blockSign B) x =
      ∑ z ∈ (validSet B y).image drop, (if z ∈ S₀ then (1 : ℝ) else 0) *
        ∑ s ∈ globalChoices B y (insert0 (y (some 0)) z),
          R.indicator (blockSign B) (insert0 s z) := by
    rw [sum_validSet_eq_sum_drop]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun s _ => hind z s
  have h2 : ∑ z ∈ (validSet B y).image drop,
      ((globalChoices B y (insert0 (y (some 0)) z)).card : ℝ) = (validSet B y).card := by
    have h := sum_validSet_eq_sum_drop B y fun _ => (1 : ℝ)
    simp only [sum_const, nsmul_eq_mul, mul_one] at h
    exact h.symm
  have h3 : ∑ z ∈ (validSet B y).image drop,
      (∑ s ∈ globalChoices B y (insert0 (y (some 0)) z),
        ∑ s' ∈ globalChoices B y (insert0 (y (some 0)) z),
          R.indicator (blockSign B) (insert0 s z) * R.indicator (blockSign B) (insert0 s' z)) /
        ((globalChoices B y (insert0 (y (some 0)) z)).card : ℝ) =
      ∑ x ∈ validSet B y, ∑ s ∈ globalChoices B y x,
        pairL B R x s / ((globalChoices B y x).card : ℝ) := by
    rw [sum_validSet_eq_sum_drop B y fun x => ∑ s ∈ globalChoices B y x,
      pairL B R x s / ((globalChoices B y x).card : ℝ)]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun s _ => ?_
    rw [hFw z s, sum_div]
    refine sum_congr rfl fun s' _ => ?_
    rw [pairL, withFirst_insert0]
  rw [h1, ← h2, ← h3]
  exact hcs

/-! ### Assembly -/

/-- `pairFactor p T` depends only on the coordinates in `T`. -/
theorem pairFactor_local [DecidableEq U] {T : Finset U} {x x' : Inp (p + 1) U}
    {s s' : U → Bool} (hx : ∀ j, ∀ u ∈ T, x j u = x' j u) (hs : ∀ u ∈ T, s u = s' u) :
    pairFactor p T x s = pairFactor p T x' s' := by
  have h1 : common x T = common x' T := Blocks.common_congr fun j u hu => hx (some j) u hu
  have h2 : common (withFirst x s) T = common (withFirst x' s') T :=
    Blocks.common_congr fun j u hu => Blocks.withFirst_congr hx hs (some j) u hu
  have h3 : (T.filter fun u => x (some 0) u = true ∧ s u = false) =
      T.filter fun u => x' (some 0) u = true ∧ s' u = false :=
    filter_congr fun u hu => by rw [hx (some 0) u hu, hs u hu]
  have h4 : (T.filter fun u => s u = true ∧ x (some 0) u = false) =
      T.filter fun u => s' u = true ∧ x' (some 0) u = false :=
    filter_congr fun u hu => by rw [hx (some 0) u hu, hs u hu]
  rw [pairFactor_def, pairFactor_def, h1, h2, h3, h4]

/-- **The induction step** (plan §2.1–§2.4): the bound at `p` and the per-block estimate give the
bound at `p + 1`. Cauchy–Schwarz (`sq_sum_le`), the decomposition (`sum_pairL_le`) and the
factorization over blocks (`sum_pairs_prod`, `card_validSet`) reduce it to `BlockPairEstimate`
on each block. -/
theorem boundAt_succ (h : BlockPairEstimate) (ih : BoundAt p) : BoundAt (p + 1) := by
  intro U I _ _ _ B y C hB hC
  obtain ⟨S₀, R, hCR, hcyl⟩ := isCylIntersection_split hC
  have h1 := sq_sum_le (B := B) y hCR
  have h2 := sum_pairL_le ih hB y hcyl
  have h3 := sum_pairs_prod hB y (fun i x s => pairFactor p (B i) x s)
    fun i _ _ _ _ hx hs => pairFactor_local hx hs
  have hW0 : ∀ i, 0 ≤ ∑ x ∈ (blockValid (B i) : Finset (Inp (p + 1) U)),
      ∑ s ∈ firstChoices x (B i), pairFactor p (B i) x s / ((firstChoices x (B i)).card : ℝ) :=
    fun i => sum_nonneg fun x _ => sum_nonneg fun s _ =>
      div_nonneg (pairFactor_nonneg p (B i) x s) (Nat.cast_nonneg _)
  have hV : ((validSet B y).card : ℝ) =
      ∏ i, ((blockValid (B i) : Finset (Inp (p + 1) U)).card : ℝ) := by
    rw [card_validSet hB y, Nat.cast_prod]
  have hB0 : 0 ≤ ∏ i, ((B i).card : ℝ) := prod_nonneg fun i _ => Nat.cast_nonneg _
  calc (∑ x ∈ validSet B y, C.indicator (blockSign B) x) ^ 2 * ∏ i, ((B i).card : ℝ)
      ≤ (((validSet B y).card : ℝ) * ∑ x ∈ validSet B y, ∑ s ∈ globalChoices B y x,
          pairL B R x s / ((globalChoices B y x).card : ℝ)) * ∏ i, ((B i).card : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hB0
    _ ≤ (((validSet B y).card : ℝ) * ∑ x ∈ validSet B y, ∑ s ∈ globalChoices B y x,
          (∏ i, pairFactor p (B i) x s) / ((globalChoices B y x).card : ℝ)) *
          ∏ i, ((B i).card : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) hB0
    _ = ((validSet B y).card : ℝ) * ∏ i, (((B i).card : ℝ) *
          ∑ x ∈ (blockValid (B i) : Finset (Inp (p + 1) U)), ∑ s ∈ firstChoices x (B i),
            pairFactor p (B i) x s / ((firstChoices x (B i)).card : ℝ)) := by
        rw [h3, prod_mul_distrib]
        ring
    _ ≤ ((validSet B y).card : ℝ) * ∏ i, (((2 : ℝ) ^ (p + 1) - 1) ^ 2 *
          ((blockValid (B i) : Finset (Inp (p + 1) U)).card : ℝ)) :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => mul_nonneg (Nat.cast_nonneg _)
          (hW0 i)) fun i _ => h p (B i)) (Nat.cast_nonneg _)
    _ = ((validSet B y).card : ℝ) ^ 2 * ((2 : ℝ) ^ (p + 1) - 1) ^ (2 * Fintype.card I) := by
        rw [prod_mul_distrib, prod_const, card_univ, ← hV, pow_mul]
        ring

/-! ### The base case -/

/-- **The base case** `p = 0`: with only the free player, a cylinder intersection is `∅` or
everything (`isCylIntersection_zero`). For `∅` the left side is `0`. For everything, either `I`
is empty (`σ ≡ 1`, both sides `|V|²`) or `Σ_V σ = 0` (`sum_validSet_blockSign`). The right side is
`|V|² · 0^{2|I|} ≥ 0`. -/
theorem boundAt_zero : BoundAt 0 := by
  intro U I _ _ _ B y C hB hC
  have hR : 0 ≤ ((validSet B y).card : ℝ) ^ 2 * ((2 : ℝ) ^ 0 - 1) ^ (2 * Fintype.card I) :=
    mul_nonneg (sq_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
  rcases isCylIntersection_zero hC with rfl | rfl
  · simp only [Set.indicator_empty, sum_const_zero]
    rw [zero_pow two_ne_zero, zero_mul]
    exact hR
  · rw [Set.indicator_univ]
    rcases isEmpty_or_nonempty I with hI | hI
    · have hσ : ∀ x : Inp 0 U, blockSign B x = 1 := fun x => by
        rw [blockSign_def, univ_eq_empty, prod_empty]
      simp only [hσ, sum_const, nsmul_eq_mul, mul_one, univ_eq_empty, prod_empty,
        Fintype.card_eq_zero, mul_zero, pow_zero, le_refl]
    · rw [sum_validSet_blockSign hB y, zero_pow two_ne_zero, zero_mul]
      exact hR

end DisjDet.Disc

/-- **The block discrepancy bound** ([She12] Theorem 4.2; [RY15] Appendix B, inequality (7)),
from the per-block estimate: by induction on the number `p` of constrained players
(`DisjDet.Disc.boundAt_zero`, `DisjDet.Disc.boundAt_succ`). Stage 6 combines it with
`blockPairEstimate`. -/
theorem disjBlockDiscBound_of (h : BlockPairEstimate) : DisjBlockDiscBound := by
  refine DisjDet.Disc.disjBlockDiscBound_iff_forall.mpr fun p => ?_
  induction p with
  | zero => exact DisjDet.Disc.boundAt_zero
  | succ p ih => exact DisjDet.Disc.boundAt_succ h ih

end CommunicationComplexity.NOF
