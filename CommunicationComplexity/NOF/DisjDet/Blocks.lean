import CommunicationComplexity.NOF.DisjDet.Interfaces

/-!
# The block toolkit for the deterministic disjointness bound

Stage 2 of `NOF_DISJ_DET_PLAN.md`: the counting, factorization, Cauchy–Schwarz and cylinder
lemmas behind the induction of [RY15] Appendix B (Stage 4) and the lower bound (Stage 5).
Source: [RY15] A. Rao and A. Yehudayoff, *Simplified lower bounds on the multiparty communication
complexity of disjointness*, CCC 2015 (ECCC TR14-060, revision 1, Appendix B). The definitions
`Inp`, `common`, `validSet`, `blockSign`, `withFirst`, `firstChoices` and `blockValid` are those
of `NOF/DisjDet/Interfaces.lean`.

## Factorization over blocks (plan §2.4, [RY15] (11))

* `boxSet B d`: the functions `U → M` equal to `d` off the blocks `B i`.
* `sum_boxSet_prod`: for pairwise disjoint blocks, a sum over `boxSet B d` of a product of
  block-local factors is the product of the per-block sums. It is proved by induction on the set
  of blocks (`Blocks.sum_boxOn_prod`): adding a block `a` splits a function into its values on
  `B a` and the rest. Every other product formula is derived from it.
* `sum_validSet_prod`, `card_validSet`: the same for `validSet`. An input is written element-major
  (`Function.swap`, `U → (Option (Fin p) → Bool)`), and the validity of each block becomes an
  indicator factor. A block-local function may change its default off the block
  (`Blocks.sum_boxSet_unit_congr`), which turns each factor into a sum over `blockValid`.

## One block (plan §2.5)

* `card_blockValid`: `|blockValid B| = ℓ (2^p − 1)^{ℓ−1} 2^ℓ` with `ℓ = |B|`. The configurations
  are split by their common element `c` (`Finset.card_biUnion`); for fixed `c` they form a
  `Fintype.piFinset` of per-element sets of membership vectors (`Blocks.vecSet`).
* `two_mul_card_blockValid_disjoint`: toggling the free player's membership of the common element
  (`Blocks.toggle`) is an involution that swaps disjoint and non-disjoint configurations.
* `sum_validSet_blockSign` (`Σ_V σ = 0` once there is a block) and `card_validSet_allDisjoint`
  (the all-disjoint inputs are a `2^{−|I|}` fraction of `V`), from `sum_validSet_prod`.

## Player `some 0` (plan §2.1–2.4)

* `drop` removes player `some 0` and renames `some (j + 1)` to `some j`; `insert0 a` inserts `a`
  as player `some 0`'s set. `drop_insert0`, `insert0_drop`, `insert0_some_zero` and
  `withFirst_eq_insert0` relate them.
* `globalChoices B y x`: the replacements `A(x)` for player `some 0`'s set that keep `x` valid.
  `card_globalChoices`: `|A(x)| = ∏ᵢ |firstChoices x (B i)|`. `self_mem_globalChoices`,
  `withFirst_mem_validSet` and `globalChoices_withFirst` are the basic facts.
* `sum_validSet_eq_sum_drop`: a sum over `validSet` regrouped by the other players' inputs.
* `sum_pairs_prod`: the weighted pair sum of §2.4 factorizes into per-block weighted sums. A pair
  `(x, s)` is one element-major function `U → (Option (Fin (p + 1)) → Bool) × Bool`
  (`Blocks.sum_pairs_eq_sum_boxSet`). Every denominator is positive on the summed pairs
  (`Blocks.card_firstChoices_pos`); no division by zero is used.
* `sq_sum_fiber_le`: the weighted Cauchy–Schwarz inequality of §2.1, from
  `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`.
* `isCylIntersection_split`: a cylinder intersection is `S₀ ∩ R`, with `S₀` blind to player
  `some 0` and `R` the intersection of the other cylinders; fixing player `some 0`'s set to two
  values in `R` gives a cylinder intersection of the smaller game. `isCylIntersection_zero`: with
  only the free player, a cylinder intersection is `∅` or everything.

Helpers live in the namespace `DisjDet.Blocks`.
-/

namespace CommunicationComplexity.NOF.DisjDet

open Finset
open scoped BigOperators

variable {p : ℕ} {U I M : Type}

/-! ### Factorization over blocks -/

/-- **Functions equal to `d` off the blocks** `B i`. With `M = Option (Fin p) → Bool` these are
the inputs equal to a default off the blocks, written element-major (`Function.swap`). -/
def boxSet [Fintype U] [DecidableEq U] [Fintype I] [Fintype M] [DecidableEq M]
    (B : I → Finset U) (d : U → M) : Finset (U → M) :=
  univ.filter fun f => ∀ u, (∀ i, u ∉ B i) → f u = d u

namespace Blocks

/-- Membership in `boxSet`. -/
theorem mem_boxSet [Fintype U] [DecidableEq U] [Fintype I] [Fintype M] [DecidableEq M]
    (B : I → Finset U) (d : U → M) (f : U → M) :
    f ∈ boxSet B d ↔ ∀ u, (∀ i, u ∉ B i) → f u = d u := by
  simp [boxSet]

/-- Membership in `boxSet` for a single block. -/
@[simp] theorem mem_boxSet_unit [Fintype U] [DecidableEq U] [Fintype M] [DecidableEq M]
    (B : Finset U) (d : U → M) (f : U → M) :
    f ∈ boxSet (fun _ : Unit => B) d ↔ ∀ u, u ∉ B → f u = d u := by
  simp [boxSet]

/-- Functions equal to `d` off the blocks indexed by `T`. -/
def boxOn [Fintype U] [DecidableEq U] [Fintype M] [DecidableEq M] (T : Finset I)
    (B : I → Finset U) (d : U → M) : Finset (U → M) :=
  univ.filter fun f => ∀ u, (∀ i ∈ T, u ∉ B i) → f u = d u

/-- Membership in `boxOn`. -/
theorem mem_boxOn [Fintype U] [DecidableEq U] [Fintype M] [DecidableEq M] (T : Finset I)
    (B : I → Finset U) (d : U → M) (f : U → M) :
    f ∈ boxOn T B d ↔ ∀ u, (∀ i ∈ T, u ∉ B i) → f u = d u := by
  simp [boxOn]

/-- The factorization over the blocks indexed by a finset `T`, by induction on `T`. -/
theorem sum_boxOn_prod {R : Type*} [CommSemiring R] [Fintype U] [DecidableEq U] [Fintype M]
    [DecidableEq M] [DecidableEq I] {B : I → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (d : U → M)
    (F : I → (U → M) → R) (hF : ∀ i f f', (∀ u ∈ B i, f u = f' u) → F i f = F i f')
    (T : Finset I) :
    ∑ f ∈ boxOn T B d, ∏ i ∈ T, F i f = ∏ i ∈ T, ∑ f ∈ boxSet (fun _ : Unit => B i) d, F i f := by
  induction T using Finset.induction_on with
  | empty =>
    have h : boxOn (∅ : Finset I) B d = {d} := by
      ext f
      simp [mem_boxOn, funext_iff]
    simp [h]
  | insert a T ha ih =>
    simp only [prod_insert ha]
    rw [← ih, sum_mul_sum, ← sum_product']
    have hdis : ∀ i ∈ T, ∀ u ∈ B a, u ∉ B i := fun i hi u hua hui =>
      Finset.disjoint_left.mp (hB (show a ≠ i from fun h => ha (h ▸ hi))) hua hui
    refine sum_nbij' (fun f => (fun u => if u ∈ B a then f u else d u,
        fun u => if u ∈ B a then d u else f u))
      (fun gh u => if u ∈ B a then gh.1 u else gh.2 u) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      rw [mem_boxOn] at hf
      simp only [mem_product, mem_boxSet_unit, mem_boxOn]
      refine ⟨fun u hu => by simp [hu], fun u hu => ?_⟩
      by_cases hua : u ∈ B a
      · simp [hua]
      · simp only [hua, ite_false]
        exact hf u (by simpa [hua] using hu)
    · rintro ⟨g, h⟩ hgh
      simp only [mem_product, mem_boxSet_unit, mem_boxOn] at hgh
      rw [mem_boxOn]
      intro u hu
      have hua : u ∉ B a := hu a (mem_insert_self a T)
      simp only [hua, ite_false]
      exact hgh.2 u fun i hi => hu i (mem_insert_of_mem hi)
    · intro f _
      funext u
      by_cases hua : u ∈ B a <;> simp [hua]
    · rintro ⟨g, h⟩ hgh
      simp only [mem_product, mem_boxSet_unit, mem_boxOn] at hgh
      refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
      · by_cases hua : u ∈ B a
        · simp [hua]
        · simp [hua, hgh.1 u hua]
      · by_cases hua : u ∈ B a
        · simp [hua, hgh.2 u fun i hi => hdis i hi u hua]
        · simp [hua]
    · intro f _
      congr 1
      · exact hF a _ _ fun u hu => by simp [hu]
      · refine prod_congr rfl fun i hi => hF i _ _ fun u hu => ?_
        have hua : u ∉ B a := fun h => hdis i hi u h hu
        simp [hua]

/-- Changing the default off a single block does not change a sum of a block-local function. -/
theorem sum_boxSet_unit_congr {R : Type*} [AddCommMonoid R] [Fintype U] [DecidableEq U]
    [Fintype M] [DecidableEq M] (B : Finset U) (d d' : U → M) (G : (U → M) → R)
    (hG : ∀ f f', (∀ u ∈ B, f u = f' u) → G f = G f') :
    ∑ f ∈ boxSet (fun _ : Unit => B) d, G f = ∑ f ∈ boxSet (fun _ : Unit => B) d', G f := by
  refine sum_nbij' (fun f u => if u ∈ B then f u else d' u)
    (fun f u => if u ∈ B then f u else d u) ?_ ?_ ?_ ?_ ?_
  · intro f _
    rw [mem_boxSet_unit]
    intro u hu
    simp [hu]
  · intro f _
    rw [mem_boxSet_unit]
    intro u hu
    simp [hu]
  · intro f hf
    rw [mem_boxSet_unit] at hf
    funext u
    by_cases hu : u ∈ B
    · simp [hu]
    · simp [hu, hf u hu]
  · intro f hf
    rw [mem_boxSet_unit] at hf
    funext u
    by_cases hu : u ∈ B
    · simp [hu]
    · simp [hu, hf u hu]
  · intro f _
    exact hG _ _ fun u hu => by simp [hu]

/-- The factorization lemma over any commutative semiring. -/
theorem sum_boxSet_prod' {R : Type*} [CommSemiring R] [Fintype U] [DecidableEq U] [Fintype I]
    [Fintype M] [DecidableEq M] {B : I → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (d : U → M)
    (F : I → (U → M) → R) (hF : ∀ i f f', (∀ u ∈ B i, f u = f' u) → F i f = F i f') :
    ∑ f ∈ boxSet B d, ∏ i, F i f = ∏ i, ∑ f ∈ boxSet (fun _ : Unit => B i) d, F i f := by
  classical
  have h : boxSet B d = boxOn univ B d := by
    ext f
    simp [mem_boxSet, mem_boxOn]
  rw [h]
  exact sum_boxOn_prod hB d F hF univ

end Blocks

/-- **Factorization over blocks** ([RY15] (11), plan §2.4). For pairwise disjoint blocks and
functions `F i` that depend only on the coordinates in `B i`, the sum of `∏ᵢ F i` over the
functions equal to `d` off the blocks is the product of the per-block sums over the functions
equal to `d` off `B i`. -/
theorem sum_boxSet_prod [Fintype U] [DecidableEq U] [Fintype I] [Fintype M] [DecidableEq M]
    {B : I → Finset U} (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (d : U → M)
    (F : I → (U → M) → ℝ) (hF : ∀ i f f', (∀ u ∈ B i, f u = f' u) → F i f = F i f') :
    ∑ f ∈ boxSet B d, ∏ i, F i f = ∏ i, ∑ f ∈ boxSet (fun _ : Unit => B i) d, F i f :=
  Blocks.sum_boxSet_prod' hB d F hF


namespace Blocks

/-- The common part on `B` depends only on the constrained players' coordinates in `B`. -/
theorem common_congr {x x' : Inp p U} {B : Finset U}
    (h : ∀ j : Fin p, ∀ u ∈ B, x (some j) u = x' (some j) u) : common x B = common x' B := by
  rw [common_def, common_def]
  exact filter_congr fun u hu => forall_congr' fun j => by rw [h j u hu]

/-- A sum over `validSet` as a sum over element-major functions equal to the default off the
blocks, with the validity condition as an indicator. -/
theorem sum_validSet_eq_sum_boxSet {R : Type*} [AddCommMonoid R] [Fintype U] [DecidableEq U]
    [Fintype I] (B : I → Finset U) (y : Inp p U) (G : Inp p U → R) :
    ∑ x ∈ validSet B y, G x = ∑ f ∈ boxSet B (Function.swap y),
      if ∀ i, (common (Function.swap f) (B i)).card = 1 then G (Function.swap f) else 0 := by
  rw [← sum_filter]
  refine sum_nbij' (fun x => Function.swap x) (fun f => Function.swap f) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_validSet] at hx
    rw [mem_filter, mem_boxSet]
    exact ⟨fun u hu => funext fun j => hx.1 u hu j, hx.2⟩
  · intro f hf
    rw [mem_filter, mem_boxSet] at hf
    rw [mem_validSet]
    exact ⟨fun u hu j => congrFun (hf.1 u hu) j, hf.2⟩
  · intro x _
    rfl
  · intro f _
    rfl
  · intro x _
    rfl

/-- `sum_validSet_prod` over any commutative semiring. -/
theorem sum_validSet_prod' {R : Type*} [CommSemiring R] [Fintype U] [DecidableEq U] [Fintype I]
    {B : I → Finset U} (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (y : Inp p U)
    (F : I → Inp p U → R) (hF : ∀ i x x', (∀ j, ∀ u ∈ B i, x j u = x' j u) → F i x = F i x') :
    ∑ x ∈ validSet B y, ∏ i, F i x = ∏ i, ∑ x ∈ (blockValid (B i) : Finset (Inp p U)), F i x := by
  rw [sum_validSet_eq_sum_boxSet]
  have h1 : ∀ f : U → Option (Fin p) → Bool,
      (if ∀ i, (common (Function.swap f) (B i)).card = 1 then
        ∏ i, F i (Function.swap f) else 0) =
      ∏ i, (if (common (Function.swap f) (B i)).card = 1 then F i (Function.swap f) else 0) :=
    fun f => Fintype.prod_ite_zero.symm
  rw [sum_congr rfl fun f _ => h1 f, sum_boxSet_prod' hB]
  · refine prod_congr rfl fun i _ => ?_
    rw [blockValid_def, sum_validSet_eq_sum_boxSet]
    simp only [forall_const]
    refine sum_boxSet_unit_congr _ _ _ _ fun f f' hff => ?_
    have hc : common (Function.swap f) (B i) = common (Function.swap f') (B i) :=
      common_congr fun j u hu => congrFun (hff u hu) (some j)
    rw [hc, hF i (Function.swap f) (Function.swap f') fun j u hu => congrFun (hff u hu) j]
  · intro i f f' hff
    have hc : common (Function.swap f) (B i) = common (Function.swap f') (B i) :=
      common_congr fun j u hu => congrFun (hff u hu) (some j)
    rw [hc, hF i (Function.swap f) (Function.swap f') fun j u hu => congrFun (hff u hu) j]

end Blocks

/-- **Factorization of sums over `validSet`** (plan §2.4): for block-local factors `F i`, the
sum of `∏ᵢ F i` over `validSet B y` is the product of the per-block sums over `blockValid`. -/
theorem sum_validSet_prod [Fintype U] [DecidableEq U] [Fintype I] {B : I → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (y : Inp p U) (F : I → Inp p U → ℝ)
    (hF : ∀ i x x', (∀ j, ∀ u ∈ B i, x j u = x' j u) → F i x = F i x') :
    ∑ x ∈ validSet B y, ∏ i, F i x = ∏ i, ∑ x ∈ (blockValid (B i) : Finset (Inp p U)), F i x :=
  Blocks.sum_validSet_prod' hB y F hF

/-- `|V| = ∏ᵢ |𝒱(Bᵢ)|`: the valid inputs are independent across blocks. -/
theorem card_validSet [Fintype U] [DecidableEq U] [Fintype I] {B : I → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (y : Inp p U) :
    (validSet B y).card = ∏ i, (blockValid (B i) : Finset (Inp p U)).card := by
  simpa using Blocks.sum_validSet_prod' (R := ℕ) hB y (fun _ _ => 1) fun _ _ _ _ => rfl

namespace Blocks

/-- The membership vectors (over all players) in which every constrained player is present. -/
def allOnes (p : ℕ) : Finset (Option (Fin p) → Bool) :=
  univ.filter fun v => ∀ j : Fin p, v (some j) = true

/-- The membership vectors in which some constrained player is absent. -/
def notAllOnes (p : ℕ) : Finset (Option (Fin p) → Bool) :=
  univ.filter fun v => ¬ ∀ j : Fin p, v (some j) = true

/-- Two vectors have every constrained player present: the free player's bit is free. -/
theorem card_allOnes (p : ℕ) : (allOnes p).card = 2 := by
  have h : (allOnes p).card = (univ : Finset Bool).card := by
    refine card_nbij' (fun v => v none) (fun b o => Option.elim o b fun _ => true) ?_ ?_ ?_ ?_
    · intro v _
      simp
    · intro b _
      simp [allOnes]
    · intro v hv
      simp [allOnes] at hv
      funext o
      cases o <;> simp [hv]
    · intro b _
      rfl
  simpa using h

/-- The other `2^{p+1} − 2 = 2 (2^p − 1)` vectors miss some constrained player. -/
theorem card_notAllOnes (p : ℕ) : (notAllOnes p).card = 2 * (2 ^ p - 1) := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Option (Fin p) → Bool)))
    (fun v => ∀ j : Fin p, v (some j) = true)
  change (allOnes p).card + (notAllOnes p).card = _ at h
  rw [card_allOnes, card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_bool,
    Fintype.card_fin, pow_succ] at h
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  omega

end Blocks

namespace Blocks

/-- The membership vectors allowed at `u` in a configuration on `B` with common element `c`. -/
def vecSet [DecidableEq U] (B : Finset U) (c u : U) : Finset (Option (Fin p) → Bool) :=
  if u ∈ B then (if u = c then allOnes p else notAllOnes p) else {fun _ => false}

/-- The sizes of the per-element sets: `2` at `c`, `2 (2^p − 1)` elsewhere in `B`, `1` off
`B`. -/
theorem card_vecSet [DecidableEq U] (B : Finset U) (c u : U) :
    (vecSet (p := p) B c u).card = if u ∈ B then (if u = c then 2 else 2 * (2 ^ p - 1)) else 1 := by
  unfold vecSet
  split_ifs
  · exact card_allOnes p
  · exact card_notAllOnes p
  · exact card_singleton _

/-- The configurations of `blockValid B`, element-major, split by the common element. -/
theorem card_blockValid_eq_card_biUnion [Fintype U] [DecidableEq U] (B : Finset U) :
    (blockValid B : Finset (Inp p U)).card =
      (B.biUnion fun c => Fintype.piFinset fun u => vecSet (p := p) B c u).card := by
  refine card_nbij' (fun x => Function.swap x) (fun f => Function.swap f) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_coe, blockValid_def, mem_validSet] at hx
    obtain ⟨c, hc⟩ := card_eq_one.mp (hx.2 ())
    have hcm : c ∈ common x B := by rw [hc]; exact mem_singleton_self c
    rw [common_def, mem_filter] at hcm
    rw [mem_coe, mem_biUnion]
    refine ⟨c, hcm.1, Fintype.mem_piFinset.mpr fun u => ?_⟩
    unfold vecSet
    split_ifs with hu huc
    · subst huc
      simpa [allOnes, Function.swap] using hcm.2
    · simp only [notAllOnes, mem_filter, mem_univ, true_and, Function.swap]
      intro hall
      have hum : u ∈ common x B := by
        rw [common_def, mem_filter]
        exact ⟨hu, hall⟩
      rw [hc, mem_singleton] at hum
      exact huc hum
    · rw [mem_singleton]
      funext j
      exact hx.1 u (fun _ => hu) j
  · intro f hf
    rw [mem_coe, mem_biUnion] at hf
    obtain ⟨c, hcB, hf⟩ := hf
    rw [Fintype.mem_piFinset] at hf
    rw [mem_coe, blockValid_def, mem_validSet]
    refine ⟨fun u hu j => ?_, fun _ => card_eq_one.mpr ⟨c, ?_⟩⟩
    · have h := hf u
      unfold vecSet at h
      rw [ite_eq_right (hu ())] at h
      rw [mem_singleton] at h
      exact congrFun h j
    · ext u
      rw [common_def, mem_filter, mem_singleton]
      constructor
      · rintro ⟨huB, hall⟩
        by_contra huc
        have h := hf u
        unfold vecSet at h
        rw [ite_eq_left huB, ite_eq_right huc] at h
        simp only [notAllOnes, mem_filter, mem_univ, true_and] at h
        exact h hall
      · rintro rfl
        have h := hf u
        unfold vecSet at h
        rw [ite_eq_left hcB, ite_eq_left rfl] at h
        simp only [allOnes, mem_filter, mem_univ, true_and] at h
        exact ⟨hcB, h⟩
  · intro x _
    rfl
  · intro f _
    rfl

end Blocks

/-- **The number of valid configurations of one block** ([RY15] (12), plan §2.5):
`|𝒱(B)| = ℓ (2^p − 1)^{ℓ−1} 2^ℓ` with `ℓ = |B|`. Choose the common element; every other element
of `B` has a constrained-membership vector other than all ones; the free player's set is
arbitrary. Both sides are `0` for an empty block, and at `p = 0` unless `ℓ = 1`. -/
theorem card_blockValid [Fintype U] [DecidableEq U] (B : Finset U) :
    (blockValid B : Finset (Inp p U)).card = B.card * (2 ^ p - 1) ^ (B.card - 1) * 2 ^ B.card := by
  rw [Blocks.card_blockValid_eq_card_biUnion, card_biUnion]
  · have h : ∀ c ∈ B, (Fintype.piFinset fun u => Blocks.vecSet (p := p) B c u).card =
        2 * (2 * (2 ^ p - 1)) ^ (B.card - 1) := by
      intro c hc
      rw [Fintype.card_piFinset]
      simp only [Blocks.card_vecSet]
      rw [Fintype.prod_ite_mem, ← mul_prod_erase B _ hc, ite_eq_left rfl,
        prod_congr rfl fun u hu => ite_eq_right (ne_of_mem_erase hu), prod_const,
        card_erase_of_mem hc]
    rw [sum_congr rfl h, sum_const, smul_eq_mul]
    rcases Nat.eq_zero_or_pos B.card with h0 | hpos
    · rw [h0]
      simp
    · obtain ⟨m, hm⟩ : ∃ m, B.card = m + 1 := ⟨B.card - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel, mul_pow, pow_succ]
      ring
  · intro c hc c' hc' hne
    rw [Function.onFun, disjoint_left]
    intro f hf hf'
    rw [Fintype.mem_piFinset] at hf hf'
    have h1 := hf c
    have h2 := hf' c
    unfold Blocks.vecSet at h1 h2
    rw [ite_eq_left (mem_coe.mp hc), ite_eq_left rfl] at h1
    rw [ite_eq_left (mem_coe.mp hc), ite_eq_right hne] at h2
    simp only [Blocks.allOnes, Blocks.notAllOnes, mem_filter, mem_univ, true_and] at h1 h2
    exact h2 h1

namespace Blocks

/-- Toggle the free player's membership of the common elements of `B`. -/
def toggle [DecidableEq U] (B : Finset U) (x : Inp p U) : Inp p U
  | none => fun u => if u ∈ common x B then !x none u else x none u
  | some j => x (some j)

/-- Toggling does not change the common part. -/
theorem common_toggle [DecidableEq U] (B : Finset U) (x : Inp p U) :
    common (toggle B x) B = common x B :=
  common_congr fun _ _ _ => rfl

/-- Toggling is an involution. -/
theorem toggle_toggle [DecidableEq U] (B : Finset U) (x : Inp p U) :
    toggle B (toggle B x) = x := by
  funext o u
  cases o with
  | none =>
    change (if u ∈ common (toggle B x) B then !toggle B x none u else toggle B x none u) = _
    rw [common_toggle]
    by_cases hu : u ∈ common x B <;> simp [toggle, hu]
  | some j => rfl

/-- Toggling preserves the valid configurations of a block. -/
theorem toggle_mem_blockValid [Fintype U] [DecidableEq U] {B : Finset U} {x : Inp p U}
    (hx : x ∈ (blockValid B : Finset (Inp p U))) :
    toggle B x ∈ (blockValid B : Finset (Inp p U)) := by
  rw [blockValid_def, mem_validSet] at hx ⊢
  refine ⟨fun u hu j => ?_, fun i => by rw [common_toggle]; exact hx.2 i⟩
  cases j with
  | none =>
    have hu' : u ∉ common x B := fun h => hu () (mem_filter.mp h).1
    change (if u ∈ common x B then !x none u else x none u) = false
    rw [ite_eq_right hu']
    exact hx.1 u hu none
  | some j => exact hx.1 u hu (some j)

/-- On a configuration with common element `c`, the block is non-disjoint exactly when the free
player holds `c`. -/
theorem exists_all_iff {B : Finset U} {x : Inp p U} {c : U} (hc : common x B = {c}) :
    (∃ u ∈ B, ∀ j, x j u = true) ↔ x none c = true := by
  have hcm : c ∈ common x B := by rw [hc]; exact mem_singleton_self c
  rw [common_def, mem_filter] at hcm
  constructor
  · rintro ⟨u, huB, hu⟩
    have hum : u ∈ common x B := by
      rw [common_def, mem_filter]
      exact ⟨huB, fun j => hu (some j)⟩
    rw [hc, mem_singleton] at hum
    rw [← hum]
    exact hu none
  · intro h
    refine ⟨c, hcm.1, fun j => ?_⟩
    cases j with
    | none => exact h
    | some j => exact hcm.2 j

/-- Toggling swaps the non-disjoint and the disjoint configurations. -/
theorem card_blockValid_disjoint_eq [Fintype U] [DecidableEq U] (B : Finset U) :
    ((blockValid B : Finset (Inp p U)).filter fun x => ∃ u ∈ B, ∀ j, x j u = true).card =
      ((blockValid B : Finset (Inp p U)).filter fun x => ¬ ∃ u ∈ B, ∀ j, x j u = true).card := by
  have key : ∀ x ∈ (blockValid B : Finset (Inp p U)),
      ((∃ u ∈ B, ∀ j, toggle B x j u = true) ↔ ¬ ∃ u ∈ B, ∀ j, x j u = true) := by
    intro x hx
    rw [blockValid_def, mem_validSet] at hx
    obtain ⟨c, hc⟩ := card_eq_one.mp (hx.2 ())
    have hcm : c ∈ common x B := by rw [hc]; exact mem_singleton_self c
    have hc' : common (toggle B x) B = {c} := by rw [common_toggle, hc]
    rw [exists_all_iff hc, exists_all_iff hc']
    change (if c ∈ common x B then !x none c else x none c) = true ↔ _
    rw [ite_eq_left hcm]
    cases x none c <;> simp
  refine card_nbij' (toggle B) (toggle B) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_coe, mem_filter] at hx ⊢
    exact ⟨toggle_mem_blockValid hx.1, fun h => ((key x hx.1).mp h) hx.2⟩
  · intro x hx
    rw [mem_coe, mem_filter] at hx ⊢
    exact ⟨toggle_mem_blockValid hx.1, (key x hx.1).mpr hx.2⟩
  · intro x _
    exact toggle_toggle B x
  · intro x _
    exact toggle_toggle B x

end Blocks

/-- **Half of the configurations of a block are disjoint**: toggling the free player's
membership of the common element is an involution of `blockValid B` that swaps disjoint and
non-disjoint configurations. -/
theorem two_mul_card_blockValid_disjoint [Fintype U] [DecidableEq U] (B : Finset U) :
    2 * ((blockValid B : Finset (Inp p U)).filter fun x => ¬ ∃ u ∈ B, ∀ j, x j u = true).card =
      (blockValid B : Finset (Inp p U)).card := by
  have h := card_filter_add_card_filter_not (s := (blockValid B : Finset (Inp p U)))
    (fun x => ∃ u ∈ B, ∀ j, x j u = true)
  rw [Blocks.card_blockValid_disjoint_eq] at h
  omega

namespace Blocks

/-- The sign of one block sums to `0` over its valid configurations. -/
theorem sum_blockValid_sign [Fintype U] [DecidableEq U] (B : Finset U) :
    ∑ x ∈ (blockValid B : Finset (Inp p U)),
      (if ∃ u ∈ B, ∀ j, x j u = true then (1 : ℝ) else -1) = 0 := by
  rw [sum_ite, sum_const, sum_const, card_blockValid_disjoint_eq]
  simp

end Blocks

/-- **The sign sums to `0`** over the valid inputs once there is a block: it factorizes, and each
block contributes `0`. -/
theorem sum_validSet_blockSign [Fintype U] [DecidableEq U] [Fintype I] [Nonempty I]
    {B : I → Finset U} (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (y : Inp p U) :
    ∑ x ∈ validSet B y, blockSign B x = 0 := by
  simp only [blockSign_def]
  rw [sum_validSet_prod hB y fun i x => if ∃ u ∈ B i, ∀ j, x j u = true then 1 else -1]
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact prod_eq_zero (mem_univ i) (Blocks.sum_blockValid_sign (B i))
  · intro i x x' h
    exact if_congr (exists_congr fun u => and_congr_right fun hu =>
      forall_congr' fun j => by rw [h j u hu]) rfl rfl

/-- **The all-disjoint inputs** are a `2^{−|I|}` fraction of the valid inputs. -/
theorem card_validSet_allDisjoint [Fintype U] [DecidableEq U] [Fintype I] {B : I → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (y : Inp p U) :
    2 ^ Fintype.card I *
        ((validSet B y).filter fun x => ∀ i, ¬ ∃ u ∈ B i, ∀ j, x j u = true).card =
      (validSet B y).card := by
  have h := Blocks.sum_validSet_prod' (R := ℕ) hB y
    (fun i x => if ¬ ∃ u ∈ B i, ∀ j, x j u = true then 1 else 0) fun i x x' h =>
      if_congr (not_congr (exists_congr fun u => and_congr_right fun hu =>
        forall_congr' fun j => by rw [h j u hu])) rfl rfl
  simp only [Fintype.prod_boole] at h
  rw [← card_filter] at h
  rw [h, card_validSet hB, ← card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← two_mul_card_blockValid_disjoint, card_filter]

/-! ### Removing and inserting player `some 0` -/

/-- The inputs of the players other than `some 0`, renamed: `none ↦ none`,
`some (j + 1) ↦ some j`. -/
def drop (x : Inp (p + 1) U) : Inp p U := fun j => x (Option.map Fin.succ j)

/-- Insert `a` as player `some 0`'s set. -/
def insert0 (a : U → Bool) (z : Inp p U) : Inp (p + 1) U
  | none => z none
  | some j => Fin.cases a (fun j' => z (some j')) j

namespace Blocks

/-- `insert0` keeps the free player's set. -/
@[simp] theorem insert0_none (a : U → Bool) (z : Inp p U) : insert0 a z none = z none :=
  rfl

/-- `insert0` shifts the other constrained players. -/
@[simp] theorem insert0_some_succ (a : U → Bool) (z : Inp p U) (j : Fin p) :
    insert0 a z (some j.succ) = z (some j) :=
  rfl

end Blocks

/-- Removing an inserted player gives back the other players' inputs. -/
@[simp] theorem drop_insert0 (a : U → Bool) (z : Inp p U) : drop (insert0 a z) = z := by
  funext j
  cases j with
  | none => rfl
  | some j => rfl

/-- Re-inserting player `some 0`'s own set gives back the input. -/
@[simp] theorem insert0_drop (x : Inp (p + 1) U) : insert0 (x (some 0)) (drop x) = x := by
  funext j
  cases j with
  | none => rfl
  | some j => cases j using Fin.cases <;> rfl

/-- The inserted set is player `some 0`'s set. -/
@[simp] theorem insert0_some_zero (a : U → Bool) (z : Inp p U) : insert0 a z (some 0) = a :=
  rfl

/-- Replacing player `some 0`'s set is inserting the new set into the other players' inputs. -/
theorem withFirst_eq_insert0 (x : Inp (p + 1) U) (s : U → Bool) :
    withFirst x s = insert0 s (drop x) := by
  funext j
  cases j with
  | none => rfl
  | some j =>
    cases j using Fin.cases with
    | zero => simp [withFirst_def]
    | succ j =>
      rw [withFirst_def, Function.update_of_ne (by simp [Fin.succ_ne_zero]),
        Blocks.insert0_some_succ]
      rfl

/-! ### Replacements for player `some 0` -/

/-- Replacements for player `some 0` keeping an input valid: equal to `y (some 0)` off the
blocks, and exactly one common element in each block. -/
def globalChoices [Fintype U] [DecidableEq U] [Fintype I] (B : I → Finset U)
    (y : Inp (p + 1) U) (x : Inp (p + 1) U) : Finset (U → Bool) :=
  univ.filter fun s => (∀ u, (∀ i, u ∉ B i) → s u = y (some 0) u) ∧
    ∀ i, (common (withFirst x s) (B i)).card = 1

namespace Blocks

/-- Membership in `globalChoices`. -/
theorem mem_globalChoices [Fintype U] [DecidableEq U] [Fintype I] (B : I → Finset U)
    (y x : Inp (p + 1) U) (s : U → Bool) :
    s ∈ globalChoices B y x ↔ (∀ u, (∀ i, u ∉ B i) → s u = y (some 0) u) ∧
      ∀ i, (common (withFirst x s) (B i)).card = 1 := by
  simp [globalChoices]

end Blocks

/-- The replacements do not depend on player `some 0`'s current set. -/
theorem globalChoices_withFirst [Fintype U] [DecidableEq U] [Fintype I] (B : I → Finset U)
    (y x : Inp (p + 1) U) (s : U → Bool) :
    globalChoices B y (withFirst x s) = globalChoices B y x := by
  ext s'
  simp only [Blocks.mem_globalChoices, withFirst_def, Function.update_idem]

/-- On a valid input, player `some 0`'s own set is a replacement, so `globalChoices` is
nonempty there. -/
theorem self_mem_globalChoices [Fintype U] [DecidableEq U] [Fintype I] {B : I → Finset U}
    {y x : Inp (p + 1) U} (hx : x ∈ validSet B y) : x (some 0) ∈ globalChoices B y x := by
  rw [mem_validSet] at hx
  rw [Blocks.mem_globalChoices, withFirst_def, Function.update_eq_self]
  exact ⟨fun u hu => hx.1 u hu (some 0), hx.2⟩

/-- Replacing player `some 0`'s set by a replacement keeps the input valid. -/
theorem withFirst_mem_validSet [Fintype U] [DecidableEq U] [Fintype I] {B : I → Finset U}
    {y x : Inp (p + 1) U} {s : U → Bool} (hx : x ∈ validSet B y)
    (hs : s ∈ globalChoices B y x) : withFirst x s ∈ validSet B y := by
  rw [mem_validSet] at hx ⊢
  rw [Blocks.mem_globalChoices] at hs
  refine ⟨fun u hu j => ?_, hs.2⟩
  by_cases hj : j = some 0
  · subst hj
    rw [withFirst_def, Function.update_self]
    exact hs.1 u hu
  · rw [withFirst_def, Function.update_of_ne hj]
    exact hx.1 u hu j

namespace Blocks

/-- `withFirst` respects agreement on a block. -/
theorem withFirst_congr {x x' : Inp (p + 1) U} {B : Finset U} {s s' : U → Bool}
    (hx : ∀ j, ∀ u ∈ B, x j u = x' j u) (hs : ∀ u ∈ B, s u = s' u) :
    ∀ j, ∀ u ∈ B, withFirst x s j u = withFirst x' s' j u := by
  intro j u hu
  by_cases hj : j = some 0
  · subst hj
    simp only [withFirst_def, Function.update_self]
    exact hs u hu
  · simp only [withFirst_def, Function.update_of_ne hj]
    exact hx j u hu

/-- `firstChoices x B` depends only on the coordinates of `x` in `B`. -/
theorem firstChoices_congr [Fintype U] [DecidableEq U] {x x' : Inp (p + 1) U} {B : Finset U}
    (hx : ∀ j, ∀ u ∈ B, x j u = x' j u) : firstChoices x B = firstChoices x' B := by
  ext s
  rw [mem_firstChoices, mem_firstChoices,
    common_congr fun j u hu => withFirst_congr hx (fun _ _ => rfl) (some j) u hu]

/-- With one block and default `false`, `globalChoices` is `firstChoices`. -/
theorem globalChoices_unit [Fintype U] [DecidableEq U] (B : Finset U) (x : Inp (p + 1) U) :
    globalChoices (fun _ : Unit => B) (fun _ _ => false) x = firstChoices x B := by
  ext s
  simp [mem_globalChoices, mem_firstChoices]

/-- On a valid block, player `some 0`'s own set (restricted to the block) is a replacement. -/
theorem card_firstChoices_pos [Fintype U] [DecidableEq U] {x : Inp (p + 1) U} {B : Finset U}
    (hx : (common x B).card = 1) : 0 < (firstChoices x B).card := by
  refine card_pos.mpr ⟨fun u => if u ∈ B then x (some 0) u else false, ?_⟩
  rw [mem_firstChoices]
  refine ⟨fun u hu => by simp [hu], ?_⟩
  rw [common_congr fun j u hu => withFirst_congr (x' := x) (s' := x (some 0))
    (fun _ _ _ => rfl) (fun u hu => by simp [hu]) (some j) u hu,
    withFirst_def, Function.update_eq_self]
  exact hx

end Blocks

/-- **The replacements factorize over blocks**: `|A(x)| = ∏ᵢ |Aᵢ(x)|` (plan §2), with
`Aᵢ(x) = firstChoices x (B i)`. -/
theorem card_globalChoices [Fintype U] [DecidableEq U] [Fintype I] {B : I → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (y x : Inp (p + 1) U) :
    (globalChoices B y x).card = ∏ i, (firstChoices x (B i)).card := by
  have h1 : globalChoices B y x = (boxSet B (y (some 0))).filter
      fun s => ∀ i, (common (withFirst x s) (B i)).card = 1 := by
    ext s
    rw [Blocks.mem_globalChoices, mem_filter, Blocks.mem_boxSet]
  have h2 : ∀ s : U → Bool, (if ∀ i, (common (withFirst x s) (B i)).card = 1 then 1 else 0) =
      ∏ i, if (common (withFirst x s) (B i)).card = 1 then 1 else 0 :=
    fun s => Fintype.prod_boole.symm
  rw [h1, card_filter, sum_congr rfl fun s _ => h2 s, Blocks.sum_boxSet_prod' hB]
  · refine prod_congr rfl fun i _ => ?_
    rw [Blocks.sum_boxSet_unit_congr _ _ (fun _ => false), ← card_filter]
    · congr 1
      ext s
      simp [mem_firstChoices]
    · intro s s' hss
      rw [Blocks.common_congr fun j u hu =>
        Blocks.withFirst_congr (fun _ _ _ => rfl) hss (some j) u hu]
  · intro i s s' hss
    rw [Blocks.common_congr fun j u hu =>
      Blocks.withFirst_congr (fun _ _ _ => rfl) hss (some j) u hu]

/-- **Regrouping by the other players** (plan §2.1): a sum over `validSet` is a sum over the
other players' inputs `z = drop x` of a sum over player `some 0`'s replacements. -/
theorem sum_validSet_eq_sum_drop [Fintype U] [DecidableEq U] [Fintype I] (B : I → Finset U)
    (y : Inp (p + 1) U) (F : Inp (p + 1) U → ℝ) :
    ∑ x ∈ validSet B y, F x = ∑ z ∈ (validSet B y).image drop,
      ∑ s ∈ globalChoices B y (insert0 (y (some 0)) z), F (insert0 s z) := by
  rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem drop hx) F]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hz
  rw [← withFirst_eq_insert0, globalChoices_withFirst]
  symm
  refine sum_nbij' (fun s => insert0 s (drop x₀)) (fun x => x (some 0)) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    rw [mem_filter, ← withFirst_eq_insert0]
    refine ⟨withFirst_mem_validSet hx₀ hs, ?_⟩
    rw [withFirst_eq_insert0, drop_insert0]
  · intro x hx
    rw [mem_filter] at hx
    have hg : globalChoices B y x₀ = globalChoices B y x := by
      rw [← globalChoices_withFirst B y x₀ (x (some 0)), withFirst_eq_insert0, ← hx.2,
        insert0_drop]
    rw [hg]
    exact self_mem_globalChoices hx.1
  · intro s _
    rfl
  · intro x hx
    rw [mem_filter] at hx
    rw [← hx.2, insert0_drop]
  · intro s _
    rfl

/-! ### The pair sum -/

namespace Blocks

/-- The player-major input of an element-major pair function. -/
def pairX (f : U → (Option (Fin (p + 1)) → Bool) × Bool) : Inp (p + 1) U :=
  fun j u => (f u).1 j

/-- The replacement set of an element-major pair function. -/
def pairS (f : U → (Option (Fin (p + 1)) → Bool) × Bool) : U → Bool :=
  fun u => (f u).2

/-- The element-major form of a pair `(x, s)`. -/
def pairOf (x : Inp (p + 1) U) (s : U → Bool) : U → (Option (Fin (p + 1)) → Bool) × Bool :=
  fun u => (fun j => x j u, s u)

/-- The pairs `(x, s)` with `x ∈ validSet B y` and `s ∈ globalChoices B y x`, as element-major
functions equal to the default off the blocks, with both validity conditions as an indicator. -/
theorem sum_pairs_eq_sum_boxSet {R : Type*} [AddCommMonoid R] [Fintype U] [DecidableEq U]
    [Fintype I] (B : I → Finset U) (y : Inp (p + 1) U) (H : Inp (p + 1) U → (U → Bool) → R) :
    ∑ x ∈ validSet B y, ∑ s ∈ globalChoices B y x, H x s =
      ∑ f ∈ boxSet B (pairOf y (y (some 0))),
        if ∀ i, (common (pairX f) (B i)).card = 1 ∧
            (common (withFirst (pairX f) (pairS f)) (B i)).card = 1
        then H (pairX f) (pairS f) else 0 := by
  rw [sum_sigma', ← sum_filter]
  refine sum_nbij' (fun xs => pairOf xs.1 xs.2) (fun f => ⟨pairX f, pairS f⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, s⟩ h
    rw [mem_sigma, mem_validSet, mem_globalChoices] at h
    rw [mem_filter, mem_boxSet]
    exact ⟨fun u hu => Prod.ext (funext fun j => h.1.1 u hu j) (h.2.1 u hu),
      fun i => ⟨h.1.2 i, h.2.2 i⟩⟩
  · intro f hf
    rw [mem_filter, mem_boxSet] at hf
    rw [mem_sigma, mem_validSet, mem_globalChoices]
    exact ⟨⟨fun u hu j => congrFun (congrArg Prod.fst (hf.1 u hu)) j, fun i => (hf.2 i).1⟩,
      fun u hu => congrArg Prod.snd (hf.1 u hu), fun i => (hf.2 i).2⟩
  · rintro ⟨x, s⟩ _
    rfl
  · intro f _
    rfl
  · rintro ⟨x, s⟩ _
    rfl

end Blocks

/-- **The pair sum factorizes over blocks** ([RY15] (11), plan §2.4): for block-local factors
`Φ i`, the weighted sum over pairs `(x, s)` with `x ∈ validSet B y` and `s ∈ globalChoices B y x`
is the product of the per-block weighted sums over `blockValid (B i)` and `firstChoices x (B i)`.
On the summed pairs every denominator is positive (`self_mem_globalChoices`,
`Blocks.card_firstChoices_pos`). -/
theorem sum_pairs_prod [Fintype U] [DecidableEq U] [Fintype I] {B : I → Finset U}
    (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (y : Inp (p + 1) U)
    (Φ : I → Inp (p + 1) U → (U → Bool) → ℝ)
    (hΦ : ∀ i x x' s s', (∀ j, ∀ u ∈ B i, x j u = x' j u) → (∀ u ∈ B i, s u = s' u) →
      Φ i x s = Φ i x' s') :
    ∑ x ∈ validSet B y, ∑ s ∈ globalChoices B y x,
        (∏ i, Φ i x s) / ((globalChoices B y x).card : ℝ) =
      ∏ i, ∑ x ∈ (blockValid (B i) : Finset (Inp (p + 1) U)), ∑ s ∈ firstChoices x (B i),
        Φ i x s / ((firstChoices x (B i)).card : ℝ) := by
  -- `|globalChoices B y x| = ∏ᵢ |firstChoices x (B i)|`, every factor positive on `validSet`
  have h1 : ∀ x ∈ validSet B y, ∀ s ∈ globalChoices B y x,
      (∏ i, Φ i x s) / ((globalChoices B y x).card : ℝ) =
        ∏ i, Φ i x s / ((firstChoices x (B i)).card : ℝ) := by
    intro x hx s _
    have hpos : ∀ i, ((firstChoices x (B i)).card : ℝ) ≠ 0 := fun i =>
      Nat.cast_ne_zero.mpr (Blocks.card_firstChoices_pos (((mem_validSet B y x).mp hx).2 i)).ne'
    rw [card_globalChoices hB, Nat.cast_prod,
      div_eq_iff (prod_ne_zero_iff.mpr fun i _ => hpos i), ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (div_mul_cancel₀ _ (hpos i)).symm
  rw [sum_congr rfl fun x hx => sum_congr rfl fun s hs => h1 x hx s hs,
    Blocks.sum_pairs_eq_sum_boxSet]
  -- the per-block factors, with the validity conditions as indicators
  set G : I → (U → (Option (Fin (p + 1)) → Bool) × Bool) → ℝ := fun i f =>
    if (common (Blocks.pairX f) (B i)).card = 1 ∧
        (common (withFirst (Blocks.pairX f) (Blocks.pairS f)) (B i)).card = 1
    then Φ i (Blocks.pairX f) (Blocks.pairS f) /
      ((firstChoices (Blocks.pairX f) (B i)).card : ℝ) else 0 with hG
  have hGloc : ∀ i f f', (∀ u ∈ B i, f u = f' u) → G i f = G i f' := by
    intro i f f' hff
    have hx : ∀ j, ∀ u ∈ B i, Blocks.pairX f j u = Blocks.pairX f' j u := fun j u hu => by
      simp [Blocks.pairX, hff u hu]
    have hs : ∀ u ∈ B i, Blocks.pairS f u = Blocks.pairS f' u := fun u hu => by
      simp [Blocks.pairS, hff u hu]
    simp only [hG]
    rw [Blocks.common_congr fun j u hu => hx (some j) u hu,
      Blocks.common_congr fun j u hu => Blocks.withFirst_congr hx hs (some j) u hu,
      Blocks.firstChoices_congr hx, hΦ i _ _ _ _ hx hs]
  have h2 : ∀ f : U → (Option (Fin (p + 1)) → Bool) × Bool,
      (if ∀ i, (common (Blocks.pairX f) (B i)).card = 1 ∧
          (common (withFirst (Blocks.pairX f) (Blocks.pairS f)) (B i)).card = 1
        then ∏ i, Φ i (Blocks.pairX f) (Blocks.pairS f) /
          ((firstChoices (Blocks.pairX f) (B i)).card : ℝ) else 0) = ∏ i, G i f :=
    fun f => Fintype.prod_ite_zero.symm
  rw [sum_congr rfl fun f _ => h2 f, Blocks.sum_boxSet_prod' hB _ G hGloc]
  refine prod_congr rfl fun i _ => ?_
  have h3 : ∀ x : Inp (p + 1) U, ∑ s ∈ firstChoices x (B i),
      Φ i x s / ((firstChoices x (B i)).card : ℝ) =
      ∑ s ∈ globalChoices (fun _ : Unit => B i) (fun _ _ => false) x,
        Φ i x s / ((firstChoices x (B i)).card : ℝ) := fun x => by
    rw [Blocks.globalChoices_unit]
  rw [sum_congr rfl fun x _ => h3 x, blockValid_def, Blocks.sum_pairs_eq_sum_boxSet]
  simp only [forall_const]
  exact Blocks.sum_boxSet_unit_congr _ _ _ _ (hGloc i)

/-! ### Weighted Cauchy–Schwarz -/

/-- **Weighted Cauchy–Schwarz** ([RY15] (8), plan §2.1): for nonempty fibers `A i`, weights
`g i ∈ [0, 1]` and any real `h`,
`(Σᵢ gᵢ Σ_{a ∈ Aᵢ} h i a)² ≤ (Σᵢ |Aᵢ|) Σᵢ (Σ_{a, a' ∈ Aᵢ} h i a h i a') / |Aᵢ|`. -/
theorem sq_sum_fiber_le {ι α : Type*} (s : Finset ι) (A : ι → Finset α) (g : ι → ℝ)
    (h : ι → α → ℝ) (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ 1) (hA : ∀ i ∈ s, (A i).Nonempty) :
    (∑ i ∈ s, g i * ∑ a ∈ A i, h i a) ^ 2 ≤
      (∑ i ∈ s, ((A i).card : ℝ)) *
        ∑ i ∈ s, (∑ a ∈ A i, ∑ a' ∈ A i, h i a * h i a') / ((A i).card : ℝ) := by
  have hpos : ∀ i ∈ s, (0 : ℝ) < (A i).card := fun i hi => by
    exact_mod_cast (hA i hi).card_pos
  have hsq : ∀ i, ∑ a ∈ A i, ∑ a' ∈ A i, h i a * h i a' = (∑ a ∈ A i, h i a) ^ 2 :=
    fun i => by rw [sq, sum_mul_sum]
  simp_rw [hsq]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i hi => (hpos i hi).le)
    (fun i hi => div_nonneg (sq_nonneg _) (hpos i hi).le) fun i hi => ?_
  rw [mul_div_cancel₀ _ (hpos i hi).ne', mul_pow]
  have hg2 : g i ^ 2 ≤ 1 := pow_le_one₀ (hg i hi).1 (hg i hi).2
  nlinarith [sq_nonneg (∑ a ∈ A i, h i a)]

/-! ### Cylinder intersections -/

namespace Blocks

/-- The renamed players are the players other than `some 0`. -/
theorem map_succ_ne_some_zero (j : Option (Fin p)) : Option.map Fin.succ j ≠ some 0 := by
  cases j with
  | none => simp
  | some j => simp [Fin.succ_ne_zero]

/-- Every player other than `some 0` is a renamed player. -/
theorem exists_map_succ_eq {j : Option (Fin (p + 1))} (hj : j ≠ some 0) :
    ∃ j' : Option (Fin p), Option.map Fin.succ j' = j := by
  cases j with
  | none => exact ⟨none, rfl⟩
  | some j =>
    cases j using Fin.cases with
    | zero => exact absurd rfl hj
    | succ k => exact ⟨some k, rfl⟩

/-- Inserting the same set for player `some 0` keeps agreement off one direction. -/
theorem insert0_congr {z z' : Inp p U} {j₀ : Option (Fin p)} (h : ∀ j, j ≠ j₀ → z j = z' j)
    (a : U → Bool) : ∀ j, j ≠ Option.map Fin.succ j₀ → insert0 a z j = insert0 a z' j := by
  intro j hj
  cases j with
  | none => exact h none fun h0 => hj (by rw [← h0]; rfl)
  | some j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ k => exact h (some k) fun h0 => hj (by rw [← h0]; rfl)

end Blocks

/-- **Splitting off player `some 0`** (plan §2.1, §2.3). A cylinder intersection `C` is
`S₀ ∩ R`, where membership in `S₀` depends only on the other players (`drop x`) and `R` is the
intersection of the cylinders in the other directions. Fixing player `some 0`'s set to `a` and to
`b` in `R` gives a cylinder intersection of the game with players `Option (Fin p)`. -/
theorem isCylIntersection_split {C : Set (Inp (p + 1) U)} (hC : IsCylIntersection C) :
    ∃ (S₀ : Set (Inp p U)) (R : Set (Inp (p + 1) U)), (∀ x, x ∈ C ↔ drop x ∈ S₀ ∧ x ∈ R) ∧
      ∀ a b : U → Bool, IsCylIntersection {z : Inp p U | insert0 a z ∈ R ∧ insert0 b z ∈ R} := by
  obtain ⟨S, hS, rfl⟩ := hC
  refine ⟨{z | insert0 (fun _ => false) z ∈ S (some 0)}, {x | ∀ j, j ≠ some 0 → x ∈ S j},
    fun x => ?_, fun a b => ?_⟩
  · have h0 : insert0 (fun _ => false) (drop x) ∈ S (some 0) ↔ x ∈ S (some 0) := by
      rw [← withFirst_eq_insert0]
      exact hS (some 0) _ _ fun j hj => by rw [withFirst_def, Function.update_of_ne hj]
    change x ∈ ⋂ j, S j ↔ insert0 (fun _ => false) (drop x) ∈ S (some 0) ∧
      ∀ j, j ≠ some 0 → x ∈ S j
    rw [h0, Set.mem_iInter]
    constructor
    · intro h
      exact ⟨h (some 0), fun j _ => h j⟩
    · rintro ⟨h0, h⟩ j
      by_cases hj : j = some 0
      · subst hj
        exact h0
      · exact h j hj
  · refine ⟨fun j' => {z | insert0 a z ∈ S (Option.map Fin.succ j') ∧
        insert0 b z ∈ S (Option.map Fin.succ j')}, fun j' => ?_, ?_⟩
    · intro z z' hzz
      have ha := hS (Option.map Fin.succ j') (insert0 a z) (insert0 a z')
        (Blocks.insert0_congr hzz a)
      have hb := hS (Option.map Fin.succ j') (insert0 b z) (insert0 b z')
        (Blocks.insert0_congr hzz b)
      exact and_congr ha hb
    · ext z
      rw [Set.mem_iInter]
      constructor
      · rintro ⟨ha, hb⟩ j'
        exact ⟨ha _ (Blocks.map_succ_ne_some_zero j'), hb _ (Blocks.map_succ_ne_some_zero j')⟩
      · intro h
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · obtain ⟨j', rfl⟩ := Blocks.exists_map_succ_eq hj
          exact (h j').1
        · obtain ⟨j', rfl⟩ := Blocks.exists_map_succ_eq hj
          exact (h j').2

/-- **One player**: with the free player alone, a cylinder intersection is empty or
everything. -/
theorem isCylIntersection_zero {C : Set (Inp 0 U)} (hC : IsCylIntersection C) :
    C = ∅ ∨ C = Set.univ := by
  obtain ⟨S, hS, rfl⟩ := hC
  have hall : ∀ x x' : Inp 0 U, x ∈ S none ↔ x' ∈ S none := fun x x' =>
    hS none x x' fun j hj => by
      cases j with
      | none => exact absurd rfl hj
      | some j => exact j.elim0
  have hC : (⋂ i, S i) = S none := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · intro h
      exact h none
    · intro h j
      cases j with
      | none => exact h
      | some j => exact j.elim0
  rw [hC]
  by_cases h : (fun _ _ => false : Inp 0 U) ∈ S none
  · right
    ext x
    simp only [Set.mem_univ, iff_true]
    exact (hall _ x).mp h
  · left
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun hx => h ((hall x _).mp hx)

end CommunicationComplexity.NOF.DisjDet
