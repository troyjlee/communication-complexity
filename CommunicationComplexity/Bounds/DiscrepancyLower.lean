import CommunicationComplexity.Bounds.Discrepancy
import CommunicationComplexity.Probability.Conditioning

/-!
# Discrepancy lower bounds

`DiscBound` in `Bounds/Discrepancy.lean` is an upper bound on the rectangle biases under one
input distribution. The square-root-rank bound needs the opposite kind of statement, quantified
over all distributions (`LOVETT_RANK_PLAN.md`, §4 and §5):

`DiscAtLeast f δ`: for **every** distribution `σ` on `X × Y` there is a rectangle `A × B` with
`|∑_{z ∈ A × B} σ(z) sgn(f z)| ≥ δ`.

Rectangles are pairs of sets `A : Set X`, `B : Set Y`, as everywhere in the library. The signed
mass of `f` on `A × B` is `signedRectMass f σ A B`, defined with `Set.indicator`, so no
decidability is needed. Signs are `sgn true = 1`, `sgn false = -1`.

If `X × Y` is empty there is no distribution, and `DiscAtLeast f δ` holds for every `δ`. Every
statement that needs a distribution assumes nonempty input types.

## Main results

* `signedRectMass_coe_finset`: on finset rectangles, the signed mass is the existing
  `rectBias (Problem.total f)`; `discAtLeast_iff_finset` restates the predicate with finsets;
* `signedRectMass_eq_sub`, `sgn_mul_signedRectMass`: the signed mass is the mass of the
  rectangle's inputs with value `true` minus those with value `false`; multiplied by `sgn b`, it
  is the bias toward the output `b`;
* `abs_signedRectMass_le`: the signed mass is at most the mass of the rectangle;
* `DiscAtLeast.mono`, `discAtLeast_of_nonpos`, `DiscAtLeast.le_one`: monotonicity in `δ`, the
  trivial range `δ ≤ 0`, and `δ ≤ 1` on nonempty inputs;
* `DiscAtLeast.comap`: the predicate is inherited by submatrices, and more generally by pulling
  `f` back along any local maps. A distribution on the smaller matrix is pushed forward (for a
  submatrix: extended by zero) and the rectangle found is pulled back;
* `discAtLeast_of_support`, `exists_le_abs_signedRectMass_of_support`: conversely, a
  distribution supported on a submatrix may be restricted to it (`FinDist.restrictRect`), so
  `DiscAtLeast f δ` follows from the predicate for submatrices containing the supports;
* `discAtLeast_not_iff`, `discAtLeast_swap_iff`: invariance under negating the function (the
  other Boolean convention) and under exchanging the parties;
* `DiscAtLeast.le_of_discBound`, `discAtLeast_iff_forall_discBound`: the relation with
  `DiscBound`. `DiscAtLeast f δ` says exactly that no distribution has a discrepancy bound
  below `δ`. The proof takes a finite maximum over finset rectangles;
* `signedRectMass_inter_of_support`: if `σ` is supported on the rectangle `A₀ × B₀`,
  intersecting a rectangle with `A₀ × B₀` does not change its signed mass;
* `discAtLeast_const`: a constant function has discrepancy at least `1`.
-/

namespace CommunicationComplexity

variable {X Y X' Y' : Type*} [Fintype X] [Fintype Y]

/-- The signed `σ`-mass of `f` on the rectangle `A × B`: `∑_{z ∈ A × B} σ(z) sgn(f z)`. -/
noncomputable def signedRectMass (f : X → Y → Bool) (σ : FinDist (X × Y)) (A : Set X)
    (B : Set Y) : ℝ :=
  ∑ z, (A ×ˢ B).indicator (fun z => σ.prob z * sgn (f z.1 z.2)) z

/-- The definition of `signedRectMass`, stated as a theorem so that its text is protected. -/
theorem signedRectMass_eq (f : X → Y → Bool) (σ : FinDist (X × Y)) (A : Set X) (B : Set Y) :
    signedRectMass f σ A B = ∑ z, (A ×ˢ B).indicator (fun z => σ.prob z * sgn (f z.1 z.2)) z :=
  rfl

/-- **Hereditary discrepancy at least `δ`.** For every distribution `σ` on `X × Y` some
rectangle `A × B` has `|∑_{z ∈ A × B} σ(z) sgn(f z)| ≥ δ`. -/
def DiscAtLeast (f : X → Y → Bool) (δ : ℝ) : Prop :=
  ∀ σ : FinDist (X × Y), ∃ (A : Set X) (B : Set Y), δ ≤ |signedRectMass f σ A B|

/-- The definition of `DiscAtLeast`, stated as a theorem so that its text is protected. -/
theorem discAtLeast_iff (f : X → Y → Bool) (δ : ℝ) :
    DiscAtLeast f δ ↔
      ∀ σ : FinDist (X × Y), ∃ (A : Set X) (B : Set Y), δ ≤ |signedRectMass f σ A B| :=
  Iff.rfl

variable {f : X → Y → Bool} {σ : FinDist (X × Y)} {δ : ℝ}

/-! ### The signed mass of a rectangle -/

theorem signedRectMass_eq_sum_mul (f : X → Y → Bool) (σ : FinDist (X × Y)) (A : Set X)
    (B : Set Y) :
    signedRectMass f σ A B = ∑ z, σ.prob z * (A ×ˢ B).indicator (fun z => sgn (f z.1 z.2)) z :=
  Finset.sum_congr rfl fun _ _ => Set.indicator_mul_right _ _ _

/-- On finset rectangles, the signed mass is the existing `rectBias`. -/
theorem signedRectMass_coe_finset (f : X → Y → Bool) (σ : FinDist (X × Y)) (A : Finset X)
    (B : Finset Y) : signedRectMass f σ ↑A ↑B = rectBias (Problem.total f) σ A B := by
  rw [signedRectMass, ← Finset.coe_product, Finset.sum_indicator_subset _ (Finset.subset_univ _),
    Finset.sum_product]
  rfl

/-- The signed mass is the mass of the rectangle's `true` inputs minus that of its `false`
inputs. -/
theorem signedRectMass_eq_sub (f : X → Y → Bool) (σ : FinDist (X × Y)) (A : Set X) (B : Set Y) :
    signedRectMass f σ A B =
      σ.eventMass ((A ×ˢ B) ∩ {z | f z.1 z.2 = true}) -
        σ.eventMass ((A ×ˢ B) ∩ {z | f z.1 z.2 = false}) := by
  classical
  rw [signedRectMass, FinDist.eventMass_eq_sum_ite, FinDist.eventMass_eq_sum_ite,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ A ×ˢ B
  · rw [Set.indicator_of_mem hz]
    rcases Bool.eq_false_or_eq_true (f z.1 z.2) with h | h <;> simp [hz, h, sgn]
  · rw [Set.indicator_of_notMem hz]
    simp [hz]

/-- **Bias toward an output.** `sgn b` times the signed mass is the mass of the rectangle's
inputs with value `b` minus the mass of those with value `≠ b`. -/
theorem sgn_mul_signedRectMass (b : Bool) (f : X → Y → Bool) (σ : FinDist (X × Y)) (A : Set X)
    (B : Set Y) :
    sgn b * signedRectMass f σ A B =
      σ.eventMass ((A ×ˢ B) ∩ {z | f z.1 z.2 = b}) -
        σ.eventMass ((A ×ˢ B) ∩ {z | f z.1 z.2 ≠ b}) := by
  rw [signedRectMass_eq_sub]
  cases b
  · have h1 : {z : X × Y | f z.1 z.2 ≠ false} = {z | f z.1 z.2 = true} := by
      ext z
      simp
    rw [h1, sgn]
    simp
  · have h1 : {z : X × Y | f z.1 z.2 ≠ true} = {z | f z.1 z.2 = false} := by
      ext z
      simp
    rw [h1, sgn]
    simp

/-- The signed mass of a rectangle is at most its mass. -/
theorem abs_signedRectMass_le (f : X → Y → Bool) (σ : FinDist (X × Y)) (A : Set X) (B : Set Y) :
    |signedRectMass f σ A B| ≤ σ.eventMass (A ×ˢ B) := by
  rw [signedRectMass, FinDist.eventMass]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  by_cases hz : z ∈ A ×ˢ B
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, abs_mul, abs_sgn, mul_one,
      abs_of_nonneg (σ.nonneg z)]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, abs_zero]

/-- Negating the function negates the signed mass. -/
theorem signedRectMass_not (f : X → Y → Bool) (σ : FinDist (X × Y)) (A : Set X) (B : Set Y) :
    signedRectMass (fun x y => !f x y) σ A B = -signedRectMass f σ A B := by
  rw [signedRectMass, signedRectMass, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ A ×ˢ B
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    cases f z.1 z.2 <;> simp [sgn]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, neg_zero]

/-- **Pushing a distribution forward.** The signed mass of `f` on `A × B` under the law of
`Prod.map i j` is the signed mass of the pulled-back function on the pulled-back rectangle. -/
theorem signedRectMass_law [Fintype X'] [Fintype Y'] [DecidableEq (X × Y)] (f : X → Y → Bool)
    (σ : FinDist (X' × Y')) (i : X' → X) (j : Y' → Y) (A : Set X) (B : Set Y) :
    signedRectMass f (σ.law (Prod.map i j)) A B =
      signedRectMass (fun x' y' => f (i x') (j y')) σ (i ⁻¹' A) (j ⁻¹' B) := by
  rw [signedRectMass_eq_sum_mul, signedRectMass_eq_sum_mul, FinDist.sum_law_mul]
  rfl

/-- **Exchanging the parties.** The signed mass of the transposed function under the swapped
distribution, on the transposed rectangle. -/
theorem signedRectMass_swap [DecidableEq (Y × X)] (f : X → Y → Bool) (σ : FinDist (X × Y))
    (A : Set X) (B : Set Y) :
    signedRectMass (fun y x => f x y) (σ.law Prod.swap) B A = signedRectMass f σ A B := by
  rw [signedRectMass_eq_sum_mul, signedRectMass_eq_sum_mul, FinDist.sum_law_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  by_cases hz : z ∈ A ×ˢ B
  · have hz' : Prod.swap z ∈ B ×ˢ A := Set.mem_prod.2 ⟨hz.2, hz.1⟩
    rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
    rfl
  · have hz' : Prod.swap z ∉ B ×ˢ A := fun h => hz (Set.mem_prod.2 ⟨h.2, h.1⟩)
    rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']

/-- If `σ` is supported on the rectangle `A₀ × B₀`, intersecting a rectangle with `A₀ × B₀`
(which gives a rectangle) does not change its signed mass. -/
theorem signedRectMass_inter_of_support (f : X → Y → Bool) {σ : FinDist (X × Y)} {A₀ : Set X}
    {B₀ : Set Y} (h : ∀ z, σ.prob z ≠ 0 → z ∈ A₀ ×ˢ B₀) (A : Set X) (B : Set Y) :
    signedRectMass f σ (A ∩ A₀) (B ∩ B₀) = signedRectMass f σ A B := by
  rw [signedRectMass_eq_sum_mul, signedRectMass_eq_sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h0 : σ.prob z = 0
  · rw [h0, zero_mul, zero_mul]
  · have hz := h z h0
    rw [← Set.prod_inter_prod]
    by_cases hAB : z ∈ A ×ˢ B
    · rw [Set.indicator_of_mem hAB, Set.indicator_of_mem (Set.mem_inter hAB hz)]
    · rw [Set.indicator_of_notMem hAB, Set.indicator_of_notMem (fun h' => hAB h'.1)]

/-- The signed mass depends on the distribution only through its probabilities. -/
theorem signedRectMass_congr (f : X → Y → Bool) {σ₁ σ₂ : FinDist (X × Y)}
    (h : ∀ z, σ₁.prob z = σ₂.prob z) (A : Set X) (B : Set Y) :
    signedRectMass f σ₁ A B = signedRectMass f σ₂ A B := by
  simp only [signedRectMass, h]

/-! ### The predicate `DiscAtLeast` -/

/-- **Finset form.** Rectangles may equally be taken to be finsets, with the existing
`rectBias`. -/
theorem discAtLeast_iff_finset :
    DiscAtLeast f δ ↔
      ∀ σ : FinDist (X × Y), ∃ (A : Finset X) (B : Finset Y),
        δ ≤ |rectBias (Problem.total f) σ A B| := by
  constructor
  · intro h σ
    obtain ⟨A, B, hAB⟩ := h σ
    refine ⟨(Set.toFinite A).toFinset, (Set.toFinite B).toFinset, ?_⟩
    rw [← signedRectMass_coe_finset, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
    exact hAB
  · intro h σ
    obtain ⟨A, B, hAB⟩ := h σ
    exact ⟨↑A, ↑B, by rwa [signedRectMass_coe_finset]⟩

/-- **Monotonicity in the parameter.** -/
theorem DiscAtLeast.mono {δ' : ℝ} (h : DiscAtLeast f δ) (hδ : δ' ≤ δ) : DiscAtLeast f δ' :=
  fun σ => (h σ).imp fun _ => Exists.imp fun _ hAB => hδ.trans hAB

/-- Nonpositive parameters are trivial. -/
theorem discAtLeast_of_nonpos (hδ : δ ≤ 0) : DiscAtLeast f δ :=
  fun _ => ⟨∅, ∅, hδ.trans (abs_nonneg _)⟩

/-- On nonempty inputs the parameter is at most `1`: a rectangle's signed mass is at most its
mass, and some distribution exists. -/
theorem DiscAtLeast.le_one [Nonempty X] [Nonempty Y] (h : DiscAtLeast f δ) : δ ≤ 1 := by
  classical
  obtain ⟨A, B, hAB⟩ := h (FinDist.uniform Finset.univ Finset.univ_nonempty)
  exact hAB.trans ((abs_signedRectMass_le _ _ _ _).trans (FinDist.eventMass_le_one _ _))

/-- **Submatrices and local maps.** If `f` has hereditary discrepancy at least `δ`, so does its
pullback along any local maps `i : X' → X`, `j : Y' → Y`. For inclusions of subsets this is
the restriction to a submatrix: a distribution on the submatrix is extended by zero. -/
theorem DiscAtLeast.comap [Fintype X'] [Fintype Y'] (h : DiscAtLeast f δ) (i : X' → X)
    (j : Y' → Y) : DiscAtLeast (fun x' y' => f (i x') (j y')) δ := by
  classical
  intro σ
  obtain ⟨A, B, hAB⟩ := h (σ.law (Prod.map i j))
  exact ⟨i ⁻¹' A, j ⁻¹' B, by rwa [← signedRectMass_law]⟩

/-- **Restriction to a rectangle containing the support.** If `σ` is supported on the finset
rectangle `A₀ × B₀` and the restriction of `f` to `A₀ × B₀` has hereditary discrepancy at least
`δ`, then some rectangle has signed `σ`-mass at least `δ` in absolute value. The restricted
distribution is `FinDist.restrictRect`, and the rectangle found in the submatrix is mapped back
by the inclusions. -/
theorem exists_le_abs_signedRectMass_of_support {A₀ : Finset X} {B₀ : Finset Y}
    (hsupp : ∀ z, σ.prob z ≠ 0 → z ∈ (A₀ : Set X) ×ˢ (B₀ : Set Y))
    (h : DiscAtLeast (fun (x : A₀) (y : B₀) => f x y) δ) :
    ∃ (A : Set X) (B : Set Y), δ ≤ |signedRectMass f σ A B| := by
  classical
  have hpos : 0 < σ.eventMass ((A₀ : Set X) ×ˢ (B₀ : Set Y)) := by
    rw [σ.eventMass_eq_one_of_support hsupp]
    exact one_pos
  obtain ⟨A', B', hAB⟩ := h (σ.restrictRect A₀ B₀ hpos)
  refine ⟨Subtype.val '' A', Subtype.val '' B', ?_⟩
  rw [signedRectMass_congr f
      (fun z => (σ.law_restrictRect_prob_of_support A₀ B₀ hpos hsupp z).symm),
    signedRectMass_law, Set.preimage_image_eq _ Subtype.val_injective,
    Set.preimage_image_eq _ Subtype.val_injective]
  exact hAB

/-- **Support restriction.** To prove `DiscAtLeast f δ` it suffices to find, for each
distribution, a finset rectangle containing its support on which the restriction of `f` has
hereditary discrepancy at least `δ`. Plan §5 applies this to the positive supports of the
marginals. -/
theorem discAtLeast_of_support
    (h : ∀ σ : FinDist (X × Y), ∃ (A₀ : Finset X) (B₀ : Finset Y),
      (∀ z, σ.prob z ≠ 0 → z ∈ (A₀ : Set X) ×ˢ (B₀ : Set Y)) ∧
        DiscAtLeast (fun (x : A₀) (y : B₀) => f x y) δ) :
    DiscAtLeast f δ := fun σ => by
  obtain ⟨A₀, B₀, hsupp, hdisc⟩ := h σ
  exact exists_le_abs_signedRectMass_of_support hsupp hdisc

/-- **Both Boolean conventions.** Negating the function does not change the predicate. -/
theorem discAtLeast_not_iff : DiscAtLeast (fun x y => !f x y) δ ↔ DiscAtLeast f δ := by
  simp only [DiscAtLeast, signedRectMass_not, abs_neg]

/-- **Exchanging the parties** does not change the predicate. -/
theorem discAtLeast_swap_iff : DiscAtLeast (fun y x => f x y) δ ↔ DiscAtLeast f δ := by
  classical
  constructor
  · intro h σ
    obtain ⟨B, A, hBA⟩ := h (σ.law Prod.swap)
    exact ⟨A, B, by rwa [signedRectMass_swap] at hBA⟩
  · intro h τ
    obtain ⟨B, A, hBA⟩ := h (τ.law Prod.swap)
    exact ⟨A, B, by rwa [signedRectMass_swap (fun y x => f x y)] at hBA⟩

/-- **Relation with `DiscBound`.** A discrepancy bound `γ` for any distribution is at least
every hereditary lower bound. -/
theorem DiscAtLeast.le_of_discBound {γ : ℝ} (h : DiscAtLeast f δ)
    (hγ : DiscBound (Problem.total f) σ γ) : δ ≤ γ := by
  obtain ⟨A, B, hAB⟩ := discAtLeast_iff_finset.1 h σ
  exact hAB.trans (hγ A B)

/-- **`DiscAtLeast` as the failure of discrepancy bounds.** `DiscAtLeast f δ` holds iff every
discrepancy bound `γ` of every distribution is at least `δ`. The reverse direction uses the
finite maximum of the rectangle biases, which is a discrepancy bound attained by a finset
rectangle. -/
theorem discAtLeast_iff_forall_discBound :
    DiscAtLeast f δ ↔
      ∀ (σ : FinDist (X × Y)) (γ : ℝ), DiscBound (Problem.total f) σ γ → δ ≤ γ := by
  refine ⟨fun h _ _ hγ => h.le_of_discBound hγ, fun h => ?_⟩
  rw [discAtLeast_iff_finset]
  intro σ
  let bias : Finset X × Finset Y → ℝ := fun R => |rectBias (Problem.total f) σ R.1 R.2|
  obtain ⟨R, -, hR⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty bias
  refine ⟨R.1, R.2, ?_⟩
  refine h σ _ fun A B => ?_
  change bias (A, B) ≤ bias R
  rw [← hR]
  exact Finset.le_sup' bias (Finset.mem_univ (A, B))

/-- A constant function has hereditary discrepancy at least `1`: under every distribution the
whole input space has signed mass `±1`. -/
theorem discAtLeast_const (b : Bool) : DiscAtLeast (fun (_ : X) (_ : Y) => b) 1 := by
  intro σ
  refine ⟨Set.univ, Set.univ, le_of_eq ?_⟩
  rw [signedRectMass, Set.univ_prod_univ]
  simp only [Set.indicator_univ, ← Finset.sum_mul, σ.sum_eq_one, one_mul, abs_sgn]

end CommunicationComplexity
