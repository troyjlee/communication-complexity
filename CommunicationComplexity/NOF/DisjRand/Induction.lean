import CommunicationComplexity.NOF.DisjRand.CauchySchwarz

/-!
# [She13] Lemma 4.15 from Theorem 4.12 and Claim 4.16

Stage 9a of `NOF_DISJ_RAND_PLAN.md` (§2.2.4; §4 Stage 9). Source: [She13] A. Sherstov,
*Communication lower bounds using directional derivatives*, STOC 2013 (ECCC TR13-005), §4.3,
pp. 47–50, (4.31)–(4.36).

* `gammaRecurrence_of_claim416 : LambdaDecomposition → Claim416 → GammaRecurrence` ([She13]
  Lemma 4.15), from `Ind.gammaRecurrence_explicit`, which keeps the constant `c` of
  `LambdaDecomposition` (Stage 11 chains it with Stage 7's `St.lambdaDecomposition_explicit` at
  `c = 1/1024`).

## Route

1. **Cauchy–Schwarz** ([She13] (4.31)–(4.32), `P1.corr_sq_le_phiInner`,
   `NOF/DisjRand/CauchySchwarz.lean`): `corr(C)² ≤ ⟨Φ_χ, ⊗_a λ_{k,m}⟩` with `P1.IsCylSlices χ`.
2. **Decomposition** ((4.33)–(4.36)): for each `a = (t, z)`, Theorem 4.12 with
   `i = PARITY*(z)` (`P1.parity`) writes `λ_{k,m} = λ₀ + λ₁ + λ₂`; the decomposition is chosen once
   per `i : Bool`.
3. **Multilinearity** (`Ind.phiInner_sum`): `⟨Φ, ⊗_a Σ_u f_{a,u}⟩ = Σ_ι ⟨Φ, ⊗_a f_{a,ι(a)}⟩` over
   all `ι : {(t, z)} → {0, 1, 2}`.
4. **Claim 4.16 per `ι`** (the hypothesis `Claim416`) with `s = (1, p, q)` and
   `M := M (i_ι) (j_ι)`, where `i_ι t`, `j_ι t` count the `z ∈ Z_t` with `ι = 1`, `ι = 2`
   (`Ind.cnt`); `∏_a s(ι a) = ∏_t p^{i_t} q^{j_t}` (`Ind.prod_pick_eq`).
5. **Count** (`Ind.card_iota`, from `Ind.card_fin3_filter`): there are
   `∏_t C(ℓ_t, i_t) C(ℓ_t − i_t, j_t)` maps `ι` with given counts (choose the `1`s, then the
   `2`s among the rest); `Ind.sum_iota_eq` regroups the sum over `ι` by the counts, which lie in
   `0, …, ℓ_t`. The natural subtraction `ℓ_t − i_t` is in range (`i_t ≤ ℓ_t`).
6. **From `corr²` to `Γ²`**: `Γ = ⨆_Z ⨆_C |corr|` (`P1.Gamma_le_of`), so `Γ ≤ √RHS`; the right
   side is `≥ 0` because it bounds `corr(univ)²` for some admissible `Z` (which exists since
   `ℓ_t ≤ 2^d`).

Helpers live in `CommunicationComplexity.NOF.DisjRand.Ind`.
-/

open Finset

namespace CommunicationComplexity.NOF.DisjRand.Ind

open P1

/-! ### Counting the maps `ι` -/

section Count

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The number of maps `g : α → {0, 1, 2}` with `i` values `1` and `j` values `2`** is
`C(|α|, i) C(|α| − i, j)`: choose the `i` positions of the `1`s, then `j` of the remaining
`|α| − i` positions for the `2`s. -/
theorem card_fin3_filter (i j : ℕ) :
    (univ.filter fun g : α → Fin 3 =>
        (univ.filter fun z => g z = 1).card = i ∧ (univ.filter fun z => g z = 2).card = j).card =
      (Fintype.card α).choose i * (Fintype.card α - i).choose j := by
  have hT : ((powersetCard i (univ : Finset α)).sigma fun A => powersetCard j Aᶜ).card =
      (Fintype.card α).choose i * (Fintype.card α - i).choose j := by
    rw [card_sigma, Finset.sum_congr rfl fun A hA => by
      rw [card_powersetCard, card_compl, (mem_powersetCard.mp hA).2], sum_const,
      card_powersetCard, card_univ, smul_eq_mul]
  -- the map `(A, B) ↦ g` with `g⁻¹(1) = A`, `g⁻¹(2) = B` (for `B ⊆ Aᶜ`)
  set toG : (Σ _ : Finset α, Finset α) → α → Fin 3 :=
    fun AB z => if z ∈ AB.1 then 1 else if z ∈ AB.2 then 2 else 0 with htoG
  have key : ∀ AB : Σ _ : Finset α, Finset α, AB.2 ⊆ AB.1ᶜ →
      (univ.filter fun z => toG AB z = 1) = AB.1 ∧ (univ.filter fun z => toG AB z = 2) = AB.2 := by
    intro AB hsub
    constructor
    · ext z
      by_cases hz : z ∈ AB.1 <;> by_cases hz' : z ∈ AB.2 <;> simp [htoG, hz, hz']
    · ext z
      by_cases hz : z ∈ AB.1
      · have hz' : z ∉ AB.2 := fun h => mem_compl.mp (hsub h) hz
        simp [htoG, hz, hz']
      · by_cases hz' : z ∈ AB.2 <;> simp [htoG, hz, hz']
  rw [← hT]
  refine card_nbij' (fun g => ⟨univ.filter fun z => g z = 1, univ.filter fun z => g z = 2⟩)
    toG (fun g hg => ?_)
    (fun AB hAB => ?_) (fun g _ => ?_) (fun AB hAB => ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powersetCard, subset_univ, true_and,
      hg.1, hg.2, and_true]
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    simp [hz]
  · simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powersetCard, subset_univ,
      true_and] at hAB
    obtain ⟨hA, hBsub, hB⟩ := hAB
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, (key AB hBsub).1,
      (key AB hBsub).2]
    exact ⟨hA, hB⟩
  · funext z
    have h3 : ∀ v : Fin 3, (if v = 1 then (1 : Fin 3) else if v = 2 then 2 else 0) = v := by
      decide
    simp only [htoG, mem_filter, mem_univ, true_and]
    exact h3 (g z)
  · simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powersetCard, subset_univ,
      true_and] at hAB
    exact Sigma.ext (key AB hAB.2.1).1 (heq_of_eq (key AB hAB.2.1).2)

end Count

variable {d n : ℕ}

/-- The `A` entries over `t` with a given property are the `z ∈ Z t` with it. -/
theorem card_filter_fst_eq (Z : Fin n → Finset (Fin d → Bool)) (t : Fin n) (P : AIdx Z → Prop)
    [DecidablePred P] :
    (univ.filter fun a : AIdx Z => a.1 = t ∧ P a).card =
      (univ.filter fun z : {z // z ∈ Z t} => P ⟨t, z⟩).card := by
  symm
  refine card_bij (fun z _ => ⟨t, z⟩) (fun z hz => ?_) (fun z₁ _ z₂ _ h => ?_) (fun a ha => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact hz
  · exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  · obtain ⟨t', z⟩ := a
    simp only [mem_filter, mem_univ, true_and] at ha
    obtain ⟨rfl, hz⟩ := ha
    exact ⟨z, by simpa using hz, rfl⟩

/-- The number of `z ∈ Z_t` with `ι(t, z) = v`: `i_t` for `v = 1` and `j_t` for `v = 2`
([She13]'s `|ι_t⁻¹(2)|` and `|ι_t⁻¹(3)|`, its values being `1, 2, 3`). -/
def cnt (Z : Fin n → Finset (Fin d → Bool)) (ι : AIdx Z → Fin 3) (v : Fin 3) (t : Fin n) : ℕ :=
  (univ.filter fun a : AIdx Z => a.1 = t ∧ ι a = v).card

theorem cnt_def (Z : Fin n → Finset (Fin d → Bool)) (ι : AIdx Z → Fin 3) (v : Fin 3) (t : Fin n) :
    cnt Z ι v t = (univ.filter fun a : AIdx Z => a.1 = t ∧ ι a = v).card :=
  rfl

theorem cnt_le (Z : Fin n → Finset (Fin d → Bool)) (ι : AIdx Z → Fin 3) (v : Fin 3) (t : Fin n) :
    cnt Z ι v t ≤ (Z t).card := by
  rw [cnt, card_filter_fst_eq Z t fun a => ι a = v]
  exact (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_coe])

/-- **The count of the `ι`** ([She13] p. 50): the maps `ι : {(t, z)} → {0, 1, 2}` with `i_t`
values `1` and `j_t` values `2` over every `t` number `∏_t C(|Z_t|, i_t) C(|Z_t| − i_t, j_t)`. -/
theorem card_iota (Z : Fin n → Finset (Fin d → Bool)) (i j : Fin n → ℕ) :
    (univ.filter fun ι : AIdx Z → Fin 3 => ∀ t, cnt Z ι 1 t = i t ∧ cnt Z ι 2 t = j t).card =
      ∏ t, (Z t).card.choose (i t) * ((Z t).card - i t).choose (j t) := by
  set Q : ∀ t, ({z // z ∈ Z t} → Fin 3) → Prop := fun t g =>
    (univ.filter fun z => g z = 1).card = i t ∧ (univ.filter fun z => g z = 2).card = j t
    with hQ
  have hiff : ∀ ι : AIdx Z → Fin 3, (∀ t, cnt Z ι 1 t = i t ∧ cnt Z ι 2 t = j t) ↔
      ∀ t, Q t (Equiv.piCurry (fun t (_ : {z // z ∈ Z t}) => Fin 3) ι t) := by
    intro ι
    refine forall_congr' fun t => ?_
    rw [cnt, cnt, card_filter_fst_eq Z t fun a => ι a = 1, card_filter_fst_eq Z t fun a => ι a = 2]
    rfl
  rw [← Fintype.card_subtype, Fintype.card_congr ((Equiv.subtypeEquiv
    (Equiv.piCurry (fun t (_ : {z // z ∈ Z t}) => Fin 3)) hiff).trans
    (Equiv.subtypePiEquivPi (p := Q))), Fintype.card_pi]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Fintype.card_subtype, card_fin3_filter, Fintype.card_coe]

/-- **Grouping the `ι` by their counts** ([She13] p. 50): a function of the counts
`(i_t, j_t) = (|ι_t⁻¹(1)|, |ι_t⁻¹(2)|)` summed over all `ι` is the sum over `0 ≤ i_t, j_t ≤ ℓ_t`
weighted by `∏_t C(ℓ_t, i_t) C(ℓ_t − i_t, j_t)`. -/
theorem sum_iota_eq (Z : Fin n → Finset (Fin d → Bool)) {ℓ : Fin n → ℕ}
    (hZ : ∀ t, (Z t).card = ℓ t) (G : (Fin n → ℕ) → (Fin n → ℕ) → ℝ) :
    ∑ ι : AIdx Z → Fin 3, G (cnt Z ι 1) (cnt Z ι 2) =
      ∑ i ∈ Fintype.piFinset fun t => range (ℓ t + 1),
        ∑ j ∈ Fintype.piFinset fun t => range (ℓ t + 1),
          (∏ t, ((ℓ t).choose (i t) * (ℓ t - i t).choose (j t) : ℝ)) * G i j := by
  set PF := Fintype.piFinset fun t => range (ℓ t + 1) with hPF
  have hmem : ∀ (ι : AIdx Z → Fin 3) (v : Fin 3), cnt Z ι v ∈ PF := fun ι v => by
    rw [hPF, Fintype.mem_piFinset]
    intro t
    rw [mem_range, Nat.lt_succ_iff, ← hZ t]
    exact cnt_le Z ι v t
  rw [← Finset.sum_product (s := PF) (t := PF)
      (f := fun y => (∏ t, ((ℓ t).choose (y.1 t) * (ℓ t - y.1 t).choose (y.2 t) : ℝ)) *
        G y.1 y.2),
    ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := PF ×ˢ PF)
      (g := fun ι => (cnt Z ι 1, cnt Z ι 2)) (fun ι _ => mem_product.mpr ⟨hmem ι 1, hmem ι 2⟩)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl fun ι hι => show G (cnt Z ι 1) (cnt Z ι 2) = G y.1 y.2 by
    rw [← (mem_filter.mp hι).2], sum_const, nsmul_eq_mul]
  congr 1
  have hfil : (univ.filter fun ι : AIdx Z → Fin 3 => (cnt Z ι 1, cnt Z ι 2) = y) =
      univ.filter fun ι : AIdx Z → Fin 3 => ∀ t, cnt Z ι 1 t = y.1 t ∧ cnt Z ι 2 t = y.2 t := by
    refine Finset.filter_congr fun ι _ => ?_
    rw [Prod.ext_iff, funext_iff, funext_iff, ← forall_and]
  rw [hfil, card_iota]
  push_cast
  simp only [hZ]

/-- `∏_a s(ι a) = ∏_t p^{i_t} q^{j_t}` for `s = (1, p, q)`. -/
theorem prod_pick_eq (Z : Fin n → Finset (Fin d → Bool)) (ι : AIdx Z → Fin 3) (p q : ℝ) :
    ∏ a, (![1, p, q] : Fin 3 → ℝ) (ι a) = ∏ t, p ^ cnt Z ι 1 t * q ^ cnt Z ι 2 t := by
  have h1 : ∀ v : Fin 3, (![1, p, q] : Fin 3 → ℝ) v =
      p ^ (if v = 1 then 1 else 0) * q ^ (if v = 2 then 1 else 0) := by
    intro v
    fin_cases v <;> simp
  rw [← Finset.prod_fiberwise univ (fun a : AIdx Z => a.1)]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Finset.prod_congr rfl fun a _ => h1 (ι a), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.sum_boole, Finset.sum_boole,
    Finset.filter_filter, Finset.filter_filter]
  rfl

/-- **Multilinearity** ([She13] p. 50): `⟨Φ, ⊗_a Σ_u f_{a,u}⟩ = Σ_ι ⟨Φ, ⊗_a f_{a,ι(a)}⟩`. -/
theorem phiInner_sum {k m : ℕ} {U : Type*} [Fintype U] (Z : Fin n → Finset (Fin d → Bool))
    (χ : Set (LInp (k + 1) (encWidth k m Z))) (f : AIdx Z → U → LamSpace k m → ℝ) :
    phiInner k m d Z χ (fun a x => ∑ u, f a u x) =
      ∑ ι : AIdx Z → U, phiInner k m d Z χ (fun a => f a (ι a)) := by
  simp only [phiInner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.mul_sum, Fintype.prod_sum (fun a u => f a u (X a))]

/-! ### The recurrence -/

/-- **[She13] Lemma 4.15, explicit form**: the recurrence for `Γ` with the same constant `c` as
the decomposition `h₁` of `λ_{k,m}` (the body of `LambdaDecomposition` at `c`), from Claim 4.16.
The natural subtraction `ℓ t - i t - (d + 1) * j t` is the truncation `max{0, ·}` of [She13]
(intended), and `ℓ t - i t` is in range on every term (`i t ≤ ℓ t`). -/
theorem gammaRecurrence_explicit {c : ℝ}
    (h₁ : ∀ α : ℝ, 0 < α → α < 1 → ∀ (k m : ℕ), 2 ≤ k → 1 ≤ m → ∀ i : Bool,
      ∃ (N : ℕ) (w : Fin N → ℝ) (P : Fin N → Fin 8 → Col (k - 1) → ℕ)
        (lam₂ lam₃ : P1.LamSpace k m → ℝ),
        (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ 1 ∧
        (∀ j, P1.InG i k m α (P j) ∧ P j 0 (P1.allOnes (k - 1)) = 0 ∧
          P j 1 (P1.allOnes (k - 1)) = 0 ∧ P j 3 (P1.allOnes (k - 1)) = 0) ∧
        (∀ x, lam₂ x ≠ 0 → P1.IsGood k m α x) ∧
        ∑ x, |lam₂ x| ≤ Real.sqrt (2 ^ k / (c * m)) + 2 ^ k / (2 : ℝ) ^ (c * α ^ 2 * m) ∧
        ∑ x, |lam₃ x| ≤ 2 ^ k / (2 : ℝ) ^ (c * α ^ 2 * m) ∧
        ∀ x, P1.lam k m x = ∑ j, w j * P1.nuP i k m (P j) x + lam₂ x + lam₃ x)
    (h₂ : Claim416) :
    ∀ α : ℝ, 0 < α → α < 1 → ∀ (k m d n : ℕ), 2 ≤ k → 1 ≤ m →
    ∀ ℓ : Fin n → ℕ, (∀ t, ℓ t ≤ 2 ^ d) →
    ∀ M : (Fin n → ℕ) → (Fin n → ℕ) → ℝ,
      (∀ i j ℓ' : Fin n → ℕ, (∀ t, 2 * (ℓ t - i t - (d + 1) * j t) ≤ ℓ' t) →
        (∀ t, ℓ' t ≤ 2 ^ (d + 1)) →
        Gamma (k - 1) ⌈(1 - α) * m / 2⌉₊ (d + 1) ℓ' ≤ M i j) →
      Gamma k m d ℓ ^ 2 ≤
        ∑ i ∈ Fintype.piFinset fun t => range (ℓ t + 1),
          ∑ j ∈ Fintype.piFinset fun t => range (ℓ t + 1),
            (∏ t, ((ℓ t).choose (i t) * (ℓ t - i t).choose (j t) : ℝ) *
              (Real.sqrt (2 ^ k / (c * m)) + 2 ^ k / (2 : ℝ) ^ (c * α ^ 2 * m)) ^ i t *
              (2 ^ k / (2 : ℝ) ^ (c * α ^ 2 * m)) ^ j t) * M i j := by
  intro α hα hα1 k m d n hk hm ℓ hℓ M hM
  set p : ℝ := Real.sqrt (2 ^ k / (c * m)) + 2 ^ k / (2 : ℝ) ^ (c * α ^ 2 * m) with hp
  set q : ℝ := 2 ^ k / (2 : ℝ) ^ (c * α ^ 2 * m) with hq
  set R : ℝ := ∑ i ∈ Fintype.piFinset fun t => range (ℓ t + 1),
    ∑ j ∈ Fintype.piFinset fun t => range (ℓ t + 1),
      (∏ t, ((ℓ t).choose (i t) * (ℓ t - i t).choose (j t) : ℝ) * p ^ i t * q ^ j t) * M i j
    with hR
  -- the decomposition of `λ_{k,m}`, once for each value of the parity
  choose N w P l₂ l₃ hdec using h₁ α hα hα1 k m hk hm
  set F₀ : Bool → LamSpace k m → ℝ := fun i x => ∑ j, w i j * nuP i k m (P i j) x with hF₀
  -- the bound on every correlation of an admissible `Z`
  have hbound : ∀ Z : Fin n → Finset (Fin d → Bool), (∀ t, (Z t).card = ℓ t) →
      ∀ C : Set (LInp k (encWidth k m Z)), IsCylIntersection C → P1.corr k m d Z C ^ 2 ≤ R := by
    intro Z hZ C hC
    obtain ⟨χ, hχ, hcs⟩ := P1.corr_sq_le_phiInner hk Z C hC
    set f : AIdx Z → Fin 3 → LamSpace k m → ℝ :=
      fun a => ![F₀ (parity a.2.1), l₂ (parity a.2.1), l₃ (parity a.2.1)] with hf
    have hlam : (fun _ : AIdx Z => lam k m) = fun a x => ∑ u, f a u x := by
      funext a x
      rw [Fin.sum_univ_three]
      simp only [hf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hF₀]
      exact (hdec (parity a.2.1)).2.2.2.2.2.2 x
    have hι : ∀ ι : AIdx Z → Fin 3, phiInner k m d Z χ (fun a => f a (ι a)) ≤
        (∏ t, p ^ cnt Z ι 1 t * q ^ cnt Z ι 2 t) * M (cnt Z ι 1) (cnt Z ι 2) := by
      intro ι
      rw [← prod_pick_eq]
      refine h₂ α hα hα1 k m d n hk hm Z χ hχ ι (fun a => f a (ι a))
        (fun a => (![1, p, q] : Fin 3 → ℝ) (ι a)) (fun a ha => ?_) (fun a ha => ?_)
        (fun a ha => ?_) _ (fun ℓ' h1 h2 => hM _ _ ℓ' (fun t => by rw [← hZ t]; exact h1 t) h2)
      · refine ⟨N (parity a.2.1), w (parity a.2.1), P (parity a.2.1), (hdec _).1, ?_,
          (hdec _).2.2.1, fun x => ?_⟩
        · simp only [ha, Matrix.cons_val_zero]
          exact (hdec _).2.1
        · simp only [hf, ha, Matrix.cons_val_zero, hF₀]
      · simp only [hf, ha, Matrix.cons_val_one]
        exact ⟨(hdec _).2.2.2.1, (hdec _).2.2.2.2.1⟩
      · simp only [hf, ha, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        exact (hdec _).2.2.2.2.2.1
    calc P1.corr k m d Z C ^ 2 ≤ phiInner k m d Z χ (fun _ => lam k m) := hcs
      _ = ∑ ι : AIdx Z → Fin 3, phiInner k m d Z χ (fun a => f a (ι a)) := by
          rw [hlam, phiInner_sum]
      _ ≤ ∑ ι : AIdx Z → Fin 3,
            (∏ t, p ^ cnt Z ι 1 t * q ^ cnt Z ι 2 t) * M (cnt Z ι 1) (cnt Z ι 2) :=
          Finset.sum_le_sum fun ι _ => hι ι
      _ = R := by
          rw [sum_iota_eq Z hZ (fun i j => (∏ t, p ^ i t * q ^ j t) * M i j), hR]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc, ← Finset.prod_mul_distrib]
          congr 1
          exact Finset.prod_congr rfl fun t _ => by ring
  -- the right side is nonnegative: it bounds `corr(univ)²` for some admissible `Z`
  have hZex : ∀ t, ∃ Zt : Finset (Fin d → Bool), Zt.card = ℓ t := fun t => by
    obtain ⟨Zt, -, hZt⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin d → Bool)))
      (n := ℓ t) (by simpa using hℓ t)
    exact ⟨Zt, hZt⟩
  choose Z₀ hZ₀ using hZex
  have hR0 : 0 ≤ R := (sq_nonneg _).trans (hbound Z₀ hZ₀ Set.univ isCylIntersection_univ)
  have hG : Gamma k m d ℓ ≤ Real.sqrt R :=
    Gamma_le_of (fun Z hZ C hC => Real.abs_le_sqrt (hbound Z hZ C hC)) (Real.sqrt_nonneg _)
  calc Gamma k m d ℓ ^ 2 ≤ Real.sqrt R ^ 2 := pow_le_pow_left₀ (Gamma_nonneg _ _ _ _) hG 2
    _ = R := Real.sq_sqrt hR0

end CommunicationComplexity.NOF.DisjRand.Ind

namespace CommunicationComplexity.NOF

/-- **[She13] Lemma 4.15** from Theorem 4.12 (`LambdaDecomposition`) and Claim 4.16
(`Claim416`), with the constant `c` of the decomposition. -/
theorem gammaRecurrence_of_claim416 (h₁ : LambdaDecomposition) (h₂ : Claim416) :
    GammaRecurrence := by
  obtain ⟨c, hc, h⟩ := h₁
  exact ⟨c, hc, DisjRand.Ind.gammaRecurrence_explicit h h₂⟩

end CommunicationComplexity.NOF
