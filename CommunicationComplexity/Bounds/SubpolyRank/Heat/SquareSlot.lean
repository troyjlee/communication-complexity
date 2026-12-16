import CommunicationComplexity.Bounds.SubpolyRank.Heat.Pins
import CommunicationComplexity.Bounds.SubpolyRank.Heat.ProductRule

/-!
# The slot identity: on order `s`, `A = 𝓑^*𝓑` acts as `A_s`

Luo, proof of Proposition 3.1, lines 333–335 of the source: "On order `s` the operator `A` acts
as `A_s`. Differentiation contributes `(s)_u`, and reinsertion symmetrizes over `binom s u`
subsets. Division by `u!` leaves exactly their sum." This file proves the identity in the Fock
model of `Heat/FockModel.lean`, in the form the proof of (3.6) uses:

* `fock_ev_heatOp`: for `s ≤ 2D`, `Z ∈ V^{⊗s}` and every polynomial `r`,
  `⟨ev(A_s Z), r⟩ = ∑_{u=1}^{2D} ∑_q ⟨(𝓑_u ev Z)_q, (𝓑_u r)_q⟩`, where `ev Z = ⟨Z, g^{⊗s}⟩`
  and `A_s` is `heatOp` ((3.4)). Its hypothesis is `Intertwines E Φ` (the `Φ_u` intertwine slot
  permutations); `Z` need not be symmetric.

The proof goes through the polynomial identity `ev_heatOp`:
`ev(A_s Z) = ∑_{u=1}^{2D} (λ_u/u!) ∑_{ι ∈ [n]^u} H_u(ι) ∂_ι ev(Z)`, with
`H_u(b) = ∑_a ⟨Φ_u e_a, Φ_u e_b⟩ g^a` (`hPol`). Its two ingredients:

* `ev_phiOn_gram`: one subset `I` with `|I| = u` contributes
  `ev(Φ_{u,I}^* Φ_{u,I} e_ρ) = (∏_{r ∉ I} g_{ρ_r}) H_u(ρ|_I)`.
* `kcl`: differentiating a product of variables along all words and weighting by a function `K`
  of the word's exponent vector gives `u!` times the sum over the `u`-subsets of the factors,
  `∑_{ι ∈ [n]^u} K(wexp ι) ∂_ι ∏_{r ∈ S} g_{ρ_r} =
  u! ∑_{I ⊆ S, |I| = u} K(∑_{r ∈ I} e_{ρ_r}) ∏_{r ∈ S \ I} g_{ρ_r}` (the paper's "`(s)_u`
  and `binom s u` subsets"; proved by induction on `S` with the Leibniz rule `dw_mul_X`).

Intertwining makes `H_u(b ∘ π) = H_u(b)` for permutations `π` (`hPol_comp_perm`), so `H_u` is a
function of the exponent vector of the word (`hHat`, `hHat_wexp`, using `exists_perm_of_wexp_eq`:
words with the same exponent vector differ by a permutation). This is where `Intertwines` is
used, and the only place.
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Square

open MvPolynomial Finset
open scoped InnerProductSpace

variable {n : ℕ}

/-! ### Words, exponent vectors and the words-to-subsets identity -/

/-- The exponent vector of a word: `wexp ι = ∑_r e_{ι_r}`, so that `g^ι = g^{wexp ι}`. -/
noncomputable def wexp {u : ℕ} (ι : Fin u → Fin n) : Fin n →₀ ℕ := ∑ r, Finsupp.single (ι r) 1

/-- `(wexp ι)_a` is the number of positions of `ι` carrying the letter `a`. -/
theorem wexp_apply {u : ℕ} (ι : Fin u → Fin n) (a : Fin n) :
    wexp ι a = Fintype.card {r // ι r = a} := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter]
  simp [wexp, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem wexp_insertNth {h : ℕ} (m : Fin (h + 1)) (i : Fin n) (ι : Fin h → Fin n) :
    wexp (Fin.insertNth m i ι : Fin (h + 1) → Fin n) = Finsupp.single i 1 + wexp ι := by
  unfold wexp
  rw [Fin.sum_univ_succAbove _ m]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem wexp_zero (ι : Fin 0 → Fin n) : wexp ι = 0 := by simp [wexp]

/-- `kcl` for words of length zero. -/
theorem kcl_zero {s : ℕ} (ρ : Fin s → Fin n) (S : Finset (Fin s)) (K : (Fin n →₀ ℕ) → Pol n) :
    ∑ ι : Fin 0 → Fin n, K (wexp ι) * dw ι (∏ r ∈ S, X (ρ r)) =
      ((0 : ℕ).factorial : ℝ) • ∑ I ∈ S.powersetCard 0,
        K (∑ r ∈ I, Finsupp.single (ρ r) 1) * ∏ r ∈ S \ I, X (ρ r) := by
  rw [sum_words_zero, powersetCard_zero, sum_singleton, wexp_zero, dw_zero]
  simp

theorem dw_one_eq_zero {h : ℕ} (ι : Fin (h + 1) → Fin n) : dw ι (1 : Pol n) = 0 := by
  rw [← C_1]
  exact dw_eq_zero ((degLT_C 1).mono (by omega)) ι

/-- **The words-to-subsets identity.** For a product `∏_{r ∈ S} g_{ρ_r}` of variables and any
`K` on exponent vectors, `∑_{ι ∈ [n]^u} K(wexp ι) ∂_ι ∏_{r ∈ S} g_{ρ_r} =
u! ∑_{I ⊆ S, |I| = u} K(∑_{r ∈ I} e_{ρ_r}) ∏_{r ∈ S \ I} g_{ρ_r}`. -/
theorem kcl {s : ℕ} (ρ : Fin s → Fin n) (S : Finset (Fin s)) :
    ∀ (u : ℕ) (K : (Fin n →₀ ℕ) → Pol n),
      ∑ ι : Fin u → Fin n, K (wexp ι) * dw ι (∏ r ∈ S, X (ρ r)) =
        (u.factorial : ℝ) • ∑ I ∈ S.powersetCard u,
          K (∑ r ∈ I, Finsupp.single (ρ r) 1) * ∏ r ∈ S \ I, X (ρ r) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro u K
    cases u with
    | zero => exact kcl_zero ρ ∅ K
    | succ h =>
      rw [Finset.powersetCard_eq_empty.2 (by simp)]
      simp only [prod_empty, sum_empty, smul_zero]
      exact Finset.sum_eq_zero fun ι _ => by rw [dw_one_eq_zero, mul_zero]
  | insert r₀ S hr ih =>
    intro u K
    cases u with
    | zero => exact kcl_zero ρ _ K
    | succ h =>
      set p : Pol n := ∏ r ∈ S, X (ρ r) with hp
      have hprod : ∏ r ∈ insert r₀ S, X (ρ r) = p * X (ρ r₀) := by
        rw [prod_insert hr, mul_comm]
      -- the left side
      have hL : ∑ ι : Fin (h + 1) → Fin n, K (wexp ι) * dw ι (p * X (ρ r₀)) =
          (∑ ι : Fin (h + 1) → Fin n, K (wexp ι) * dw ι p) * X (ρ r₀) +
            ((h + 1 : ℕ) : ℝ) • ∑ ι : Fin h → Fin n,
              K (Finsupp.single (ρ r₀) 1 + wexp ι) * dw ι p := by
        simp only [dw_mul_X, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun ι _ => by ring
        · rw [Finset.sum_comm]
          have hm : ∀ m : Fin (h + 1), ∑ ι : Fin (h + 1) → Fin n,
              K (wexp ι) * (if ι m = ρ r₀ then dw (Fin.removeNth m ι) p else 0) =
              ∑ ι : Fin h → Fin n, K (Finsupp.single (ρ r₀) 1 + wexp ι) * dw ι p := by
            intro m
            rw [sum_words_insertNth m, Finset.sum_comm]
            refine Finset.sum_congr rfl fun ι _ => ?_
            rw [Finset.sum_eq_single (ρ r₀)]
            · simp [Fin.insertNth_apply_same, Fin.removeNth_insertNth, wexp_insertNth]
            · intro j _ hj
              simp [Fin.insertNth_apply_same, hj]
            · simp
          rw [Finset.sum_congr rfl fun m _ => hm m, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [hprod, hL, ih (h + 1) K, ih h (fun β => K (Finsupp.single (ρ r₀) 1 + β))]
      -- the right side
      rw [powersetCard_succ_insert hr, sum_union, sum_image]
      · have h1 : ∀ I ∈ S.powersetCard (h + 1),
            K (∑ r ∈ I, Finsupp.single (ρ r) 1) * ∏ r ∈ insert r₀ S \ I, X (ρ r) =
              K (∑ r ∈ I, Finsupp.single (ρ r) 1) * (∏ r ∈ S \ I, X (ρ r)) * X (ρ r₀) := by
          intro I hI
          have hrI : r₀ ∉ I := fun h' => hr ((mem_powersetCard.1 hI).1 h')
          rw [insert_sdiff_of_notMem _ hrI, prod_insert (fun h' => hr (mem_sdiff.1 h').1)]
          ring
        have h2 : ∀ I ∈ S.powersetCard h,
            K (∑ r ∈ insert r₀ I, Finsupp.single (ρ r) 1) *
                ∏ r ∈ insert r₀ S \ insert r₀ I, X (ρ r) =
              K (Finsupp.single (ρ r₀) 1 + ∑ r ∈ I, Finsupp.single (ρ r) 1) *
                ∏ r ∈ S \ I, X (ρ r) := by
          intro I hI
          have hrI : r₀ ∉ I := fun h' => hr ((mem_powersetCard.1 hI).1 h')
          rw [sum_insert hrI, insert_sdiff_insert, sdiff_insert_of_notMem hr]
        have hfac : ((h + 1 : ℕ) : ℝ) * (h.factorial : ℝ) = ((h + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [sum_congr rfl h1, sum_congr rfl h2, smul_mul_assoc, Finset.sum_mul, smul_smul, hfac,
          ← smul_add]
      · intro I hI J hJ hIJ
        have hrI : r₀ ∉ I := fun h' => hr ((mem_powersetCard.1 hI).1 h')
        have hrJ : r₀ ∉ J := fun h' => hr ((mem_powersetCard.1 hJ).1 h')
        rw [← erase_insert hrI, ← erase_insert hrJ]
        exact congrArg (fun A => A.erase r₀) hIJ
      · rw [disjoint_left]
        intro I hI hI'
        obtain ⟨J, _, rfl⟩ := mem_image.1 hI'
        exact hr ((mem_powersetCard.1 hI).1 (mem_insert_self r₀ J))

/-- Two words with the same exponent vector differ by a permutation of the positions. -/
theorem exists_perm_of_wexp_eq {u : ℕ} {f g : Fin u → Fin n} (h : wexp f = wexp g) :
    ∃ σ : Equiv.Perm (Fin u), ∀ r, f (σ r) = g r := by
  classical
  have hc : ∀ a, Fintype.card {r // g r = a} = Fintype.card {r // f r = a} := fun a => by
    rw [← wexp_apply, ← wexp_apply, h]
  let e : ∀ a, {r // g r = a} ≃ {r // f r = a} := fun a => Fintype.equivOfCardEq (hc a)
  let σ : Equiv.Perm (Fin u) :=
    (Equiv.sigmaFiberEquiv g).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f))
  refine ⟨σ, fun r => ?_⟩
  exact (e (g r) ⟨r, rfl⟩).2

section Gram

variable {μ : Type} [Fintype μ]

/-- The Gram matrix `⟨Φ e_a, Φ e_b⟩` of a map on `V^{⊗u}`, in the word basis. -/
noncomputable def gram {u : ℕ} (F : VT n u →L[ℝ] Cod n μ u) (a b : Fin u → Fin n) : ℝ :=
  ∑ c, ent F c a * ent F c b

/-- `H(b) = ∑_a ⟨Φ e_a, Φ e_b⟩ g^a`. -/
noncomputable def hPol {u : ℕ} (F : VT n u →L[ℝ] Cod n μ u) (b : Fin u → Fin n) : Pol n :=
  ∑ a, gram F a b • gw a

/-- `σ e_b = e_{b ∘ σ⁻¹}` for the slot permutation `permT`. -/
theorem permT_single {u : ℕ} (σ : Equiv.Perm (Fin u)) (b : Fin u → Fin n) :
    permT σ (EuclideanSpace.single b (1 : ℝ)) = EuclideanSpace.single (b ∘ σ.symm) 1 := by
  ext κ
  simp only [permT, PiLp.single_apply]
  simp [Equiv.eq_comp_symm]

/-- Intertwining, on matrix entries. -/
theorem ent_comp_symm {u : ℕ} {F : VT n u →L[ℝ] Cod n μ u}
    (hF : ∀ σ x, F (permT σ x) = permCod σ (F x)) (σ : Equiv.Perm (Fin u))
    (c : μ × (Fin u → Option (Fin n))) (b : Fin u → Fin n) :
    ent F c (b ∘ σ.symm) = ent F (c.1, c.2 ∘ σ) b := by
  simp only [ent]
  rw [← permT_single, hF]
  rfl

/-- Intertwining makes the Gram matrix invariant under a simultaneous permutation. -/
theorem gram_comp_symm {u : ℕ} {F : VT n u →L[ℝ] Cod n μ u}
    (hF : ∀ σ x, F (permT σ x) = permCod σ (F x)) (σ : Equiv.Perm (Fin u))
    (a b : Fin u → Fin n) : gram F (a ∘ σ.symm) (b ∘ σ.symm) = gram F a b := by
  unfold gram
  simp only [ent_comp_symm hF]
  exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl μ) (σ.symm.arrowCongr (Equiv.refl _)))
    _ _ (fun c => rfl)

/-- `g^{a ∘ π} = g^a`. -/
theorem gw_comp_perm {u : ℕ} (a : Fin u → Fin n) (π : Equiv.Perm (Fin u)) :
    gw (a ∘ π) = gw a := by
  unfold gw
  exact Fintype.prod_equiv π _ _ (fun r => rfl)

/-- Intertwining makes `H(b)` symmetric in the word `b`. -/
theorem hPol_comp_perm {u : ℕ} {F : VT n u →L[ℝ] Cod n μ u}
    (hF : ∀ σ x, F (permT σ x) = permCod σ (F x)) (b : Fin u → Fin n) (π : Equiv.Perm (Fin u)) :
    hPol F (b ∘ π) = hPol F b := by
  unfold hPol
  refine Fintype.sum_equiv (π.arrowCongr (Equiv.refl _)) _ _ (fun a => ?_)
  have h1 : (π.arrowCongr (Equiv.refl (Fin n))) a = a ∘ π.symm := rfl
  have h2 : gram F (a ∘ π.symm) b = gram F a (b ∘ π) := by
    have := gram_comp_symm hF π a (b ∘ π)
    rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this
  rw [h1, gw_comp_perm, h2]

/-- `H` as a function of the exponent vector of the word (any word with that vector; `0` if
there is none). -/
noncomputable def hHat {u : ℕ} (F : VT n u →L[ℝ] Cod n μ u) (β : Fin n →₀ ℕ) : Pol n :=
  if h : ∃ b : Fin u → Fin n, wexp b = β then hPol F h.choose else 0

/-- For intertwining `Φ_u`, `H(b)` depends only on the exponent vector of `b`. -/
theorem hHat_wexp {u : ℕ} {F : VT n u →L[ℝ] Cod n μ u}
    (hF : ∀ σ x, F (permT σ x) = permCod σ (F x)) (b : Fin u → Fin n) :
    hHat F (wexp b) = hPol F b := by
  have h : ∃ b' : Fin u → Fin n, wexp b' = wexp b := ⟨b, rfl⟩
  rw [hHat, dite_eq_left h]
  obtain ⟨σ, hσ⟩ := exists_perm_of_wexp_eq h.choose_spec
  have : b = h.choose ∘ σ := funext fun r => (hσ r).symm
  exact (hPol_comp_perm hF _ σ).symm.trans (congrArg (hPol F) this.symm)

end Gram

section PhiOn

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- `Φ_{|I|,I} e_κ`, coordinatewise. -/
theorem phiOn_single (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {s : ℕ} (I : Finset (Fin s))
    (κ : Fin s → Fin n) (q : μ I.card × (Fin I.card → Option (Fin n)))
    (r : {j // j ∉ I} → Fin n) :
    phiOn Φ I (EuclideanSpace.single κ 1) (q, r) =
      ent (Φ I.card) q (fun j => κ (I.orderIsoOfFin rfl j)) *
        if (fun j : {j // j ∉ I} => κ j.1) = r then 1 else 0 := by
  classical
  let A : Matrix ((μ I.card × (Fin I.card → Option (Fin n))) × ({j // j ∉ I} → Fin n))
      (Fin s → Fin n) ℝ := fun z k =>
    ent (Φ I.card) z.1 (fun j => k (I.orderIsoOfFin rfl j)) *
      if (fun j : {j // j ∉ I} => k j.1) = z.2 then 1 else 0
  change (Matrix.mulVec A (Pi.single κ 1)) (q, r) = _
  rw [Matrix.mulVec_single_one]
  rfl

/-- `(Φ_{|I|,I}^* Φ_{|I|,I} e_ρ)_κ = [κ = ρ off I] ⟨Φ e_{κ|_I}, Φ e_{ρ|_I}⟩`. -/
theorem phiOn_gram (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {s : ℕ} (I : Finset (Fin s))
    (κ ρ : Fin s → Fin n) :
    ContinuousLinearMap.adjoint (phiOn Φ I) (phiOn Φ I (EuclideanSpace.single ρ 1)) κ =
      if (fun j : {j // j ∉ I} => κ j.1) = (fun j => ρ j.1) then
        gram (Φ I.card) (fun j => κ (I.orderIsoOfFin rfl j)) (fun j => ρ (I.orderIsoOfFin rfl j))
      else 0 := by
  classical
  have h1 : ContinuousLinearMap.adjoint (phiOn Φ I) (phiOn Φ I (EuclideanSpace.single ρ 1)) κ =
      ⟪EuclideanSpace.single κ (1 : ℝ),
        ContinuousLinearMap.adjoint (phiOn Φ I) (phiOn Φ I (EuclideanSpace.single ρ 1))⟫_ℝ := by
    rw [EuclideanSpace.inner_single_left]; simp
  rw [h1, ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [phiOn_single, RCLike.inner_apply', conj_trivial]
  by_cases h : (fun j : {j // j ∉ I} => κ j.1) = (fun j => ρ j.1)
  · rw [ite_eq_left h, gram]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (fun j => κ j.1)]
    · simp [h]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun x _ => ?_
    split_ifs <;> simp_all

/-- **One subset**: `ev(Φ_{|I|,I}^* Φ_{|I|,I} e_ρ) = (∏_{r ∉ I} g_{ρ_r}) H_{|I|}(ρ|_I)`, with
`ρ|_I` read in increasing order. -/
theorem ev_phiOn_gram (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) {s : ℕ} (I : Finset (Fin s))
    (ρ : Fin s → Fin n) :
    ev (ContinuousLinearMap.adjoint (phiOn Φ I) (phiOn Φ I (EuclideanSpace.single ρ 1))) =
      (∏ r ∈ univ \ I, X (ρ r)) * hPol (Φ I.card) (fun j => ρ (I.orderIsoOfFin rfl j)) := by
  classical
  unfold ev
  simp only [phiOn_gram]
  let e₀ := Equiv.piEquivPiSubtypeProd (fun r : Fin s => r ∈ I) (fun _ => Fin n)
  rw [← Equiv.sum_comp e₀.symm, Fintype.sum_prod_type]
  have hg : ∀ (f : {r // r ∈ I} → Fin n) (g : {r // r ∉ I} → Fin n),
      (fun j : {j // j ∉ I} => e₀.symm (f, g) j.1) = g := fun f g => by
    funext j; simp [e₀, j.2]
  have hf : ∀ (f : {r // r ∈ I} → Fin n) (g : {r // r ∉ I} → Fin n) (j : Fin I.card),
      e₀.symm (f, g) (I.orderIsoOfFin rfl j) = f (I.orderIsoOfFin rfl j) := fun f g j => by
    simp [e₀]
    rfl
  have hgw : ∀ (f : {r // r ∈ I} → Fin n),
      gw (e₀.symm (f, fun j => ρ j.1)) = (∏ i : I, X (f i)) * ∏ r ∈ univ \ I, X (ρ r) := by
    intro f
    unfold gw
    rw [← Finset.prod_mul_prod_compl I, ← Finset.prod_coe_sort I, Finset.compl_eq_univ_sdiff]
    congr 1
    · exact Fintype.prod_congr _ _ fun i => by simp [e₀, i.2]
    · exact Finset.prod_congr rfl fun r hr => by
        simp [e₀, (Finset.mem_sdiff.1 hr).2]
  simp only [hg, hf, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hgw]
  rw [hPol, Finset.mul_sum]
  refine Fintype.sum_equiv ((I.orderIsoOfFin rfl).toEquiv.symm.arrowCongr (Equiv.refl (Fin n)))
    _ _ (fun x => ?_)
  have h1 : ((I.orderIsoOfFin rfl).toEquiv.symm.arrowCongr (Equiv.refl (Fin n))) x =
      fun j => x (I.orderIsoOfFin rfl j) := rfl
  have hx : gw (fun j => x (I.orderIsoOfFin rfl j)) = ∏ i, X (x i) := by
    unfold gw
    exact Fintype.prod_equiv (I.orderIsoOfFin rfl).toEquiv _ _ (fun j => rfl)
  rw [h1, hx, mul_smul_comm, mul_comm]

/-- The exponent vector of `ρ|_I` is `∑_{r ∈ I} e_{ρ_r}`. -/
theorem wexp_orderIso {s : ℕ} (I : Finset (Fin s)) (ρ : Fin s → Fin n) :
    wexp (fun j => ρ (I.orderIsoOfFin rfl j)) = ∑ r ∈ I, Finsupp.single (ρ r) 1 := by
  unfold wexp
  rw [← Finset.sum_coe_sort I]
  exact Fintype.sum_equiv (I.orderIsoOfFin rfl).toEquiv _ _ (fun j => rfl)

end PhiOn

/-- `ev` as a linear map. -/
noncomputable def evL (s : ℕ) : VT n s →ₗ[ℝ] Pol n where
  toFun := ev
  map_add' x y := by simp [ev, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [ev, Finset.smul_sum, smul_smul]

theorem evL_apply {s : ℕ} (x : VT n s) : evL s x = ev x := rfl

/-- `ev e_ρ = g^ρ`. -/
theorem ev_single {s : ℕ} (ρ : Fin s → Fin n) : ev (EuclideanSpace.single ρ (1 : ℝ)) = gw ρ := by
  classical
  unfold ev
  rw [Finset.sum_eq_single ρ]
  · simp
  · intro κ _ hκ
    simp [hκ]
  · simp

/-- Grouping the nonempty subsets of `[s]` by size. -/
theorem sum_nonempty_eq_sum_card {M : Type*} [AddCommMonoid M] {s N : ℕ} (hs : s ≤ N)
    (F : Finset (Fin s) → M) :
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin s))).filter (· ≠ ∅), F I =
      ∑ u ∈ Icc 1 N, ∑ I ∈ (Finset.univ : Finset (Fin s)).powersetCard u, F I := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 1 N)]
  · refine Finset.sum_congr rfl fun u hu => Finset.sum_congr ?_ fun _ _ => rfl
    ext I
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rintro rfl
      simp at h
      have := (mem_Icc.1 hu).1
      omega
  · intro I hI
    simp only [mem_filter, mem_univ, true_and] at hI
    have h1 : 0 < I.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hI)
    have h2 : I.card ≤ s := by
      simpa using Finset.card_le_univ I
    exact mem_Icc.2 ⟨h1, h2.trans hs⟩

section Slot

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

/-- `ev_heatOp` on a basis tensor. -/
theorem ev_heatOp_single (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (hint : Intertwines E Φ)
    {s : ℕ} (hs : s ≤ 2 * dD E) (ρ : Fin s → Fin n) :
    ev (heatOp E Φ s (EuclideanSpace.single ρ 1)) =
      ∑ u ∈ Icc 1 (2 * dD E), (lam E u * ((u.factorial : ℝ))⁻¹) •
        ∑ ι : Fin u → Fin n, hPol (Φ u) ι * dw ι (gw ρ) := by
  classical
  have h1 : ev (heatOp E Φ s (EuclideanSpace.single ρ 1)) =
      ∑ I ∈ (univ : Finset (Finset (Fin s))).filter (· ≠ ∅),
        lam E I.card • (hHat (Φ I.card) (∑ r ∈ I, Finsupp.single (ρ r) 1) *
          ∏ r ∈ univ \ I, X (ρ r)) := by
    rw [← evL_apply]
    simp only [heatOp, _root_.sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, map_sum, map_smul, evL_apply]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hc1 : 1 ≤ I.card := Finset.card_pos.2
      (Finset.nonempty_iff_ne_empty.2 (Finset.mem_filter.1 hI).2)
    have hc2 : I.card ≤ 2 * dD E := (by simpa using Finset.card_le_univ I : I.card ≤ s).trans hs
    rw [ev_phiOn_gram, mul_comm, ← wexp_orderIso, hHat_wexp (hint _ hc1 hc2)]
  rw [h1, sum_nonempty_eq_sum_card hs]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu1 : 1 ≤ u := (mem_Icc.1 hu).1
  have hu2 : u ≤ 2 * dD E := (mem_Icc.1 hu).2
  have hk := kcl ρ univ u (hHat (Φ u))
  have hgw : gw ρ = ∏ r ∈ univ, X (ρ r) := rfl
  have h2 : ∑ ι : Fin u → Fin n, hPol (Φ u) ι * dw ι (∏ r ∈ univ, X (ρ r)) =
      ∑ ι : Fin u → Fin n, hHat (Φ u) (wexp ι) * dw ι (∏ r ∈ univ, X (ρ r)) :=
    Finset.sum_congr rfl fun ι _ => by rw [hHat_wexp (hint u hu1 hu2)]
  have h3 : ∀ I ∈ (univ : Finset (Fin s)).powersetCard u,
      lam E I.card • (hHat (Φ I.card) (∑ r ∈ I, Finsupp.single (ρ r) 1) *
          ∏ r ∈ univ \ I, X (ρ r)) =
        lam E u • (hHat (Φ u) (∑ r ∈ I, Finsupp.single (ρ r) 1) * ∏ r ∈ univ \ I, X (ρ r)) := by
    intro I hI
    rw [(mem_powersetCard.1 hI).2]
  rw [hgw, h2, hk, Finset.sum_congr rfl h3, ← Finset.smul_sum, smul_smul, mul_assoc,
    inv_mul_cancel₀ (by positivity : ((u.factorial : ℕ) : ℝ) ≠ 0), mul_one]

/-- **`ev(A_s Z) = ∑_u (λ_u/u!) ∑_ι H_u(ι) ∂_ι ev(Z)`** for `s ≤ 2D` and intertwining `Φ_u`. -/
theorem ev_heatOp (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (hint : Intertwines E Φ)
    {s : ℕ} (hs : s ≤ 2 * dD E) (Z : VT n s) :
    ev (heatOp E Φ s Z) =
      ∑ u ∈ Icc 1 (2 * dD E), (lam E u * ((u.factorial : ℝ))⁻¹) •
        ∑ ι : Fin u → Fin n, hPol (Φ u) ι * dw ι (ev Z) := by
  classical
  let L₁ : VT n s →ₗ[ℝ] Pol n := evL s ∘ₗ (heatOp E Φ s).toLinearMap
  let L₂ : VT n s →ₗ[ℝ] Pol n := ∑ u ∈ Icc 1 (2 * dD E), (lam E u * ((u.factorial : ℝ))⁻¹) •
      ∑ ι : Fin u → Fin n, (LinearMap.mulLeft ℝ (hPol (Φ u) ι)) ∘ₗ dwL ι ∘ₗ evL s
  have hL : L₁ = L₂ := (EuclideanSpace.basisFun (Fin s → Fin n) ℝ).toBasis.ext fun ρ => by
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, L₁, L₂,
      LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe, evL_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply]
    rw [ev_heatOp_single E Φ hint hs ρ, ev_single]
    rfl
  have := LinearMap.congr_fun hL Z
  simp only [L₁, L₂, LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
    evL_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.mulLeft_apply] at this
  rw [this]
  rfl

/-- `g^a(∂) = ∂_a`. -/
theorem dop_gw {h : ℕ} (a : Fin h → Fin n) (r : Pol n) : dop (gw a) r = dw a r := by
  induction h generalizing r with
  | zero =>
    have : gw a = C 1 := by simp [gw]
    rw [this, dop_C]
    simp
  | succ h ih =>
    have : gw a = gw (Fin.tail a) * X (a 0) := by
      unfold gw
      rw [Fin.prod_univ_succ, mul_comm]
      rfl
    rw [this, dop_mul_X, ih, dw_pderiv, dw_succ]

/-- `⟨g^a p, r⟩ = ⟨p, ∂_a r⟩`. -/
theorem fock_gw_mul {h : ℕ} (a : Fin h → Fin n) (p r : Pol n) :
    fock (gw a * p) r = fock p (dw a r) := by
  rw [fock_mul_dop, dop_gw]

/-- `∂_ι` commutes with `r(∂)`. -/
theorem dw_dop {h : ℕ} (ι : Fin h → Fin n) (f q : Pol n) : dw ι (dop f q) = dop f (dw ι q) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [dw_succ, dw_succ, ih, pderiv_dop]

/-- `𝓑_u` commutes with `r(∂)`: both are constant-coefficient differential operators. -/
theorem bOp_dop (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (u : ℕ) (f q : Pol n)
    (c : CodIdx n μ u) : bOp E Φ u (dop f q) c = dop f (bOp E Φ u q c) := by
  simp only [bOp, dw_dop, map_smul, map_sum]

theorem lam_nonneg (E u : ℕ) : 0 ≤ lam E u := by
  unfold lam lL rR
  positivity

/-- `c_u² = λ_u/u!`. -/
theorem cB_mul_self (E u : ℕ) : cB E u * cB E u = lam E u * ((u.factorial : ℝ))⁻¹ := by
  rw [cB, Real.mul_self_sqrt (div_nonneg (lam_nonneg E u) (by positivity)), div_eq_mul_inv]

/-- **The slot identity in Fock form**: `⟨ev(A_s Z), r⟩ = ∑_u ⟨𝓑_u ev(Z), 𝓑_u r⟩`. -/
theorem fock_ev_heatOp (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (hint : Intertwines E Φ)
    {s : ℕ} (hs : s ≤ 2 * dD E) (Z : VT n s) (r : Pol n) :
    fock (ev (heatOp E Φ s Z)) r =
      ∑ u ∈ Icc 1 (2 * dD E), ∑ c, fock (bOp E Φ u (ev Z) c) (bOp E Φ u r c) := by
  rw [ev_heatOp E Φ hint hs Z, fock_sum_left]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [fock_smul_left, fock_sum_left, ← cB_mul_self]
  simp only [hPol, Finset.sum_mul, smul_mul_assoc, fock_sum_left, fock_smul_left, fock_gw_mul,
    bOp, fock_smul_right, fock_sum_right, gram]
  simp only [Finset.mul_sum]
  conv_rhs =>
    rw [Finset.sum_comm]
    enter [2, x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ι _ =>
    Finset.sum_congr rfl fun c _ => by ring

end Slot

end CommunicationComplexity.SubpolyRank.Heat.Square
