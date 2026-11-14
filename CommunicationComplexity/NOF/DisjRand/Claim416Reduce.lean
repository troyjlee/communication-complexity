import CommunicationComplexity.NOF.DisjRand.GammaMono

/-!
# [She13] Claim 4.16, part 1: good vertices, `Z'` and the reduction to configurations

Stage 9b of `NOF_DISJ_RAND_PLAN.md` (§2.2 item 4, §4 Stage 9). Source: [She13] A. Sherstov,
*Communication lower bounds using directional derivatives*, STOC 2013 (ECCC TR13-005), proof of
Claim 4.16, pp. 50–51 ((4.37), (4.38) and the convexity step).

## Good vertices and their count ((4.37))

Fix `ι : {(t, z)} → {0, 1, 2}` ([She13]'s good, neutral, bad). `C416.IsY ι a` says that `a` is
good and has no bad neighbour in the same `Z_t`; `C416.Yt ι t` is [She13]'s `Y_t`. A vertex of
`{0,1}^d` has at most `d` hypercube neighbours (`C416.card_filter_hAdj_le`: a neighbour is
determined by the coordinate where it differs), so the good vertices outside `Y_t` number at
most `d j_t`, and `C416.card_sub_le_card_Yt` is (4.37):
`|Y_t| ≥ |Z_t| − i_t − (d + 1) j_t` (truncated subtraction, i.e. `max{0, ·}`).

Hypercube neighbours have opposite parity (`C416.parity_ne_of_hAdj`), which is why neighbouring
`ν`'s alternate between `ν⁰` and `ν¹` in Step III.

## `Z'_t = Y_t × {0, 1}`

`C416.Zp ι t = {w ∈ {0,1}^{d+1} | tail w ∈ Y_t}` (the new bit is coordinate `0`, `Fin.cons`), with
`|Z'_t| = 2 |Y_t|` (`C416.card_Zp`). `C416.wc a c` is the vertex `zc` of `Z'_t` for `a = (t, z)`
in `Y`, and `C416.yEquiv` is the bijection `AIdx Z' ≃ Y × Bool`. Adjacency in `Z'`: `zc ~ z'c`
iff `z ~ z'` (`C416.hAdj_cons_same`), and `z0 ~ z1` (`C416.hAdj_cons_flip`).

`C416.prod_sum_bits` reindexes the bits: a product over `a ∈ Y` of sums over two bits
`(b₁, b₂)` is a sum over the bits `b' : AIdx Z' → Bool`, with `b₁ = b'(z, !parity z)` and
`b₂ = b'(z, parity z)` ([She13] p. 54: `(M_1, M_2) = (M_{z1}, M_{z0})` for even `|z|`, and
`(M_{z0}, M_{z1})` for odd `|z|`).

## The reduction to configurations (convexity, [She13] (4.38))

`P1.phiInner χ λ` is linear in each `λ_a`. `C416.phiInner_expand` expands it when every `λ_a` is
a signed combination `Σ_r c_a(r) κ_a(r)`, and `C416.abs_phiInner_le` concludes
`|⟨Φ, ⊗ λ_a⟩| ≤ (∏_a s_a) · B` from `Σ_r |c_a(r)| ≤ s_a` and a bound `B` on every
`|⟨Φ, ⊗ κ_a(ρ_a)⟩|` with all `c_a(ρ_a) ≠ 0` (the choices with a zero coefficient do not
contribute; this is how [She13]'s `γ` also maximizes over the choice of the `ν`'s, outline §9
item 8).

Helpers live in `CommunicationComplexity.NOF.DisjRand.C416`.
-/

namespace CommunicationComplexity.NOF.DisjRand.C416

open Finset P1

variable {d n : ℕ}

/-! ### Hypercube adjacency -/

theorem hAdj_symm {z z' : Fin d → Bool} (h : HAdj z z') : HAdj z' z := by
  unfold HAdj at *
  simpa only [ne_comm] using h

/-- A vertex of `{0,1}^d` has at most `d` neighbours in any `S`: a neighbour is determined by the
set of coordinates where it differs, a singleton. -/
theorem card_filter_hAdj_le (z : Fin d → Bool) (S : Finset (Fin d → Bool)) :
    (S.filter fun z' => HAdj z z').card ≤ d := by
  have h := card_le_card_of_injOn (s := S.filter fun z' => HAdj z z')
    (t := powersetCard 1 (univ : Finset (Fin d)))
    (fun z' => univ.filter fun i => z i ≠ z' i) (fun z' hz' => by
      rw [mem_coe, mem_filter] at hz'
      rw [mem_coe, mem_powersetCard]
      exact ⟨subset_univ _, hz'.2⟩) (fun z₁ _ z₂ _ h12 => by
      funext i
      have hi := congrArg (fun s : Finset (Fin d) => i ∈ s) h12
      simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at hi
      cases hz : z i <;> cases h1 : z₁ i <;> cases h2 : z₂ i <;> simp_all)
  simpa [card_powersetCard] using h

/-- **Hypercube neighbours have opposite parity.** -/
theorem parity_ne_of_hAdj {z z' : Fin d → Bool} (h : HAdj z z') : parity z ≠ parity z' := by
  have key : (univ.filter fun i => z i = true).card + (univ.filter fun i => z' i = true).card =
      (univ.filter fun i => z i ≠ z' i).card +
        2 * (univ.filter fun i => z i = true ∧ z' i = true).card := by
    simp only [card_filter, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    cases z i <;> cases z' i <;> simp
  rw [show (univ.filter fun i => z i ≠ z' i).card = 1 from h] at key
  unfold parity
  intro heq
  by_cases h1 : (univ.filter fun i => z i = true).card % 2 = 1 <;>
    by_cases h2 : (univ.filter fun i => z' i = true).card % 2 = 1
  all_goals simp only [h1, h2, decide_true, decide_false] at heq
  all_goals first | omega | exact Bool.noConfusion heq

/-- Adjacency of `Fin.cons c z` and `Fin.cons c' z'`. -/
theorem card_filter_cons_ne (c c' : Bool) (z z' : Fin d → Bool) :
    (univ.filter fun i => (Fin.cons c z : Fin (d + 1) → Bool) i ≠
      (Fin.cons c' z' : Fin (d + 1) → Bool) i).card =
      (if c ≠ c' then 1 else 0) + (univ.filter fun i => z i ≠ z' i).card := by
  simp only [card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- `zc ~ z'c` in `{0,1}^{d+1}` iff `z ~ z'`. -/
theorem hAdj_cons_same (c : Bool) {z z' : Fin d → Bool} :
    HAdj (Fin.cons c z : Fin (d + 1) → Bool) (Fin.cons c z') ↔ HAdj z z' := by
  unfold HAdj
  rw [card_filter_cons_ne]
  simp

/-- `z0 ~ z1` in `{0,1}^{d+1}`. -/
theorem hAdj_cons_flip (z : Fin d → Bool) (c : Bool) :
    HAdj (Fin.cons c z : Fin (d + 1) → Bool) (Fin.cons (!c) z) := by
  unfold HAdj
  rw [card_filter_cons_ne]
  cases c <;> simp

/-! ### Good vertices -/

variable {Z : Fin n → Finset (Fin d → Bool)}

theorem aIdx_ext {a b : AIdx Z} (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) : a = b := by
  obtain ⟨t, z, hz⟩ := a
  obtain ⟨t', z', hz'⟩ := b
  simp only at h1 h2
  subst h1 h2
  rfl

/-- `a = (t, z)` is in [She13]'s `Y_t`: good (`ι a = 0`) with no bad neighbour (`ι = 2`) in
`Z_t`. -/
def IsY (ι : AIdx Z → Fin 3) (a : AIdx Z) : Prop :=
  ι a = 0 ∧ ∀ b : AIdx Z, b.1 = a.1 → HAdj a.2.1 b.2.1 → ι b ≠ 2

theorem IsY_def (ι : AIdx Z → Fin 3) (a : AIdx Z) :
    IsY ι a = (ι a = 0 ∧ ∀ b : AIdx Z, b.1 = a.1 → HAdj a.2.1 b.2.1 → ι b ≠ 2) :=
  rfl

instance (ι : AIdx Z → Fin 3) : DecidablePred (IsY ι) := fun _ => by
  unfold IsY; infer_instance

/-- **[She13]'s `Y_t`**: the good vertices of `Z_t` with no bad neighbour. -/
def Yt (ι : AIdx Z → Fin 3) (t : Fin n) : Finset (Fin d → Bool) :=
  (Z t).filter fun z => ∀ h : z ∈ Z t, IsY ι ⟨t, z, h⟩

theorem Yt_def (ι : AIdx Z → Fin 3) (t : Fin n) :
    Yt ι t = (Z t).filter fun z => ∀ h : z ∈ Z t, IsY ι ⟨t, z, h⟩ :=
  rfl

theorem mem_Yt {ι : AIdx Z → Fin 3} {t : Fin n} {z : Fin d → Bool} :
    z ∈ Yt ι t ↔ ∃ h : z ∈ Z t, IsY ι ⟨t, z, h⟩ := by
  simp only [Yt, mem_filter]
  exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

theorem Yt_subset (ι : AIdx Z → Fin 3) (t : Fin n) : Yt ι t ⊆ Z t :=
  filter_subset _ _

/-- The vertices of `AIdx Z` over `t` with a property `p`, counted in `Z t`. -/
theorem card_filter_fst_eq (t : Fin n) (p : AIdx Z → Prop) [DecidablePred p] :
    (univ.filter fun a : AIdx Z => a.1 = t ∧ p a).card =
      ((Z t).filter fun z => ∀ h : z ∈ Z t, p ⟨t, z, h⟩).card := by
  refine card_bij' (fun a _ => a.2.1) (fun z hz => ⟨t, z, (mem_filter.mp hz).1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨t', z, hz⟩ ha
    simp only [mem_filter, mem_univ, true_and] at ha
    obtain ⟨rfl, hp⟩ := ha
    exact mem_filter.mpr ⟨hz, fun _ => hp⟩
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, rfl, (mem_filter.mp hz).2 (mem_filter.mp hz).1⟩
  · rintro ⟨t', z, hz⟩ ha
    simp only [mem_filter, mem_univ, true_and] at ha
    obtain ⟨rfl, -⟩ := ha
    rfl
  · intro z hz
    rfl

theorem card_fiber (t : Fin n) :
    (univ.filter fun a : AIdx Z => a.1 = t).card = (Z t).card := by
  have h := card_filter_fst_eq (Z := Z) t (fun _ => True)
  simp only [and_true] at h
  rw [h]
  simp

/-- The neighbours in `Z_t` of a vertex: at most `d`. -/
theorem card_nbrs_le (t : Fin n) (z : Fin d → Bool) :
    (univ.filter fun a : AIdx Z => a.1 = t ∧ HAdj z a.2.1).card ≤ d := by
  rw [card_filter_fst_eq]
  exact (card_le_card fun z' hz' => by
    simp only [mem_filter] at hz' ⊢
    exact ⟨hz'.1, hz'.2 hz'.1⟩).trans (card_filter_hAdj_le z (Z t))

/-- **[She13] (4.37)**: `|Y_t| ≥ |Z_t| − i_t − (d + 1) j_t`, with truncated subtraction
(`max{0, ·}`, intended). The good vertices outside `Y_t` are neighbours of the `j_t` bad ones,
and each vertex has at most `d` neighbours. -/
theorem card_sub_le_card_Yt (ι : AIdx Z → Fin 3) (t : Fin n) :
    (Z t).card - (univ.filter fun a : AIdx Z => a.1 = t ∧ ι a = 1).card -
      (d + 1) * (univ.filter fun a : AIdx Z => a.1 = t ∧ ι a = 2).card ≤ (Yt ι t).card := by
  set G := univ.filter fun a : AIdx Z => a.1 = t ∧ ι a = 0
  set I := univ.filter fun a : AIdx Z => a.1 = t ∧ ι a = 1
  set J := univ.filter fun a : AIdx Z => a.1 = t ∧ ι a = 2
  set Yf := univ.filter fun a : AIdx Z => a.1 = t ∧ IsY ι a
  set N := J.biUnion fun b => univ.filter fun a : AIdx Z => a.1 = t ∧ HAdj b.2.1 a.2.1
  have hY : Yf.card = (Yt ι t).card := card_filter_fst_eq t (IsY ι)
  have hZ : (Z t).card = G.card + I.card + J.card := by
    rw [← card_fiber t]
    simp only [G, I, J, card_filter]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a.1 = t
    · have : ι a = 0 ∨ ι a = 1 ∨ ι a = 2 := by
        rcases ι a with ⟨v, hv⟩
        simp only [Fin.ext_iff]
        omega
      rcases this with h | h | h <;> simp [ha, h]
    · simp [ha]
  have hGN : G ⊆ Yf ∪ N := by
    intro a ha
    simp only [G, mem_filter, mem_univ, true_and] at ha
    rw [mem_union]
    by_cases hy : IsY ι a
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, ha.1, hy⟩)
    · right
      have : ∃ b : AIdx Z, b.1 = a.1 ∧ HAdj a.2.1 b.2.1 ∧ ι b = 2 := by
        by_contra hc
        push Not at hc
        exact hy ⟨ha.2, fun b h1 h2 => hc b h1 h2⟩
      obtain ⟨b, h1, h2, h3⟩ := this
      exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, h1.trans ha.1, h3⟩,
        mem_filter.mpr ⟨mem_univ _, ha.1, hAdj_symm h2⟩⟩
  have hN : N.card ≤ d * J.card := by
    refine card_biUnion_le.trans ((sum_le_sum fun b _ => card_nbrs_le t b.2.1).trans ?_)
    rw [sum_const, smul_eq_mul, mul_comm]
  have hG : G.card ≤ Yf.card + N.card := (card_le_card hGN).trans (card_union_le _ _)
  have hm : (d + 1) * J.card = d * J.card + J.card := by ring
  omega

/-! ### `Z'_t = Y_t × {0, 1}` -/

/-- **`Z'_t = Y_t × {0, 1} ⊆ {0,1}^{d+1}`**: the new bit is coordinate `0` (`Fin.cons`). -/
def Zp (ι : AIdx Z → Fin 3) (t : Fin n) : Finset (Fin (d + 1) → Bool) :=
  univ.filter fun v : Fin (d + 1) → Bool => (Fin.tail v : Fin d → Bool) ∈ Yt ι t

theorem Zp_def (ι : AIdx Z → Fin 3) (t : Fin n) :
    Zp ι t = univ.filter fun v : Fin (d + 1) → Bool => (Fin.tail v : Fin d → Bool) ∈ Yt ι t :=
  rfl

theorem mem_Zp {ι : AIdx Z → Fin 3} {t : Fin n} {v : Fin (d + 1) → Bool} :
    v ∈ Zp ι t ↔ (Fin.tail v : Fin d → Bool) ∈ Yt ι t := by
  simp [Zp]

/-- `|Z'_t| = 2 |Y_t|`. -/
theorem card_Zp (ι : AIdx Z → Fin 3) (t : Fin n) : (Zp ι t).card = 2 * (Yt ι t).card := by
  have h : Zp ι t = ((univ : Finset Bool) ×ˢ Yt ι t).image
      (fun p => (Fin.cons p.1 p.2 : Fin (d + 1) → Bool)) := by
    ext v
    simp only [mem_Zp, mem_image, mem_product, mem_univ, true_and, Prod.exists]
    constructor
    · intro hv
      exact ⟨v 0, Fin.tail v, hv, Fin.cons_self_tail v⟩
    · rintro ⟨c, z, hz, rfl⟩
      rwa [Fin.tail_cons]
  rw [h, card_image_of_injective _ (fun p q hpq => by
    obtain ⟨h1, h2⟩ := Fin.cons_inj.mp hpq
    exact Prod.ext h1 h2), card_product, card_univ, Fintype.card_bool]

theorem card_Zp_le (ι : AIdx Z → Fin 3) (t : Fin n) : (Zp ι t).card ≤ 2 ^ (d + 1) := by
  rw [card_Zp, pow_succ, mul_comm]
  exact Nat.mul_le_mul_right 2 ((card_le_card (Yt_subset ι t)).trans
    ((card_le_univ _).trans (by simp)))

/-- The vertices of `Y`, as a subtype of `AIdx Z`. -/
abbrev YSub (ι : AIdx Z → Fin 3) := {a : AIdx Z // IsY ι a}

/-- The vertex `zc` of `Z'_t`, for `a = (t, z)` in `Y`. -/
def zc {ι : AIdx Z → Fin 3} (a : YSub ι) (c : Bool) : {v // v ∈ Zp ι a.1.1} :=
  ⟨Fin.cons c a.1.2.1, mem_Zp.mpr (by rw [Fin.tail_cons]; exact mem_Yt.mpr ⟨a.1.2.2, a.2⟩)⟩

theorem zc_val {ι : AIdx Z → Fin 3} (a : YSub ι) (c : Bool) :
    (zc a c).1 = (Fin.cons c a.1.2.1 : Fin (d + 1) → Bool) :=
  rfl

/-- The vertex `(t, zc)` of `AIdx Z'`: the index of `M_{zc}` ([She13] p. 54). -/
def wc {ι : AIdx Z → Fin 3} (a : YSub ι) (c : Bool) : AIdx (Zp ι) := ⟨a.1.1, zc a c⟩

theorem wc_def {ι : AIdx Z → Fin 3} (a : YSub ι) (c : Bool) : wc a c = ⟨a.1.1, zc a c⟩ :=
  rfl

theorem wc_injective {ι : AIdx Z → Fin 3} {a a' : YSub ι} {c c' : Bool}
    (h : wc a c = wc a' c') : a = a' ∧ c = c' := by
  have h1 : a.1.1 = a'.1.1 := congrArg (fun w : AIdx (Zp ι) => w.1) h
  have h2 : (Fin.cons c a.1.2.1 : Fin (d + 1) → Bool) = Fin.cons c' a'.1.2.1 := by
    have := congrArg (fun w : AIdx (Zp ι) => w.2.1) h
    exact this
  obtain ⟨hc, hz⟩ := Fin.cons_inj.mp h2
  exact ⟨Subtype.ext (aIdx_ext h1 hz), hc⟩

/-- **`AIdx Z' ≃ Y × {0, 1}`.** -/
def yEquiv (ι : AIdx Z → Fin 3) : AIdx (Zp ι) ≃ YSub ι × Bool where
  toFun w := (⟨⟨w.1, Fin.tail w.2.1, (mem_Yt.mp (mem_Zp.mp w.2.2)).fst⟩,
    (mem_Yt.mp (mem_Zp.mp w.2.2)).snd⟩, w.2.1 0)
  invFun p := wc p.1 p.2
  left_inv w := by
    obtain ⟨t, v, hv⟩ := w
    simp only [wc, zc]
    congr
    exact Fin.cons_self_tail v
  right_inv p := by
    obtain ⟨⟨⟨t, z, hz⟩, hY⟩, c⟩ := p
    simp only [wc, zc, Fin.tail_cons, Fin.cons_zero]

theorem yEquiv_symm_apply (ι : AIdx Z → Fin 3) (p : YSub ι × Bool) :
    (yEquiv ι).symm p = wc p.1 p.2 :=
  rfl

/-- **Reindexing the bits** ([She13] p. 54): a product over `a ∈ Y` of sums over two bits is a
sum over the bits `b'` of `Z'`, with `(b₁, b₂) = (b'(z, !PARITY(z)), b'(z, PARITY(z)))`. -/
theorem prod_sum_bits (ι : AIdx Z → Fin 3) (F : YSub ι → Bool → Bool → ℝ) :
    ∏ a : YSub ι, ∑ b₁ : Bool, ∑ b₂ : Bool, F a b₁ b₂ =
      ∑ b' : AIdx (Zp ι) → Bool, ∏ a : YSub ι,
        F a (b' (wc a (!parity a.1.2.1))) (b' (wc a (parity a.1.2.1))) := by
  have h1 : ∀ a : YSub ι, ∑ b₁ : Bool, ∑ b₂ : Bool, F a b₁ b₂ =
      ∑ q : Bool → Bool, F a (q (!parity a.1.2.1)) (q (parity a.1.2.1)) := by
    intro a
    rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.boolArrowEquivProd, Equiv.coe_fn_symm_mk]
    cases parity a.1.2.1
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      exact Finset.sum_comm
    · simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
  rw [Finset.prod_congr rfl fun a _ => h1 a, Fintype.prod_sum]
  let e : (YSub ι → Bool → Bool) ≃ (AIdx (Zp ι) → Bool) :=
    { toFun := fun q w => q (yEquiv ι w).1 (yEquiv ι w).2
      invFun := fun b' a c => b' (wc a c)
      left_inv := fun q => by
        funext a c
        exact congrArg (fun p : YSub ι × Bool => q p.1 p.2) ((yEquiv ι).apply_symm_apply (a, c))
      right_inv := fun b' => by
        funext w
        exact congrArg b' ((yEquiv ι).symm_apply_apply w) }
  exact Fintype.sum_equiv e _ _ fun q => rfl

/-- `∏_{a ∈ Y} f(b'(z, !PARITY z)) f(b'(z, PARITY z)) = ∏_{w ∈ Z'} f(b' w)`. -/
theorem prod_pair_eq_prod (ι : AIdx Z → Fin 3) (f : AIdx (Zp ι) → ℝ) :
    ∏ a : YSub ι, f (wc a (!parity a.1.2.1)) * f (wc a (parity a.1.2.1)) = ∏ w, f w := by
  have h1 : ∀ a : YSub ι, f (wc a (!parity a.1.2.1)) * f (wc a (parity a.1.2.1)) =
      ∏ c : Bool, f (wc a c) := by
    intro a
    rw [Fintype.prod_bool]
    cases parity a.1.2.1
    · rfl
    · exact mul_comm _ _
  rw [Finset.prod_congr rfl fun a _ => h1 a, ← Fintype.prod_prod_type']
  exact Fintype.prod_equiv (yEquiv ι).symm _ _ fun p => rfl

/-! ### The multilinear expansion of `⟨Φ, ⊗ λ_a⟩` -/

variable {k m : ℕ}

/-- `⟨Φ, ⊗_a λ_a⟩` is multilinear: if `λ_a = Σ_r c_a(r) κ_a(r)`, it expands over the choices
`ρ_a`. -/
theorem phiInner_expand (Z : Fin n → Finset (Fin d → Bool))
    (χ : Set (LInp (k + 1) (encWidth k m Z))) {R : AIdx Z → Type*} [∀ a, Fintype (R a)]
    (c : ∀ a, R a → ℝ) (κ : ∀ a, R a → LamSpace k m → ℝ) (lams : AIdx Z → LamSpace k m → ℝ)
    (hl : ∀ a x, lams a x = ∑ r, c a r * κ a r x) :
    phiInner k m d Z χ lams =
      ∑ ρ : (∀ a, R a), (∏ a, c a (ρ a)) * phiInner k m d Z χ (fun a => κ a (ρ a)) := by
  unfold phiInner
  have h1 : ∀ x : AIdx Z → LamSpace k m, ∏ a, lams a (x a) =
      ∑ ρ : (∀ a, R a), (∏ a, c a (ρ a)) * ∏ a, κ a (ρ a) (x a) := by
    intro x
    simp only [hl, Fintype.prod_sum, ← Finset.prod_mul_distrib]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- **The convexity step** ([She13] (4.38)): if `λ_a = Σ_r c_a(r) κ_a(r)` with
`Σ_r |c_a(r)| ≤ s_a`, and `|⟨Φ, ⊗ κ_a(ρ_a)⟩| ≤ B` whenever every `c_a(ρ_a) ≠ 0`, then
`|⟨Φ, ⊗ λ_a⟩| ≤ (∏_a s_a) B`. -/
theorem abs_phiInner_le (Z : Fin n → Finset (Fin d → Bool))
    (χ : Set (LInp (k + 1) (encWidth k m Z))) {R : AIdx Z → Type*} [∀ a, Fintype (R a)]
    (c : ∀ a, R a → ℝ) (κ : ∀ a, R a → LamSpace k m → ℝ) (lams : AIdx Z → LamSpace k m → ℝ)
    (hl : ∀ a x, lams a x = ∑ r, c a r * κ a r x) (s : AIdx Z → ℝ)
    (hs : ∀ a, ∑ r, |c a r| ≤ s a) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ ρ : (∀ a, R a), (∀ a, c a (ρ a) ≠ 0) →
      |phiInner k m d Z χ (fun a => κ a (ρ a))| ≤ B) :
    |phiInner k m d Z χ lams| ≤ (∏ a, s a) * B := by
  rw [phiInner_expand Z χ c κ lams hl]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ ρ : (∀ a, R a), |(∏ a, c a (ρ a)) * phiInner k m d Z χ (fun a => κ a (ρ a))| ≤
      (∏ a, |c a (ρ a)|) * B := by
    intro ρ
    rw [abs_mul, Finset.abs_prod]
    by_cases h : ∀ a, c a (ρ a) ≠ 0
    · exact mul_le_mul_of_nonneg_left (hB ρ h) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    · push Not at h
      obtain ⟨a, ha⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (by rw [ha, abs_zero]), zero_mul, zero_mul]
  calc ∑ ρ : (∀ a, R a), |(∏ a, c a (ρ a)) * phiInner k m d Z χ (fun a => κ a (ρ a))|
      ≤ ∑ ρ : (∀ a, R a), (∏ a, |c a (ρ a)|) * B := Finset.sum_le_sum fun ρ _ => h1 ρ
    _ = (∏ a, ∑ r, |c a r|) * B := by rw [Fintype.prod_sum, Finset.sum_mul]
    _ ≤ (∏ a, s a) * B := mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
      (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) fun a _ => hs a) hB0

end CommunicationComplexity.NOF.DisjRand.C416
