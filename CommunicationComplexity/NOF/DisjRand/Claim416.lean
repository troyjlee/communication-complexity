import CommunicationComplexity.NOF.DisjRand.Claim416Table

/-!
# [She13] Claim 4.16

Stage 9b of `NOF_DISJ_RAND_PLAN.md` (§2.2 item 4, §4 Stage 9). Source: [She13] A. Sherstov,
*Communication lower bounds using directional derivatives*, STOC 2013 (ECCC TR13-005), Claim 4.16
and its proof, pp. 50–56; Definition 4.13 and Proposition 4.14 (pp. 44–45).

## Route

1. **Configurations** (`C416.cfgFac`): at the vertices of `Y` (good, no bad neighbour,
   `NOF/DisjRand/Claim416Reduce.lean`) a distribution `ν^{PARITY(z)}_{k,P_a} ∈ 𝒢` with
   `P_1, P_2, P_4` free of all-ones columns; elsewhere the point mass at a fixed pair, good unless
   the vertex is bad.
2. **Histogram form** (`C416.phiInner_cfg`): `⟨Φ, ⊗ κ_a⟩` of a configuration is
   `Σ_{b'} ∏_w (DISJ(b'_w)/2) · σ₀ · Σ_y 1_χ(y) Pr[σ · enc = y | b']`, where `b'` are bits on
   `Z' = Y × {0,1}` (`C416.prod_sum_bits`), the encoded list has the histograms `C416.cfgH`, and
   `σ₀ = ±1` collects the DISJ signs of the fixed pairs (`C416.sgn0`). The DISJ signs at the
   vertices of `Y` are the bits by the DISJ identity (`NOF/DisjRand/Claim416Table.lean`).
3. **Step I** (`C416.sum_indicator_stepI`, `NOF/DisjRand/Claim416Split.lean`): split every entry
   by its bottom two rows. The block sizes are independent of `b'` (they are source widths plus
   fixed sizes by the block lemma `C416.exists_blockSrc`, `NOF/DisjRand/Claim416Table.lean`), so
   one layout `ψ` (chosen in the proof of `C416.abs_phiInner_cfg_le`) works for all `b'`, and the
   outer permutation `υ` comes out of the sum over `b'`; for each `υ` the relevant set of block
   lists is a `(k−1)`-dimensional cylinder intersection (`C416.isCylIntersection_asm`).
4. **Step III** (`C416.listArrW_src_eq`, Proposition 4.14): the block list is the push-forward of
   the encoding over `Z'` (independent uniform arrangements of `P1.encHist (k − 1) m' Z' b'`) under
   the random row-wise maps `y ↦ τ · C416.simMap0 … y` (`C416.isRowwise_simMap`): copy the source
   entry, bar it if needed, append a fixed matrix with the fixed histogram, permute.
   `Sim.abs_sum_indicator_le_of_pushforward_rowwise` then bounds every cylinder-intersection sum
   by `Γ(k − 1, m', d + 1, 2|Y_t|)` (`P1.abs_corr_le_Gamma`, `|Z'_t| = 2 |Y_t|`).
5. **Configuration bound** (`C416.abs_phiInner_cfg_le`), and **[She13] Claim 4.16** (`claim416`):
   convexity (`C416.abs_phiInner_le`) over the decompositions of the `λ_a`, the count (4.37)
   (`C416.card_sub_le_card_Yt`) and the hypothesis on `M`.

Helpers live in `CommunicationComplexity.NOF.DisjRand.C416`.
-/

namespace CommunicationComplexity.NOF.DisjRand.C416

open Finset P1

variable {k m d n : ℕ} {Z : Fin n → Finset (Fin d → Bool)} {ι : AIdx Z → Fin 3}

/-! ### Configurations and their histogram form -/

/-- **The factor of a configuration** at `a`: `ν^{PARITY(z)}_{k,P_a}` on `Y`, the point mass at
`x₀ a` elsewhere. -/
noncomputable def cfgFac (k m : ℕ) (ι : AIdx Z → Fin 3) (P : AIdx Z → Fin 8 → Col (k - 1) → ℕ)
    (x₀ : AIdx Z → LamSpace k m) (a : AIdx Z) (X : LamSpace k m) : ℝ :=
  if IsY ι a then nuP (parity a.2.1) k m (P a) X else if X = x₀ a then 1 else 0

theorem cfgFac_def (k m : ℕ) (ι : AIdx Z → Fin 3) (P : AIdx Z → Fin 8 → Col (k - 1) → ℕ)
    (x₀ : AIdx Z → LamSpace k m) (a : AIdx Z) (X : LamSpace k m) :
    cfgFac k m ι P x₀ a X =
      if IsY ι a then nuP (parity a.2.1) k m (P a) X else if X = x₀ a then 1 else 0 :=
  rfl

/-- The fixed DISJ signs of the fixed pairs: `σ₀ = ±1`. -/
noncomputable def sgn0 (ι : AIdx Z → Fin 3) (x₀ : AIdx Z → LamSpace k m) : ℝ :=
  ∏ a : {a : AIdx Z // ¬IsY ι a}, disjSign (view₁ (x₀ a.1).1) * disjSign (view₂ (x₀ a.1).1)

theorem sgn0_def (ι : AIdx Z → Fin 3) (x₀ : AIdx Z → LamSpace k m) :
    sgn0 ι x₀ =
      ∏ a : {a : AIdx Z // ¬IsY ι a}, disjSign (view₁ (x₀ a.1).1) * disjSign (view₂ (x₀ a.1).1) :=
  rfl

theorem abs_sgn0 (ι : AIdx Z → Fin 3) (x₀ : AIdx Z → LamSpace k m) : |sgn0 ι x₀| = 1 := by
  rw [sgn0, Finset.abs_prod]
  exact Finset.prod_eq_one fun a _ => by rw [abs_mul, abs_disjSign, abs_disjSign, mul_one]

/-- The weight of the pair at `a ∈ Y` given the bits: `Pr[ν = X | M_1, M_2] / 4`. -/
noncomputable def tW (k m : ℕ) (P : Fin 8 → Col (k - 1) → ℕ) (par b₁ b₂ : Bool)
    (X : LamSpace k m) : ℝ :=
  arrW (nuHistA k P b₁ b₂) X.1 * arrW (nuHistB par k P b₁ b₂) X.2 / 4

theorem tW_def (k m : ℕ) (P : Fin 8 → Col (k - 1) → ℕ) (par b₁ b₂ : Bool) (X : LamSpace k m) :
    tW k m P par b₁ b₂ X = arrW (nuHistA k P b₁ b₂) X.1 * arrW (nuHistB par k P b₁ b₂) X.2 / 4 :=
  rfl

/-- The weight of the configuration at `a` given the bits `b'` of `Z'`. -/
noncomputable def gW (k m : ℕ) (ι : AIdx Z → Fin 3) (P : AIdx Z → Fin 8 → Col (k - 1) → ℕ)
    (x₀ : AIdx Z → LamSpace k m) (b' : AIdx (Zp ι) → Bool) (a : AIdx Z) (X : LamSpace k m) : ℝ :=
  if h : IsY ι a then
    tW k m (P a) (parity a.2.1) (b' (wc ⟨a, h⟩ (!parity a.2.1))) (b' (wc ⟨a, h⟩ (parity a.2.1))) X
  else if X = x₀ a then 1 else 0

theorem gW_def (k m : ℕ) (ι : AIdx Z → Fin 3) (P : AIdx Z → Fin 8 → Col (k - 1) → ℕ)
    (x₀ : AIdx Z → LamSpace k m) (b' : AIdx (Zp ι) → Bool) (a : AIdx Z) (X : LamSpace k m) :
    gW k m ι P x₀ b' a X = if h : IsY ι a then
      tW k m (P a) (parity a.2.1) (b' (wc ⟨a, h⟩ (!parity a.2.1))) (b' (wc ⟨a, h⟩ (parity a.2.1))) X
    else if X = x₀ a then 1 else 0 :=
  rfl

/-- Expanding the `ν`'s of a configuration over the bits `b'` of `Z'`. -/
theorem prod_cfgFac (P : AIdx Z → Fin 8 → Col (k - 1) → ℕ) (x₀ : AIdx Z → LamSpace k m)
    (x : AIdx Z → LamSpace k m) :
    ∏ a, cfgFac k m ι P x₀ a (x a) = ∑ b' : AIdx (Zp ι) → Bool, ∏ a, gW k m ι P x₀ b' a (x a) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (IsY ι)]
  have hY : ∏ a : YSub ι, cfgFac k m ι P x₀ a.1 (x a.1) =
      ∏ a : YSub ι, ∑ b₁ : Bool, ∑ b₂ : Bool, tW k m (P a.1) (parity a.1.2.1) b₁ b₂ (x a.1) :=
    Finset.prod_congr rfl fun a _ => by rw [cfgFac, ite_eq_left a.2]; rfl
  rw [hY, prod_sum_bits, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype (IsY ι)]
  congr 1
  · exact Finset.prod_congr rfl fun a _ => by rw [gW, dite_eq_left a.2]
  · exact Finset.prod_congr rfl fun a _ => by rw [gW, dite_eq_right a.2, cfgFac, ite_eq_right a.2]

theorem hist_eq_of_arrW_ne_zero {r w : ℕ} {h : Col r → ℕ} {y : Fin r → Fin w → Bool}
    (hy : arrW h y ≠ 0) : hist y = h := by
  by_contra hne
  exact hy (arrW_eq_zero hne)

/-- **The histogram form of a configuration** ([She13] (4.43)–(4.44) before Step I). -/
theorem phiInner_cfg (hk : 1 ≤ k) {α : ℝ} (χ : Set (LInp (k + 1) (encWidth k m Z)))
    (P : AIdx Z → Fin 8 → Col (k - 1) → ℕ) (x₀ : AIdx Z → LamSpace k m)
    (hP : ∀ a, IsY ι a → InG (parity a.2.1) k m α (P a) ∧ P a 0 (allOnes (k - 1)) = 0 ∧
      P a 1 (allOnes (k - 1)) = 0 ∧ P a 3 (allOnes (k - 1)) = 0) :
    phiInner k m d Z χ (cfgFac k m ι P x₀) =
      ∑ b' : AIdx (Zp ι) → Bool, (∏ w, bitSign (b' w) / 2) * sgn0 ι x₀ *
        ∑ y, χ.indicator (listArrW (cfgH k ι P x₀ b')) y := by
  unfold phiInner
  simp only [prod_cfgFac, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  set S := ∑ y, χ.indicator (listArrW (cfgH k ι P x₀ b')) y
  -- the signs at the vertices
  set sg : AIdx Z → ℝ := fun a => if h : IsY ι a then
    bitSign (b' (wc ⟨a, h⟩ (!parity a.2.1))) * bitSign (b' (wc ⟨a, h⟩ (parity a.2.1)))
    else disjSign (view₁ (x₀ a).1) * disjSign (view₂ (x₀ a).1) with hsg
  have hphi : ∀ x : AIdx Z → LamSpace k m, phi k m d Z χ x * ∏ a, gW k m ι P x₀ b' a (x a) =
      (∏ a, sg a) * S * ∏ a, gW k m ι P x₀ b' a (x a) := by
    intro x
    by_cases hx : ∀ a, gW k m ι P x₀ b' a (x a) ≠ 0
    · have hA : ∀ a, hist (x a).1 = cfgA k ι P x₀ b' a ∧ hist (x a).2 = cfgB k ι P x₀ b' a ∧
          disjSign (view₁ (x a).1) * disjSign (view₂ (x a).1) = sg a := by
        intro a
        have ha := hx a
        by_cases h : IsY ι a
        · rw [gW, dite_eq_left h, tW] at ha
          have h1 := hist_eq_of_arrW_ne_zero (left_ne_zero_of_mul (div_ne_zero_iff.mp ha).1)
          have h2 := hist_eq_of_arrW_ne_zero (right_ne_zero_of_mul (div_ne_zero_iff.mp ha).1)
          obtain ⟨-, hp0, hp1, hp3⟩ := hP a h
          refine ⟨by rw [cfgA, dite_eq_left h]; exact h1, by rw [cfgB, dite_eq_left h]; exact h2,
            ?_⟩
          rw [hsg]
          dsimp only
          rw [dite_eq_left h, disjSign_view₁_of_hist hk h1 hp0 hp3,
            disjSign_view₂_of_hist hk h1 hp1 hp3]
        · rw [gW, dite_eq_right h, ite_ne_right_iff] at ha
          refine ⟨by rw [cfgA, dite_eq_right h, ha.1], by rw [cfgB, dite_eq_right h, ha.1], ?_⟩
          rw [hsg]
          dsimp only
          rw [dite_eq_right h, ha.1]
      have h1 : (fun a => hist (x a).1) = cfgA k ι P x₀ b' := funext fun a => (hA a).1
      have h2 : (fun a => hist (x a).2) = cfgB k ι P x₀ b' := funext fun a => (hA a).2.1
      rw [phi, h1, h2, Finset.prod_congr rfl fun a _ => (hA a).2.2]
      simp only [S, cfgH]
      ring
    · push Not at hx
      obtain ⟨a, ha⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ a) ha, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun x _ => hphi x, ← Finset.mul_sum, ← Fintype.prod_sum]
  -- the total weights
  have hsum : ∀ a, ∑ X, gW k m ι P x₀ b' a X = if IsY ι a then 1 / 4 else 1 := by
    intro a
    by_cases h : IsY ι a
    · rw [ite_eq_left h]
      simp only [gW, dite_eq_left h, tW]
      rw [← Finset.sum_div, sum_arrW_mul_arrW ((hP a h).1.1 _ _).1 ((hP a h).1.1 _ _).2]
    · rw [ite_eq_right h]
      simp only [gW, dite_eq_right h]
      rw [Fintype.sum_ite_eq']
  simp only [hsum]
  rw [mul_comm (∏ a, sg a) S, mul_assoc, ← Finset.prod_mul_distrib]
  have hprod : ∏ a, sg a * (if IsY ι a then (1 : ℝ) / 4 else 1) =
      (∏ w, bitSign (b' w) / 2) * sgn0 ι x₀ := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (IsY ι), sgn0, ← prod_pair_eq_prod]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      rw [hsg, ite_eq_left a.2]
      dsimp only
      rw [dite_eq_left a.2]
      ring
    · refine Finset.prod_congr rfl fun a _ => ?_
      rw [hsg, ite_eq_right a.2]
      dsimp only
      rw [dite_eq_right a.2, mul_one]
  rw [hprod, ← Finset.mul_sum]
  simp only [S]
  ring

/-! ### The simulation ([She13] Step III, Proposition 4.14) -/

section Simulation

variable {E' F : Type*} {r : ℕ}

/-- The width of a source: `0` for `none`, the width of the entry otherwise. -/
def srcW (w' : E' → ℕ) : Option (E' × Bool) → ℕ
  | none => 0
  | some p => w' p.1

/-- The column of the source entry feeding column `u` of the copied block. -/
def srcCol (w' : E' → ℕ) : ∀ o : Option (E' × Bool), Fin (srcW w' o) → LCol w'
  | none, u => u.elim0
  | some p, u => ⟨p.1, u⟩

/-- Whether the copied source is barred. -/
def srcBar : Option (E' × Bool) → Bool
  | none => false
  | some p => p.2

/-- The histogram of a source, from the histograms `hX` of the entries. -/
def srcHo (hX : E' → Col r → ℕ) : Option (E' × Bool) → Col r → ℕ
  | none => 0
  | some p => optBar p.2 (hX p.1)

theorem srcH_eq_srcHo {k m' : ℕ} (o : Option (EIdx (Zp ι) × Bool)) (b' : AIdx (Zp ι) → Bool) :
    srcH k m' ι o b' = srcHo (encHist (k - 1) m' (Zp ι) b') o := by
  cases o <;> rfl

/-- **The deterministic part of the simulation map**: block `f` is the source entry `src f`
(copied, and barred if needed) followed by the fixed matrix `Fx f`. -/
def simMap0 (w' : E' → ℕ) (src : F → Option (E' × Bool)) {W : F → ℕ}
    (Fx : ∀ f, Fin r → Fin (W f) → Bool) (y : LInp r w') :
    LInp r (fun f => srcW w' (src f) + W f) :=
  Sim.appendCols Fx (Sim.barEntries (fun f => srcBar (src f))
    (Sim.colMap (fun c : LCol (fun f => srcW w' (src f)) => srcCol w' (src c.1) c.2) y))

theorem simMap0_def (w' : E' → ℕ) (src : F → Option (E' × Bool)) {W : F → ℕ}
    (Fx : ∀ f, Fin r → Fin (W f) → Bool) (y : LInp r w') :
    simMap0 w' src Fx y = Sim.appendCols Fx (Sim.barEntries (fun f => srcBar (src f))
      (Sim.colMap (fun c : LCol (fun f => srcW w' (src f)) => srcCol w' (src c.1) c.2) y)) :=
  rfl

/-- The simulation map with the permutations `τ` is row-wise. -/
theorem isRowwise_simMap (w' : E' → ℕ) (src : F → Option (E' × Bool)) {W : F → ℕ}
    (Fx : ∀ f, Fin r → Fin (W f) → Bool)
    (τ : ∀ f, Equiv.Perm (Fin (srcW w' (src f) + W f))) :
    Sim.IsRowwise (fun y => listPerm τ (simMap0 w' src Fx y)) :=
  fun _ _ => rfl

/-- The histogram of a copied source. -/
theorem hist_srcCol (w' : E' → ℕ) (o : Option (E' × Bool)) (y : LInp r w') :
    hist (fun p (u : Fin (srcW w' o)) => y p (srcCol w' o u)) =
      match o with
      | none => 0
      | some p => hist (entry y p.1) := by
  cases o with
  | none =>
    funext v
    simp only [hist, Pi.zero_apply]
    exact Finset.card_eq_zero.mpr (by ext u; exact u.elim0)
  | some p => rfl

theorem ite_barH_eq_optBar {j : ℕ} (br : Bool) (h : Col j → ℕ) :
    (if br = true then barH h else h) = optBar br h := by
  cases br <;> rfl

theorem size_optBar {j : ℕ} (br : Bool) (h : Col j → ℕ) : size (optBar br h) = size h := by
  cases br
  · rfl
  · exact size_barH h

/-- On the support of independent uniform arrangements of the `hX e`, block `f` of the simulated
list has the histogram `src f + Fx f`. -/
theorem hist_entry_simMap0 [Fintype E'] (w' : E' → ℕ) (hX : E' → Col r → ℕ)
    (src : F → Option (E' × Bool)) {W : F → ℕ} (Fx : ∀ f, Fin r → Fin (W f) → Bool)
    (y : LInp r w') (hy : listArrW hX y ≠ 0) (f : F) :
    hist (entry (simMap0 w' src Fx y) f) = srcHo hX (src f) + hist (Fx f) := by
  rw [simMap0, Sim.hist_entry_appendCols, Sim.hist_entry_barEntries, ite_barH_eq_optBar]
  congr 1
  have h := hist_srcCol w' (src f) y
  change optBar (srcBar (src f)) (hist (fun p (u : Fin (srcW w' (src f))) =>
    y p (srcCol w' (src f) u))) = _
  rw [h]
  cases src f with
  | none => exact optBar_zero false
  | some p => exact congrArg (optBar p.2) (Sim.hist_entry_of_listArrW_ne_zero hy p.1)

/-- **The push-forward** ([She13] Step III, the derivations (4.45)–(4.59)): for independent
uniform arrangements `y` of the `hX e`, the uniformly permuted simulated lists are independent
uniform arrangements of the histograms `src f + Fx f`: for a fixed `y`, the average over `τ_f` of
a function of `τ_f · x₀` is the uniform arrangement of `hist x₀` (independent across blocks even
when two blocks copy the same entry). -/
theorem listArrW_src_eq [Fintype E'] [DecidableEq E'] [Fintype F] [DecidableEq F]
    (w' : E' → ℕ) (hX : E' → Col r → ℕ) (hs : ∀ e, size (hX e) = w' e)
    (src : F → Option (E' × Bool)) {W : F → ℕ} (Fx : ∀ f, Fin r → Fin (W f) → Bool)
    (y' : LInp r (fun f => srcW w' (src f) + W f)) :
    listArrW (fun f => srcHo hX (src f) + hist (Fx f)) y' =
      ∑ τ : (∀ f, Equiv.Perm (Fin (srcW w' (src f) + W f))),
        (1 / ∏ f, ((srcW w' (src f) + W f).factorial : ℝ)) *
          ∑ y, if listPerm τ (simMap0 w' src Fx y) = y' then listArrW hX y else 0 := by
  have hN : (0 : ℝ) < ∏ f, ((srcW w' (src f) + W f).factorial : ℝ) :=
    Finset.prod_pos fun f _ => by exact_mod_cast Nat.factorial_pos _
  have key := Sim.sum_mul_sum_listPerm (listArrW hX) (simMap0 w' src Fx)
    (fun f => srcHo hX (src f) + hist (Fx f))
    (fun y hy f => hist_entry_simMap0 w' hX src Fx y hy f)
    (fun x => if x = y' then (1 : ℝ) else 0)
  rw [sum_listArrW hs, one_mul] at key
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at key
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∀ y, (∑ τ : (∀ f, Equiv.Perm (Fin (srcW w' (src f) + W f))),
      if listPerm τ (simMap0 w' src Fx y) = y' then listArrW hX y else 0) =
      listArrW hX y * ∑ τ : (∀ f, Equiv.Perm (Fin (srcW w' (src f) + W f))),
        (if listPerm τ (simMap0 w' src Fx y) = y' then (1 : ℝ) else 0) := fun y => by
    rw [Finset.mul_sum]
    simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl fun y _ => h2 y, key]
  field_simp

end Simulation

/-! ### The configuration bound -/

/-- The entries of `enc` have their widths when the pair histograms have the widths of the
matrices of `λ_{k,m}`. -/
theorem size_encH_lam {hA hB : AIdx Z → Col (k + 1) → ℕ}
    (hA' : ∀ a, size (hA a) = gammaLen k (2 * m)) (hB' : ∀ a, size (hB a) = bLen k m) :
    ∀ e, size (encH Z hA hB e) = encWidth k m Z e
  | .inl a => hA' a
  | .inr (q, false) => by simp only [encH, encWidth, size_add, hB']; ring
  | .inr (q, true) => by simp only [encH, encWidth, size_add, size_barH, hB']; ring

theorem size_cfgH {α : ℝ} {P : AIdx Z → Fin 8 → Col (k - 1) → ℕ} {x₀ : AIdx Z → LamSpace k m}
    (hP : ∀ a, IsY ι a → InG (parity a.2.1) k m α (P a)) (b' : AIdx (Zp ι) → Bool) (e : EIdx Z) :
    size (cfgH k ι P x₀ b' e) = encWidth k m Z e := by
  refine size_encH_lam (fun a => ?_) (fun a => ?_) e
  · by_cases h : IsY ι a
    · rw [cfgA, dite_eq_left h]; exact ((hP a h).1 _ _).1
    · rw [cfgA, dite_eq_right h]; exact sum_hist _
  · by_cases h : IsY ι a
    · rw [cfgB, dite_eq_left h]; exact ((hP a h).1 _ _).2
    · rw [cfgB, dite_eq_right h]; exact sum_hist _

/-- **The configuration bound** ([She13] (4.42) for one configuration): for a configuration
(`ν^{PARITY(z)}_{k,P_a} ∈ 𝒢` with `P_1, P_2, P_4` free of all-ones columns on `Y`, fixed pairs
elsewhere, good unless bad), `|⟨Φ, ⊗ κ_a⟩| ≤ Γ(k − 1, m', d + 1, 2|Y_t|)`. -/
theorem abs_phiInner_cfg_le (hk : 2 ≤ k) {α : ℝ} {χ : Set (LInp (k + 1) (encWidth k m Z))}
    (hχ : IsCylSlices χ) (P : AIdx Z → Fin 8 → Col (k - 1) → ℕ) (x₀ : AIdx Z → LamSpace k m)
    (hP : ∀ a, IsY ι a → InG (parity a.2.1) k m α (P a) ∧ P a 0 (allOnes (k - 1)) = 0 ∧
      P a 1 (allOnes (k - 1)) = 0 ∧ P a 3 (allOnes (k - 1)) = 0)
    (hx : ∀ a, ¬IsY ι a → ι a ≠ 2 → IsGood k m α (x₀ a)) :
    |phiInner k m d Z χ (cfgFac k m ι P x₀)| ≤
      Gamma (k - 1) (mPrime α m) (d + 1) (fun t => 2 * (Yt ι t).card) := by
  have hk1 : 1 ≤ k := by omega
  have hk1' : 1 ≤ k - 1 := by omega
  set m' := mPrime α m with hm'
  set Γ := Gamma (k - 1) m' (d + 1) (fun t => 2 * (Yt ι t).card) with hΓ
  -- the block lemma: sources and fixed parts
  choose src fix hsf using fun f => exists_blockSrc (x₀ := x₀) hk (fun a h => (hP a h).1) hx f
  have hFx : ∀ f, ∃ F : Fin (k - 1) → Fin (size (fix f)) → Bool, hist F = fix f := fun f => by
    obtain ⟨F, hF⟩ := arrSet_nonempty (w := size (fix f)) (h := fix f) rfl
    exact ⟨F, mem_arrSet.mp hF⟩
  choose Fx hFx using hFx
  set w' := encWidth (k - 1) m' (Zp ι) with hw'
  set s : EIdx Z × Bool × Bool → ℕ := fun f => srcW w' (src f) + size (fix f) with hs_def
  have hblk : ∀ b', (fun f : EIdx Z × Bool × Bool => blk (cfgH k ι P x₀ b' f.1) f.2.1 f.2.2) =
      fun f => srcHo (encHist (k - 1) m' (Zp ι) b') (src f) + hist (Fx f) := fun b' => by
    funext f
    rw [hsf f b', hFx f, srcH_eq_srcHo]
  have hsize_src : ∀ (b' : AIdx (Zp ι) → Bool) (o : Option (EIdx (Zp ι) × Bool)),
      size (srcHo (encHist (k - 1) m' (Zp ι) b') o) = srcW w' o := by
    intro b' o
    cases o with
    | none => simp [srcHo, srcW, size]
    | some p => rw [srcHo, srcW, size_optBar, size_encHist hk1']
  have hs : ∀ (b' : AIdx (Zp ι) → Bool) (f : EIdx Z × Bool × Bool),
      size (blk (cfgH k ι P x₀ b' f.1) f.2.1 f.2.2) = s f := fun b' f => by
    have := congrFun (hblk b') f
    rw [this, size_add, hsize_src, sum_hist]
  -- the layout
  have hcard : ∀ e, Fintype.card (Σ p : Bool × Bool, Fin (s (e, p))) =
      Fintype.card (Fin (encWidth k m Z e)) := fun e => by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin]
    rw [← size_cfgH (fun a h => (hP a h).1) (fun _ => false) e, ← sum_size_blk hk1]
    exact Finset.sum_congr rfl fun p _ => (hs (fun _ => false) (e, p)).symm
  let ψ : Layout (encWidth k m Z) s := fun e => Fintype.equivOfCardEq (hcard e)
  -- the signed weight on block lists
  set c : (AIdx (Zp ι) → Bool) → ℝ := fun b' => ∏ w, bitSign (b' w) / 2 with hc
  set fY : LInp (k - 1) s → ℝ := fun y' => ∑ b' : AIdx (Zp ι) → Bool, c b' *
    listArrW (fun f => srcHo (encHist (k - 1) m' (Zp ι) b') (src f) + hist (Fx f)) y' with hfY
  set N := ∏ e, ((encWidth k m Z e).factorial : ℝ) with hN
  have hNpos : 0 < N := Finset.prod_pos fun e _ => by exact_mod_cast Nat.factorial_pos _
  -- Step I: the outer permutation comes out of the sum over the bits
  have hmain : phiInner k m d Z χ (cfgFac k m ι P x₀) = sgn0 ι x₀ * (1 / N *
      ∑ υ : (∀ e, Equiv.Perm (Fin (encWidth k m Z e))), ∑ y' : LInp (k - 1) s,
        {y' : LInp (k - 1) s | listPerm υ (asm ψ y') ∈ χ}.indicator fY y') := by
    rw [phiInner_cfg hk1 χ P x₀ hP]
    simp only [fun b' => sum_indicator_stepI hk1 ψ (cfgH k ι P x₀ b') (hs b') χ, hblk]
    have hind : ∀ (υ : ∀ e, Equiv.Perm (Fin (encWidth k m Z e))) (y' : LInp (k - 1) s),
        {y' : LInp (k - 1) s | listPerm υ (asm ψ y') ∈ χ}.indicator fY y' =
          ∑ b' : AIdx (Zp ι) → Bool, c b' * {y' : LInp (k - 1) s |
            listPerm υ (asm ψ y') ∈ χ}.indicator (listArrW (fun f =>
              srcHo (encHist (k - 1) m' (Zp ι) b') (src f) + hist (Fx f))) y' := by
      intro υ y'
      by_cases hy : y' ∈ {y' : LInp (k - 1) s | listPerm υ (asm ψ y') ∈ χ}
      · simp only [Set.indicator_of_mem hy, hfY]
      · simp only [Set.indicator_of_notMem hy, mul_zero, Finset.sum_const_zero]
    simp only [hind, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun υ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun b' _ => ?_
    ring
  -- Step III: the push-forward of the encoding over `Z'`
  set N' := ∏ f, ((s f).factorial : ℝ) with hN'
  have hN'pos : 0 < N' := Finset.prod_pos fun f _ => by exact_mod_cast Nat.factorial_pos _
  have hY : ∀ y', fY y' = ∑ τ : (∀ f, Equiv.Perm (Fin (s f))), 1 / N' *
      ∑ y, if listPerm τ (simMap0 w' src Fx y) = y' then Sim.corrFn (k - 1) m' (Zp ι) y
        else 0 := by
    intro y'
    simp only [hfY, listArrW_src_eq w' (encHist (k - 1) m' (Zp ι) _) (size_encHist hk1' (Zp ι) _)
      src Fx y', Finset.mul_sum, Sim.corrFn]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b' _ => by simp only [hc]; ring
    · simp
  have hbound : ∀ υ : (∀ e, Equiv.Perm (Fin (encWidth k m Z e))),
      |∑ y' : LInp (k - 1) s, {y' : LInp (k - 1) s | listPerm υ (asm ψ y') ∈ χ}.indicator fY y'|
        ≤ Γ := fun υ =>
    Sim.abs_sum_indicator_le_of_pushforward_rowwise (fun _ : (∀ f, Equiv.Perm (Fin (s f))) =>
      1 / N') (fun _ => by positivity) (le_of_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [← hN', mul_one_div_cancel hN'pos.ne']))
      (fun τ y => listPerm τ (simMap0 w' src Fx y)) (fun τ => isRowwise_simMap w' src Fx τ)
      (Sim.corrFn (k - 1) m' (Zp ι)) fY hY
      (fun C hC => by
        rw [← Sim.corr_eq_sum_indicator_corrFn]
        exact abs_corr_le_Gamma (card_Zp ι) hC) _ (isCylIntersection_asm ψ hχ υ)
  -- conclusion
  rw [hmain, abs_mul, abs_sgn0, one_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / N)]
  calc 1 / N * |∑ υ : (∀ e, Equiv.Perm (Fin (encWidth k m Z e))), ∑ y' : LInp (k - 1) s,
        {y' : LInp (k - 1) s | listPerm υ (asm ψ y') ∈ χ}.indicator fY y'|
      ≤ 1 / N * ∑ _υ : (∀ e, Equiv.Perm (Fin (encWidth k m Z e))), Γ :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun υ _ => hbound υ)) (by positivity)
    _ = Γ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [← hN]
        field_simp

end CommunicationComplexity.NOF.DisjRand.C416

namespace CommunicationComplexity.NOF

open Finset DisjRand DisjRand.P1 DisjRand.C416

/-- **[She13] Claim 4.16**: `⟨Φ, ⊗_a λ_a⟩ ≤ (∏_a s_a) · M` when the `λ_a` are as in
Theorem 4.12 (`ι a = 0`: a conical combination of `ν^{PARITY(z)}_{k,P_j} ∈ 𝒢` with
`P_1, P_2, P_4` free of all-ones columns; `ι a = 1`: supported on good pairs; `ι a = 2`:
arbitrary; `‖λ_a‖₁ ≤ s_a`) and `M` bounds `Γ(k − 1, m', d + 1, ℓ')` over
`2 max{0, ℓ_t − i_t − (d + 1) j_t} ≤ ℓ'_t ≤ 2^{d+1}`. Proof: convexity (`C416.abs_phiInner_le`)
reduces to configurations, each bounded by `Γ(k − 1, m', d + 1, 2 |Y_t|)`
(`C416.abs_phiInner_cfg_le`: Steps I–III), and `2 |Y_t|` is admissible by (4.37)
(`C416.card_sub_le_card_Yt`, `C416.card_Zp_le`). -/
theorem claim416 : Claim416 := by
  intro α _ _ k m d n hk _ Z χ hχ ι lams s h0 h1 h2 M hM
  have hι : ∀ a, ι a = 0 ∨ ι a = 1 ∨ ι a = 2 := fun a => by
    rcases ι a with ⟨v, hv⟩
    simp only [Fin.ext_iff]
    omega
  -- the decompositions of the `λ_a` with `ι a = 0`
  have hdec : ∀ a, ∃ (N : ℕ) (w : Fin N → ℝ) (P : Fin N → Fin 8 → Col (k - 1) → ℕ),
      ι a = 0 → (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ s a ∧
        (∀ j, InG (parity a.2.1) k m α (P j) ∧ P j 0 (allOnes (k - 1)) = 0 ∧
          P j 1 (allOnes (k - 1)) = 0 ∧ P j 3 (allOnes (k - 1)) = 0) ∧
        ∀ x, lams a x = ∑ j, w j * nuP (parity a.2.1) k m (P j) x := by
    intro a
    by_cases ha : ι a = 0
    · obtain ⟨N, w, P, h⟩ := h0 a ha
      exact ⟨N, w, P, fun _ => h⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun h => absurd h ha⟩
  choose N w P hdec using hdec
  -- `‖λ_a‖₁ ≤ s_a` for `ι a = 0`, and `s_a ≥ 0`
  have hl1 : ∀ a, ι a = 0 → ∑ x, |lams a x| ≤ s a := by
    intro a ha
    obtain ⟨hw, hws, hP, hl⟩ := hdec a ha
    calc ∑ x, |lams a x| ≤ ∑ x, ∑ j, w a j * nuP (parity a.2.1) k m (P a j) x := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [hl x, abs_of_nonneg (Finset.sum_nonneg fun j _ =>
            mul_nonneg (hw j) (nuP_nonneg _ _ _))]
      _ = ∑ j, w a j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by
            rw [← Finset.mul_sum, sum_nuP (hP j).1.1, mul_one]
      _ ≤ s a := hws
  have hs0 : ∀ a, 0 ≤ s a := by
    intro a
    have h := Finset.sum_nonneg fun x (_ : x ∈ univ) => abs_nonneg (lams a x)
    rcases hι a with ha | ha | ha
    · exact h.trans (hl1 a ha)
    · exact h.trans (h1 a ha).2
    · exact h.trans (h2 a ha)
  -- the signed combinations
  let c : ∀ a, Fin (N a) ⊕ LamSpace k m → ℝ := fun a r =>
    Sum.elim (fun j => if IsY ι a then w a j else 0) (fun x => if IsY ι a then 0 else lams a x) r
  let κ : ∀ a, Fin (N a) ⊕ LamSpace k m → LamSpace k m → ℝ := fun a r =>
    Sum.elim (fun j => nuP (parity a.2.1) k m (P a j)) (fun x X => if X = x then 1 else 0) r
  have hl : ∀ a x, lams a x = ∑ r, c a r * κ a r x := by
    intro a x
    rw [Fintype.sum_sum_type]
    by_cases hY : IsY ι a
    · simp only [c, κ, Sum.elim_inl, Sum.elim_inr, ite_eq_left hY, zero_mul,
        Finset.sum_const_zero, add_zero]
      exact (hdec a hY.1).2.2.2 x
    · simp only [c, κ, Sum.elim_inl, Sum.elim_inr, ite_eq_right hY, zero_mul,
        Finset.sum_const_zero, zero_add, mul_ite, mul_one, mul_zero]
      rw [Fintype.sum_ite_eq]
  have hcs : ∀ a, ∑ r, |c a r| ≤ s a := by
    intro a
    rw [Fintype.sum_sum_type]
    by_cases hY : IsY ι a
    · simp only [c, Sum.elim_inl, Sum.elim_inr, ite_eq_left hY, abs_zero, Finset.sum_const_zero,
        add_zero]
      obtain ⟨hw, hws, -, -⟩ := hdec a hY.1
      rw [Finset.sum_congr rfl fun j _ => abs_of_nonneg (hw j)]
      exact hws
    · simp only [c, Sum.elim_inl, Sum.elim_inr, ite_eq_right hY, abs_zero, Finset.sum_const_zero,
        zero_add]
      rcases hι a with ha | ha | ha
      · exact hl1 a ha
      · exact (h1 a ha).2
      · exact h2 a ha
  -- every choice with nonzero coefficients is a configuration
  have hB : ∀ ρ : (∀ a, Fin (N a) ⊕ LamSpace k m), (∀ a, c a (ρ a) ≠ 0) →
      |phiInner k m d Z χ (fun a => κ a (ρ a))| ≤
        Gamma (k - 1) (mPrime α m) (d + 1) (fun t => 2 * (Yt ι t).card) := by
    intro ρ hρ
    let P' : AIdx Z → Fin 8 → Col (k - 1) → ℕ := fun a => Sum.elim (P a) (fun _ => 0) (ρ a)
    let x₀ : AIdx Z → LamSpace k m := fun a =>
      Sum.elim (fun _ => (fun _ _ => false, fun _ _ => false)) id (ρ a)
    have hρY : ∀ a, IsY ι a → ∃ j, ρ a = .inl j := by
      intro a hY
      have := hρ a
      cases hr : ρ a with
      | inl j => exact ⟨j, rfl⟩
      | inr x => simp [c, hr, hY] at this
    have hρN : ∀ a, ¬IsY ι a → ∃ x, ρ a = .inr x ∧ lams a x ≠ 0 := by
      intro a hY
      have := hρ a
      cases hr : ρ a with
      | inl j => simp [c, hr, hY] at this
      | inr x => exact ⟨x, rfl, by simpa [c, hr, hY] using this⟩
    have hfac : (fun a => κ a (ρ a)) = cfgFac k m ι P' x₀ := by
      funext a X
      by_cases hY : IsY ι a
      · obtain ⟨j, hj⟩ := hρY a hY
        simp only [κ, cfgFac, P', hj, Sum.elim_inl, ite_eq_left hY]
      · obtain ⟨x, hx, -⟩ := hρN a hY
        simp only [κ, cfgFac, x₀, hx, Sum.elim_inr, ite_eq_right hY, id]
    rw [hfac]
    refine abs_phiInner_cfg_le hk hχ P' x₀ (fun a hY => ?_) (fun a hY h2a => ?_)
    · obtain ⟨j, hj⟩ := hρY a hY
      simp only [P', hj, Sum.elim_inl]
      exact (hdec a hY.1).2.2.1 j
    · obtain ⟨x, hx, hlx⟩ := hρN a hY
      simp only [x₀, hx, Sum.elim_inr, id]
      rcases hι a with ha | ha | ha
      · obtain ⟨-, -, hP, hl'⟩ := hdec a ha
        rw [hl' x] at hlx
        obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlx
        exact (hP j).1.2 x (right_ne_zero_of_mul hj)
      · exact (h1 a ha).1 x hlx
      · exact absurd ha h2a
  -- conclusion
  have hΓM : Gamma (k - 1) (mPrime α m) (d + 1) (fun t => 2 * (Yt ι t).card) ≤ M :=
    hM _ (fun t => Nat.mul_le_mul_left 2 (card_sub_le_card_Yt ι t))
      (fun t => by rw [← card_Zp]; exact card_Zp_le ι t)
  calc phiInner k m d Z χ lams ≤ |phiInner k m d Z χ lams| := le_abs_self _
    _ ≤ (∏ a, s a) * Gamma (k - 1) (mPrime α m) (d + 1) (fun t => 2 * (Yt ι t).card) :=
        abs_phiInner_le Z χ c κ lams hl s hcs (Gamma_nonneg _ _ _ _) hB
    _ ≤ (∏ a, s a) * M :=
        mul_le_mul_of_nonneg_left hΓM (Finset.prod_nonneg fun a _ => hs0 a)

end CommunicationComplexity.NOF
