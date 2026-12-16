import CommunicationComplexity.Bounds.SubpolyRank.Construct.Structural.Module

/-!
# The factorization `𝒜_{a+c} = Δ₂ (𝒜_a ⊗ 𝒜_c)` (§4.3, lines 650–661)

The algebraic core of (3.3) (Luo, lines 659–661: "Splitting first into two groups and then within
each group retains exactly the terms using all `u` arguments"; milestone-0 report F40, F42).

`d2G β β₁ β₂` is the matrix of `Δ₂` (the adjoint of the splitting `Δ₂^*` of a moment of order
`a + c`, weight `β`, into moments of orders `a` and `c`, weights `β₁`, `β₂`, retaining the external
indices), for any moment sets `Mon gr S b`, `Mon gr S₁ b₁`, `Mon gr S₂ b₂`; the matrix `d2Entry` of
`Construct/Maps.lean` is the case `β = β_{a+c}`, `β₁ = β_a`, `β₂ = β_c` (`d2L_eq`).

**`anaM_split`**: if `S ⊆ S₁`, `S ⊆ S₂`, `b ≤ b₁`, `b ≤ b₂` (the pieces of a moment of grade
`≤ b_u` have grade `≤ b_u ≤ b_a, b_b`, so nothing is truncated, F40) and `a, c ≥ 1`, then
`𝒜_{a+c} x = Δ₂ ((𝒜_a ⊗ 𝒜_c)(split x))`. The entry identity `synth_split` is the
multiplicativity of `splitCoef` (`splitCoef_append`); the weights `β₁^{|ν₁|} β₂^{|ν₂|}` cancel.
-/

namespace CommunicationComplexity.SubpolyRank.Construct.Structural

open Heat Finset
open scoped InnerProductSpace

variable {τ : Type} [Fintype τ] [DecidableEq τ] (gr : τ → ℕ)

/-- The matrix of `Δ₂` between moment sets `Mon gr S b` (order `a + c`, weight `β`) and
`Mon gr S₁ b₁`, `Mon gr S₂ b₂` (orders `a`, `c`, weights `β₁`, `β₂`). -/
noncomputable def d2G (β β₁ β₂ : ℝ) {S S₁ S₂ : Finset τ} {b b₁ b₂ a c n : ℕ}
    (q : Mon gr S b × (Fin (a + c) → Option (Fin n)))
    (p : (Mon gr S₁ b₁ × (Fin a → Option (Fin n))) × (Mon gr S₂ b₂ × (Fin c → Option (Fin n)))) :
    ℝ :=
  if q.2 = Fin.append p.1.2 p.2.2 ∧ q.1.1 = p.1.1.1 + p.2.1.1 then
    β ^ mdeg q.1.1 * splitCoef q.1.1 ![p.1.1.1, p.2.1.1] / (β₁ ^ mdeg p.1.1.1 * β₂ ^ mdeg p.2.1.1)
  else 0

/-- `Δ₂` of `Construct/Maps.lean` is `d2G` with the weights `β_{a+b}`, `β_a`, `β_b`. -/
theorem d2L_eq (base : Finset τ) {E G : ℕ} {loc : ℕ → Finset τ} (a b : ℕ) :
    (d2L base a b : EuclideanSpace ℝ _ →L[ℝ] Cod (nV gr base E G) (muT gr E G loc (a + b)) (a + b)) =
      matCLM (Matrix.of (d2G gr (mw (a + b)) (mw a) (mw b))) :=
  rfl

variable {gr} {base : Finset τ} {g : ℕ}

theorem d2G_ne_zero {β β₁ β₂ : ℝ} {S S₁ S₂ : Finset τ} {b b₁ b₂ a c n : ℕ}
    {q : Mon gr S b × (Fin (a + c) → Option (Fin n))}
    {p : (Mon gr S₁ b₁ × (Fin a → Option (Fin n))) × (Mon gr S₂ b₂ × (Fin c → Option (Fin n)))}
    (h : d2G gr β β₁ β₂ q p ≠ 0) : q.2 = Fin.append p.1.2 p.2.2 ∧ q.1.1 = p.1.1.1 + p.2.1.1 := by
  by_contra hc
  exact h (by rw [d2G, ite_eq_right hc])

theorem d2G_of {β β₁ β₂ : ℝ} {S S₁ S₂ : Finset τ} {b b₁ b₂ a c n : ℕ}
    {q : Mon gr S b × (Fin (a + c) → Option (Fin n))}
    {p : (Mon gr S₁ b₁ × (Fin a → Option (Fin n))) × (Mon gr S₂ b₂ × (Fin c → Option (Fin n)))}
    (h : q.2 = Fin.append p.1.2 p.2.2 ∧ q.1.1 = p.1.1.1 + p.2.1.1) :
    d2G gr β β₁ β₂ q p =
      β ^ mdeg q.1.1 * splitCoef q.1.1 ![p.1.1.1, p.2.1.1] /
        (β₁ ^ mdeg p.1.1.1 * β₂ ^ mdeg p.2.1.1) := by
  rw [d2G, ite_eq_left h]

/-- The support condition on the two halves of the slots. -/
theorem synthCond_append {a c : ℕ} {ν₁ ν₂ : τ → ℕ} {w₁ : Fin a → Option (Fin (nB gr base g))}
    {w₂ : Fin c → Option (Fin (nB gr base g))} {κ₁ : Fin a → Fin (nB gr base g)}
    {κ₂ : Fin c → Fin (nB gr base g)} (h₁ : SynthCond gr base g ν₁ w₁ κ₁)
    (h₂ : SynthCond gr base g ν₂ w₂ κ₂) :
    SynthCond gr base g (ν₁ + ν₂) (Fin.append w₁ w₂) (Fin.append κ₁ κ₂) := by
  refine ⟨fun k => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [Fin.append_left]; exact h₁.1 i
    · simp only [Fin.append_right]; exact h₂.1 i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [h₁.2, h₂.2]

/-- **The entry identity of the factorization.** -/
theorem synth_split (β β₁ β₂ : ℝ) (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) {S S₁ S₂ : Finset τ}
    {b b₁ b₂ : ℕ} (hS₁ : S ⊆ S₁) (hS₂ : S ⊆ S₂) (hb₁ : b ≤ b₁) (hb₂ : b ≤ b₂) {a c : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (ν : Mon gr S b) (w : Fin (a + c) → Option (Fin (nB gr base g)))
    (κ₁ : Fin a → Fin (nB gr base g)) (κ₂ : Fin c → Fin (nB gr base g)) :
    synthEntry gr base g β ν.1 w (Fin.append κ₁ κ₂) =
      ∑ p : (Mon gr S₁ b₁ × (Fin a → Option (Fin (nB gr base g)))) ×
          (Mon gr S₂ b₂ × (Fin c → Option (Fin (nB gr base g)))),
        d2G gr β β₁ β₂ (ν, w) p *
          (synthEntry gr base g β₁ p.1.1.1 p.1.2 κ₁ * synthEntry gr base g β₂ p.2.1.1 p.2.2 κ₂) := by
  set w₁ : Fin a → Option (Fin (nB gr base g)) := fun k => w (Fin.castAdd c k) with hw₁
  set w₂ : Fin c → Option (Fin (nB gr base g)) := fun k => w (Fin.natAdd a k) with hw₂
  have hw : w = Fin.append w₁ w₂ := Fin.append_castAdd_natAdd.symm
  set ν₁ : τ → ℕ := ∑ k, (bmon gr base g (κ₁ k) - omon gr base g (w₁ k)) with hν₁
  set ν₂ : τ → ℕ := ∑ k, (bmon gr base g (κ₂ k) - omon gr base g (w₂ k)) with hν₂
  by_cases hC : SynthCond gr base g ν.1 w (Fin.append κ₁ κ₂)
  · have h₁ : SynthCond gr base g ν₁ w₁ κ₁ := by
      refine ⟨fun k => ?_, rfl⟩
      have := hC.1 (Fin.castAdd c k)
      simpa only [Fin.append_left] using this
    have h₂ : SynthCond gr base g ν₂ w₂ κ₂ := by
      refine ⟨fun k => ?_, rfl⟩
      have := hC.1 (Fin.natAdd a k)
      simpa only [Fin.append_right] using this
    have hν : ν.1 = ν₁ + ν₂ := by
      rw [← hC.2, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hw₁, hw₂, hν₁, hν₂]
    have hpos₁ : 0 < mdeg ν₁ := by
      rw [hν₁, mdeg_sum]
      exact lt_of_lt_of_le (h₁.1 ⟨0, ha⟩).2
        (single_le_sum (f := fun k => mdeg (bmon gr base g (κ₁ k) - omon gr base g (w₁ k)))
          (fun _ _ => Nat.zero_le _) (mem_univ _))
    have hpos₂ : 0 < mdeg ν₂ := by
      rw [hν₂, mdeg_sum]
      exact lt_of_lt_of_le (h₂.1 ⟨0, hc⟩).2
        (single_le_sum (f := fun k => mdeg (bmon gr base g (κ₂ k) - omon gr base g (w₂ k)))
          (fun _ _ => Nat.zero_le _) (mem_univ _))
    have hm₁ : ν₁ ∈ monSet gr S₁ b₁ :=
      mem_monSet_of_le ν.2 (by rw [hν]; exact fun v => Nat.le_add_right _ _) hpos₁ hS₁ hb₁
    have hm₂ : ν₂ ∈ monSet gr S₂ b₂ :=
      mem_monSet_of_le ν.2 (by rw [hν]; exact fun v => Nat.le_add_left _ _) hpos₂ hS₂ hb₂
    set p₀ : (Mon gr S₁ b₁ × (Fin a → Option (Fin (nB gr base g)))) ×
        (Mon gr S₂ b₂ × (Fin c → Option (Fin (nB gr base g)))) :=
      ((⟨ν₁, hm₁⟩, w₁), (⟨ν₂, hm₂⟩, w₂)) with hp₀
    rw [sum_eq_single p₀]
    · rw [d2G_of ⟨hw, hν⟩, synthEntry_of_cond hC, synthEntry_of_cond h₁, synthEntry_of_cond h₂]
      unfold synthVal
      rw [splitCoef_append ν.1 ν₁ ν₂, Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right, hw₁, hw₂, hp₀]
      have e₁ : β₁ ^ mdeg ν₁ ≠ 0 := pow_ne_zero _ hβ₁
      have e₂ : β₂ ^ mdeg ν₂ ≠ 0 := pow_ne_zero _ hβ₂
      field_simp
    · intro p _ hp
      by_contra hne
      have hd := d2G_ne_zero (left_ne_zero_of_mul hne)
      have hs₁ := cond_of_synthEntry_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul hne))
      have hs₂ := cond_of_synthEntry_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
      simp only at hd
      have hpw₁ : p.1.2 = w₁ := by
        funext k; rw [hw₁]; simp only; rw [hd.1, Fin.append_left]
      have hpw₂ : p.2.2 = w₂ := by
        funext k; rw [hw₂]; simp only; rw [hd.1, Fin.append_right]
      apply hp
      have e₁ : p.1.1.1 = ν₁ := by rw [← hs₁.2, hpw₁]
      have e₂ : p.2.1.1 = ν₂ := by rw [← hs₂.2, hpw₂]
      rw [hp₀]
      exact Prod.ext (Prod.ext (Subtype.ext e₁) hpw₁) (Prod.ext (Subtype.ext e₂) hpw₂)
    · intro h; exact absurd (mem_univ _) h
  · rw [synthEntry_of_not hC]
    symm
    refine sum_eq_zero fun p _ => ?_
    by_contra hne
    have hd := d2G_ne_zero (left_ne_zero_of_mul hne)
    have hs₁ := cond_of_synthEntry_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul hne))
    have hs₂ := cond_of_synthEntry_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
    apply hC
    have := synthCond_append hs₁ hs₂
    simp only at hd
    rw [hd.1, hd.2]
    exact this

/-- **The factorization** `𝒜_{a+c} x = Δ₂ ((𝒜_a ⊗ 𝒜_c)(split x))` (line 661, F42). -/
theorem anaM_split (β β₁ β₂ : ℝ) (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) {S S₁ S₂ : Finset τ}
    {b b₁ b₂ : ℕ} (hS₁ : S ⊆ S₁) (hS₂ : S ⊆ S₂) (hb₁ : b ≤ b₁) (hb₂ : b ≤ b₂) {a c : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (x : VT (nB gr base g) (a + c)) :
    anaM gr base g S b β (a + c) x =
      matCLM (Matrix.of (d2G gr β β₁ β₂))
        (kron (anaM gr base g S₁ b₁ β₁ a) (anaM gr base g S₂ b₂ β₂ c) (splitT x)) := by
  ext q
  rw [anaM_apply, matCLM_apply]
  simp only [Matrix.of_apply, ErrorEst.kron_apply, ent_anaM, splitT]
  rw [← (Fin.appendEquiv a c).sum_comp]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun κ _ => ?_
  have happ : Fin.appendEquiv a c κ = Fin.append κ.1 κ.2 := funext (Fin.appendEquiv_apply a c κ)
  rw [happ, synth_split β β₁ β₂ hβ₁ hβ₂ hS₁ hS₂ hb₁ hb₂ ha hc q.1 q.2 κ.1 κ.2, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  ring

end CommunicationComplexity.SubpolyRank.Construct.Structural
