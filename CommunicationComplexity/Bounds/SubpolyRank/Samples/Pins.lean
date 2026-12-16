import CommunicationComplexity.Bounds.SubpolyRank.Samples.Basic

/-!
# Lemma 4.1 (two samples): the parts of the proof, pinned

The proof of Luo's Lemma 4.1 (§5 of *A Subpolynomial Bound for the Log-Rank Problem*, Hexagon
2612.02635v1) splits into the following statements. Each is a `Prop`-valued definition; the
`*_iff` theorems restate them by `Iff.rfl`. `Samples/Assembly.lean` proves `TwoSamples` from them.

* `EntropyRestriction` (§5.1, first paragraph and (5.1)): every list in the unit ball and every
  `K > 0` have an event `S` of mass at least `e^{-K ln(1 + d)}`, `d` the dimension of the span
  of the list, on which the conditioned law is `Regular` at `K`. Proved in
  `Samples/Entropy.lean`.
* `MgfOfRegular` (§5.1, (5.2)): regularity at `K` gives the exponential moment bound
  `MgfBound` at `K`. Proved in `Samples/Mgf.lean`.
* `LowRankProjection` (§5.2): if a law with the exponential moment bound at `k` has a test with
  independent response at most `1/k` and repeated response above `k^{-1/1024}`, then the data
  `Core κ N` of (5.3)–(5.4) exist, with `κ = k^{1/4}` and `N = 2 + 2 d₀`.
* `CoreFalse` (§§5.3–5.5): for large `κ` and `ln N ≤ 1.6·10⁻⁷ (ln κ)²` the data `Core κ N`
  cannot exist. It is split further:
  * `SymmBound` (§5.3, the last bound of (5.5)): `‖Π q‖² ≤ (1 - (l/t)²)^{1 - X}` for the
    symmetrization `Π` of the two groups of `t` slots and the vector `q` of the witness, whenever
    `‖C‖_HS² ≤ X` and `l < t`;
  * `TailBound` (§5.4, (5.6)): the spectral law of `X_s = -log R_s` at `y^{⊗s}` has tails
    `2 exp(1 - a / (8 L₀ √s))`, `L₀ = ln(n/ε)`;
  * `Comparison` (§5.5): `SymmBound` and `TailBound` give `CoreFalse`.

The hypothesis `ln N ≤ 1.6·10⁻⁷ (ln κ)²` of `CoreFalse` is the hypothesis `ln N ≤ 10⁻⁸ (ln k)²`
of Lemma 4.1 at `k = κ⁴`.

## Objects of §§5.3–5.4

* `symmT t x`: the symmetrizer `Π` on `(W^{⊗t}) ⊗ (W^{⊗t})`, `W = ℝ^{α × β}`, averaging over
  whole-slot permutations `σ`, `τ` of the two groups separately:
  `(Π x)(κ₁, κ₂) = (t!)^{-2} ∑_{σ,τ} x(κ₁ ∘ σ, κ₂ ∘ τ)`.
* `qvec t l ξ υ C`: the paper's `q_i`. In `w = (ξ ⊗ υ)^{⊗2t}` the tested pair of factors of
  slot `r < l` (the first index of slot `r` of group one and the second index of slot `r` of
  group two) is replaced by `vec(C)`.
* `mixPow π z ε s`: `R_s = E_{i∼π} ((1 - ε) z_i z_i^T + ε I/n)^{⊗s}`, `n = |W|`, as a matrix
  indexed by `Fin s → W`; `tpowv s y = y^{⊗s}`.
-/

namespace CommunicationComplexity.SubpolyRank.Samples

open Matrix

/-! ### §5.1 -/

/-- **§5.1, the entropy restriction.** For every list `v` in the unit ball and every `K > 0`
there is an event `S` of mass at least `e^{-K ln(1 + d)}`, `d = dim span{v_y}`, on which the
conditioned law satisfies (5.1) at `K`. -/
def EntropyRestriction : Prop :=
  ∀ (Y : Type) [Fintype Y] (p : FinDist Y) (κ : Type) [Fintype κ] [DecidableEq κ]
    (v : Y → κ → ℝ), (∀ y, v y ⬝ᵥ v y ≤ 1) → ∀ K : ℝ, 0 < K →
    ∃ (S : Set Y) (hS : 0 < p.eventMass S),
      Real.exp (-(K * Real.log (1 + (Module.finrank ℝ (Submodule.span ℝ (Set.range v)) : ℝ)))) ≤
        p.eventMass S ∧
      Regular (p.cond S hS) v K

theorem entropyRestriction_iff :
    EntropyRestriction ↔
      ∀ (Y : Type) [Fintype Y] (p : FinDist Y) (κ : Type) [Fintype κ] [DecidableEq κ]
        (v : Y → κ → ℝ), (∀ y, v y ⬝ᵥ v y ≤ 1) → ∀ K : ℝ, 0 < K →
        ∃ (S : Set Y) (hS : 0 < p.eventMass S),
          Real.exp (-(K * Real.log (1 + (Module.finrank ℝ (Submodule.span ℝ (Set.range v)) : ℝ))))
            ≤ p.eventMass S ∧
          Regular (p.cond S hS) v K :=
  Iff.rfl

/-- **§5.1, (5.2).** For a list in the unit ball, (5.1) at `K > 0` gives the exponential
moment bound at `K`. -/
def MgfOfRegular : Prop :=
  ∀ (Y : Type) [Fintype Y] (p : FinDist Y) (κ : Type) [Fintype κ] [DecidableEq κ]
    (v : Y → κ → ℝ), (∀ y, v y ⬝ᵥ v y ≤ 1) → ∀ K : ℝ, 0 < K → Regular p v K → MgfBound p v K

theorem mgfOfRegular_iff :
    MgfOfRegular ↔
      ∀ (Y : Type) [Fintype Y] (p : FinDist Y) (κ : Type) [Fintype κ] [DecidableEq κ]
        (v : Y → κ → ℝ), (∀ y, v y ⬝ᵥ v y ≤ 1) → ∀ K : ℝ, 0 < K → Regular p v K →
          MgfBound p v K :=
  Iff.rfl

/-! ### §5.2 -/

/-- **§5.2, finding a low-rank projection.** For large `k`: let `u` be a list in the unit ball
with `d₀ = dim span{u_y}` and `ln(2 + 2 d₀) ≤ 10⁻⁸ (ln k)²`, under a law `p` with the
exponential moment bound (5.2) at `k`. If a test `0 ⪯ M ⪯ I` on the tensor square has
independent response at most `1/k` and repeated response above `k^{-1/1024}`, then the data
`Core κ N` of (5.3)–(5.4) exist, with `κ = k^{1/4}` and `N = 2 + 2 d₀`. -/
def LowRankProjection : Prop :=
  ∃ k₀ : ℝ, ∀ k : ℝ, k₀ ≤ k →
    ∀ (Y : Type) [Fintype Y] (p : FinDist Y) (ι : Type) [Fintype ι] [DecidableEq ι]
      (u : Y → ι → ℝ), (∀ y, u y ⬝ᵥ u y ≤ 1) →
      Real.log (2 + 2 * (Module.finrank ℝ (Submodule.span ℝ (Set.range u)) : ℝ)) ≤
        1e-8 * Real.log k ^ 2 →
      MgfBound p u k →
      ∀ M : Matrix (ι × ι) (ι × ι) ℝ, IsContr M →
        ∑ y, ∑ y', p.prob y * p.prob y' * quad M (tv (u y) (u y')) ≤ k⁻¹ →
        k ^ (-(1 / 1024 : ℝ)) < ∑ y, p.prob y * quad M (tv (u y) (u y)) →
        Nonempty (Core (k ^ (1 / 4 : ℝ))
          (2 + 2 * (Module.finrank ℝ (Submodule.span ℝ (Set.range u)) : ℝ)))

theorem lowRankProjection_iff :
    LowRankProjection ↔
      ∃ k₀ : ℝ, ∀ k : ℝ, k₀ ≤ k →
        ∀ (Y : Type) [Fintype Y] (p : FinDist Y) (ι : Type) [Fintype ι] [DecidableEq ι]
          (u : Y → ι → ℝ), (∀ y, u y ⬝ᵥ u y ≤ 1) →
          Real.log (2 + 2 * (Module.finrank ℝ (Submodule.span ℝ (Set.range u)) : ℝ)) ≤
            1e-8 * Real.log k ^ 2 →
          MgfBound p u k →
          ∀ M : Matrix (ι × ι) (ι × ι) ℝ, IsContr M →
            ∑ y, ∑ y', p.prob y * p.prob y' * quad M (tv (u y) (u y')) ≤ k⁻¹ →
            k ^ (-(1 / 1024 : ℝ)) < ∑ y, p.prob y * quad M (tv (u y) (u y)) →
            Nonempty (Core (k ^ (1 / 4 : ℝ))
              (2 + 2 * (Module.finrank ℝ (Submodule.span ℝ (Set.range u)) : ℝ))) :=
  Iff.rfl

/-! ### §§5.3–5.5 -/

/-- **§§5.3–5.5.** For large `κ`, `N ≥ 2` and `ln N ≤ 1.6·10⁻⁷ (ln κ)²`, there are no data
`Core κ N`. -/
def CoreFalse : Prop :=
  ∃ κ₀ : ℝ, ∀ κ : ℝ, κ₀ ≤ κ → ∀ N : ℝ, 2 ≤ N → Real.log N ≤ 1.6e-7 * Real.log κ ^ 2 →
    Core κ N → False

theorem coreFalse_iff :
    CoreFalse ↔
      ∃ κ₀ : ℝ, ∀ κ : ℝ, κ₀ ≤ κ → ∀ N : ℝ, 2 ≤ N → Real.log N ≤ 1.6e-7 * Real.log κ ^ 2 →
        Core κ N → False :=
  Iff.rfl

section Tensors

variable {α β W : Type*}

/-- The symmetrizer `Π` of §5.3 on `(W^{⊗t}) ⊗ (W^{⊗t})`: the average over whole-slot
permutations of the two groups separately, `(Π x)(κ₁, κ₂) = (t!)^{-2} ∑_{σ,τ} x(κ₁ ∘ σ, κ₂ ∘ τ)`. -/
noncomputable def symmT (t : ℕ) (x : (Fin t → W) × (Fin t → W) → ℝ) :
    (Fin t → W) × (Fin t → W) → ℝ :=
  fun κ => ((t.factorial : ℝ) ^ 2)⁻¹ *
    ∑ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t), x (κ.1 ∘ σ, κ.2 ∘ τ)

theorem symmT_apply (t : ℕ) (x : (Fin t → W) × (Fin t → W) → ℝ)
    (κ : (Fin t → W) × (Fin t → W)) :
    symmT t x κ = ((t.factorial : ℝ) ^ 2)⁻¹ *
      ∑ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t), x (κ.1 ∘ σ, κ.2 ∘ τ) := rfl

/-- The paper's `q_i` (§5.3) on `(W^{⊗t}) ⊗ (W^{⊗t})`, `W = ℝ^{α × β}`: the tensor
`w = (ξ ⊗ υ)^{⊗2t}` with the tested pair of factors of each slot `r < l` (the first index of slot
`r` of group one, the second index of slot `r` of group two) replaced by `vec(C)`. -/
def qvec (t l : ℕ) (ξ : α → ℝ) (υ : β → ℝ) (C : Matrix α β ℝ) :
    (Fin t → α × β) × (Fin t → α × β) → ℝ :=
  fun κ => ∏ r : Fin t,
    if (r : ℕ) < l then C (κ.1 r).1 (κ.2 r).2 * υ (κ.1 r).2 * ξ (κ.2 r).1
    else ξ (κ.1 r).1 * υ (κ.1 r).2 * (ξ (κ.2 r).1 * υ (κ.2 r).2)

theorem qvec_apply (t l : ℕ) (ξ : α → ℝ) (υ : β → ℝ) (C : Matrix α β ℝ)
    (κ : (Fin t → α × β) × (Fin t → α × β)) :
    qvec t l ξ υ C κ = ∏ r : Fin t,
      if (r : ℕ) < l then C (κ.1 r).1 (κ.2 r).2 * υ (κ.1 r).2 * ξ (κ.2 r).1
      else ξ (κ.1 r).1 * υ (κ.1 r).2 * (ξ (κ.2 r).1 * υ (κ.2 r).2) := rfl

/-- `y^{⊗s}`. -/
def tpowv (s : ℕ) (y : W → ℝ) : (Fin s → W) → ℝ := fun κ => ∏ r, y (κ r)

theorem tpowv_apply (s : ℕ) (y : W → ℝ) (κ : Fin s → W) : tpowv s y κ = ∏ r, y (κ r) := rfl

variable [Fintype W] [DecidableEq W]

/-- `R_s = E_{i∼π} ((1 - ε) z_i z_i^T + ε I/n)^{⊗s}` (§5.4), `n = |W|`. -/
noncomputable def mixPow {Z : Type*} [Fintype Z] (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ)
    (s : ℕ) : Matrix (Fin s → W) (Fin s → W) ℝ :=
  Matrix.of fun κ κ' => ∑ i, π.prob i *
    ∏ r, ((1 - ε) * z i (κ r) * z i (κ' r) + if κ r = κ' r then ε / Fintype.card W else 0)

theorem mixPow_apply {Z : Type*} [Fintype Z] (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ) (s : ℕ)
    (κ κ' : Fin s → W) :
    mixPow π z ε s κ κ' = ∑ i, π.prob i *
      ∏ r, ((1 - ε) * z i (κ r) * z i (κ' r) + if κ r = κ' r then ε / Fintype.card W else 0) :=
  rfl

theorem isHermitian_mixPow {Z : Type*} [Fintype Z] (π : FinDist Z) (z : Z → W → ℝ) (ε : ℝ)
    (s : ℕ) : (mixPow π z ε s).IsHermitian := by
  ext κ κ'
  simp only [conjTranspose_apply, star_trivial, mixPow_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [eq_comm (a := κ' r)]
  ring

end Tensors

/-- **§5.3, the last bound of (5.5).** For a witness `C υ = ξ`, `C^T ξ = υ` with unit `ξ`, `υ`
and `‖C‖_op ≤ 1`, and `l < t`, `X ≥ ‖C‖_HS²`: `‖Π q‖² ≤ (1 - (l/t)²)^{1 - X}`. -/
def SymmBound : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] (ξ : α → ℝ) (υ : β → ℝ) (C : Matrix α β ℝ),
    ξ ⬝ᵥ ξ = 1 → υ ⬝ᵥ υ = 1 → C *ᵥ υ = ξ → Cᵀ *ᵥ ξ = υ →
    (∀ x : β → ℝ, (C *ᵥ x) ⬝ᵥ (C *ᵥ x) ≤ x ⬝ᵥ x) →
    ∀ t l : ℕ, l < t → ∀ X : ℝ, ∑ a, ∑ b, C a b ^ 2 ≤ X →
      symmT t (qvec t l ξ υ C) ⬝ᵥ symmT t (qvec t l ξ υ C) ≤
        (1 - ((l : ℝ) / t) ^ 2) ^ (1 - X)

theorem symmBound_iff :
    SymmBound ↔
      ∀ (α β : Type) [Fintype α] [Fintype β] (ξ : α → ℝ) (υ : β → ℝ) (C : Matrix α β ℝ),
        ξ ⬝ᵥ ξ = 1 → υ ⬝ᵥ υ = 1 → C *ᵥ υ = ξ → Cᵀ *ᵥ ξ = υ →
        (∀ x : β → ℝ, (C *ᵥ x) ⬝ᵥ (C *ᵥ x) ≤ x ⬝ᵥ x) →
        ∀ t l : ℕ, l < t → ∀ X : ℝ, ∑ a, ∑ b, C a b ^ 2 ≤ X →
          symmT t (qvec t l ξ υ C) ⬝ᵥ symmT t (qvec t l ξ υ C) ≤
            (1 - ((l : ℝ) / t) ^ 2) ^ (1 - X) :=
  Iff.rfl

/-- **§5.4, (5.6).** Let `z_i` lie in the unit ball for the labels of positive mass, `0 < ε < 1`
and `L₀ = ln(n/ε) ≥ 1`, `n = |W|`. Write `R_s = U diag(r) U^T` (Mathlib's orthonormal
eigenbasis; `R_s ⪰ (ε/n)^s I`, so every `r_k > 0`), so that `X_s = -log R_s` has eigenvalues
`x_k = -ln r_k`. The spectral law of `X_s` at `v = y^{⊗s}`, `y` a unit vector, gives `x_k` the
weight `c_k² = ((U^T v)_k)²`; its mean is `m = ⟨v, X_s v⟩`. Then for `a ≥ 0`,
`Pr_v{|X_s - m| > a} ≤ 2 exp(1 - a / (8 L₀ √s))`. -/
def TailBound : Prop :=
  ∀ (Z W : Type) [Fintype Z] [Fintype W] [DecidableEq W] [Nonempty W] (π : FinDist Z)
    (z : Z → W → ℝ), (∀ i, 0 < π.prob i → z i ⬝ᵥ z i ≤ 1) →
    ∀ ε : ℝ, 0 < ε → ε < 1 → 1 ≤ Real.log (Fintype.card W / ε) →
    ∀ s : ℕ, 1 ≤ s → ∀ y : W → ℝ, y ⬝ᵥ y = 1 → ∀ a : ℝ, 0 ≤ a →
      let h := isHermitian_mixPow π z ε s
      let c : (Fin s → W) → ℝ := (h.eigenvectorUnitary : Matrix (Fin s → W) (Fin s → W) ℝ)ᵀ *ᵥ
        tpowv s y
      let x : (Fin s → W) → ℝ := fun k => -Real.log (h.eigenvalues k)
      let m : ℝ := ∑ k, c k ^ 2 * x k
      ∑ k, (if a < |x k - m| then c k ^ 2 else 0) ≤
        2 * Real.exp (1 - a / (8 * Real.log (Fintype.card W / ε) * Real.sqrt s))

theorem tailBound_iff :
    TailBound ↔
      ∀ (Z W : Type) [Fintype Z] [Fintype W] [DecidableEq W] [Nonempty W] (π : FinDist Z)
        (z : Z → W → ℝ), (∀ i, 0 < π.prob i → z i ⬝ᵥ z i ≤ 1) →
        ∀ ε : ℝ, 0 < ε → ε < 1 → 1 ≤ Real.log (Fintype.card W / ε) →
        ∀ s : ℕ, 1 ≤ s → ∀ y : W → ℝ, y ⬝ᵥ y = 1 → ∀ a : ℝ, 0 ≤ a →
          let h := isHermitian_mixPow π z ε s
          let c : (Fin s → W) → ℝ :=
            (h.eigenvectorUnitary : Matrix (Fin s → W) (Fin s → W) ℝ)ᵀ *ᵥ tpowv s y
          let x : (Fin s → W) → ℝ := fun k => -Real.log (h.eigenvalues k)
          let m : ℝ := ∑ k, c k ^ 2 * x k
          ∑ k, (if a < |x k - m| then c k ^ 2 else 0) ≤
            2 * Real.exp (1 - a / (8 * Real.log (Fintype.card W / ε) * Real.sqrt s)) :=
  Iff.rfl

/-- **§5.5, comparing the two experiments.** The bounds (5.5) of §5.3 and (5.6) of §5.4 rule
out the data `Core κ N` for large `κ`: the comparison (5.7), the choice of a common scale `t`,
the projections `U`, `V` and the final contradiction. -/
def Comparison : Prop := SymmBound → TailBound → CoreFalse

theorem comparison_iff : Comparison ↔ (SymmBound → TailBound → CoreFalse) := Iff.rfl

/-- §§5.3–5.5 from their three parts. -/
theorem coreFalse_of_parts (h3 : SymmBound) (h4 : TailBound) (h5 : Comparison) : CoreFalse :=
  h5 h3 h4

end CommunicationComplexity.SubpolyRank.Samples
