import CommunicationComplexity.Randomized.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.BigOperators.Field

/-!
# Yao's principle: the hard direction (finite minimax)

For finite input spaces:
* `hasPublicCoin_of_forall_hasDistributional`: if every input distribution `ν` supported on valid
  inputs admits a deterministic protocol of cost `≤ c` with `ν`-error `≤ ε`, then some public-coin
  protocol of cost `≤ c` has worst-case error `≤ ε`;
* `hasPublicCoin_iff_forall_hasDistributional`: with coin fixing
  (`HasPublicCoinProtocol.hasDistributional`), this is an equivalence.

**Proof.** The error vector of a protocol records, for each input, whether it is wrong. Protocols
of depth `≤ c` have finitely many error vectors, so their convex hull `K` is compact. Suppose no
mixture of them has error `≤ ε` on every valid input. Then `K` misses the closed convex set
`C = {v | v p ≤ ε for every valid p}`. A separating functional `f = ∑ φ_p v_p` exists by the
geometric Hahn–Banach theorem.
* Because `C` is unbounded below in each coordinate, every `φ_p ≤ 0`.
* Because `C` is unconstrained at invalid inputs, `φ_p = 0` there.
* Normalizing `-φ` gives a distribution supported on valid inputs, under which every protocol of
  depth `≤ c` has error `> ε`.
-/

namespace CommunicationComplexity

open Protocol

variable {X Y : Type*} [Fintype X] [Fintype Y] {P : Problem X Y}

/-- The error vector of `π`: entry `(x, y)` is `1` if `π` is wrong there and `0` otherwise. -/
noncomputable def errVec (P : Problem X Y) (π : Protocol X Y Bool) : X × Y → ℝ :=
  fun p => wrong P (π.run p.1 p.2) p.1 p.2

omit [Fintype X] [Fintype Y] in
/-- A mixture of protocols of depth `≤ c`, with weights `w` on their error vectors, is a
public-coin protocol. Its error at `(x, y)` is the mixed error vector at `(x, y)`. -/
theorem hasPublicCoin_of_mixture {ε : ℝ} {c : ℕ} (S : Finset (X × Y → ℝ))
    (prot : (X × Y → ℝ) → Protocol X Y Bool)
    (hdepth : ∀ s ∈ S, (prot s).depth ≤ c) (hvec : ∀ s ∈ S, errVec P (prot s) = s)
    (w : (X × Y → ℝ) → ℝ) (hw0 : ∀ s ∈ S, 0 ≤ w s) (hw1 : ∑ s ∈ S, w s = 1)
    (hε : ∀ x y, (x, y) ∈ P.domain → ∑ s ∈ S, w s * s (x, y) ≤ ε) :
    HasPublicCoinProtocol P ε c := by
  let σ : Fin S.card ≃ S := S.equivFin.symm
  have hsum : ∀ g : (X × Y → ℝ) → ℝ, ∑ r, g (σ r) = ∑ s ∈ S, g s := fun g => by
    rw [Equiv.sum_comp σ (fun s : S => g s)]
    exact Finset.sum_coe_sort S g
  let μ : FinDist (Fin S.card) :=
    { prob := fun r => w (σ r)
      nonneg := fun r => hw0 _ (σ r).2
      sum_eq_one := by rw [hsum w]; exact hw1 }
  refine ⟨S.card, μ, fun r => prot (σ r), fun r _ => hdepth _ (σ r).2, fun x y hv => ?_⟩
  have herr : errProb P μ (fun r => prot (σ r)) x y = ∑ s ∈ S, w s * s (x, y) := by
    unfold errProb
    rw [← hsum (fun s => w s * s (x, y))]
    refine Finset.sum_congr rfl fun r _ => ?_
    have := congrFun (hvec _ (σ r).2) (x, y)
    simp only [errVec] at this
    simp only [μ, this]
  rw [herr]
  exact hε x y hv

/-- **Yao's principle, hard direction.** For finite input spaces, if every distribution supported
on valid inputs has a deterministic protocol of cost `≤ c` and distributional error `≤ ε`, then
there is a public-coin protocol of cost `≤ c` and worst-case error `≤ ε`. -/
theorem hasPublicCoin_of_forall_hasDistributional {ε : ℝ} {c : ℕ}
    (h : ∀ ν : FinDist (X × Y), (∀ p, ν.prob p ≠ 0 → p ∈ P.domain) →
      HasDistributionalProtocol P ν ε c) :
    HasPublicCoinProtocol P ε c := by
  classical
  by_contra hno
  -- The finite set of error vectors of protocols of depth `≤ c`.
  let Sset : Set (X × Y → ℝ) := {s | ∃ π : Protocol X Y Bool, π.depth ≤ c ∧ errVec P π = s}
  have hfin : Sset.Finite := by
    refine (Set.finite_range fun g : X × Y → Bool => fun p => wrong P (g p) p.1 p.2).subset ?_
    rintro s ⟨π, -, rfl⟩
    exact ⟨fun p => π.run p.1 p.2, rfl⟩
  let S : Finset (X × Y → ℝ) := hfin.toFinset
  have hS : (S : Set (X × Y → ℝ)) = Sset := hfin.coe_toFinset
  have hmemS : ∀ π : Protocol X Y Bool, π.depth ≤ c → errVec P π ∈ S := fun π hπ => by
    rw [← Finset.mem_coe, hS]
    exact ⟨π, hπ, rfl⟩
  let prot : (X × Y → ℝ) → Protocol X Y Bool := fun s =>
    if hs : ∃ π : Protocol X Y Bool, π.depth ≤ c ∧ errVec P π = s then hs.choose else output true
  have hprot : ∀ s ∈ S, (prot s).depth ≤ c ∧ errVec P (prot s) = s := fun s hs => by
    rw [← Finset.mem_coe, hS] at hs
    simp only [prot]
    split_ifs with h'
    · exact h'.choose_spec
    · exact absurd hs h'
  -- The two convex sets.
  let K : Set (X × Y → ℝ) := convexHull ℝ (S : Set (X × Y → ℝ))
  let C : Set (X × Y → ℝ) := {v | ∀ p ∈ P.domain, v p ≤ ε}
  have hKconv : Convex ℝ K := convex_convexHull ℝ _
  have hKcomp : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  have hCconv : Convex ℝ C := by
    intro u hu v hv a b ha hb hab p hp
    have h1 := hu p hp
    have h2 := hv p hp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  have hCclosed : IsClosed C := by
    have : C = ⋂ p ∈ P.domain, {v : X × Y → ℝ | v p ≤ ε} := by
      ext v
      simp [C]
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_le (continuous_apply p) continuous_const
  have hdisj : Disjoint K C := by
    refine Set.disjoint_left.2 fun v hvK hvC => hno ?_
    obtain ⟨w, hw0, hw1, hwv⟩ := Finset.mem_convexHull'.1 hvK
    refine hasPublicCoin_of_mixture S prot (fun s hs => (hprot s hs).1)
      (fun s hs => (hprot s hs).2) w hw0 hw1 fun x y hv => ?_
    have := hvC (x, y) hv
    rw [← hwv] at this
    simpa [Finset.sum_apply, smul_eq_mul] using this
  obtain ⟨f, u, v', hfK, huv, hfC⟩ :=
    geometric_hahn_banach_compact_closed hKconv hKcomp hCconv hCclosed hdisj
  -- Coordinates of the separating functional.
  let δ : X × Y → (X × Y → ℝ) := fun p q => if p = q then 1 else 0
  let φ : X × Y → ℝ := fun p => f (δ p)
  have hf : ∀ z, f z = ∑ p, z p * φ p := fun z => by
    have := LinearMap.pi_apply_eq_sum_univ (f : (X × Y → ℝ) →ₗ[ℝ] ℝ) z
    simpa [smul_eq_mul, φ, δ] using this
  let b₀ : X × Y → ℝ := fun _ => ε
  have hb₀ : b₀ ∈ C := fun p _ => le_rfl
  have hfb₀ := hfC b₀ hb₀
  have hφ_le : ∀ p, φ p ≤ 0 := by
    intro p
    by_contra hp
    push Not at hp
    set t := (f b₀ - v') / φ p + 1 with ht
    have ht0 : 0 ≤ t := by
      have : 0 ≤ (f b₀ - v') / φ p := div_nonneg (by linarith) hp.le
      linarith
    have hbC : b₀ - t • δ p ∈ C := by
      intro q _
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, b₀, δ]
      split_ifs <;> nlinarith
    have hfb := hfC _ hbC
    rw [map_sub, map_smul, smul_eq_mul] at hfb
    have : t * φ p = f b₀ - v' + φ p := by
      rw [ht, add_mul, div_mul_cancel₀ _ hp.ne', one_mul]
    change v' < f b₀ - t * φ p at hfb
    linarith
  have hφ_off : ∀ p, p ∉ P.domain → φ p = 0 := by
    intro p hpD
    refine le_antisymm (hφ_le p) ?_
    by_contra hp
    push Not at hp
    set t := (f b₀ - v') / (-φ p) + 1 with ht
    have hnφ : 0 < -φ p := by linarith
    have ht0 : 0 ≤ t := by
      have : 0 ≤ (f b₀ - v') / (-φ p) := div_nonneg (by linarith) hnφ.le
      linarith
    have hbC : b₀ + t • δ p ∈ C := by
      intro q hq
      have hpq : p ≠ q := fun h => hpD (h ▸ hq)
      simp [b₀, δ, hpq]
    have hfb := hfC _ hbC
    rw [map_add, map_smul, smul_eq_mul] at hfb
    have : t * (-φ p) = f b₀ - v' + (-φ p) := by
      rw [ht, add_mul, div_mul_cancel₀ _ hnφ.ne', one_mul]
    change v' < f b₀ + t * φ p at hfb
    linarith
  -- The total weight.
  set W := ∑ p, -φ p with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun p _ => neg_nonneg.2 (hφ_le p)
  have hfb₀' : f b₀ = -ε * W := by
    rw [hf, hW, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  -- A protocol of depth `0` exists, so `K` is nonempty.
  have hs₀ : errVec P (output true) ∈ K :=
    subset_convexHull ℝ _ (Finset.mem_coe.2 (hmemS _ (by simp [depth])))
  rcases hW0.lt_or_eq with hWpos | hWzero
  · -- Normalize `-φ` into a distribution supported on valid inputs.
    let ν : FinDist (X × Y) :=
      { prob := fun p => -φ p / W
        nonneg := fun p => div_nonneg (neg_nonneg.2 (hφ_le p)) hW0
        sum_eq_one := by rw [← Finset.sum_div, ← hW, div_self hWpos.ne'] }
    have hsupp : ∀ p, ν.prob p ≠ 0 → p ∈ P.domain := fun p hp => by
      by_contra hpD
      apply hp
      change -φ p / W = 0
      rw [hφ_off p hpD, neg_zero, zero_div]
    obtain ⟨-, π, hd, herr⟩ := h ν hsupp
    have hπK : errVec P π ∈ K := subset_convexHull ℝ _ (Finset.mem_coe.2 (hmemS π hd))
    have hfπ := hfK _ hπK
    have hfs : f (errVec P π) = -W * distErr P ν π := by
      rw [hf, distErr, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [errVec, ν]
      field_simp
    rw [hfs] at hfπ
    rw [hfb₀'] at hfb₀
    have : ε * W < distErr P ν π * W := by nlinarith
    have := (mul_lt_mul_iff_of_pos_right hWpos).1 this
    linarith
  · -- Zero weight: the functional vanishes, contradicting strict separation.
    have hφ0 : ∀ p, φ p = 0 := fun p => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => neg_nonneg.2 (hφ_le q)).1
        (by rw [← hW, hWzero]) p (Finset.mem_univ p)
      linarith
    have h1 := hfK _ hs₀
    rw [hf] at h1
    simp only [hφ0, mul_zero, Finset.sum_const_zero] at h1
    rw [hfb₀', ← hWzero, mul_zero] at hfb₀
    linarith

/-- **Yao's principle (finite minimax).** For finite input spaces, public-coin protocols of cost
`≤ c` with worst-case error `≤ ε` exist exactly when every distribution supported on valid inputs
admits a deterministic protocol of cost `≤ c` with distributional error `≤ ε`. -/
theorem hasPublicCoin_iff_forall_hasDistributional {ε : ℝ} {c : ℕ} :
    HasPublicCoinProtocol P ε c ↔ ∀ ν : FinDist (X × Y), (∀ p, ν.prob p ≠ 0 → p ∈ P.domain) →
      HasDistributionalProtocol P ν ε c :=
  ⟨fun h ν hν => h.hasDistributional ν hν, hasPublicCoin_of_forall_hasDistributional⟩

end CommunicationComplexity
