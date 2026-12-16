import CommunicationComplexity.Bounds.CubeRootRank.PredictionInformation
import CommunicationComplexity.Information.Interfaces

/-!
# Identities of relative entropy and mutual information

Song–Zhang, Lemma "Relative entropy and information" (Lemma 2.1), Parts (b), (c) and the
identity of Part (d). The relative entropy is `klSum ρ π = ∑ ρ_i log(ρ_i / π_i)` and the mutual
information of joint weights `p y z = Pr[Y = y, Z = z]` is `mutualInfo p`
(`PredictionInformation.lean`), both in nats.

* `klSum_prod_chain`, Part (b): the chain rule
  `KL(ρ_XY ‖ π_XY) = KL(ρ_X ‖ π_X) + E_{x∼ρ_X}[KL(ρ_{Y|x} ‖ π_{Y|x})]` when
  `supp ρ ⊆ supp π`, the condition for the divergence to be finite.
* `klSum_prod_eq`, Part (c): `KL(p_YZ ‖ α ⊗ β) = I(Y; Z) + KL(p_Y ‖ α) + KL(p_Z ‖ β)` when
  `supp p_Y ⊆ supp α` and `supp p_Z ⊆ supp β`, the conditions for the three divergences to be
  finite.
* `mutualInfo_eq_entropy_sub`, Part (d): `I(Y; Z) = H(Y) − H(Y | Z)`, with
  `H(Y) = −∑ p_Y log p_Y` and `H(Y | Z) = −∑ p(y, z) log(p(y, z) / p_Z(z))`.
* `mutualInfo_law_eq`: for random variables `A`, `B` on a finite probability space,
  `mutualInfo` of their joint law is `log 2` times `FinDist.mutualInfo μ A B`, the library's
  mutual information in bits. This connects the two information theories of the library.

The identities hold for nonnegative weights: the laws need not have total mass one. In the chain
rule the sum runs over every `x`; a term with `ρ_X(x) = 0` is zero, so this is the expectation
over `ρ_X`.

## Not proved

The second half of Part (a) (data processing) and Part (f) for a general two-valued `B`.

The proof of the main theorem does not import this file. It uses Part (a)'s nonnegativity
(`Terminal.klSum_nonneg`), Part (e) (`mutualInfo_fiberCompose`) and Part (f) for `B = g(Y)`
(`mutualInfo_signObs_le`), and argues directly where the paper cites the other parts.
-/

namespace CommunicationComplexity.CubeRootRank

open Finset

section RelativeEntropy

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- **The chain rule for relative entropy** (Lemma 2.1(b)): for nonnegative joint weights `ρ`,
`π` with `supp ρ ⊆ supp π`,
`KL(ρ_XY ‖ π_XY) = KL(ρ_X ‖ π_X) + ∑_x ρ_X(x) KL(ρ_{Y|x} ‖ π_{Y|x})`. -/
theorem klSum_prod_chain (ρ π : X → Y → ℝ) (hρ : ∀ x y, 0 ≤ ρ x y) (hπ : ∀ x y, 0 ≤ π x y)
    (hfin : ∀ x y, 0 < ρ x y → 0 < π x y) :
    klSum (fun q : X × Y => ρ q.1 q.2) (fun q => π q.1 q.2) =
      klSum (fun x => ∑ y, ρ x y) (fun x => ∑ y, π x y) +
      ∑ x, (∑ y, ρ x y) *
        klSum (fun y => ρ x y / ∑ y', ρ x y') (fun y => π x y / ∑ y', π x y') := by
  rw [klSum, Fintype.sum_prod_type, klSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hX0 : 0 ≤ ∑ y, ρ x y := Finset.sum_nonneg fun y _ => hρ x y
  rcases hX0.eq_or_lt with hX | hX
  · have h0 : ∀ y, ρ x y = 0 := fun y =>
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hρ x y).1 hX.symm y (Finset.mem_univ y)
    simp [h0]
  · have hPX : 0 < ∑ y, π x y := by
      obtain ⟨y, -, hy⟩ := Finset.exists_lt_of_sum_lt
        (by simpa using hX : ∑ _y : Y, (0 : ℝ) < ∑ y, ρ x y)
      exact (hfin x y hy).trans_le
        (Finset.single_le_sum (fun y' _ => hπ x y') (Finset.mem_univ y))
    rw [klSum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases (hρ x y).eq_or_lt with h | h
    · rw [← h]
      ring
    · have hp := hfin x y h
      rw [Real.log_div h.ne' hp.ne', Real.log_div hX.ne' hPX.ne',
        Real.log_div (div_pos h hX).ne' (div_pos hp hPX).ne', Real.log_div h.ne' hX.ne',
        Real.log_div hp.ne' hPX.ne']
      field_simp
      ring

/-- **Relative entropy from a product law** (Lemma 2.1(c)): for nonnegative joint weights `p` of
`(Y, Z)` and weights `α`, `β` with `supp p_Y ⊆ supp α` and `supp p_Z ⊆ supp β`,
`KL(p_YZ ‖ α ⊗ β) = I(Y; Z) + KL(p_Y ‖ α) + KL(p_Z ‖ β)`. -/
theorem klSum_prod_eq (p : Y → Z → ℝ) (α : Y → ℝ) (β : Z → ℝ) (hp : ∀ y z, 0 ≤ p y z)
    (hα : ∀ y, 0 < ∑ z, p y z → 0 < α y) (hβ : ∀ z, 0 < ∑ y, p y z → 0 < β z) :
    klSum (fun q : Y × Z => p q.1 q.2) (fun q => α q.1 * β q.2) =
      mutualInfo p + klSum (fun y => ∑ z, p y z) α + klSum (fun z => ∑ y, p y z) β := by
  have key : ∀ y z, p y z * Real.log (p y z / (α y * β z)) =
      p y z * Real.log (p y z / ((∑ z', p y z') * ∑ y', p y' z)) +
        p y z * Real.log ((∑ z', p y z') / α y) +
        p y z * Real.log ((∑ y', p y' z) / β z) := by
    intro y z
    rcases (hp y z).eq_or_lt with h | h
    · rw [← h]
      ring
    · have hY : 0 < ∑ z', p y z' :=
        h.trans_le (Finset.single_le_sum (fun z' _ => hp y z') (Finset.mem_univ z))
      have hZ : 0 < ∑ y', p y' z :=
        h.trans_le (Finset.single_le_sum (fun y' _ => hp y' z) (Finset.mem_univ y))
      have hA := hα y hY
      have hB := hβ z hZ
      rw [Real.log_div h.ne' (mul_pos hA hB).ne', Real.log_mul hA.ne' hB.ne',
        Real.log_div h.ne' (mul_pos hY hZ).ne', Real.log_mul hY.ne' hZ.ne',
        Real.log_div hY.ne' hA.ne', Real.log_div hZ.ne' hB.ne']
      ring
  have hB : ∑ y, (∑ z, p y z) * Real.log ((∑ z, p y z) / α y) =
      ∑ y, ∑ z, p y z * Real.log ((∑ z', p y z') / α y) :=
    Finset.sum_congr rfl fun y _ => Finset.sum_mul _ _ _
  have hC : ∑ z, (∑ y, p y z) * Real.log ((∑ y, p y z) / β z) =
      ∑ y, ∑ z, p y z * Real.log ((∑ y', p y' z) / β z) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_mul _ _ _
  rw [mutualInfo, klSum, Fintype.sum_prod_type, klSum, klSum, hB, hC,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => key y z

/-- **Mutual information is entropy minus conditional entropy** (Lemma 2.1(d)), in nats: for
nonnegative joint weights `p` of `(Y, Z)`, `I(Y; Z) = H(Y) − H(Y | Z)` with
`H(Y) = −∑_y p_Y(y) log p_Y(y)` and `H(Y | Z) = −∑_{y,z} p(y, z) log(p(y, z) / p_Z(z))`. -/
theorem mutualInfo_eq_entropy_sub (p : Y → Z → ℝ) (hp : ∀ y z, 0 ≤ p y z) :
    mutualInfo p = -∑ y, (∑ z, p y z) * Real.log (∑ z, p y z) -
      -∑ y, ∑ z, p y z * Real.log (p y z / ∑ y', p y' z) := by
  rw [mutualInfo, sub_neg_eq_add, neg_add_eq_sub, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun z _ => ?_
  rcases (hp y z).eq_or_lt with h | h
  · rw [← h]
    ring
  · have hY : 0 < ∑ z', p y z' :=
      h.trans_le (Finset.single_le_sum (fun z' _ => hp y z') (Finset.mem_univ z))
    have hZ : 0 < ∑ y', p y' z :=
      h.trans_le (Finset.single_le_sum (fun y' _ => hp y' z) (Finset.mem_univ y))
    rw [Real.log_div h.ne' (mul_pos hY hZ).ne', Real.log_mul hY.ne' hZ.ne',
      Real.log_div h.ne' hZ.ne']
    ring

end RelativeEntropy

/-! ### The link with the library's mutual information in bits -/

section Bits

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The first marginal of the law of a pair. -/
theorem law_fst_eq_sum (μ : FinDist Ω) (A : Ω → α) (B : Ω → β) (a : α) :
    (μ.law A).prob a = ∑ b, (μ.law fun ω => (A ω, B ω)).prob (a, b) := by
  simp only [FinDist.law_prob, Prod.mk.injEq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [ite_and]

omit [DecidableEq α] [DecidableEq β] in
/-- `∑_b q_b ∑_a η(p_{ab} / q_b) = −∑_{a,b} p_{ab} log(p_{ab} / q_b)` for nonnegative `p` with
`q_b = ∑_a p_{ab}`, where `η(t) = −t log t`. -/
theorem sum_mul_sum_negMulLog_div {p : α → β → ℝ} (hp : ∀ a b, 0 ≤ p a b) :
    ∑ b, (∑ a, p a b) * ∑ a, Real.negMulLog (p a b / ∑ a', p a' b) =
      -∑ a, ∑ b, p a b * Real.log (p a b / ∑ a', p a' b) := by
  rw [Finset.sum_comm (f := fun a b => p a b * Real.log (p a b / ∑ a', p a' b)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hq : 0 ≤ ∑ a', p a' b := Finset.sum_nonneg fun a' _ => hp a' b
  rcases hq.eq_or_lt with h | h
  · have h0 : p a b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => hp a' b).1 h.symm a (Finset.mem_univ a)
    rw [← h, h0]
    simp
  · rw [Real.negMulLog]
    field_simp

/-- **The two mutual informations agree**: for random variables `A`, `B` on a finite
probability space, the mutual information in nats of their joint law is `log 2` times the
library's mutual information `FinDist.mutualInfo μ A B = H(A) − H(A | B)` in bits. -/
theorem mutualInfo_law_eq (μ : FinDist Ω) (A : Ω → α) (B : Ω → β) :
    mutualInfo (fun a b => (μ.law fun ω => (A ω, B ω)).prob (a, b)) =
      Real.log 2 * μ.mutualInfo A B := by
  set p : α → β → ℝ := fun a b => (μ.law fun ω => (A ω, B ω)).prob (a, b) with hpdef
  have hp : ∀ a b, 0 ≤ p a b := fun a b => FinDist.nonneg _ _
  have hA : ∀ a, (μ.law A).prob a = ∑ b, p a b := fun a => law_fst_eq_sum μ A B a
  have hB : ∀ b, (μ.law B).prob b = ∑ a, p a b := fun b => FinDist.law_snd μ A B b
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h1 : Real.log 2 * (μ.law A).entropy =
      -∑ a, (∑ b, p a b) * Real.log (∑ b, p a b) := by
    rw [FinDist.entropy, CommunicationComplexity.shannon, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_div_cancel₀ _ hl2, Real.negMulLog, hA, neg_mul]
  have h2 : Real.log 2 * FinDist.condEntropy μ A B =
      -∑ a, ∑ b, p a b * Real.log (p a b / ∑ a', p a' b) := by
    rw [← sum_mul_sum_negMulLog_div hp, FinDist.condEntropy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [CommunicationComplexity.shannon, hB, ← mul_assoc, mul_comm (Real.log 2), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_div_cancel₀ _ hl2]
  rw [mutualInfo_eq_entropy_sub p hp, FinDist.mutualInfo_eq, mul_sub, h1, h2]

end Bits

end CommunicationComplexity.CubeRootRank
