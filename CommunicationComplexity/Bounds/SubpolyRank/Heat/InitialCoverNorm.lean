import CommunicationComplexity.Bounds.SubpolyRank.Heat.InitialFock

/-!
# The norm of a cover tensor

For an ordered cover `I ∪ J = [s]` (Luo, §3.1, lines 255–259 of the source), the tensor
`coverT A I J x y` places `x` on the slots of `I`, `y` on those of `J`, and multiplies by `μ₀` on
`I ∩ J`. The bound of the omitted covers (lines 430–431) uses that this costs at most `4^{|I∩J|}`.
We prove the cruder `‖coverT A I J x y‖ ≤ 4^s ‖x‖ ‖y‖` (`norm_coverT_le`), which is enough for
(3.9), as follows.

* `sum_sq_kron_le`: if a matrix `K` has `‖K w‖² ≤ C ‖w‖²`, then its `d`-fold Kronecker power
  has `‖K^{⊗d} v‖² ≤ C^d ‖v‖²` (induction on `d`, slicing off the first slot).
* `norm_slotMul_le`: the slotwise product `(V⁺)^{⊗s} × (V⁺)^{⊗s} → (V⁺)^{⊗s}` is the `s`-fold
  Kronecker power of the multiplication of `V⁺`, which has norm at most four on the Hilbert
  tensor product (`HeatAlg.norm_mul_le`); so `‖x · y‖ ≤ 4^s ‖x‖ ‖y‖`.
* `coverT_eq_slotMul`: a cover tensor is the restriction to `V^{⊗s}` of the slotwise product of
  `x` placed on `I` and `y` placed on `J`, with the unit `1` on the other slots (`place`): on a
  slot of `I \ J` the product is `e_i · 1 = e_i`, on `J \ I` it is `1 · e_j = e_j`, and off
  `I ∪ J` it is `1 · 1 = 1`, which has no `V`-component.
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Initial

open Finset
open scoped InnerProductSpace

variable {n : ℕ}

/-! ### Kronecker powers -/

theorem sum_fun_succ {M : Type*} [AddCommMonoid M] {α : Type*} [Fintype α] {d : ℕ}
    (F : (Fin (d + 1) → α) → M) :
    ∑ a, F a = ∑ a₀, ∑ a' : Fin d → α, F (Fin.cons a₀ a') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => α)) _ _ fun x => rfl).symm

/-- **Kronecker powers**: if `‖K w‖² ≤ C ‖w‖²` for all `w`, then
`‖K^{⊗d} v‖² ≤ C^d ‖v‖²` for all `v`. -/
theorem sum_sq_kron_le {α β : Type*} [Fintype α] [Fintype β] (K : β → α → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hK : ∀ w : α → ℝ, ∑ b, (∑ a, K b a * w a) ^ 2 ≤ C * ∑ a, w a ^ 2) :
    ∀ (d : ℕ) (v : (Fin d → α) → ℝ),
      ∑ b : Fin d → β, (∑ a : Fin d → α, (∏ r, K (b r) (a r)) * v a) ^ 2 ≤
        C ^ d * ∑ a, v a ^ 2
  | 0, v => by
    simp only [Finset.univ_eq_empty, prod_empty, one_mul, pow_zero, Fintype.sum_unique]
    rfl
  | d + 1, v => by
    set u : α → (Fin d → β) → ℝ := fun a₀ b' =>
      ∑ a' : Fin d → α, (∏ r, K (b' r) (a' r)) * v (Fin.cons a₀ a') with hu
    have hin : ∀ b₀ (b' : Fin d → β),
        ∑ a : Fin (d + 1) → α, (∏ r, K ((Fin.cons b₀ b' : Fin (d + 1) → β) r) (a r)) * v a =
          ∑ a₀, K b₀ a₀ * u a₀ b' := by
      intro b₀ b'
      rw [sum_fun_succ]
      refine sum_congr rfl fun a₀ _ => ?_
      rw [hu, Finset.mul_sum]
      refine sum_congr rfl fun a' _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    have ih := fun a₀ => sum_sq_kron_le K hC hK d (fun a' => v (Fin.cons a₀ a'))
    calc ∑ b : Fin (d + 1) → β, (∑ a : Fin (d + 1) → α, (∏ r, K (b r) (a r)) * v a) ^ 2
        = ∑ b' : Fin d → β, ∑ b₀, (∑ a₀, K b₀ a₀ * u a₀ b') ^ 2 := by
          rw [sum_fun_succ, Finset.sum_comm]
          simp only [hin]
      _ ≤ ∑ b' : Fin d → β, C * ∑ a₀, u a₀ b' ^ 2 :=
          sum_le_sum fun b' _ => hK (fun a₀ => u a₀ b')
      _ = C * ∑ a₀, ∑ b' : Fin d → β, u a₀ b' ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ C * ∑ a₀, C ^ d * ∑ a' : Fin d → α, v (Fin.cons a₀ a') ^ 2 := by
          gcongr with a₀
          exact ih a₀
      _ = C ^ (d + 1) * ∑ a, v a ^ 2 := by
          rw [sum_fun_succ, ← Finset.mul_sum, ← mul_assoc, pow_succ, mul_comm C]

/-! ### The slotwise product -/

theorem sum_sq_mul_le (A : HeatAlg n) (w : Option (Fin n) × Option (Fin n) → ℝ) :
    ∑ k, (∑ p, A.c p.1 p.2 k * w p) ^ 2 ≤ 16 * ∑ p, w p ^ 2 := by
  have h := A.norm_mul_le (WithLp.toLp 2 w)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
  calc ∑ k, (∑ p, A.c p.1 p.2 k * w p) ^ 2 = ∑ k, (∑ p, w p * A.c p.1 p.2 k) ^ 2 :=
        sum_congr rfl fun k _ => by rw [sum_congr rfl fun p _ => mul_comm (A.c p.1 p.2 k) (w p)]
    _ ≤ 4 ^ 2 * ∑ p, w p ^ 2 := h2
    _ = 16 * ∑ p, w p ^ 2 := by norm_num

/-- **The slotwise product has norm at most `4^s`**: `‖x · y‖² ≤ 16^s ‖x‖² ‖y‖²`. -/
theorem norm_sq_slotMul_le (A : HeatAlg n) {s : ℕ} (x y : VPT n s) :
    ‖slotMul A x y‖ ^ 2 ≤ 16 ^ s * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin s) (fun _ => Option (Fin n))
    (fun _ => Option (Fin n))
  let v : (Fin s → Option (Fin n) × Option (Fin n)) → ℝ :=
    fun a => x (fun r => (a r).1) * y (fun r => (a r).2)
  have hsum : ∀ κ, slotMul A x y κ =
      ∑ a : Fin s → Option (Fin n) × Option (Fin n), (∏ r, A.c (a r).1 (a r).2 (κ r)) * v a := by
    intro κ
    simp only [slotMul, WithLp.ofLp_toLp]
    rw [← Fintype.sum_prod_type', ← e.symm.sum_comp]
    refine sum_congr rfl fun p _ => ?_
    simp only [v, e, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
    ring
  have hv2 : ∑ a, v a ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type', ← e.symm.sum_comp]
    refine sum_congr rfl fun p _ => ?_
    simp only [v, e, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
    ring
  have hk := sum_sq_kron_le (C := 16)
    (fun (k : Option (Fin n)) (p : Option (Fin n) × Option (Fin n)) => A.c p.1 p.2 k)
    (by norm_num) (sum_sq_mul_le A) s v
  rw [EuclideanSpace.real_norm_sq_eq, ← hv2]
  calc ∑ κ, slotMul A x y κ ^ 2 = ∑ κ : Fin s → Option (Fin n),
        (∑ a : Fin s → Option (Fin n) × Option (Fin n), (∏ r, A.c (a r).1 (a r).2 (κ r)) * v a) ^ 2 :=
        sum_congr rfl fun κ _ => by rw [hsum κ]
    _ ≤ _ := hk

/-! ### Cover tensors as slotwise products -/

/-- The word in `(V⁺)^{⊗s}` that is `α` (through the enumeration of `I`) on `I` and the unit
`none` off `I`. -/
noncomputable def embW {s : ℕ} (I : Finset (Fin s)) (α : Fin I.card → Fin n) :
    Fin s → Option (Fin n) :=
  fun r => if h : r ∈ I then some (α (pos I r h)) else none

theorem pos_orderIsoOfFin {s : ℕ} (I : Finset (Fin s)) (j : Fin I.card) (h) :
    pos I (I.orderIsoOfFin rfl j) h = j := by
  simp only [pos, Subtype.coe_eta, OrderIso.symm_apply_apply]

theorem embW_injective {s : ℕ} (I : Finset (Fin s)) : Function.Injective (embW (n := n) I) := by
  intro α α' h
  funext j
  have hj := congrFun h (I.orderIsoOfFin rfl j)
  simp only [embW, dite_eq_left (I.orderIsoOfFin rfl j).2, pos_orderIsoOfFin,
    Option.some.injEq] at hj
  exact hj

/-- `x ∈ V^{⊗|I|}` placed on the slots of `I`, with the unit on the other slots. -/
noncomputable def place {s : ℕ} (I : Finset (Fin s)) (x : VT n I.card) : VPT n s :=
  WithLp.toLp 2 fun ι => ∑ α, if ι = embW I α then x α else 0

theorem sum_place_mul {s : ℕ} (I : Finset (Fin s)) (x : VT n I.card)
    (G : (Fin s → Option (Fin n)) → ℝ) :
    ∑ ι, place I x ι * G ι = ∑ α, x α * G (embW I α) := by
  classical
  simp only [place, WithLp.ofLp_toLp, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun α _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true]

theorem norm_place {s : ℕ} (I : Finset (Fin s)) (x : VT n I.card) : ‖place I x‖ = ‖x‖ := by
  classical
  have h : ‖place I x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hsq : ∀ ι : Fin s → Option (Fin n),
        (place I x ι) ^ 2 = ∑ α, if ι = embW I α then x α ^ 2 else 0 := by
      intro ι
      simp only [place, WithLp.ofLp_toLp]
      by_cases hι : ∃ α, ι = embW I α
      · obtain ⟨α, rfl⟩ := hι
        have hinj := embW_injective (n := n) I
        simp only [hinj.eq_iff, Finset.sum_ite_eq, mem_univ, ite_true]
      · have hι' : ∀ α, ¬ ι = embW I α := fun α h => hι ⟨α, h⟩
        simp only [hι', ite_false, sum_const_zero]; norm_num
    simp only [hsq]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', mem_univ, ite_true]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem coverFactor_eq (A : HeatAlg n) {s : ℕ} (I J : Finset (Fin s)) (α : Fin I.card → Fin n)
    (β : Fin J.card → Fin n) (r : Fin s) (k : Fin n) :
    A.c (embW I α r) (embW J β r) (some k) =
      if hI : r ∈ I then
        if hJ : r ∈ J then A.c (some (α (pos I r hI))) (some (β (pos J r hJ))) (some k)
        else if α (pos I r hI) = k then 1 else 0
      else if hJ : r ∈ J then (if β (pos J r hJ) = k then 1 else 0) else 0 := by
  by_cases hI : r ∈ I <;> by_cases hJ : r ∈ J <;>
    simp only [embW, hI, hJ, dite_true, dite_false]
  · rw [A.comm, A.unit_mul]; simp
  · rw [A.unit_mul]; simp
  · rw [A.unit_mul]; simp

/-- A cover tensor is the restriction of the slotwise product of the placed factors. -/
theorem coverT_eq_slotMul (A : HeatAlg n) {s : ℕ} (I J : Finset (Fin s)) (x : VT n I.card)
    (y : VT n J.card) (κ : Fin s → Fin n) :
    coverT A I J x y κ = slotMul A (place I x) (place J y) (fun r => some (κ r)) := by
  have hR : slotMul A (place I x) (place J y) (fun r => some (κ r)) =
      ∑ α, ∑ β, x α * y β * ∏ r, A.c (embW I α r) (embW J β r) (some (κ r)) := by
    simp only [slotMul, WithLp.ofLp_toLp, mul_assoc, ← Finset.mul_sum]
    rw [sum_place_mul]
    refine sum_congr rfl fun α _ => ?_
    rw [sum_place_mul, Finset.mul_sum]
  rw [hR]
  simp only [coverT, WithLp.ofLp_toLp, coverFactor_eq]

/-- **`‖C_{I,J}(x, y)‖ ≤ 4^s ‖x‖ ‖y‖`.** -/
theorem norm_coverT_le (A : HeatAlg n) {s : ℕ} (I J : Finset (Fin s)) (x : VT n I.card)
    (y : VT n J.card) : ‖coverT A I J x y‖ ≤ 4 ^ s * (‖x‖ * ‖y‖) := by
  set f : (Fin s → Option (Fin n)) → ℝ := fun ι => slotMul A (place I x) (place J y) ι ^ 2
  have h1 : ‖coverT A I J x y‖ ^ 2 ≤ ‖slotMul A (place I x) (place J y)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [coverT_eq_slotMul]
    let e : (Fin s → Fin n) ↪ (Fin s → Option (Fin n)) :=
      ⟨fun κ r => some (κ r), fun κ κ' h => funext fun r => Option.some_injective _
        (congrFun h r)⟩
    calc ∑ κ : Fin s → Fin n, f (fun r => some (κ r)) = ∑ ι ∈ univ.map e, f ι :=
          (sum_map univ e f).symm
      _ ≤ ∑ ι, f ι := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have h2 := norm_sq_slotMul_le A (place I x) (place J y)
  rw [norm_place, norm_place] at h2
  have h3 : ‖coverT A I J x y‖ ^ 2 ≤ (4 ^ s * (‖x‖ * ‖y‖)) ^ 2 := by
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm s 2, pow_mul]; norm_num
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3

end CommunicationComplexity.SubpolyRank.Heat.Initial
