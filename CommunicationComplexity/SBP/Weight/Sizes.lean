import CommunicationComplexity.SBP.Weight.Counting
import Mathlib.Tactic.GCongr

/-!
# A six-query private encoding of length O(l² log³ l)

At l = 2^m we use O(m) equations with O(l²) sources, O(m) layers
per equation and O(m) checked Boolean wires per internal addition.
Only the O(l²m) endpoint instructions use O(m²) wires each.
Only the encoded word contributes to input length.
-/

namespace CommunicationComplexity.SBP.Weight
noncomputable section

variable {m : ℕ}

def length (m : ℕ) :=
  Width (Wire m) (Option (Eqn m)) (2^m) (width m) (count (Wire m) (2^m)) (width m)

theorem wires_le (hm : 1 ≤ m) : Fintype.card (Wire m) ≤ 4*m := by
  simp only [Wire, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

theorem equations_le (hm : 1 ≤ m) : Fintype.card (Option (Eqn m)) ≤ 7*m := by
  simp only [Eqn, Fintype.card_option, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  have := wires_le hm
  omega

theorem sources_le (hm : 1 ≤ m) : count (Wire m) (2^m) ≤ 6*(2^m)^2 := by
  have h : Fintype.card (Wire m) ≤ 4 * 2^m :=
    (wires_le hm).trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
  unfold count Source
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fin]
  nlinarith [Nat.mul_le_mul_right (2^m) h]

private theorem width_bound {W J : Type} [Fintype W] [Fintype J] {l n r : ℕ}
    (hm : 1 ≤ m) (hw : Fintype.card W ≤ 4*m) (hj : Fintype.card J ≤ 7*m)
    (hn : n ≤ 6*l^2) (hr : r ≤ 5*m) : Width W J l r n r ≤ 16384*l^2*m^3 := by
  have hv : Fintype.card (Var W J l r n) ≤ 760*l^2*m^2 := by
    simp only [Var, Share, Fintype.card_sum, Fintype.card_prod, Fintype.card_option,
      Fintype.card_bool, Fintype.card_fin]
    calc
      _ ≤ 4*m*l + 7*m*(3*(6*m*(6*l^2))) := by gcongr; omega
      _ ≤ _ := by
        have h : m*l ≤ (m*l)^2 := Nat.le_self_pow (by decide) _
        nlinarith only [h]
  have hk : Fintype.card (Internal J r n) ≤ 420*l^2*m^2 := by
    simp only [Internal, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    calc
      _ ≤ 7*m*(2*(5*m*(6*l^2))) := by gcongr
      _ = _ := by ring
  have ha : Fintype.card (Aux r) ≤ 144*m^2 := by
    simp only [Aux, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith [show r+1 ≤ 6*m by omega]
  have he : Fintype.card (J × Fin n) ≤ 42*l^2*m := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul hj hn).trans_eq (by ring)
  change Fintype.card (Fin (l^2) ⊕ (Var W J l r n × Fin r) ⊕
    ((J × Fin n) × Aux r) ⊕ (Internal J r n × Fin (r+1))) ≤ _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]
  have hV := Nat.mul_le_mul hv (show Fintype.card (Fin r) ≤ 5*m by simpa using hr)
  have hE := Nat.mul_le_mul he ha
  have hK := Nat.mul_le_mul hk (show r+1 ≤ 6*m by omega)
  rw [← Fintype.card_prod] at hV
  rw [← Fintype.card_prod] at hE
  rw [← Fintype.card_fin (r+1), ← Fintype.card_prod] at hK
  rw [Fintype.card_fin]
  refine (Nat.add_le_add_left (Nat.add_le_add hV (Nat.add_le_add hE hK)) _).trans ?_
  have h₁ : 1 ≤ m^3 := Nat.one_le_pow _ _ hm
  nlinarith only [Nat.mul_le_mul_left (l^2) h₁, show 0 ≤ l^2 by omega]

theorem length_le (hm : 1 ≤ m) : length m ≤ 16384*(2^m)^2*m^3 :=
  width_bound hm (wires_le hm) (equations_le hm) (sources_le hm)
    (by unfold width; omega)

/-- No assumed circuit or grid. This instantiates all three properties
of the encoding on the same word at every dyadic scale. -/
theorem certificate (hm : 1 ≤ m) : Certificate (2^m) (length m) := by
  have hk : count (Wire m) (2^m) ≤ 2^(width m) := by
    refine (sources_le hm).trans ?_
    rw [square, width, pow_add]
    omega
  exact (spec m).certificate hk (by unfold width; omega) (domain_iff hm)

end
end CommunicationComplexity.SBP.Weight
