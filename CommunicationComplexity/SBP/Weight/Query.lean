import CommunicationComplexity.SBP.Weight.Scale
import CommunicationComplexity.SBP.Padding

/-!
# A nearly square-root lower bound for the AND of two copies

A six-query total problem needs Ω(√(N/log³ N)) queries on two copies,
where each copy has N bits. The statement holds at every large length.
-/

namespace CommunicationComplexity.SBP.Weight
open Counting

theorem query_bounds {N : ℕ} (hN : 2^256 ≤ N) :
    ∃ (F : Word N → Bool) (α : ℝ),
      1 / (2 * (N : ℝ)) ≤ α ∧ HasSBPQueryAt (total F) α 6 ∧
      ∀ c, HasSBPQuery (both (total F)) c → N < (2^20 * c)^2 * Nat.clog 2 N ^ 3 := by
  classical
  obtain ⟨m, hm, hb, _, hlo, hhi⟩ := scale hN (show 3 ≤ 4 by decide)
  have hl : 8 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ m by omega)
  obtain ⟨f, Ω, iΩ, nΩ, run, α, hL, hh, hp, hu, ha⟩ := certificate (show 1 ≤ m by omega)
  have hpriv : Private (problem (2^m)) run (2^m / 192) (2^m / 32) := by
    intro A hA
    obtain ⟨D,hD,he⟩ := hp (2^m / 192) (by omega) A hA
    exact ⟨D, by omega, he⟩
  have htwo := ((witness hl).encode hh hpriv).lower (by norm_num) (by norm_num)
  have hn : length m ≤ N := by
    refine (length_le (by omega)).trans (le_trans ?_ hlo)
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hb _))
  let : Nonempty (Fin (length m)) := ⟨⟨0,hL⟩⟩
  let i := Fin.castLE hn
  let j := Function.invFun i
  have hj : ∀ a, j (i a) = a := Function.leftInverse_invFun (Fin.castLE_injective hn)
  let F := fun x : Word N => f (x ∘ i)
  refine ⟨F, α, ?_, hu.of_reindex i (fun _ _ => trivial) (fun _ _ => rfl), ?_⟩
  · refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) ha
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by norm_num)
  · rintro c ⟨β, hβ⟩
    have hc : HasSBPQuery (both (total f)) c := by
      refine ⟨β, hβ.of_reindex (Sum.map j j) (fun _ _ => ⟨trivial, trivial⟩) ?_⟩
      intro x _
      have he₁ : ((x ∘ Sum.map j j) ∘ Sum.inl) ∘ i = x ∘ Sum.inl := by
        funext a
        simp [hj]
      have he₂ : ((x ∘ Sum.map j j) ∘ Sum.inr) ∘ i = x ∘ Sum.inr := by
        funext a
        simp [hj]
      simp only [both, total, F, he₁, he₂]
    have hg : 2^m / 192 < c := lt_of_not_ge fun h => htwo (hc.mono h)
    refine hhi.trans_le ?_
    rw [mul_right_comm]
    refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (show 2^m ≤ 192*c by omega) 2)).trans ?_)
    rw [mul_pow, mul_pow (2^20), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)

end CommunicationComplexity.SBP.Weight
