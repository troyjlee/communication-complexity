import CommunicationComplexity.GraphConnectivity.PermutationProblem

/-!
# The number of accepting inputs

This is the count at the start of Zhang's Section 4. `BConn n` has `T_n = n! · (n − 1)!`
accepting inputs. Every accepting input is `(b * c, b)` for a unique permutation `b` and full
cycle `c`, namely `c = b⁻¹ * a`.
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv

/-- **`T_n = n! (n − 1)!`.** For `n ≥ 1`, `BConn n` has `n! · (n − 1)!` accepting inputs. -/
theorem card_bconn_accepting {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun p : Perm (Fin n) × Perm (Fin n) =>
      (BConn n).value p.1 p.2 = true).card = n.factorial * (n - 1).factorial := by
  have hcard : ((Finset.univ : Finset (Perm (Fin n))) ×ˢ
      (Finset.univ.filter fun σ : Perm (Fin n) => IsFullCycle σ)).card =
      n.factorial * (n - 1).factorial := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      card_isFullCycle hn]
  rw [← hcard]
  symm
  refine Finset.card_nbij' (fun q => (q.1 * q.2, q.1)) (fun p => (p.2, p.2⁻¹ * p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨b, c⟩ hq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_filter,
      true_and] at hq ⊢
    simpa [bconn_value_eq_true_iff] using hq
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_filter,
      true_and, bconn_value_eq_true_iff] at hp ⊢
    exact hp
  · rintro ⟨b, c⟩ -
    simp
  · rintro ⟨a, b⟩ -
    simp

end CommunicationComplexity.GraphConnectivity
