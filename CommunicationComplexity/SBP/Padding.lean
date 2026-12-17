import CommunicationComplexity.SBP.Sizes

/-!
# Total SBP query separation at every sufficiently large length

Pull queries back along maps of coordinates. Adding dummy bits preserves
the upper bound, and an algorithm on two padded instances would also
work on the original pair by repeating a coordinate in the padding.
-/

namespace CommunicationComplexity

namespace DTree
variable {ι κ : Type*}

/-- Substitute one input position for each query. Repetitions are allowed. -/
def reindex (f : ι → κ) : DTree ι Bool Bool → DTree κ Bool Bool
  | .leaf b => .leaf b
  | .query i next => .query (f i) (fun b => reindex f (next b))

theorem eval_reindex (f : ι → κ) (T : DTree ι Bool Bool) (z : κ → Bool) :
    (T.reindex f).eval z = T.eval (z ∘ f) := by
  induction T with
  | leaf => rfl
  | query _ _ ih => exact ih _

theorem depth_reindex (f : ι → κ) (T : DTree ι Bool Bool) :
    (T.reindex f).depth = T.depth := by
  induction T with
  | leaf => rfl
  | query i next ih =>
    simp only [reindex, depth_query]
    exact congrArg (· + 1) (Finset.sup_congr rfl fun b _ => ih b)

end DTree

open SBP

theorem HasSBPQueryAt.of_reindex {ι κ : Type*} {P : QueryProblem ι} {Q : QueryProblem κ}
    {α : ℝ} {d : ℕ} (h : HasSBPQueryAt P α d) (f : ι → κ)
    (hvalid : ∀ z ∈ Q.domain, z ∘ f ∈ P.domain)
    (he : ∀ z ∈ Q.domain, P.value (z ∘ f) = Q.value z) : HasSBPQueryAt Q α d := by
  obtain ⟨hα, n, μ, T, ht, hg⟩ := h
  refine ⟨hα, n, μ, fun r => (T r).reindex f, fun r hr => ?_, fun z hz => ?_⟩
  · rw [DTree.depth_reindex]
    exact ht r hr
  · simp only [DTree.eval_reindex, ← he z hz]
    exact hg (z ∘ f) (hvalid z hz)

namespace SBP.Counting

private theorem scale {N : ℕ} (hN : 224 * 8 ^ 11 ≤ N) :
    ∃ ℓ : ℕ, 8 ≤ ℓ ∧ 224 * ℓ ^ 11 ≤ N ∧ N < 224 * (ℓ + 1) ^ 11 := by
  have hex : ∃ k : ℕ, N < 224 * (k + 1) ^ 11 := by
    refine ⟨N, ?_⟩
    have hh := Nat.pow_le_pow_right (by omega : 0 < N + 1) (show 1 ≤ 11 by decide)
    rw [pow_one] at hh
    omega
  let ℓ := Nat.find hex
  have hu : N < 224 * (ℓ + 1) ^ 11 := Nat.find_spec hex
  have hlo : 8 ≤ ℓ := by
    by_contra! h
    exact (Nat.not_le.mpr hu) ((Nat.mul_le_mul_left 224
      (Nat.pow_le_pow_left (show ℓ + 1 ≤ 8 by omega) 11)).trans hN)
  refine ⟨ℓ, hlo, ?_, hu⟩
  have ha : ¬ N < 224 * (ℓ - 1 + 1) ^ 11 := Nat.find_min hex (show ℓ - 1 < ℓ by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ ℓ)] at ha
  exact Nat.le_of_not_gt ha

/-- **Total SBP query separation.** For every sufficiently large `N`, a
total function has depth-four SBP with threshold at least `1/(2N)`. The
AND of two independent copies requires more than `N^(1/11)/64` queries
for every positive threshold. -/
theorem total_separation {N : ℕ} (hN : 224 * 8 ^ 11 ≤ N) :
    ∃ (F : Bits (Fin N) → Bool) (α : ℝ),
      1 / (2 * (N : ℝ)) ≤ α ∧ HasSBPQueryAt (total F) α 4 ∧
      ∀ c, HasSBPQuery (both (total F)) c → N < (64 * c) ^ 11 := by
  obtain ⟨ℓ, hℓ, hlo, hhi⟩ := scale hN
  obtain ⟨n, f, α, hl, hu, ha, hone, htwo, _⟩ := total_query_separation hℓ
  have hn : n ≤ N := hu.trans hlo
  have hn' : 0 < n := lt_of_lt_of_le (pow_pos (by omega : 0 < ℓ) 2) hl
  let : Nonempty (Fin n) := ⟨⟨0, hn'⟩⟩
  let i := Fin.castLE hn
  let j := Function.invFun i
  have hj : ∀ a, j (i a) = a := Function.leftInverse_invFun (Fin.castLE_injective hn)
  let F := fun x : Bits (Fin N) => f (x ∘ i)
  refine ⟨F, α, ?_, hone.of_reindex i (fun _ _ => trivial) (fun _ _ => rfl), ?_⟩
  · refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) ha
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by norm_num)
  · rintro c ⟨β, hβ⟩
    have hb : HasSBPQuery (both (total f)) c := by
      refine ⟨β, hβ.of_reindex (Sum.map j j) (fun _ _ => ⟨trivial, trivial⟩) ?_⟩
      intro x _
      have he₁ : ((x ∘ Sum.map j j) ∘ Sum.inl) ∘ i = x ∘ Sum.inl := by
        funext a
        simp [hj]
      have he₂ : ((x ∘ Sum.map j j) ∘ Sum.inr) ∘ i = x ∘ Sum.inr := by
        funext a
        simp [hj]
      simp only [both, total, F, he₁, he₂]
    have hc : ℓ / 32 < c := lt_of_not_ge fun h => htwo (hb.mono h)
    calc
      _ < 224 * (ℓ + 1) ^ 11 := hhi
      _ ≤ 224 * (32 * c) ^ 11 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : ℓ + 1 ≤ 32 * c) _)
      _ ≤ _ := by
        rw [mul_pow, mul_pow 64, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide)

end SBP.Counting
end CommunicationComplexity
