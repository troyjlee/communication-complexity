import CommunicationComplexity

/-!
# Sanity checks for the Gram expansion

These examples test `CommunicationComplexity.Bounds.CubeRootRank.GramExpansion`:

* the entrywise power and exponential are entrywise, and `E^{∘0}` is the all-ones matrix;
* `gramExpansion` at `l = 0` needs no recurrence and holds with `h = 0`: `N 0 ≤ exp_ent(128k N 0)`;
* for `1 × 1` matrices the statement is the scalar inequality `x ≤ exp(2t x)`;
* a singular initial matrix is allowed: the zero family gives `0 ≤` the all-ones matrix;
* the hypotheses are the paper's, with the triple product associated to the left.
-/

namespace CommunicationComplexityChecks.CubeRootRankGramExpansion

open Matrix CommunicationComplexity.CubeRootRank

example (E : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) : hpow E 3 i j = E i j ^ 3 := rfl

example (E : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) : hpow E 0 i j = 1 := by simp [hpow_apply]

example (E : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    expEnt ((3 : ℝ) • E) i j = Real.exp (3 * E i j) := by simp [expEnt_apply]

/-- At `l = 0` only `N 0 ≤ P · N 0` is used, and `h = 0` is allowed. -/
example {n : Type*} [Finite n] (E : Matrix n n ℝ) (hE : E.PosSemidef) (k : ℝ) (hk : 1 ≤ k) :
    (expEnt ((2 * (64 * k * (2 * (0 : ℕ) + 1))) • E) - E).PosSemidef :=
  gramExpansion (fun _ => E) 0 0 1 k le_rfl hk (fun _ _ => hE)
    (fun _ _ => by simpa using PosSemidef.zero) (fun i hi => absurd hi (Nat.not_lt_zero i))
    (by norm_num)

/-- The `1 × 1` case is a scalar inequality. -/
example (x k : ℝ) (hx : 0 ≤ x) (hk : 1 ≤ k) : x ≤ Real.exp (128 * k * x) := by
  have hE : (Matrix.of fun _ _ : Fin 1 => x).PosSemidef := by
    have h := posSemidef_vecMulVec_self_star (fun _ : Fin 1 => Real.sqrt x)
    convert h using 1
    ext i j
    simp [vecMulVec_apply, Real.mul_self_sqrt hx]
  have h := gramExpansion (fun _ => Matrix.of fun _ _ : Fin 1 => x) 0 0 1 k le_rfl hk
    (fun _ _ => hE) (fun _ _ => by simpa using PosSemidef.zero)
    (fun i hi => absurd hi (Nat.not_lt_zero i)) (by norm_num)
  have h0 := h.diag_nonneg (i := 0)
  simp only [Matrix.sub_apply, expEnt_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul] at h0
  have : 2 * (64 * k * (2 * ((0 : ℕ) : ℝ) + 1)) * x = 128 * k * x := by push_cast; ring
  rw [this] at h0
  linarith

/-- The zero family: a singular `N 0` is allowed, with any `l` and `h`. -/
example (l h : ℕ) :
    (expEnt ((2 * (64 * (1 : ℝ) * (2 * h + 1))) • (0 : Matrix (Fin 3) (Fin 3) ℝ)) - 0).PosSemidef :=
  gramExpansion (fun _ => 0) l h 1 1 le_rfl le_rfl (fun _ _ => PosSemidef.zero)
    (fun _ _ => by simpa using PosSemidef.zero) (fun _ _ => by simpa using PosSemidef.zero)
    (by simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8))

end CommunicationComplexityChecks.CubeRootRankGramExpansion
