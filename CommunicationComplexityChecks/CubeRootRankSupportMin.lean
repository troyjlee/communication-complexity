import CommunicationComplexity

/-!
# Sanity checks for the minimization over supports

These examples test `CommunicationComplexity.Bounds.CubeRootRank.SupportMin`:

* extension by zero from the whole index set changes nothing, and a function on a proper
  subset extends by zero outside it;
* the normalized vector of an index outside the subset is zero, and the bound `‖z_i‖² ≤ d`
  there reads `0 ≤ d`;
* a frame of a subset of vectors in `ℤ²` has dimension at most two;
* for every family of integer vectors and every positive prior there are frames and a
  minimizing pair, and the minimizing law is positive exactly on its subset;
* **a concrete instance** of the spectral floor: one index, one coordinate, the prior `π = 1`,
  `N = 1000`, `V = 1`. Here every law is the point mass, so `KL(λ ‖ π) = 0 ≤ N²` is proved,
  not assumed, and all hypotheses of `IsSupportMin.posSemidef_moment_sub` hold together.
-/

namespace CommunicationComplexityChecks.CubeRootRankSupportMin

open Matrix CommunicationComplexity.CubeRootRank

example (f : ↥(Finset.univ : Finset (Fin 3)) → ℝ) (i : Fin 3) :
    extendZero Finset.univ f i = f ⟨i, Finset.mem_univ i⟩ :=
  extendZero_of_mem f (Finset.mem_univ i)

example (f : ↥({0} : Finset (Fin 3)) → ℝ) : extendZero {0} f 1 = 0 :=
  extendZero_of_notMem f (by decide)

example (u : Fin 3 → Fin 2 → ℤ) (F : SupportFrame u {0, 1}) : F.vec 2 = 0 :=
  F.vec_of_notMem (by decide)

example (u : Fin 3 → Fin 2 → ℤ) (F : SupportFrame u {0, 1}) : F.dim ≤ 2 := by
  simpa using F.dim_le_card

/-- The potential of a frame is the potential of its maximizing moment. -/
example (u : Fin 3 → Fin 2 → ℤ) (F : SupportFrame u {0, 1}) (ℓ : ℝ) :
    F.pot ℓ = Real.log ((F.dim : ℝ) • F.A).det + 6 * F.dim * ℓ := by
  simp [SupportFrame.pot_def, phi_def]

/-- Frames and a minimizing pair exist, and the law is positive exactly on its subset. -/
example (u : Fin 3 → Fin 2 → ℤ) {π : Fin 3 → ℝ} (hπ : ∀ i, 0 < π i) {V ε : ℝ} (hV : 0 < V)
    (hε : 0 < ε) (ℓ : ℝ) :
    ∃ (Fr : ∀ E : Finset (Fin 3), E.Nonempty → SupportFrame u E) (E : Finset (Fin 3))
      (hE : E.Nonempty) (lam : Fin 3 → ℝ),
      IsSupportMin Fr π V ε ℓ E hE lam ∧ ∀ i, 0 < lam i ↔ i ∈ E := by
  let Fr : ∀ E : Finset (Fin 3), E.Nonempty → SupportFrame u E := fun E hE =>
    (exists_supportFrame u hE).some
  obtain ⟨E, hE, lam, g⟩ := exists_isSupportMin Fr hπ hV hε ℓ
  refine ⟨Fr, E, hE, lam, g, fun i => ⟨fun h => ?_, fun h => g.pos hπ hV hε h⟩⟩
  by_contra hi
  rw [g.2.1 i hi] at h
  exact lt_irrefl _ h

/-! ### A concrete instance of the spectral floor -/

/-- One index, one coordinate, the prior `π = 1`, `N = 1000`, `V = 1`: there is a minimizing
pair, its divergence is `0`, and the floor holds. -/
example (u : Unit → Unit → ℤ) :
    ∃ (Fr : ∀ E : Finset Unit, E.Nonempty → SupportFrame u E) (E : Finset Unit)
      (hE : E.Nonempty) (lam : Unit → ℝ),
      IsSupportMin Fr (fun _ => 1) 1 (((1000 : ℕ) : ℝ)⁻¹ ^ 100)
        (Real.log (2 * (1000 : ℕ) + 2)) E hE lam ∧
      klSum lam (fun _ => 1) = 0 ∧
      (moment lam (Fr E hE).vec -
        (((1000 : ℕ) : ℝ)⁻¹ ^ 16) • (1 : Matrix _ _ ℝ)).PosSemidef := by
  let Fr : ∀ E : Finset Unit, E.Nonempty → SupportFrame u E := fun E hE =>
    (exists_supportFrame u hE).some
  obtain ⟨E, hE, lam, g⟩ := exists_isSupportMin Fr (π := fun _ => (1 : ℝ)) (fun _ => one_pos)
    (V := 1) one_pos (ε := ((1000 : ℕ) : ℝ)⁻¹ ^ 100) (by positivity)
    (Real.log (2 * (1000 : ℕ) + 2))
  have hl : lam () = 1 := by simpa using g.1.2
  have hKL : klSum lam (fun _ => (1 : ℝ)) = 0 := by
    rw [klSum_def]; simp [hl]
  refine ⟨Fr, E, hE, lam, g, hKL, ?_⟩
  exact g.posSemidef_moment_sub (N := 1000) le_rfl (by simp) rfl rfl rfl (fun _ => one_pos)
    (by simp) one_pos (by norm_num) (by rw [hKL]; positivity)

end CommunicationComplexityChecks.CubeRootRankSupportMin
