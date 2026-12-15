import CommunicationComplexity

/-!
# Sanity checks for the bounds on the potential and the divergence

These examples test `CommunicationComplexity.Bounds.CubeRootRank.PotentialBounds`:

* for `ℓ ≥ 0` the potential of a frame is nonnegative, and for sign vectors in two coordinates
  with `N = 1` it lies between `6 d ℓ` and `8 d ℓ`;
* the regularized potential of the zero vectors is `0`, the lower end of `regPot_nonneg`;
* the numerical inequality `117 (N + 1) log(2N + 2) ≤ N²` at `N = 1000`;
* for three sign vectors in `ℤ²` and any positive probability prior there are frames and a
  minimizing pair, and its divergence obeys the bound of Part (a);
* **a concrete instance** of the spectral floor without a hypothesis on the divergence: one
  index, the sign vector `(1)`, the prior `π = 1`, `N = 1000`, `V = 1`. Every hypothesis of
  `IsSupportMin.posSemidef_moment_sub_of_sign` is proved.
-/

namespace CommunicationComplexityChecks.CubeRootRankPotentialBounds

open Matrix CommunicationComplexity.CubeRootRank

example (u : Fin 3 → Fin 2 → ℤ) (F : SupportFrame u {0, 1}) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    0 ≤ F.pot ℓ :=
  le_trans (by positivity) (F.six_mul_le_pot ℓ)

example (u : Fin 3 → Fin 2 → ℤ) (hsign : ∀ i a, |u i a| ≤ 1) (F : SupportFrame u {0, 1}) :
    6 * F.dim * Real.log 4 ≤ F.pot (Real.log 4) ∧ F.pot (Real.log 4) ≤ 8 * F.dim * Real.log 4 :=
  ⟨F.six_mul_le_pot _, F.pot_le (N := 1) (fun i _ a => hsign i a) (by simp) (by norm_num)⟩

example (lam : Fin 3 → ℝ) : regPot (1 : ℝ) (fun _ : Fin 3 => (0 : Fin 2 → ℝ)) lam = 0 := by
  simp [regPot_def, moment_def]

example : 117 * ((1000 : ℝ) + 1) * Real.log (2 * 1000 + 2) ≤ 1000 ^ 2 :=
  IsSupportMin.mul_log_le_sq le_rfl

/-- Frames and a minimizing pair exist, and the divergence obeys the bound of Part (a). -/
example (u : Fin 3 → Fin 2 → ℤ) (hsign : ∀ i a, |u i a| ≤ 1) {π : Fin 3 → ℝ}
    (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i = 1) {V : ℝ} (hV : 0 < V) :
    ∃ (Fr : ∀ E : Finset (Fin 3), E.Nonempty → SupportFrame u E) (E : Finset (Fin 3))
      (hE : E.Nonempty) (lam : Fin 3 → ℝ),
      IsSupportMin Fr π V (((7 : ℕ) : ℝ)⁻¹ ^ 100) (Real.log (2 * (7 : ℕ) + 2)) E hE lam ∧
      klSum lam π ≤ 117 * ((7 : ℕ) + 1) * Real.log (2 * (7 : ℕ) + 2) / V := by
  let Fr : ∀ E : Finset (Fin 3), E.Nonempty → SupportFrame u E := fun E hE =>
    (exists_supportFrame u hE).some
  obtain ⟨E, hE, lam, g⟩ := exists_isSupportMin Fr hπ hV
    (ε := ((7 : ℕ) : ℝ)⁻¹ ^ 100) (by positivity) (Real.log (2 * (7 : ℕ) + 2))
  exact ⟨Fr, E, hE, lam, g, g.klSum_le (N := 7) (by norm_num) (by simp) rfl rfl hπ hπ1 hV hsign⟩

/-! ### A concrete instance of the spectral floor -/

/-- One index, the sign vector `(1)`, the prior `π = 1`, `N = 1000`, `V = 1`. -/
example :
    ∃ (Fr : ∀ E : Finset Unit, E.Nonempty → SupportFrame (fun _ _ : Unit => (1 : ℤ)) E)
      (E : Finset Unit) (hE : E.Nonempty) (lam : Unit → ℝ),
      IsSupportMin Fr (fun _ => 1) 1 (((1000 : ℕ) : ℝ)⁻¹ ^ 100)
        (Real.log (2 * (1000 : ℕ) + 2)) E hE lam ∧
      (moment lam (Fr E hE).vec -
        (((1000 : ℕ) : ℝ)⁻¹ ^ 16) • (1 : Matrix _ _ ℝ)).PosSemidef := by
  let Fr : ∀ E : Finset Unit, E.Nonempty → SupportFrame (fun _ _ : Unit => (1 : ℤ)) E :=
    fun E hE => (exists_supportFrame _ hE).some
  obtain ⟨E, hE, lam, g⟩ := exists_isSupportMin Fr (π := fun _ => (1 : ℝ)) (fun _ => one_pos)
    (V := 1) one_pos (ε := ((1000 : ℕ) : ℝ)⁻¹ ^ 100) (by positivity)
    (Real.log (2 * (1000 : ℕ) + 2))
  exact ⟨Fr, E, hE, lam, g, g.posSemidef_moment_sub_of_sign (N := 1000) le_rfl (by simp) rfl rfl
    rfl (fun _ => one_pos) (by simp) le_rfl (by norm_num) (fun _ _ => by simp)⟩

end CommunicationComplexityChecks.CubeRootRankPotentialBounds
