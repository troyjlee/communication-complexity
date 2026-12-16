import CommunicationComplexity.Bounds.SubpolyRank.Local.Coupling

/-!
# §6.3: the steps of the selection, at the level of matrices

Tools for `Local/Assembly.lean`, which proves `MatrixRect` from the parts of `Local/Pins.lean`.

* Facts about the maps of (6.2): `qmat_posSemidef`, `dotProduct_qmat` (`vᵀ J^*J v = ‖J v‖²`),
  `sq_le_dotProduct_qmat` (`(R_x^* v)² ≤ ‖J_{x,a} v‖²`, the first claim of (6.2)),
  `trace_qmat_le` (`tr J_{x,a}^* J_{x,a} ≤ r + r²/a`, the second), and the potential:
  `pot_nonneg`, `one_le_stateD`, `stateD_cons`.
* `elig_step`: the one-step guarantee (6.6) (l.1250–1286) from `PotDrop`, Markov's inequality and
  `couplingMass`, for thresholds `H₀`, `H₁` with `47/48 · H₀ ≤ 99/100 · H₁`.
-/

namespace CommunicationComplexity.SubpolyRank.Local

open Matrix CubeRootRank
open scoped InnerProductSpace MatrixOrder

/-! ### The maps -/

section Maps

variable {P : Type} [Fintype P] [DecidableEq P] {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
  [DecidableEq κ]

omit [DecidableEq κ] in
theorem qmat_posSemidef (a : ℝ) (z : P → EuclideanSpace ℝ ι) (S : Matrix P κ ℝ) (x : P) :
    (qmat a z S x).PosSemidef := by
  have := posSemidef_conjTranspose_mul_self (jmap a z S x)
  rwa [conjTranspose_eq_transpose_of_trivial] at this

omit [DecidableEq κ] in
theorem dotProduct_qmat (a : ℝ) (z : P → EuclideanSpace ℝ ι) (S : Matrix P κ ℝ) (x : P)
    (v : κ → ℝ) : v ⬝ᵥ (qmat a z S x *ᵥ v) = (jmap a z S x *ᵥ v) ⬝ᵥ (jmap a z S x *ᵥ v) := by
  rw [qmat, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

omit [DecidableEq κ] in
/-- The first claim of (6.2): `(R_x^* v)² ≤ ‖J_{x,a} v‖²` (evaluation at the anchor). -/
theorem sq_le_dotProduct_qmat {a : ℝ} (ha : 0 < a) {z : P → EuclideanSpace ℝ ι}
    (hz : Function.Injective z) (S : Matrix P κ ℝ) (x : P) (v : κ → ℝ) :
    (S *ᵥ v) x ^ 2 ≤ v ⬝ᵥ (qmat a z S x *ᵥ v) := by
  rw [dotProduct_qmat]
  exact sq_le_interp (by linarith) hz S x v

theorem trace_eq_sum_dotProduct (Q : Matrix κ κ ℝ) :
    Q.trace = ∑ k, Pi.single k (1 : ℝ) ⬝ᵥ (Q *ᵥ Pi.single k 1) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  classical
  simp [mulVec_single]

end Maps

/-! ### The trace bound of (6.2) for the points `z_i = (p_i, R_i/√r)` -/

section TraceBound

variable {P : Type} [Fintype P] [DecidableEq P] {n r : ℕ}

omit [Fintype P] [DecidableEq P] in
/-- The values `R_h^* v` are affine in the points `z_h = (p_h, R_h/√r)`:
`R_h^* v = R_i^* v + ⟨z_h - z_i, (0, √r v)⟩`. -/
theorem mulVec_eq_affine (p : P → EuclideanSpace ℝ (Fin n)) (S : Matrix P (Fin r) ℝ)
    (v : Fin r → ℝ) (h i : P) :
    (S *ᵥ v) h = (S *ᵥ v) i +
      ⟪locPts p S h - locPts p S i,
        (WithLp.toLp 2 (Sum.elim (fun _ => 0) fun k => Real.sqrt r * v k) :
          EuclideanSpace ℝ (Fin n ⊕ Fin r))⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp [locPts]
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    simp [mulVec, dotProduct]
  have hs : Real.sqrt r ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hr)
  simp only [mulVec, dotProduct]
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

/-- The second claim of (6.2): `tr J_{x,a}^* J_{x,a} ≤ r + r²/a`, from the feasible map with the
constant `R_x^* v` and the linear coefficient `√(r/a) v` (`interp_le_of_affine`). -/
theorem trace_qmat_le {a : ℝ} (ha : 0 < a) (p : P → EuclideanSpace ℝ (Fin n))
    (S : Matrix P (Fin r) ℝ) (hinj : Function.Injective (locPts p S))
    (hS : ∀ i k, S i k = 1 ∨ S i k = -1) (x : P) :
    (qmat a (locPts p S) S x).trace ≤ r + (r : ℝ) ^ 2 / a := by
  rw [trace_eq_sum_dotProduct]
  have hk : ∀ k : Fin r, Pi.single k (1 : ℝ) ⬝ᵥ (qmat a (locPts p S) S x *ᵥ Pi.single k 1) ≤
      1 + r / a := by
    intro k
    rw [dotProduct_qmat]
    have h := interp_le_of_affine (a := a / 2) (by linarith) hinj S x (Pi.single k 1) _
      ((S *ᵥ Pi.single k 1) x) (fun h => mulVec_eq_affine p S (Pi.single k 1) h x)
    refine h.trans (le_of_eq ?_)
    have h1 : (S *ᵥ Pi.single k 1) x ^ 2 = 1 := by
      rw [mulVec_single_one]
      simp only [col_apply]
      rcases hS x k with h | h <;> rw [h] <;> norm_num
    rw [h1]
    congr 1
    rw [EuclideanSpace.norm_eq]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Fintype.sum_sum_type, Pi.single_apply]
    ring
  calc ∑ k : Fin r, Pi.single k (1 : ℝ) ⬝ᵥ (qmat a (locPts p S) S x *ᵥ Pi.single k 1)
      ≤ ∑ _k : Fin r, (1 + r / a) := Finset.sum_le_sum fun k _ => hk k
    _ = r + (r : ℝ) ^ 2 / a := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end TraceBound

/-! ### The potential -/

section Potential

variable {P : Type} [Fintype P] [DecidableEq P] {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
  [DecidableEq κ]

omit [Fintype κ] in
theorem posDef_of_one_le {D : Matrix κ κ ℝ} (hD : 1 ≤ D) : D.PosDef := by
  have := PosDef.one.add_posSemidef (Matrix.le_iff.1 hD)
  rwa [add_sub_cancel] at this

theorem inv_posSemidef_of_one_le {D : Matrix κ κ ℝ} (hD : 1 ≤ D) : D⁻¹.PosSemidef :=
  (posDef_of_one_le hD).inv.posSemidef

theorem inv_le_one_of_one_le {D : Matrix κ κ ℝ} (hD : 1 ≤ D) : D⁻¹ ≤ 1 := by
  have := pot_inv_le_inv PosDef.one hD
  rwa [inv_one] at this

theorem trace_qmat_mul_inv_nonneg (a : ℝ) (z : P → EuclideanSpace ℝ ι) (S : Matrix P κ ℝ)
    {D : Matrix κ κ ℝ} (hD : 1 ≤ D) (i : P) : 0 ≤ (qmat a z S i * D⁻¹).trace :=
  trace_mul_nonneg_of_posSemidef (qmat_posSemidef a z S i) (inv_posSemidef_of_one_le hD)

theorem trace_qmat_mul_inv_le (a : ℝ) (z : P → EuclideanSpace ℝ ι) (S : Matrix P κ ℝ)
    {D : Matrix κ κ ℝ} (hD : 1 ≤ D) (i : P) :
    (qmat a z S i * D⁻¹).trace ≤ (qmat a z S i).trace := by
  have h := trace_mul_nonneg_of_posSemidef (qmat_posSemidef a z S i)
    (Matrix.le_iff.1 (inv_le_one_of_one_le hD))
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_one] at h
  linarith

theorem pot_nonneg (t : ℝ) (l : ℕ) (z : P → EuclideanSpace ℝ ι) (S : Matrix P κ ℝ)
    {D : Matrix κ κ ℝ} (hD : 1 ≤ D) (i : P) : 0 ≤ pot t l z S D i :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (trace_qmat_mul_inv_nonneg _ z S hD i)

omit [Fintype κ] in
theorem stateD_cons (Λ t : ℝ) (z : P → EuclideanSpace ℝ ι) (S : Matrix P κ ℝ) (x : P)
    (xs : List P) :
    stateD Λ t z S (x :: xs) = stateD Λ t z S xs + Λ • qmat t z S x := by
  simp only [stateD, List.map_cons, List.sum_cons, smul_add]
  abel

omit [DecidableEq κ] in
theorem sum_qmat_posSemidef (t : ℝ) (z : P → EuclideanSpace ℝ ι) (S : Matrix P κ ℝ)
    (xs : List P) : (xs.map fun x => qmat t z S x).sum.PosSemidef := by
  induction xs with
  | nil => simpa using PosSemidef.zero
  | cons x xs ih =>
      rw [List.map_cons, List.sum_cons]
      exact (qmat_posSemidef t z S x).add ih

theorem one_le_stateD {Λ : ℝ} (hΛ : 0 ≤ Λ) (t : ℝ) (z : P → EuclideanSpace ℝ ι)
    (S : Matrix P κ ℝ) (xs : List P) : 1 ≤ stateD Λ t z S xs := by
  rw [Matrix.le_iff, stateD, add_sub_cancel_left]
  exact (sum_qmat_posSemidef t z S xs).smul hΛ

theorem pot_one_le (t : ℝ) (l : ℕ) (z : P → EuclideanSpace ℝ ι) (S : Matrix P κ ℝ) (i : P)
    {B : ℝ} (hB : ∀ j < l, (qmat (scale t l j) z S i).trace ≤ B) (hB0 : 0 ≤ B) :
    pot t l z S 1 i ≤ 2 * B := by
  rw [pot, inv_one]
  calc ∑ j ∈ Finset.range l, (1 / 2 : ℝ) ^ j * (qmat (scale t l j) z S i * 1).trace
      ≤ ∑ j ∈ Finset.range l, (1 / 2 : ℝ) ^ j * B := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Matrix.mul_one]
        exact mul_le_mul_of_nonneg_left (hB j (Finset.mem_range.1 hj)) (by positivity)
    _ = B * ∑ j ∈ Finset.range l, (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]; ring_nf
    _ ≤ B * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hB0
        rw [geom_sum_eq (by norm_num)]
        have : (0 : ℝ) ≤ (1 / 2) ^ l := by positivity
        rw [div_le_iff_of_neg (by norm_num)]
        linarith
    _ = 2 * B := by ring

end Potential

/-! ### The one-step guarantee (6.6) -/

section Step

variable {P : Type} [Fintype P] [DecidableEq P] {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
  [DecidableEq κ]

theorem sum_coupling_total {p : P → ℝ} (hp : IsLaw p) {c : ℝ} (hc : 0 ≤ c)
    (z : P → EuclideanSpace ℝ ι) : ∑ i, ∑ x, coupling p c z i x = 1 := by
  rw [← hp.2]
  exact Finset.sum_congr rfl fun i _ => sum_coupling_right hp.1 hc z i

/-- **Markov's inequality for the coupling.** -/
theorem coupling_markov {p : P → ℝ} (hp : IsLaw p) {c : ℝ} (hc : 0 ≤ c)
    (z : P → EuclideanSpace ℝ ι) (φ : P → P → ℝ) (hφ : ∀ i x, 0 ≤ φ i x) {H : ℝ} (hH : 0 < H)
    (hE : ∑ i, ∑ x, coupling p c z i x * φ i x ≤ 99 / 100 * H) :
    1 / 100 ≤ ∑ q ∈ Finset.univ.filter (fun q : P × P => φ q.1 q.2 ≤ H),
      coupling p c z q.1 q.2 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hpt : ∀ i x, coupling p c z i x ≤
      (if φ i x ≤ H then coupling p c z i x else 0) + coupling p c z i x * φ i x / H := by
    intro i x
    have h0 := coupling_nonneg p c z i x
    split_ifs with h
    · have : 0 ≤ coupling p c z i x * φ i x / H := by
        have := hφ i x
        positivity
      linarith
    · push Not at h
      rw [zero_add, le_div_iff₀ hH]
      exact mul_le_mul_of_nonneg_left h.le h0
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt i x
  simp only [Finset.sum_add_distrib] at hsum
  rw [sum_coupling_total hp hc z] at hsum
  have h2 : ∑ i, ∑ x, coupling p c z i x * φ i x / H ≤ 99 / 100 := by
    simp only [← Finset.sum_div]
    rw [div_le_iff₀ hH]
    linarith
  linarith

/-- **The one-step guarantee (6.6)** (l.1250–1286). Let the probability law `p` on the points be
supported on rows with `F_i(D) ≤ H₀`. If `47/48 · H₀`, `4r/Λ` and `2 · 2^{-l} F_l` are at most
`99/100 · H₁`, where `F_l` bounds `tr(J_{i,t}^* J_{i,t} D⁻¹)`, then independent `i, x ∼ p` have
`F_i(D + Λ J_{x,t}^* J_{x,t}) ≤ H₁` with probability at least `1/(300000 (d+1)^s)`, for points
in `ℝ^d` with `‖z_i‖² ≤ 5` and `s ≥ (e - 1)·10tl + ln 2000`. The proof: `PotDrop` bounds the
expected new potential under the coupling by `99/100 · H₁` in all cases, Markov gives coupling
mass `1/100`, and `couplingMass` (with `R² = 5`, `c = tl`) gives the product mass. -/
theorem elig_step (hPD : PotDrop) {z : P → EuclideanSpace ℝ ι} (hz : Function.Injective z)
    (hz5 : ∀ i, ‖z i‖ ^ 2 ≤ 5) (S : Matrix P κ ℝ) {t Λ : ℝ} {l : ℕ} {D : Matrix κ κ ℝ}
    (p : FinDist P) {H₀ H₁ Fl : ℝ} {s : ℕ} (ht : 0 < t) (hl : 1 ≤ l) (hΛ : 0 < Λ) (hD : 1 ≤ D)
    (hsupp : ∀ i, p.prob i ≠ 0 → pot t l z S D i ≤ H₀)
    (hFl : ∀ i, (qmat t z S i * D⁻¹).trace ≤ Fl) (hH₁ : 0 < H₁)
    (h1 : 47 / 48 * H₀ ≤ 99 / 100 * H₁) (h2 : 4 * Fintype.card κ / Λ ≤ 99 / 100 * H₁)
    (h3 : 2 * (1 / 2 : ℝ) ^ l * Fl ≤ 99 / 100 * H₁)
    (hs : (Real.exp 1 - 1) * (10 * (t * l)) + Real.log 2000 ≤ s) :
    1 / (300000 * ((Fintype.card ι : ℝ) + 1) ^ s) ≤
      ∑ i, ∑ x, if pot t l z S (D + Λ • qmat t z S x) i ≤ H₁ then p.prob i * p.prob x else 0 := by
  have hp : IsLaw p.prob := ⟨p.nonneg, p.sum_eq_one⟩
  have htl : 0 ≤ t * l := by positivity
  obtain ⟨hA, hB⟩ := hPD z hz S t Λ l D p.prob ht hl hΛ hD hp
  set f := ∑ i, p.prob i * pot t l z S D i with hf
  set Eπ := ∑ i, ∑ x, coupling p.prob (t * l) z i x * pot t l z S (D + Λ • qmat t z S x) i
    with hEπ
  have hfH : f ≤ H₀ := by
    calc f ≤ ∑ i, p.prob i * H₀ := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : p.prob i = 0
          · rw [h, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hsupp i h) (p.nonneg i)
      _ = H₀ := by rw [← Finset.sum_mul, p.sum_eq_one, one_mul]
  have hfl : ∑ i, p.prob i * (qmat t z S i * D⁻¹).trace ≤ Fl := by
    calc ∑ i, p.prob i * (qmat t z S i * D⁻¹).trace ≤ ∑ i, p.prob i * Fl :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hFl i) (p.nonneg i)
      _ = Fl := by rw [← Finset.sum_mul, p.sum_eq_one, one_mul]
  have hEle : Eπ ≤ 99 / 100 * H₁ := by
    by_cases hc1 : 4 * Fintype.card κ / Λ ≤ f
    · by_cases hc2 : 2 * (1 / 2 : ℝ) ^ l * ∑ i, p.prob i * (qmat t z S i * D⁻¹).trace ≤ f
      · have := hB hc1 hc2
        linarith
      · push Not at hc2
        have : 2 * (1 / 2 : ℝ) ^ l * ∑ i, p.prob i * (qmat t z S i * D⁻¹).trace ≤
            2 * (1 / 2 : ℝ) ^ l * Fl :=
          mul_le_mul_of_nonneg_left hfl (by positivity)
        linarith
    · push Not at hc1
      linarith
  have hφ : ∀ i x, 0 ≤ pot t l z S (D + Λ • qmat t z S x) i := by
    intro i x
    refine pot_nonneg t l z S ?_ i
    refine le_trans hD ?_
    rw [Matrix.le_iff, add_sub_cancel_left]
    exact (qmat_posSemidef t z S x).smul hΛ.le
  have hmk := coupling_markov hp htl z (fun i x => pot t l z S (D + Λ • qmat t z S x) i) hφ
    hH₁ hEle
  have hcm := couplingMass (p := p.prob) hp (t * l) htl z (10 * (t * l))
    (fun i => by nlinarith [hz5 i]) s hs _ hmk
  refine hcm.trans (le_of_eq ?_)
  rw [Finset.sum_filter, Fintype.sum_prod_type]

end Step

end CommunicationComplexity.SubpolyRank.Local
