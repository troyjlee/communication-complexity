import CommunicationComplexity.Bounds.SubpolyRank.Local.Finish
import CommunicationComplexity.Bounds.SubpolyRank.Local.Arith
import CommunicationComplexity.Bounds.SubpolyRank.Local.Merge

/-!
# Lemma 2.1 from the parts of §6

`matrixRect_of_parts : Selection → PotDrop → ClusterBound → MatrixRect` (§6.3, l.1240–1316) and
`localInterpBound_of_parts`, Luo's Lemma 2.1 (`LocalInterpBound`) from the remaining pinned parts
of `Local/Pins.lean`.

## Parameters

With `N = 16 + r² + n`, `ℓ = log₂ N ≥ 4` and `K = ⌈ℓ⌉` (so `N ≤ 2^K`):
`d = 2K + 5` (odd), `t = d a`, `l = 2K + 7`, `m = 140(K + 3)` anchors, `Λ = 100 N²`,
thresholds `H_u = 4N (95/96)^u + 1/(16N)` (the paper's `8n(95/96)^u`, plus a floor; the paper
stops at the first `u` with `H_u ≤ n^{-16}`, we use a fixed `m`), `δ² = 8(r+1)16^{-d}`, and the
integers `s ≥ (e-1)·10tl + ln 2000` (steps) and `s' ≥ (e-1)·16d(M+1)² + ln 2000` (clusters).

The anchors come from `Selection` with eligibility `F_i(D_u) ≤ H_u` (current eligibility), whose
one-step hypothesis is `elig_step` (`PotDrop`, Markov, `couplingMass`), for the rows' points
`z_i = (p_i, S_i/√r)` with `‖z_i‖² ≤ 5`. The clusters come from `ClusterBound` at each anchor
(`cluster_iter`) with `h = a`, `R = M + 1`; constancy from `sq_row_le` and `const_arith`; the
rectangle from the majority sign (`rect_of_const`). The cost is `final_arith`, with `C₀ = 300000`.
-/

namespace CommunicationComplexity.SubpolyRank.Local

open Matrix CubeRootRank
open scoped InnerProductSpace MatrixOrder

universe u v

/-! ### Facts about the points and the sign matrix -/

/-- `‖z_i‖² ≤ 5` for `z_i = (p_i, S_i/√r)` with `‖p_i‖ ≤ 2` and `S_i ∈ {±1}^r`. -/
theorem norm_locPts_sq_le {P : Type} {n r : ℕ} (p : P → EuclideanSpace ℝ (Fin n))
    (S : Matrix P (Fin r) ℝ) (hp : ∀ i, ‖p i‖ ≤ 2) (hS : ∀ i k, S i k = 1 ∨ S i k = -1)
    (i : P) : ‖locPts p S i‖ ^ 2 ≤ 5 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fintype.sum_sum_type]
  simp only [locPts_apply_inl, locPts_apply_inr, Real.norm_eq_abs, sq_abs, Fintype.card_fin]
  have h1 : ∑ k, (p i k) ^ 2 = ‖p i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs]
  have h2 : ∑ k : Fin r, (S i k / Real.sqrt r) ^ 2 ≤ 1 := by
    have hk : ∀ k, (S i k / Real.sqrt r) ^ 2 = 1 / r := by
      intro k
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
      rcases hS i k with h | h <;> rw [h] <;> norm_num
    simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; norm_num
    · rw [mul_one_div, div_self (by exact_mod_cast hr.ne')]
  have h3 : ‖p i‖ ^ 2 ≤ 4 := by
    have := hp i
    have h0 := norm_nonneg (p i)
    nlinarith
  linarith

/-- `tr J_{x,b}^* J_{x,b} ≤ r + r² ≤ 2N` for `b ≥ 1`. -/
theorem trace_qmat_le_two_N {P : Type} [Fintype P] [DecidableEq P] {n r : ℕ}
    (p : P → EuclideanSpace ℝ (Fin n)) (S : Matrix P (Fin r) ℝ)
    (hinj : Function.Injective (locPts p S)) (hS : ∀ i k, S i k = 1 ∨ S i k = -1) {b : ℝ}
    (hb : 1 ≤ b) (x : P) :
    (qmat b (locPts p S) S x).trace ≤ 2 * (16 + (r : ℝ) ^ 2 + n) := by
  have h := trace_qmat_le (by linarith) p S hinj hS x
  have h1 : (r : ℝ) ^ 2 / b ≤ (r : ℝ) ^ 2 := div_le_self (sq_nonneg _) hb
  have h2 : (r : ℝ) ≤ (r : ℝ) ^ 2 + 1 := by nlinarith
  have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem one_le_scale {t : ℝ} (ht : 1 ≤ t) {l j : ℕ} (hj : j < l) : 1 ≤ scale t l j := by
  have hjl : (j : ℝ) + 1 ≤ l := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [scale, le_div_iff₀ (by linarith)]
  nlinarith

theorem stateD_nil {P : Type} [Fintype P] [DecidableEq P] {ι : Type} [Fintype ι] {κ : Type}
    [DecidableEq κ] (Λ t : ℝ) (z : P → EuclideanSpace ℝ ι) (S : Matrix P κ ℝ) :
    stateD Λ t z S [] = 1 := by
  simp [stateD_def]

/-- The mass of `G` in terms of its sections `E_x = {y : (x, y) ∈ G}`. -/
theorem sum_mass_eq_sections {P Y : Type*} [Fintype P] [Fintype Y] [DecidableEq P]
    [DecidableEq Y] (μ : FinDist P) (ν : FinDist Y) (G : Finset (P × Y)) :
    ∑ q ∈ G, μ.prob q.1 * ν.prob q.2 =
      ∑ x, μ.prob x * ∑ y ∈ Finset.univ.filter (fun y => (x, y) ∈ G), ν.prob y := by
  rw [← Finset.filter_univ_mem G, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp

/-- The final mass: `exp(-C) ≤ κ^m (cρ)^{2m}/2` when the cost `1 + m(13 + s₁ ln(x₁+1)) +
2m(ln(1/c) + 13 + s₂ ln(x₂+1))` is at most `C`, for `κ = 1/(300000(x₁+1)^{s₁})` and
`ρ = 1/(300000(x₂+1)^{s₂})`. -/
theorem mass_lower {c C : ℝ} (hc : 0 < c) (x₁ s₁ x₂ s₂ m : ℕ)
    (hE : 1 + m * (13 + s₁ * Real.log ((x₁ : ℝ) + 1)) +
      2 * m * (Real.log (1 / c) + 13 + s₂ * Real.log ((x₂ : ℝ) + 1)) ≤ C) :
    Real.exp (-C) ≤ (1 / (300000 * ((x₁ : ℝ) + 1) ^ s₁)) ^ m *
      (c * (1 / (300000 * ((x₂ : ℝ) + 1) ^ s₂))) ^ (2 * m) / 2 := by
  set a₁ := 13 + s₁ * Real.log ((x₁ : ℝ) + 1)
  set a₂ := 13 + s₂ * Real.log ((x₂ : ℝ) + 1)
  have hsplit : Real.exp (-(1 + m * a₁ + 2 * m * (Real.log (1 / c) + a₂))) =
      Real.exp (-1) * Real.exp (-a₁) ^ m *
        (Real.exp (-Real.log (1 / c)) * Real.exp (-a₂)) ^ (2 * m) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
      ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hc' : Real.exp (-Real.log (1 / c)) = c := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hc]
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    have : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    exact inv_anti₀ (by norm_num) this
  have h1 := exp_neg_le_inv x₁ s₁
  have h2 := exp_neg_le_inv x₂ s₂
  calc Real.exp (-C) ≤ Real.exp (-(1 + m * a₁ + 2 * m * (Real.log (1 / c) + a₂))) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-1) * Real.exp (-a₁) ^ m *
        (Real.exp (-Real.log (1 / c)) * Real.exp (-a₂)) ^ (2 * m) := hsplit
    _ ≤ 1 / 2 * (1 / (300000 * ((x₁ : ℝ) + 1) ^ s₁)) ^ m *
        (c * (1 / (300000 * ((x₂ : ℝ) + 1) ^ s₂))) ^ (2 * m) := by
        rw [hc']
        gcongr
    _ = _ := by ring

/-! ### The pieces of §6.3 with the chosen parameters -/

theorem dotProduct_sub_self_le {r : ℕ} (u v : Fin r → ℝ) (hu : ∀ k, |u k| ≤ 1)
    (hv : ∀ k, |v k| ≤ 1) : (u - v) ⬝ᵥ (u - v) ≤ 4 * r := by
  have hk : ∀ k, (u - v) k * (u - v) k ≤ 4 := by
    intro k
    have h1 := abs_le.1 (hu k)
    have h2 := abs_le.1 (hv k)
    simp only [Pi.sub_apply]
    nlinarith
  calc (u - v) ⬝ᵥ (u - v) ≤ ∑ _k : Fin r, (4 : ℝ) := Finset.sum_le_sum fun k _ => hk k
    _ = 4 * r := by simp [mul_comm]

theorem sq_mulVec_sub_eq_four {P Y : Type*} [Fintype P] {r : ℕ} {f : P → Y → Bool}
    {S : Matrix P (Fin r) ℝ} {w : Y → Fin r → ℝ} (hF : ∀ i y, signMatrix f i y = (S *ᵥ w y) i)
    (i : P) (y y' : Y) (hne : f i y ≠ f i y') : (S *ᵥ (w y - w y')) i ^ 2 = 4 := by
  rw [mulVec_sub, Pi.sub_apply, ← hF, ← hF, signMatrix_apply, signMatrix_apply]
  cases hfy : f i y <;> cases hfy' : f i y' <;> simp_all <;> norm_num

/-- The start of the selection: `F_i(I) ≤ 4N ≤ H_0`. -/
theorem pot_start {P : Type} [Fintype P] [DecidableEq P] {n r : ℕ}
    (p : P → EuclideanSpace ℝ (Fin n)) (S : Matrix P (Fin r) ℝ)
    (hinj : Function.Injective (locPts p S)) (hS : ∀ i k, S i k = 1 ∨ S i k = -1) {N t Λ : ℝ}
    {l : ℕ} (hN : N = 16 + (r : ℝ) ^ 2 + n) (ht1 : 1 ≤ t) (i : P) :
    pot t l (locPts p S) S (stateD Λ t (locPts p S) S []) i ≤
      4 * N * (95 / 96 : ℝ) ^ ([] : List P).length + 1 / (16 * N) := by
  have hNpos : 0 < N := by rw [hN]; positivity
  rw [stateD_nil, List.length_nil, pow_zero]
  have := pot_one_le t l (locPts p S) S i (B := 2 * N)
    (fun j hj => by rw [hN]; exact trace_qmat_le_two_N p S hinj hS (one_le_scale ht1 hj) i)
    (by positivity)
  have : 0 ≤ 1 / (16 * N) := by positivity
  linarith

/-- **One step of the selection** with the chosen parameters: (6.6) for the thresholds
`H_u = 4N(95/96)^u + 1/(16N)`, `Λ = 100N²`, `l = 2K + 7`. -/
theorem anchor_step (hPD : PotDrop) {P : Type} [Fintype P] [DecidableEq P] {n r : ℕ}
    (p : P → EuclideanSpace ℝ (Fin n)) (S : Matrix P (Fin r) ℝ)
    (hinj : Function.Injective (locPts p S)) (hp : ∀ i, ‖p i‖ ≤ 2)
    (hS : ∀ i k, S i k = 1 ∨ S i k = -1) {N t Λ : ℝ} {K l s : ℕ}
    (hN : N = 16 + (r : ℝ) ^ 2 + n) (hNK : N ≤ (2 : ℝ) ^ K) (hl : l = 2 * K + 7)
    (hΛ : Λ = 100 * N ^ 2) (ht1 : 1 ≤ t)
    (hs : (Real.exp 1 - 1) * (10 * (t * l)) + Real.log 2000 ≤ s) (xs : List P) (q : FinDist P)
    (hq : ∀ i, q.prob i ≠ 0 → pot t l (locPts p S) S (stateD Λ t (locPts p S) S xs) i ≤
      4 * N * (95 / 96 : ℝ) ^ xs.length + 1 / (16 * N)) :
    1 / (300000 * (((n + r : ℕ) : ℝ) + 1) ^ s) ≤ ∑ i, ∑ x,
      if pot t l (locPts p S) S (stateD Λ t (locPts p S) S (x :: xs)) i ≤
        4 * N * (95 / 96 : ℝ) ^ (x :: xs).length + 1 / (16 * N)
      then q.prob i * q.prob x else 0 := by
  have hNpos : 0 < N := by rw [hN]; positivity
  have hrN : (r : ℝ) ≤ N := by
    rw [hN]
    have : (r : ℝ) ≤ (r : ℝ) ^ 2 + 1 := by nlinarith [sq_nonneg ((r : ℝ) - 1)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hΛpos : 0 < Λ := by rw [hΛ]; positivity
  have hl1 : 1 ≤ l := by omega
  have hD := one_le_stateD hΛpos.le t (locPts p S) S xs
  have hY : 0 ≤ 4 * N * (95 / 96 : ℝ) ^ (xs.length + 1) := by positivity
  have h2 : 4 * (Fintype.card (Fin r) : ℝ) / Λ ≤
      99 / 100 * (4 * N * (95 / 96 : ℝ) ^ (xs.length + 1) + 1 / (16 * N)) := by
    rw [Fintype.card_fin, hΛ]
    exact thr_floor_lam hNpos hrN hY
  have h3 : 2 * (1 / 2 : ℝ) ^ l * (2 * N) ≤
      99 / 100 * (4 * N * (95 / 96 : ℝ) ^ (xs.length + 1) + 1 / (16 * N)) := by
    rw [hl]
    exact thr_floor_tail hNpos hNK hY
  have key := elig_step hPD hinj (norm_locPts_sq_le p S hp hS) S q
    (H₀ := 4 * N * (95 / 96 : ℝ) ^ xs.length + 1 / (16 * N))
    (H₁ := 4 * N * (95 / 96 : ℝ) ^ (xs.length + 1) + 1 / (16 * N))
    (Fl := 2 * N) (s := s) (by linarith) hl1 hΛpos hD hq
    (fun i => (trace_qmat_mul_inv_le t (locPts p S) S hD i).trans
      (by rw [hN]; exact trace_qmat_le_two_N p S hinj hS ht1 i))
    (by positivity) (thr_drop hNpos.le (by positivity) _) h2 h3 hs
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at key
  simpa only [List.length_cons, stateD_cons] using key

/-- **Constancy** with the chosen parameters: a row with `F_i(D_m) ≤ H_m` is constant on a set of
columns where `‖J_{x,t}(w_y - w_{y'})‖ ≤ δ` at every anchor. -/
theorem row_const {P : Type} {Y : Type*} [Fintype P] [DecidableEq P] {n r : ℕ}
    (p : P → EuclideanSpace ℝ (Fin n)) (S : Matrix P (Fin r) ℝ)
    (hinj : Function.Injective (locPts p S)) (f : P → Y → Bool) (w : Y → Fin r → ℝ)
    (hw : ∀ y k, |w y k| ≤ 1) (hF : ∀ i y, signMatrix f i y = (S *ᵥ w y) i) {N t Λ δ : ℝ}
    {K l m d : ℕ} (hN : N = 16 + (r : ℝ) ^ 2 + n) (hNK : N ≤ (2 : ℝ) ^ K) (hl1 : 1 ≤ l)
    (hm : m = 140 * (K + 3)) (hd : d = 2 * K + 5) (hΛ : Λ = 100 * N ^ 2) (ht : 0 < t)
    (hδ2 : δ ^ 2 = 8 * ((r : ℝ) + 1) * (1 / 16 : ℝ) ^ d) (xs : List P) (hxs : xs.length = m)
    (i : P) (hi : pot t l (locPts p S) S (stateD Λ t (locPts p S) S xs) i ≤
      4 * N * (95 / 96 : ℝ) ^ m + 1 / (16 * N)) (y y' : Y)
    (hyy : ∀ x ∈ xs, (w y - w y') ⬝ᵥ (qmat t (locPts p S) S x *ᵥ (w y - w y')) ≤ δ ^ 2) :
    f i y = f i y' := by
  have hNpos : 0 < N := by rw [hN]; positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1N : (r : ℝ) + 1 ≤ N := by
    rw [hN]
    have : (r : ℝ) ≤ (r : ℝ) ^ 2 + 1 := by nlinarith [sq_nonneg ((r : ℝ) - 1)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have hnum : (4 * N * (95 / 96 : ℝ) ^ m + 1 / (16 * N)) * (4 * r + Λ * m * δ ^ 2) < 4 := by
    have := const_arith hNpos hNK hr0 hr1N
    rw [hΛ, hδ2, hm, hd]
    convert this using 3
  have hsq := sq_row_le (l := l) hinj S ht hl1 hΛ0 xs i (w y - w y') hyy
  rw [hxs] at hsq
  have hu := dotProduct_sub_self_le (w y) (w y') (hw y) (hw y')
  have hΛmδ : 0 ≤ Λ * m * δ ^ 2 := by positivity
  have huu : 0 ≤ (w y - w y') ⬝ᵥ (w y - w y') := by
    have := dotProduct_self_star_nonneg (w y - w y')
    simpa only [star_trivial] using this
  have hbound : (S *ᵥ (w y - w y')) i ^ 2 < 4 := by
    calc (S *ᵥ (w y - w y')) i ^ 2
        ≤ pot t l (locPts p S) S (stateD Λ t (locPts p S) S xs) i *
          ((w y - w y') ⬝ᵥ (w y - w y') + Λ * m * δ ^ 2) := hsq
      _ ≤ (4 * N * (95 / 96 : ℝ) ^ m + 1 / (16 * N)) * (4 * r + Λ * m * δ ^ 2) :=
          mul_le_mul hi (by linarith) (by linarith) (by positivity)
      _ < 4 := hnum
  by_contra hne
  have h4 := sq_mulVec_sub_eq_four hF i y y' hne
  linarith

/-- **The cost** with the chosen parameters: the mass `κ^m (cρ)^{2m}/2` is at least
`exp(-300000((1+a)ℓ⁴ + (1+M²)ℓ³ + ℓ ln(1/c)))`. -/
theorem cost_le {r n K d l m s s' : ℕ} {a M c t : ℝ} (ha : 1 ≤ a) (hc : 0 < c) (hc1 : c ≤ 1)
    (hK : K = ⌈lg r n⌉₊) (hd : d = 2 * K + 5) (hl : l = 2 * K + 7) (hm : m = 140 * (K + 3))
    (ht : t = (d : ℝ) * a)
    (hs : s = ⌈(Real.exp 1 - 1) * (10 * (t * l)) + Real.log 2000⌉₊)
    (hs' : s' = ⌈(Real.exp 1 - 1) * (16 * d * (M + 1) ^ 2) + Real.log 2000⌉₊) :
    Real.exp (-(300000 * ((1 + a) * lg r n ^ 4 + (1 + M ^ 2) * lg r n ^ 3 +
        lg r n * Real.log (1 / c)))) ≤
      (1 / (300000 * ((r : ℝ) + 1) ^ s')) ^ m *
        (c * (1 / (300000 * (((n + r : ℕ) : ℝ) + 1) ^ s))) ^ (2 * m) / 2 := by
  have hℓ := four_le_lg r n
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hKℓ : (K : ℝ) ≤ lg r n + 1 := by rw [hK]; exact ceil_lg_le r n
  have hLc : 0 ≤ Real.log (1 / c) := Real.log_nonneg (by rw [le_div_iff₀ hc]; linarith)
  have hd' : (d : ℝ) = 2 * (K : ℝ) + 5 := by rw [hd]; push_cast; ring
  have htl : t * (l : ℝ) = (2 * (K : ℝ) + 5) * a * (2 * K + 7) := by
    rw [ht, hd', hl]; push_cast; ring
  have he2 := exp_one_sub_one_le_two
  have he0 := exp_one_sub_one_nonneg
  have hl8 := log_two_thousand_le
  have hl0 := log_two_thousand_nonneg
  have hsle : (s : ℝ) ≤ 20 * ((2 * (K : ℝ) + 5) * a * (2 * K + 7)) + 9 := by
    have htl0 : 0 ≤ t * (l : ℝ) := by rw [htl]; positivity
    have h0 : 0 ≤ (Real.exp 1 - 1) * (10 * (t * l)) + Real.log 2000 := by positivity
    have h1 := Nat.ceil_lt_add_one h0
    rw [← hs] at h1
    have h2 : (Real.exp 1 - 1) * (10 * (t * l)) ≤ 2 * (10 * (t * l)) :=
      mul_le_mul_of_nonneg_right he2 (by positivity)
    rw [htl] at h1 h2
    linarith
  have hs'le : (s' : ℝ) ≤ 32 * ((2 * (K : ℝ) + 5) * (M + 1) ^ 2) + 9 := by
    have h0 : 0 ≤ (Real.exp 1 - 1) * (16 * d * (M + 1) ^ 2) + Real.log 2000 := by positivity
    have h1 := Nat.ceil_lt_add_one h0
    rw [← hs'] at h1
    have h2 : (Real.exp 1 - 1) * (16 * d * (M + 1) ^ 2) ≤ 2 * (16 * d * (M + 1) ^ 2) :=
      mul_le_mul_of_nonneg_right he2 (by positivity)
    rw [hd'] at h1 h2
    linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hrr : (r : ℝ) ≤ (r : ℝ) ^ 2 + 1 := by nlinarith [sq_nonneg ((r : ℝ) - 1)]
  have hL₁ : Real.log ((r : ℝ) + 1) ≤ lg r n := log_le_lg (by positivity) (by linarith)
  have hL₂ : Real.log (((n + r : ℕ) : ℝ) + 1) ≤ lg r n :=
    log_le_lg (by positivity) (by push_cast; linarith)
  have hfa := final_arith (K := (K : ℝ)) (s := (s : ℝ)) (s' := (s' : ℝ)) hℓ ha hLc
    hK0 hKℓ (Nat.cast_nonneg s) hsle (Nat.cast_nonneg s') hs'le
    (Real.log_nonneg (by linarith)) hL₁ (Real.log_nonneg (by push_cast; linarith)) hL₂
  have hm' : (m : ℝ) = 140 * ((K : ℝ) + 3) := by rw [hm]; push_cast; ring
  exact mass_lower hc r s' (n + r) s m (by rw [hm']; linarith)

/-! ### Lemma 2.1 for distinct points -/

/-- **§6.3**: `MatrixRect` from the selection of anchors, the potential drop and the cluster bound
(the coupling bound is `couplingMass`). The constant is `C₀ = 300000`. -/
theorem matrixRect_of_parts (hSel : Selection.{v}) (hPD : PotDrop) (hCB : ClusterBound.{v}) :
    MatrixRect.{v} := by
  refine ⟨300000, by norm_num, ?_⟩
  intro P _ _ Y _ _ r n f μ ν p S w a M c G hinj hp hS hw hF ha hM hc hcG hG
  -- the parameters, as opaque variables with their defining equations
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 16 + (r : ℝ) ^ 2 + n := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈lg r n⌉₊ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = 2 * K + 5 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = 2 * K + 7 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 140 * (K + 3) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (d : ℝ) * a := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 100 * N ^ 2 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌈(Real.exp 1 - 1) * (10 * (t * l)) + Real.log 2000⌉₊ :=
    ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s' : ℕ,
      s' = ⌈(Real.exp 1 - 1) * (16 * d * (M + 1) ^ 2) + Real.log 2000⌉₊ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = Real.sqrt (8 * ((r : ℝ) + 1) * (1 / 16 : ℝ) ^ d) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / (300000 * (((n + r : ℕ) : ℝ) + 1) ^ s) := ⟨_, rfl⟩
  obtain ⟨κc, hκc⟩ : ∃ κc : ℝ, κc = 1 / (300000 * ((r : ℝ) + 1) ^ s') := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : P → Finset Y, E = fun x => Finset.univ.filter (fun y => (x, y) ∈ G) :=
    ⟨_, rfl⟩
  obtain ⟨good, hgood⟩ : ∃ good : List P → P → Bool, good = fun xs i =>
      decide (pot t l (locPts p S) S (stateD Λ t (locPts p S) S xs) i ≤
        4 * N * (95 / 96 : ℝ) ^ xs.length + 1 / (16 * N)) := ⟨_, rfl⟩
  -- basic facts
  have hNK : N ≤ (2 : ℝ) ^ K := by rw [hN, hK]; exact le_two_pow_ceil_lg r n
  have ht1 : 1 ≤ t := by
    rw [ht]
    have : (5 : ℝ) ≤ d := by rw [hd]; push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    nlinarith
  have hl1 : 1 ≤ l := by omega
  have hc1 : c ≤ 1 := hcG.trans (sum_mass_le_one μ ν G)
  have hρpos : 0 < ρ := by rw [hρ]; positivity
  have hκpos : 0 < κc := by rw [hκc]; positivity
  have hsign : ∀ i y, (S *ᵥ w y) i = 1 ∨ (S *ᵥ w y) i = -1 := by
    intro i y
    rw [← hF, signMatrix_apply]
    split_ifs <;> simp
  -- the anchors
  have hEmass : c ≤ ∑ x, μ.prob x * ∑ y ∈ E x, ν.prob y := by
    rw [hE]
    exact hcG.trans (le_of_eq (sum_mass_eq_sections μ ν G))
  have hgood0 : ∀ i, good [] i := by
    intro i
    rw [hgood, decide_eq_true_eq]
    exact pot_start p S hinj hS hN ht1 i
  have hstep : ∀ xs : List P, xs.length < m → ∀ q : FinDist P,
      (∀ i, q.prob i ≠ 0 → good xs i) →
      ρ ≤ ∑ i, ∑ x, if good (x :: xs) i then q.prob i * q.prob x else 0 := by
    intro xs _ q hq
    have hs0 : (Real.exp 1 - 1) * (10 * (t * l)) + Real.log 2000 ≤ s := by
      rw [hs]; exact Nat.le_ceil _
    have key := anchor_step hPD p S hinj hp hS hN hNK hl hΛ ht1 hs0 xs q (fun i hi => by
      have := hq i hi
      rw [hgood, decide_eq_true_eq] at this
      exact this)
    rw [hρ, hgood]
    simpa only [decide_eq_true_eq] using key
  obtain ⟨xs, hxs_len, hxs⟩ := hSel μ ν E c hc hEmass good m ρ hρpos hgood0 hstep
  obtain ⟨A, hA⟩ : ∃ A : Finset P, A = Finset.univ.filter (fun i => good xs i) := ⟨_, rfl⟩
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Finset Y, Ω = Finset.univ.filter (fun y => ∀ x ∈ xs, y ∈ E x) :=
    ⟨_, rfl⟩
  rw [← hA, ← hΩ] at hxs
  have hμA0 : 0 ≤ ∑ i ∈ A, μ.prob i := Finset.sum_nonneg fun i _ => μ.nonneg i
  have hνΩ0 : 0 ≤ ∑ y ∈ Ω, ν.prob y := Finset.sum_nonneg fun y _ => ν.nonneg y
  have hcρ : 0 < (c * ρ) ^ (2 * m) := by positivity
  have hΩpos : 0 < ∑ y ∈ Ω, ν.prob y := by
    rcases hνΩ0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hxs; exact absurd hxs (not_le.2 hcρ)
  -- the clusters
  have hδ2 : δ ^ 2 = 8 * ((r : ℝ) + 1) * (1 / 16 : ℝ) ^ d := by
    rw [hδ]; exact Real.sq_sqrt (by positivity)
  have hδpos : 0 < δ := by rw [hδ]; exact Real.sqrt_pos.2 (by positivity)
  have hmk : 8 * (Fintype.card (Fin r) : ℝ) * (1 / 16 : ℝ) ^ d ≤ δ ^ 2 := by
    rw [hδ2, Fintype.card_fin]
    have : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ d := by positivity
    have : (8 : ℝ) * r ≤ 8 * ((r : ℝ) + 1) := by linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hfit : ∀ x, ∀ y ∈ E x, w y ⬝ᵥ (qmat a (locPts p S) S x *ᵥ w y) ≤ (M + 1) ^ 2 := by
    intro x y hy
    rw [hE] at hy
    rw [dotProduct_qmat]
    exact hG (x, y) (Finset.mem_filter.1 hy).2
  have hs0' : (Real.exp 1 - 1) * (16 * d * (M + 1) ^ 2) + Real.log 2000 ≤ s' := by
    rw [hs']; exact Nat.le_ceil _
  have hdodd : Odd d := ⟨K + 2, by omega⟩
  obtain ⟨T, -, hTmass, hTc⟩ := cluster_iter hCB hinj S w hsign ν E (h := a) (d := d)
    (R := M + 1) (δ := δ) (s := s') (by linarith) hdodd hδpos hmk hs0'
    hfit xs Ω hΩpos (fun x hx y hy => by rw [hΩ] at hy; exact (Finset.mem_filter.1 hy).2 x hx)
  rw [hxs_len, Fintype.card_fin, ← hκc] at hTmass
  have hTne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.sum_empty] at hTmass
    exact absurd hTmass (not_le.2 (by positivity))
  -- constancy
  have hconst : ∀ i ∈ A, ∀ y ∈ T, ∀ y' ∈ T, f i y = f i y' := by
    intro i hi y hy y' hy'
    have hgi : pot t l (locPts p S) S (stateD Λ t (locPts p S) S xs) i ≤
        4 * N * (95 / 96 : ℝ) ^ m + 1 / (16 * N) := by
      rw [hA] at hi
      have := (Finset.mem_filter.1 hi).2
      rw [hgood, decide_eq_true_eq, hxs_len] at this
      exact this
    exact row_const p S hinj f w hw hF hN hNK hl1 hm hd hΛ (by linarith) hδ2 xs hxs_len i hgi y y'
      (fun x hx => by rw [ht]; exact hTc x hx y hy y' hy')
  -- the rectangle
  obtain ⟨A', B', b, hmono, hmass⟩ := rect_of_const f μ ν A T hTne hconst
  refine ⟨A', B', b, hmono, le_trans ?_ hmass⟩
  have h1 : κc ^ m * (c * ρ) ^ (2 * m) ≤ κc ^ m * ((∑ i ∈ A, μ.prob i) * ∑ y ∈ Ω, ν.prob y) :=
    mul_le_mul_of_nonneg_left hxs (by positivity)
  have h2 : κc ^ m * ((∑ i ∈ A, μ.prob i) * ∑ y ∈ Ω, ν.prob y) ≤
      (∑ i ∈ A, μ.prob i) * (∑ y ∈ T, ν.prob y) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hTmass hμA0
  have hcost := cost_le ha hc hc1 hK hd hl hm ht hs hs'
  rw [← hκc, ← hρ] at hcost
  calc _ ≤ κc ^ m * (c * ρ) ^ (2 * m) / 2 := hcost
    _ ≤ (∑ i ∈ A, μ.prob i) * (∑ y ∈ T, ν.prob y) / 2 := by
        apply div_le_div_of_nonneg_right (h1.trans h2) (by norm_num)

/-- **Lemma 2.1 (Luo), from the remaining parts of §6.** -/
theorem localInterpBound_of_parts (hB : SignBasis.{u, v}) (hFB : FitBridge)
    (hSel : Selection.{v}) (hPD : PotDrop) (hCB : ClusterBound.{v}) :
    LocalInterpBound.{u, v} :=
  localInterpBound_of_matrixRect hB hFB (matrixRect_of_parts hSel hPD hCB)

/-- `PotDrop` from its chain of steps (6.4)–(6.6). -/
theorem potDrop_of_steps (hT : TraceIneq) (hL : LevelStep) (hD : DropStep) : PotDrop :=
  hD (hL hT)

/-- `ClusterBound` from its steps; the coupling bound is `couplingMass`. -/
theorem clusterBound_of_steps (hT : TensorRep) (hC : CommutatorBound.{v})
    (hS : ClusterStep.{v}) : ClusterBound.{v} :=
  hS hT hC couplingMass

/-- **Lemma 2.1 (Luo), from the leaves of §6**: each hypothesis is an independent pinned part of
`Local/Pins.lean`. -/
theorem localInterpBound_of_leaves (hB : SignBasis.{u, v}) (hFB : FitBridge)
    (hSel : Selection.{v}) (hTI : TraceIneq) (hLS : LevelStep) (hDS : DropStep)
    (hTR : TensorRep) (hCo : CommutatorBound.{v}) (hCS : ClusterStep.{v}) :
    LocalInterpBound.{u, v} :=
  localInterpBound_of_parts hB hFB hSel (potDrop_of_steps hTI hLS hDS)
    (clusterBound_of_steps hTR hCo hCS)

end CommunicationComplexity.SubpolyRank.Local
