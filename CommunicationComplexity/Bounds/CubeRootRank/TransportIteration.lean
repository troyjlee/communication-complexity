import CommunicationComplexity.Bounds.CubeRootRank.TransportTruncation
import CommunicationComplexity.Bounds.CubeRootRank.OverlapScale

/-!
# The number of transport updates and the accumulated likelihood ratio

Song–Zhang, Lemma "From local predictions to a rectangle", the paragraph from "While
`μ_X(G) < 1/2`" to "The accumulated row log-likelihood bound is `O((1+C²) t log⁵(2n))`", and the
size of the likelihood ratio `8 N n^{40}` of one update.

## Setting

The potential is abstract. A run of the iteration is a sequence of potentials `F k` and of the
paper's quantities `R k` (`R = max_j B_0^{-j} r_j`). While the iteration runs (`k < m`, the
number of updates performed), the paper's bounds hold:
`R k > 1/2`, `(log 2) R k ≤ F k ≤ Λ R k + 1` (in the paper `Λ = O(log²(2n))`) and
`F (k+1) ≤ F k - R k / 40` (the decrease of `exists_anchor_bounded_ratio`); `F 0 ≤ B` (in the
paper `B = O(n log²(2n))`). `exists_transport_stop` phrases the same argument for an abstract
state space `σ` with a stopping predicate, a relation `step` for the legal updates, a potential,
the quantity `R` and a row law per state.

## Results

* `transport_potential_le_pow`: while running, `F k ≤ (1 - 1/(40(Λ+2)))^k F 0`.
* `transport_iterations_le` (**the number of updates**): `m ≤ 1 + 40 (Λ + 2) log(2B / log 2)`.
  For `Λ = O(log²(2n))` and `B = O(n log²(2n))` this is `O(log³(2n))`.
* `transport_law_le_pow`, `transport_logRatio_le` (**the accumulated likelihood ratio**): if every
  update multiplies the row weights by at most `ρ`, then after `m` updates `ν ≤ ρ^m μ`, and every
  row set `A` of positive final mass has `-log μ(A) ≤ m log ρ - log ν(A)`.
* `exists_transport_stop`: from any state `s₀` with potential at most `B`, the iteration
  produces a sequence `s 0 = s₀, …, s m` in which every `s (k+1)`, `k < m`, is a legal update
  (a `step`) of the running state `s k`, with potential lower by `rad (s k) / 40` and row law at
  most `ρ` times; `s m` is stopped, `m ≤ 1 + 40 (Λ + 2) log(2B / log 2)` and
  `law (s m) ≤ ρ^m law s₀`. `exists_transport_stop_logRatio` (for `ρ ≥ 1`) adds: every row set
  `A` of positive final mass has
  `-log μ_0(A) ≤ (1 + 40 (Λ + 2) log(2B / log 2)) log ρ - log μ_final(A)` (the paper's
  accumulated row log-likelihood bound, with `ρ = 8 N n^{40}`).
* `transport_coupling_scale_le`: the coupling scale `c = a_j a_{j+1} / (a_j - a_{j+1})` of an
  index `j < L` satisfies `c ≤ 4 t L` (`t > 0`).
* `transport_scaleL_le_log`: `L = ⌈log₂(4d)⌉ ≤ 6 log(2n)` for `d ≤ n + 1`, `n ≥ 1`.
* `trunc_tail_le`: for `s = ⌈100(1 + c C² + log n)⌉`, `exp((e-1) c C²/2 - s) ≤ n^{-90}`.
* `trunc_log_ratio_le`: `log(8 (d+1)^s n^{40}) ≤ 4800 (1 + C²) t log²(2n)` for the same `s`,
  `c ≤ 4 t L`, `t ≥ 1`, `d ≤ n + 1` (the paper's `log(8 N n^{40}) = O((1+C²) t log²(2n))`).
* `exists_anchor_bounded_ratio_paper`: `exists_anchor_bounded_ratio_coupling` with the paper's
  parameters `s = truncDeg n c C = ⌈100(1 + c C² + log n)⌉`, `N = (d+1)^s`, `T = N n^{40}`, for
  `n ≥ 1`, `d ≤ n + 1`, `t ≥ 1`, `0 ≤ c ≤ 4 t L` and `‖z_i‖ ≤ C/2`, under
  `80 M (12 n^{-90} + n^{-40}) ≤ R`; the likelihood ratio is at most `8 N n^{40}`, and
  `log(8 N n^{40}) ≤ 4800 (1 + C²) t log²(2n)`.

## Differences from the paper

* The potential, `R`, and the bounds `(log 2) R ≤ F ≤ Λ R + 1` and `F_0 ≤ B` are hypotheses
  (to be supplied by the formalization of `F`). The stopping rule `μ_X(G) ≥ 1/2` is abstract:
  the hypotheses are required only while running, and the paper's `R > 1/2` while running is a
  hypothesis. The update (`F (k+1) ≤ F k - R k / 40` and the likelihood ratio `ρ`) is a
  hypothesis on the sequence; `exists_anchor_bounded_ratio_paper` provides one update.
* The paper's `O(log³(2n))` updates is the explicit `1 + 40 (Λ + 2) log(2B / log 2)`;
  `transport_iterations_le` assumes `log 2 ≤ 2B`, which holds whenever at least one update is
  made (then `B ≥ F_0 > (log 2)/2`) and lets the bound be stated for `m = 0` as well.
* The contraction per update is `1 - 1/(40 (Λ + 2))`, from `F ≤ Λ R + 1 < (Λ + 2) R`; the paper
  writes `1 - c_1 / log²(2n)`.
* The paper's `N = (d+1)^{s+1}` is `N = (d+1)^s` here (`trunc_proj_exists` gives the better rank
  bound), and the paper's `O((1+C²) t log²(2n))` is the explicit `4800 (1 + C²) t log²(2n)`.
* The accumulated likelihood ratio is stated multiplicatively (`ν ≤ ρ^m μ`) and for row sets
  (`transport_logRatio_le`), which is how the paper uses it.

## Not proved

The potential `F(μ_X, D)` and its bounds `(log 2) R ≤ F ≲ R log²(2n) + 1`, the bound
`F_0 = O(n log²(2n))` on the initial potential, the bound `M = O(n log² n)` on the per-row
contributions and the expected decrease `E_x[F(μ'_x, D'_x)] ≤ F(μ, D) - R/20` are not proved
in this file; they are the inputs of the abstract statements. For `transportPot` the bounds
`(log 2) R ≤ F ≤ 320 log²(2n) R + 1` are in `TransportPotential.lean`, the expected decrease in
`TransportStep.lean`, and the per-row bound `320 log²(2n) d + 1` (which also bounds the initial
potential) is `abs_transportRowPot_le` in `TransportRectangle.lean`. The concrete states `(μ_X, D)` of the
iteration and the assembly of the lemma are in `TransportRectangle.lean`.
-/

namespace CommunicationComplexity.CubeRootRank

open Matrix
open scoped MatrixOrder

/-! ### The number of updates -/

section Count

/-- **Geometric decrease.** While the iteration runs, `F k ≤ (1 - 1/(40(Λ+2)))^k F 0`. -/
theorem transport_potential_le_pow {F R : ℕ → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ) {m : ℕ}
    (hR : ∀ k < m, 1 / 2 < R k) (hup : ∀ k < m, F k ≤ Λ * R k + 1)
    (hstep : ∀ k < m, F (k + 1) ≤ F k - R k / 40) :
    ∀ k ≤ m, F k ≤ (1 - 1 / (40 * (Λ + 2))) ^ k * F 0 := by
  have hc : 0 < 40 * (Λ + 2) := by positivity
  have hq0 : 0 ≤ 1 - 1 / (40 * (Λ + 2)) := by
    rw [sub_nonneg, div_le_one hc]
    linarith
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < m := hk
    have h1 := ih hk'.le
    have hq : F (k + 1) ≤ (1 - 1 / (40 * (Λ + 2))) * F k := by
      have hRk := hR k hk'
      have hFk := hup k hk'
      have hs := hstep k hk'
      have h2 : F k ≤ (Λ + 2) * R k := by nlinarith
      have h3 : F k / (40 * (Λ + 2)) ≤ R k / 40 := by
        rw [div_le_div_iff₀ hc (by norm_num)]
        nlinarith
      have h4 : (1 - 1 / (40 * (Λ + 2))) * F k = F k - F k / (40 * (Λ + 2)) := by ring
      linarith
    calc F (k + 1) ≤ (1 - 1 / (40 * (Λ + 2))) * F k := hq
      _ ≤ (1 - 1 / (40 * (Λ + 2))) * ((1 - 1 / (40 * (Λ + 2))) ^ k * F 0) :=
          mul_le_mul_of_nonneg_left h1 hq0
      _ = (1 - 1 / (40 * (Λ + 2))) ^ (k + 1) * F 0 := by ring

/-- **The number of updates.** Let `m` updates be made, and at every state `k < m` before
stopping let `R k > 1/2`, `(log 2) R k ≤ F k ≤ Λ R k + 1` and `F (k+1) ≤ F k - R k / 40`, with
`Λ ≥ 0`, `F 0 ≤ B` and `log 2 ≤ 2B`. Then `m ≤ 1 + 40 (Λ + 2) log(2B / log 2)`. -/
theorem transport_iterations_le {F R : ℕ → ℝ} {Λ B : ℝ} (hΛ : 0 ≤ Λ)
    (hB : Real.log 2 ≤ 2 * B) {m : ℕ} (hR : ∀ k < m, 1 / 2 < R k)
    (hlow : ∀ k < m, Real.log 2 * R k ≤ F k) (hup : ∀ k < m, F k ≤ Λ * R k + 1)
    (hstep : ∀ k < m, F (k + 1) ≤ F k - R k / 40) (hF0 : F 0 ≤ B) :
    (m : ℝ) ≤ 1 + 40 * (Λ + 2) * Real.log (2 * B / Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hBpos : 0 < B := by linarith
  have hlogB : 0 ≤ Real.log (2 * B / Real.log 2) :=
    Real.log_nonneg (by rw [le_div_iff₀ hl2]; linarith)
  have hc : 0 < 40 * (Λ + 2) := by positivity
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : 0 ≤ 40 * (Λ + 2) * Real.log (2 * B / Real.log 2) := by positivity
    push_cast
    linarith
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : k < k + 1 := Nat.lt_succ_self k
  have hpow := transport_potential_le_pow hΛ hR hup hstep k hk.le
  set q := 1 - 1 / (40 * (Λ + 2)) with hq_def
  have hq0 : 0 < q := by
    rw [hq_def, sub_pos, div_lt_one hc]
    linarith
  have hfloor : Real.log 2 / 2 < F k := by
    have h1 := hR k hk
    have h2 := hlow k hk
    nlinarith
  have h1 : Real.log 2 / 2 < q ^ k * B :=
    lt_of_lt_of_le hfloor (hpow.trans (mul_le_mul_of_nonneg_left hF0 (pow_nonneg hq0.le k)))
  have h2 : Real.log (Real.log 2 / 2) < Real.log (q ^ k * B) :=
    Real.log_lt_log (by positivity) h1
  rw [Real.log_mul (pow_pos hq0 k).ne' hBpos.ne', Real.log_pow] at h2
  have h3 : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hq0
  have h5 : Real.log (2 * B / Real.log 2) = Real.log B - Real.log (Real.log 2 / 2) := by
    rw [← Real.log_div hBpos.ne' (by positivity)]
    congr 1
    field_simp
  have h6 : (k : ℝ) * (1 / (40 * (Λ + 2))) < Real.log (2 * B / Real.log 2) := by
    have h7 : (k : ℝ) * Real.log q ≤ (k : ℝ) * (q - 1) :=
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k)
    have h8 : (k : ℝ) * (q - 1) = -((k : ℝ) * (1 / (40 * (Λ + 2)))) := by
      rw [hq_def]
      ring
    linarith
  have h9 : (k : ℝ) < 40 * (Λ + 2) * Real.log (2 * B / Real.log 2) := by
    rw [mul_one_div, div_lt_iff₀ hc] at h6
    linarith
  push_cast
  linarith

end Count

/-! ### The accumulated likelihood ratio -/

section Ratio

variable {X : Type*}

/-- **The accumulated likelihood ratio.** If each of the first `m` updates multiplies every row
weight by at most `ρ ≥ 0`, then `μ_m ≤ ρ^m μ_0`. -/
theorem transport_law_le_pow {μ : ℕ → X → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) {m : ℕ}
    (h : ∀ k < m, ∀ i, μ (k + 1) i ≤ ρ * μ k i) : ∀ k ≤ m, ∀ i, μ k i ≤ ρ ^ k * μ 0 i := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    intro i
    calc μ (k + 1) i ≤ ρ * μ k i := h k hk i
      _ ≤ ρ * (ρ ^ k * μ 0 i) := mul_le_mul_of_nonneg_left (ih (by omega) i) hρ
      _ = ρ ^ (k + 1) * μ 0 i := by ring

/-- **The accumulated row log-likelihood.** If `ν ≤ ρ^m μ` with `ρ > 0`, then every row set `A`
of positive `ν`-mass has positive `μ`-mass and `-log μ(A) ≤ m log ρ - log ν(A)`. -/
theorem transport_logRatio_le {μ ν : X → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ}
    (h : ∀ i, ν i ≤ ρ ^ m * μ i) (A : Finset X) (hA : 0 < ∑ i ∈ A, ν i) :
    0 < ∑ i ∈ A, μ i ∧
      -Real.log (∑ i ∈ A, μ i) ≤ m * Real.log ρ - Real.log (∑ i ∈ A, ν i) := by
  have h1 : ∑ i ∈ A, ν i ≤ ρ ^ m * ∑ i ∈ A, μ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => h i
  have hρm : 0 < ρ ^ m := pow_pos hρ m
  have hμA : 0 < ∑ i ∈ A, μ i := by
    by_contra hcon
    have : ρ ^ m * ∑ i ∈ A, μ i ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hρm.le (not_lt.1 hcon)
    linarith
  refine ⟨hμA, ?_⟩
  have h2 : Real.log (∑ i ∈ A, ν i) ≤ Real.log (ρ ^ m * ∑ i ∈ A, μ i) :=
    Real.log_le_log hA h1
  rw [Real.log_mul hρm.ne' hμA.ne', Real.log_pow] at h2
  linarith

/-- **The iteration stops.** Let `σ` be a state space with a stopping predicate (`run s` while
the iteration continues), a relation `step` saying which updates are legal, a potential `pot`,
the paper's quantity `rad` (`R`) and a row law `law s` per state. Suppose that every running
state satisfies `rad s > 1/2` and `(log 2) rad s ≤ pot s ≤ Λ rad s + 1`, and has a legal
successor (`step s s'`) whose potential is lower by at least `rad s / 40` and whose row law is at
most `ρ` times its own. Then from every state `s₀` with `pot s₀ ≤ B` there is a run of the
iteration: states `s 0 = s₀, s 1, …, s m` such that for every `k < m` the state `s k` runs and
`s (k+1)` is a legal update of it (`step (s k) (s (k+1))`, potential lower by
`rad (s k) / 40`, row law at most `ρ` times), the state `s m` is stopped,
`m ≤ 1 + 40 (Λ + 2) log(2B / log 2)` and `law (s m) ≤ ρ^m law s₀`. -/
theorem exists_transport_stop {σ : Type*} (run : σ → Prop) (step : σ → σ → Prop)
    (pot rad : σ → ℝ) (law : σ → X → ℝ) {Λ B ρ : ℝ} (hΛ : 0 ≤ Λ) (hB : Real.log 2 ≤ 2 * B)
    (hρ : 0 ≤ ρ)
    (hbd : ∀ s, run s → 1 / 2 < rad s ∧ Real.log 2 * rad s ≤ pot s ∧ pot s ≤ Λ * rad s + 1)
    (hstep : ∀ s, run s → ∃ s', step s s' ∧ pot s' ≤ pot s - rad s / 40 ∧
      ∀ i, law s' i ≤ ρ * law s i)
    (s₀ : σ) (h₀ : pot s₀ ≤ B) :
    ∃ (m : ℕ) (s : ℕ → σ), s 0 = s₀ ∧
      (∀ k < m, run (s k) ∧ step (s k) (s (k + 1)) ∧
        pot (s (k + 1)) ≤ pot (s k) - rad (s k) / 40 ∧
        ∀ i, law (s (k + 1)) i ≤ ρ * law (s k) i) ∧
      ¬ run (s m) ∧
      (m : ℝ) ≤ 1 + 40 * (Λ + 2) * Real.log (2 * B / Real.log 2) ∧
      ∀ i, law (s m) i ≤ ρ ^ m * law s₀ i := by
  classical
  let next : σ → σ := fun s => if h : run s then Classical.choose (hstep s h) else s
  have hnext : ∀ s, run s → step s (next s) ∧
      pot (next s) ≤ pot s - rad s / 40 ∧ ∀ i, law (next s) i ≤ ρ * law s i := by
    intro s h
    simp only [next, h, ↓reduceDIte]
    exact Classical.choose_spec (hstep s h)
  let seq : ℕ → σ := fun k => next^[k] s₀
  have hseq : ∀ k, seq (k + 1) = next (seq k) := fun k => Function.iterate_succ_apply' next k s₀
  have hbound : ∀ m, (∀ k < m, run (seq k)) →
      (m : ℝ) ≤ 1 + 40 * (Λ + 2) * Real.log (2 * B / Real.log 2) := fun m hm =>
    transport_iterations_le (F := fun k => pot (seq k)) (R := fun k => rad (seq k)) hΛ hB
      (fun k hk => (hbd _ (hm k hk)).1) (fun k hk => (hbd _ (hm k hk)).2.1)
      (fun k hk => (hbd _ (hm k hk)).2.2)
      (fun k hk => by
        rw [hseq]
        exact (hnext _ (hm k hk)).2.1) h₀
  have hex : ∃ k, ¬ run (seq k) := by
    by_contra h
    push Not at h
    have h1 := hbound (⌊1 + 40 * (Λ + 2) * Real.log (2 * B / Real.log 2)⌋₊ + 1) fun k _ => h k
    have h2 := Nat.lt_floor_add_one (1 + 40 * (Λ + 2) * Real.log (2 * B / Real.log 2))
    push_cast at h1
    linarith
  have hrun : ∀ k < Nat.find hex, run (seq k) := fun k hk => not_not.1 (Nat.find_min hex hk)
  refine ⟨Nat.find hex, seq, rfl, fun k hk => ?_, Nat.find_spec hex, hbound _ hrun, ?_⟩
  · rw [hseq]
    exact ⟨hrun k hk, hnext _ (hrun k hk)⟩
  refine transport_law_le_pow (μ := fun k => law (seq k)) hρ (fun k hk i => ?_) _ le_rfl
  rw [hseq]
  exact (hnext _ (hrun k hk)).2.2 i

/-- **The accumulated row log-likelihood at the stopped state.** Under the hypotheses of
`exists_transport_stop` with `ρ ≥ 1`, there is a run `s 0 = s₀, …, s m` of the iteration, each
`s (k+1)` a legal update of the running state `s k` as there, with `s m` stopped,
`m ≤ 1 + 40 (Λ + 2) log(2B / log 2)` and `law (s m) ≤ ρ^m law s₀`, such that every row set `A`
of positive mass under `law (s m)` has positive mass under `law s₀` and
`-log law s₀ (A) ≤ (1 + 40 (Λ + 2) log(2B / log 2)) log ρ - log law (s m) (A)`. -/
theorem exists_transport_stop_logRatio {σ : Type*} (run : σ → Prop) (step : σ → σ → Prop)
    (pot rad : σ → ℝ) (law : σ → X → ℝ) {Λ B ρ : ℝ} (hΛ : 0 ≤ Λ) (hB : Real.log 2 ≤ 2 * B)
    (hρ : 1 ≤ ρ)
    (hbd : ∀ s, run s → 1 / 2 < rad s ∧ Real.log 2 * rad s ≤ pot s ∧ pot s ≤ Λ * rad s + 1)
    (hstep : ∀ s, run s → ∃ s', step s s' ∧ pot s' ≤ pot s - rad s / 40 ∧
      ∀ i, law s' i ≤ ρ * law s i)
    (s₀ : σ) (h₀ : pot s₀ ≤ B) :
    ∃ (m : ℕ) (s : ℕ → σ), s 0 = s₀ ∧
      (∀ k < m, run (s k) ∧ step (s k) (s (k + 1)) ∧
        pot (s (k + 1)) ≤ pot (s k) - rad (s k) / 40 ∧
        ∀ i, law (s (k + 1)) i ≤ ρ * law (s k) i) ∧
      ¬ run (s m) ∧
      (m : ℝ) ≤ 1 + 40 * (Λ + 2) * Real.log (2 * B / Real.log 2) ∧
      (∀ i, law (s m) i ≤ ρ ^ m * law s₀ i) ∧
      ∀ A : Finset X, 0 < ∑ i ∈ A, law (s m) i →
        0 < ∑ i ∈ A, law s₀ i ∧
        -Real.log (∑ i ∈ A, law s₀ i) ≤
          (1 + 40 * (Λ + 2) * Real.log (2 * B / Real.log 2)) * Real.log ρ -
            Real.log (∑ i ∈ A, law (s m) i) := by
  obtain ⟨m, s, hs0, hchain, hs, hm, hlaw⟩ :=
    exists_transport_stop run step pot rad law hΛ hB (by linarith) hbd hstep s₀ h₀
  refine ⟨m, s, hs0, hchain, hs, hm, hlaw, fun A hA => ?_⟩
  obtain ⟨h1, h2⟩ := transport_logRatio_le (by linarith) hlaw A hA
  refine ⟨h1, h2.trans ?_⟩
  have := mul_le_mul_of_nonneg_right hm (Real.log_nonneg hρ)
  linarith

end Ratio

/-! ### The size of one likelihood ratio -/

section Size

/-- The paper's truncation degree `s = ⌈100(1 + c C² + log n)⌉`. -/
noncomputable def truncDeg (n : ℕ) (c C : ℝ) : ℕ :=
  ⌈100 * (1 + c * C ^ 2 + Real.log n)⌉₊

/-- The coupling scale `c = a_j a_{j+1} / (a_j - a_{j+1})` of a maximizing index `j < L` is at
most `4 t L`. -/
theorem transport_coupling_scale_le {t : ℝ} (ht : 0 < t) {d j : ℕ} (hj : j < scaleL d) :
    scaleA t d j * scaleA t d (j + 1) / (scaleA t d j - scaleA t d (j + 1)) ≤
      4 * t * scaleL d := by
  have hL0 : 0 < scaleL d := by omega
  have hL : (0 : ℝ) < scaleL d := by exact_mod_cast hL0
  have hdiff : scaleA t d j - scaleA t d (j + 1) = t / scaleL d := by
    unfold scaleA
    push_cast
    field_simp
    ring
  have h1 : scaleA t d j ≤ 2 * t := by
    unfold scaleA
    have : 0 ≤ (j : ℝ) / scaleL d := by positivity
    nlinarith
  have h2 : scaleA t d (j + 1) ≤ 2 * t := by
    unfold scaleA
    have : 0 ≤ ((j + 1 : ℕ) : ℝ) / scaleL d := by positivity
    nlinarith
  have h3 : t ≤ scaleA t d (j + 1) := le_scaleA ht.le hL0 hj
  have h4 : t ≤ scaleA t d j := le_scaleA ht.le hL0 hj.le
  rw [hdiff, div_le_iff₀ (by positivity)]
  have h5 : 4 * t * scaleL d * (t / scaleL d) = 4 * t ^ 2 := by
    field_simp
  rw [h5]
  nlinarith

/-- `log 2 > 2/3`. -/
theorem iter_two_thirds_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num at this
  linarith

/-- `L = ⌈log₂(4d)⌉ ≤ 6 log(2n)` for `d ≤ n + 1` and `n ≥ 1`. -/
theorem transport_scaleL_le_log {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n + 1) :
    (scaleL d : ℝ) ≤ 6 * Real.log (2 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 := iter_two_thirds_lt_log_two
  have hlog : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log (by norm_num) (by linarith)
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0
    have : scaleL 0 = 0 := by simp [scaleL]
    rw [this, Nat.cast_zero]
    linarith
  have hlt : 2 ^ (scaleL d - 1) < 4 * d := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hL := scaleL_pos hd0
  have h16 : 2 ^ scaleL d < 16 * n := by
    have : 2 ^ scaleL d = 2 ^ (scaleL d - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    omega
  have h16' : (2 : ℝ) ^ scaleL d < 16 * n := by exact_mod_cast h16
  have h1 : (scaleL d : ℝ) * Real.log 2 < Real.log (16 * n) := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by positivity) h16'
  have h2 : Real.log (16 * n) = 3 * Real.log 2 + Real.log (2 * n) := by
    rw [show (16 : ℝ) * n = 2 ^ 3 * (2 * n) by ring, Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    push_cast
    ring
  have h3 : (scaleL d : ℝ) * Real.log 2 < 6 * Real.log (2 * n) * Real.log 2 := by
    nlinarith
  exact (lt_of_mul_lt_mul_right h3 (by linarith)).le

/-- **The truncation tail** for the paper's degree `s = ⌈100(1 + c C² + log n)⌉`:
`exp((e - 1) c C²/2 - s) ≤ n^{-90}`. -/
theorem trunc_tail_le {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c) (C : ℝ) :
    Real.exp ((Real.exp 1 - 1) * (c * C ^ 2 / 2) - truncDeg n c C) ≤ 1 / (n : ℝ) ^ 90 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn'
  have he : Real.exp 1 - 1 ≤ 2 := by
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have he0 : 0 ≤ Real.exp 1 - 1 := sub_nonneg.2 (Real.one_le_exp zero_le_one)
  have hcC : 0 ≤ c * C ^ 2 := by positivity
  have hs := Nat.le_ceil (100 * (1 + c * C ^ 2 + Real.log n))
  have h1 : (Real.exp 1 - 1) * (c * C ^ 2 / 2) ≤ c * C ^ 2 := by nlinarith
  have h2 : (Real.exp 1 - 1) * (c * C ^ 2 / 2) - truncDeg n c C ≤
      -(Real.log ((n : ℝ) ^ 90)) := by
    rw [Real.log_pow, truncDeg]
    push_cast
    linarith
  calc Real.exp ((Real.exp 1 - 1) * (c * C ^ 2 / 2) - truncDeg n c C)
      ≤ Real.exp (-(Real.log ((n : ℝ) ^ 90))) := Real.exp_le_exp.2 h2
    _ = 1 / (n : ℝ) ^ 90 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

/-- **The size of the likelihood ratio** (the paper's `log(8 N n^{40}) = O((1+C²) t log²(2n))`).
For `n ≥ 1`, `d ≤ n + 1`, `t ≥ 1`, `0 ≤ c ≤ 4 t L` with `L = ⌈log₂(4d)⌉`, and
`s = ⌈100(1 + c C² + log n)⌉`: `log(8 (d+1)^s n^{40}) ≤ 4800 (1 + C²) t log²(2n)`. -/
theorem trunc_log_ratio_le {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ n + 1) {t c : ℝ} (ht : 1 ≤ t)
    (hc0 : 0 ≤ c) (hc : c ≤ 4 * t * scaleL d) (C : ℝ) :
    Real.log (8 * (((d : ℝ) + 1) ^ truncDeg n c C * (n : ℝ) ^ 40)) ≤
      4800 * (1 + C ^ 2) * t * Real.log (2 * n) ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 := iter_two_thirds_lt_log_two
  set ℓ := Real.log (2 * n) with hℓ
  have hlog2 : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
  have hℓ0 : 0 < ℓ := by linarith
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn'
  have hlogn' : Real.log n ≤ ℓ := Real.log_le_log (by linarith) (by linarith)
  have hd' : ((d : ℝ) + 1) ≤ (n : ℝ) + 2 := by
    have : (d : ℝ) ≤ n + 1 := by exact_mod_cast hd
    linarith
  have hlogd0 : 0 ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hlogd : Real.log ((d : ℝ) + 1) ≤ 2 * ℓ := by
    have h1 : (d : ℝ) + 1 ≤ (2 * n) ^ 2 := by nlinarith
    calc Real.log ((d : ℝ) + 1) ≤ Real.log ((2 * n) ^ 2) :=
          Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) d]) h1
      _ = 2 * ℓ := by rw [Real.log_pow]; push_cast; ring
  have hL := transport_scaleL_le_log hn hd
  have hcC : 0 ≤ c * C ^ 2 := by positivity
  have hcC' : c * C ^ 2 ≤ 24 * t * ℓ * C ^ 2 := by
    have : c ≤ 24 * t * ℓ := by nlinarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg C)
  set s := truncDeg n c C with hs_def
  have hs : (s : ℝ) ≤ 100 * (1 + c * C ^ 2 + Real.log n) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hexp : Real.log (8 * (((d : ℝ) + 1) ^ s * (n : ℝ) ^ 40)) =
      3 * Real.log 2 + s * Real.log ((d : ℝ) + 1) + 40 * Real.log n := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [hexp]
  have h1 : (s : ℝ) * Real.log ((d : ℝ) + 1) ≤
      (101 + 2400 * t * ℓ * C ^ 2 + 100 * ℓ) * (2 * ℓ) := by
    have : (s : ℝ) ≤ 101 + 2400 * t * ℓ * C ^ 2 + 100 * ℓ := by nlinarith
    exact mul_le_mul this hlogd hlogd0 (by positivity)
  -- `ℓ ≥ log 2 > 2/3` gives `ℓ ≤ (3/2) ℓ²` and `log 2 ≤ (3/2) ℓ²`
  have hℓ1 : ℓ ≤ 3 / 2 * ℓ ^ 2 := by nlinarith
  have hl2le : Real.log 2 ≤ 3 / 2 * ℓ ^ 2 := by nlinarith
  have htC : 0 ≤ t * C ^ 2 * ℓ ^ 2 := by positivity
  have hℓ2 : 0 ≤ ℓ ^ 2 := sq_nonneg ℓ
  nlinarith

end Size

/-! ### The choice of the next state with the paper's parameters -/

section Paper

variable {X : Type*} [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι]

/-- **The choice of the next state with the paper's parameters.** Let `μ` be a probability law
on the rows, `n ≥ 1`, `d = |ι| ≤ n + 1`, `t ≥ 1`, `0 ≤ c ≤ 4 t L` (`L = ⌈log₂(4d)⌉`), and let
`z_i ∈ ℝ^d` with `‖z_i‖ ≤ C/2`. Put `s = truncDeg n c C = ⌈100(1 + c C² + log n)⌉`,
`N = (d+1)^s` and `T = N n^{40}`, and let `S = K^{1/2}` for `K = couplingKernel μ c z`. If the
expected new potential satisfies `∑_i ∑_x π_ix φ x i ≤ F₀ - R/20` for `π = coupling μ c z`,
`|φ| ≤ M`, `F₀ ≤ M`, `R > 0` and `80 M (12 n^{-90} + n^{-40}) ≤ R`, then there is an orthogonal
projection `E` of trace at most `N` containing the range of the truncated Gram matrix of degree
at most `s`, and an anchor `x` with `μ_x > 0` whose conditional law `ν` of the remaining pairs is
a probability law with `ν_i ≤ 8 N n^{40} μ_i` and `∑_i ν_i φ x i ≤ F₀ - R/40`. Moreover
`log(8 N n^{40}) ≤ 4800 (1 + C²) t log²(2n)`. -/
theorem exists_anchor_bounded_ratio_paper {μ : X → ℝ} (hμ : IsLaw μ) {n : ℕ} (hn : 1 ≤ n)
    (hd : Fintype.card ι ≤ n + 1) {t c C : ℝ} (ht : 1 ≤ t) (hc0 : 0 ≤ c)
    (hc : c ≤ 4 * t * scaleL (Fintype.card ι)) (z : X → EuclideanSpace ℝ ι)
    (hz : ∀ i, ‖z i‖ ≤ C / 2) (φ : X → X → ℝ) {M F₀ R : ℝ} (hφ : ∀ x i, |φ x i| ≤ M)
    (hF₀ : F₀ ≤ M) (hR : 0 < R) (hdec : ∑ i, ∑ x, coupling μ c z i x * φ x i ≤ F₀ - R / 20)
    (hdel : 80 * M * (12 / (n : ℝ) ^ 90 + 1 / (n : ℝ) ^ 40) ≤ R) :
    ∃ E : Matrix X X ℝ, Eᵀ = E ∧ E * E = E ∧
      (vecMulVec (fun i => √(μ i)) (fun i => √(μ i)) ⊙
        gaussGramLow c z (truncDeg n c C + 1)) * (1 - E) = 0 ∧
      E.trace ≤ ((Fintype.card ι : ℝ) + 1) ^ truncDeg n c C ∧
      Real.log (8 * (((Fintype.card ι : ℝ) + 1) ^ truncDeg n c C * (n : ℝ) ^ 40)) ≤
        4800 * (1 + C ^ 2) * t * Real.log (2 * n) ^ 2 ∧
      ∃ x, 0 < μ x ∧
        IsLaw (truncCond μ (CFC.sqrt (couplingKernel μ c z)) E
          (((Fintype.card ι : ℝ) + 1) ^ truncDeg n c C * (n : ℝ) ^ 40) x) ∧
        (∀ i, truncCond μ (CFC.sqrt (couplingKernel μ c z)) E
          (((Fintype.card ι : ℝ) + 1) ^ truncDeg n c C * (n : ℝ) ^ 40) x i ≤
          8 * (((Fintype.card ι : ℝ) + 1) ^ truncDeg n c C * (n : ℝ) ^ 40) * μ i) ∧
        ∑ i, truncCond μ (CFC.sqrt (couplingKernel μ c z)) E
          (((Fintype.card ι : ℝ) + 1) ^ truncDeg n c C * (n : ℝ) ^ 40) x i * φ x i ≤
          F₀ - R / 40 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : ∀ i, 2 * c * ‖z i‖ ^ 2 ≤ c * C ^ 2 / 2 := fun i => by
    have h1 : ‖z i‖ ^ 2 ≤ (C / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hz i) 2
    nlinarith
  have hN : (0 : ℝ) < ((Fintype.card ι : ℝ) + 1) ^ truncDeg n c C := by positivity
  have hT : (0 : ℝ) < ((Fintype.card ι : ℝ) + 1) ^ truncDeg n c C * (n : ℝ) ^ 40 := by
    positivity
  obtain ⟨x₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hμ.2]; exact one_ne_zero : ∑ i, μ i ≠ 0)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hφ x₀ x₀)
  have hdel' : 80 * M * (12 * Real.exp ((Real.exp 1 - 1) * (c * C ^ 2 / 2) - truncDeg n c C) +
      ((Fintype.card ι : ℝ) + 1) ^ truncDeg n c C /
        (((Fintype.card ι : ℝ) + 1) ^ truncDeg n c C * (n : ℝ) ^ 40)) ≤ R := by
    have h1 := trunc_tail_le hn hc0 C
    have h2 : ((Fintype.card ι : ℝ) + 1) ^ truncDeg n c C /
        (((Fintype.card ι : ℝ) + 1) ^ truncDeg n c C * (n : ℝ) ^ 40) = 1 / (n : ℝ) ^ 40 := by
      field_simp
    rw [h2]
    refine le_trans ?_ hdel
    have h80 : (0 : ℝ) ≤ 80 * M := by linarith
    have h3 : 12 * Real.exp ((Real.exp 1 - 1) * (c * C ^ 2 / 2) - truncDeg n c C) +
        1 / (n : ℝ) ^ 40 ≤ 12 / (n : ℝ) ^ 90 + 1 / (n : ℝ) ^ 40 := by
      have : 12 / (n : ℝ) ^ 90 = 12 * (1 / (n : ℝ) ^ 90) := by ring
      rw [this]
      linarith
    exact mul_le_mul_of_nonneg_left h3 h80
  obtain ⟨E, hEt, hE, hlow, htr, x, hx, -, hlaw, hratio, hpot⟩ :=
    exists_anchor_bounded_ratio_coupling hμ hc0 z (truncDeg n c C) hA hT φ hφ hF₀ hR hdec hdel'
  exact ⟨E, hEt, hE, hlow, htr, trunc_log_ratio_le hn hd ht hc0 hc C, x, hx, hlaw, hratio, hpot⟩

end Paper

end CommunicationComplexity.CubeRootRank
