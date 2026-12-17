import CommunicationComplexity.ArthurMerlin.Bitstrings
import CommunicationComplexity.ArthurMerlin.Network
import CommunicationComplexity.ArthurMerlin.Simulation

/-!
# From local probes to transcript privacy

One probe may charge one raw data bit and at most two shares per wire.
It may also look at complete vertex views, provided the corresponding
terminal values are determined by those charged data and shares.
For `D` probes, `2D+1` shares per wire suffice.
-/

namespace CommunicationComplexity.ArthurMerlin.Rows

open Parity

variable {W J I G : Type*} [AddCommGroup G] [Fintype I] [DecidableEq I]
    {m k l n D : ℕ}

/-- How one bit of an encoded transcript depends on data, shares and flows.
The sets are fixed before the raw input and the random tape are known. -/
structure Probe (h : I) (k₀ : Fin n)
    (a : Data m k → W → G) (f : Data m k → Terminals W J I G n)
    (run : Data m k → Coins W J I G n → Fin l → Bool) (p : Fin l) where
  /-- Charged raw data positions. -/
  raw : Finset (Fin m × Fin k)
  /-- Charged share indices at each wire. -/
  wire : W → Finset I
  /-- Vertices whose views can affect the probe. -/
  vertices : J → Finset (Fin n)
  /-- Each probe needs at most one raw bit. -/
  raw_le : raw.card ≤ 1
  /-- Each terminal can be a product of two shares. -/
  wire_le : ∀ w, (wire w).card ≤ 2
  /-- Agreement on charged inputs and shares fixes the relevant terminals. -/
  terminals : ∀ u v, (∀ i ∈ raw, u i.1 i.2 = v i.1 i.2) →
    ∀ x y, (∀ w i, i ∈ wire w → x w i = y w i) →
      ∀ j i, i ∈ vertices j → f u x j i = f v y j i
  /-- Those inputs, shares and views suffice to recover the probed bit. -/
  reads : ∀ u v, (∀ i ∈ raw, u i.1 i.2 = v i.1 i.2) →
    ∀ r t : Coins W J I G n,
      (∀ w i, i ∈ wire w → shares h (a u) r.1 w i = shares h (a v) t.1 w i) →
      (∀ j i, i ∈ vertices j →
        view (edges h k₀ (a u) (f u) r j) i = view (edges h k₀ (a v) (f v) t j) i) →
      run u r p = run v t p

private theorem probe_count {α : Type*} [DecidableEq α] {T : Finset (Fin l)} (hT : T.card ≤ D)
    (g : Fin l → Finset α) (b : ℕ) (hg : ∀ p, (g p).card ≤ b) :
    (T.biUnion g).card ≤ b * D := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun p _ => hg p)).trans ?_)
  rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left b hT

/-- A single change of variables on the complete tape protects the joint view
of an arbitrary set of probes, even across many dependent gates. -/
theorem couple_on_of_probes (domain : Data m k → Prop) {h : I} {k₀ : Fin n}
    {a : Data m k → W → G} {f : Data m k → Terminals W J I G n}
    {run : Data m k → Coins W J I G n → Fin l → Bool}
    (hv : ∀ u, domain u → Valid (a u) (f u))
    (P : ∀ p, Probe h k₀ a f run p) (hD : 2 * D < Fintype.card I) :
    ∀ T : Finset (Fin l), T.card ≤ D → ∃ S : Finset (Fin m × Fin k), S.card ≤ D ∧
      ∀ u v, domain u → domain v → (∀ i ∈ S, u i.1 i.2 = v i.1 i.2) →
        ∃ e : Equiv.Perm (Coins W J I G n), ∀ r, ∀ p ∈ T, run u r p = run v (e r) p := by
  intro T hT
  let R := T.biUnion fun p => (P p).raw
  let S := fun w => T.biUnion fun p => (P p).wire w
  let V := fun j => T.biUnion fun p => (P p).vertices j
  have hr : R.card ≤ D := by
    simpa using probe_count hT (fun p => (P p).raw) 1 (fun p => (P p).raw_le)
  have hw (w : W) : (S w).card < Fintype.card I :=
    (probe_count hT (fun p => (P p).wire w) 2 (fun p => (P p).wire_le w)).trans_lt hD
  refine ⟨R, hr, fun u v hu hv' huv => ?_⟩
  have eq (p) (hp : p ∈ T) : ∀ i ∈ (P p).raw, u i.1 i.2 = v i.1 i.2 :=
    fun i hi => huv i (Finset.mem_biUnion.mpr ⟨p, hp, hi⟩)
  have ht (x y : W → I → G) (hxy : ∀ w i, i ∈ S w → x w i = y w i) (j i) (hi : i ∈ V j) :
      f u x j i = f v y j i := by
    obtain ⟨p, hp, hi⟩ := Finset.mem_biUnion.mp hi
    exact (P p).terminals u v (eq p hp) x y
      (fun w t hwt => hxy w t (Finset.mem_biUnion.mpr ⟨p, hp, hwt⟩)) j i hi
  obtain ⟨e, he⟩ := network_coupling h k₀ (hv u hu) (hv v hv') S V hw ht
  exact ⟨e, fun r p hp => (P p).reads u v (eq p hp) r (e r)
    (fun w i hi => (he r).1 w i (Finset.mem_biUnion.mpr ⟨p, hp, hi⟩))
    (fun j i hi => (he r).2 j i (Finset.mem_biUnion.mpr ⟨p, hp, hi⟩))⟩

/-- Specialization to the promise that all or at most a quarter of the rows are hit. -/
theorem couples_of_probes {h : I} {k₀ : Fin n}
    {a : Data m k → W → G} {f : Data m k → Terminals W J I G n}
    {run : Data m k → Coins W J I G n → Fin l → Bool}
    (hv : ∀ u, promise u → Valid (a u) (f u))
    (P : ∀ p, Probe h k₀ a f run p) (hD : 2 * D < Fintype.card I) :
    Couples run D :=
  couple_on_of_probes promise hv P hD

/-- It suffices to verify local access bounds for the proposed encoding. The
random tapes may include more bits than the transcript delivered to the players. -/
theorem Layout.binary_bounds_of_probes {s q M d N : ℕ} [NeZero m]
    [Fintype W] [Fintype J] [Fintype G] {L : Layout (Fin l) m k s q}
    {h : I} {k₀ : Fin n} {a : Data m k → W → G} {f : Data m k → Terminals W J I G n}
    {run : Data m k → Coins W J I G n → Fin l → Bool}
    (hM : 0 < M) (hn : M * l ≤ N)
    (hsize : 12 * l ≤ (d + 2) * M)
    (hwidth : (1285 * (2 * (d + 2))) ^ 2 ≤ k)
    (hrows : 2 * (d + 2) * Nat.clog 2 (l + 1) + (d + 1) ≤ m)
    (hL : L.Sound)
    (hr : ∀ u, promise u → ∀ r, L.bad (run u r) = false ∧ L.data (run u r) = u)
    (hv : ∀ u, promise u → Valid (a u) (f u))
    (P : ∀ p, Probe h k₀ a f run p) (hD : 2 * (2 * (d + 2)) < Fintype.card I) :
    ∃ F : (Fin N → Bool) → (Fin N → Bool) → Bool,
      HasAMProtocol (Problem.total F) 0 (1 / 4) (Nat.clog 2 (s * M ^ q + k * M)) ∧
      (∃ ν, DiscBound (Problem.total F) ν ((2 ^ d : ℝ)⁻¹)) ∧
      ∀ b c, HasMAProtocol (Problem.total F) (1 / 3) b c → 4 * d ≤ 13 * (b + c + 2) ^ 2 := by
  classical
  exact Layout.binary_bounds hM hn hsize hwidth hrows hL
    (honest_of_run hr) (couples_of_probes hv P hD).private

end CommunicationComplexity.ArthurMerlin.Rows
