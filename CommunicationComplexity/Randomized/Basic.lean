import CommunicationComplexity.Protocol.Deterministic
import CommunicationComplexity.Probability.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Randomized protocols

All randomness lives in finite seed spaces `Fin n`, with a `FinDist`, the library's finite
probability interface (see `docs/CONVENTIONS.md`). On a valid input `(x, y)` the error is the
probability over the seed that the output differs from `P.value x y`. Inputs outside the
promise are unconstrained.

* **Public coins** (`HasPublicCoinProtocol P ε c`): a seed distribution `μ` and a deterministic
  public-output protocol `π r` per seed. Every seed in the support has depth `≤ c`, and the
  worst-case error over valid inputs is `≤ ε`.
* **Private coins** (`HasPrivateCoinProtocol P ε c`): independent seeds `ra ∼ μA`, `rb ∼ μB`, and
  one protocol on `X × Fin nA` and `Y × Fin nB`. Each node sees only the speaker's input and own
  seed, and the tree depth is `≤ c`. Tree depth bounds every seed, supported or not, which is
  stricter than the public-coin condition; the private-to-public simulation only needs this
  direction.
* **One-sided error** (`HasOneSidedPublicCoinProtocol P b ε c`): every supported seed answers
  correctly on valid inputs whose value is not `b`. Error `≤ ε` is allowed only on inputs with
  value `b`.
* **Distributional error** (`HasDistributionalProtocol P ν ε c`): one deterministic protocol
  whose error, averaged over an input distribution `ν`, is `≤ ε`.

Main results: deterministic protocols embed into every model; private coins are simulated by
public coins (`HasPrivateCoinProtocol.hasPublicCoin`); errors and costs are monotone; local
reductions apply; and coin fixing (`HasPublicCoinProtocol.hasDistributional`, the easy direction
of Yao's principle). Amplification and Newman's theorem are later work.
-/

namespace CommunicationComplexity

open Protocol

variable {X Y X' Y' : Type*} {P : Problem X Y}

/-- `1` if the output `o` is wrong on `(x, y)`, else `0`. -/
def wrong (P : Problem X Y) (o : Bool) (x : X) (y : Y) : ℝ :=
  if o = P.value x y then 0 else 1

theorem wrong_nonneg (P : Problem X Y) (o : Bool) (x : X) (y : Y) : 0 ≤ wrong P o x y := by
  unfold wrong
  split_ifs <;> norm_num

/-- The error probability of the public-coin protocol `π` on `(x, y)`. -/
noncomputable def errProb (P : Problem X Y) {n : ℕ} (μ : FinDist (Fin n))
    (π : Fin n → Protocol X Y Bool) (x : X) (y : Y) : ℝ :=
  ∑ r, μ.prob r * wrong P ((π r).run x y) x y

/-- `P` has a public-coin protocol of cost `≤ c` and worst-case error `≤ ε`. -/
def HasPublicCoinProtocol (P : Problem X Y) (ε : ℝ) (c : ℕ) : Prop :=
  ∃ (n : ℕ) (μ : FinDist (Fin n)) (π : Fin n → Protocol X Y Bool),
    (∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c) ∧ ∀ x y, (x, y) ∈ P.domain → errProb P μ π x y ≤ ε

/-- `P` has a public-coin protocol of cost `≤ c` whose errors occur only on valid inputs with
value `b`, with probability `≤ ε` there. -/
def HasOneSidedPublicCoinProtocol (P : Problem X Y) (b : Bool) (ε : ℝ) (c : ℕ) : Prop :=
  ∃ (n : ℕ) (μ : FinDist (Fin n)) (π : Fin n → Protocol X Y Bool),
    (∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c) ∧
    (∀ x y, (x, y) ∈ P.domain → P.value x y ≠ b → ∀ r, μ.prob r ≠ 0 →
      (π r).run x y = P.value x y) ∧
    ∀ x y, (x, y) ∈ P.domain → P.value x y = b → errProb P μ π x y ≤ ε

/-- The error probability of a private-coin protocol on `(x, y)`. -/
noncomputable def privErrProb (P : Problem X Y) {nA nB : ℕ} (μA : FinDist (Fin nA))
    (μB : FinDist (Fin nB)) (π : Protocol (X × Fin nA) (Y × Fin nB) Bool) (x : X) (y : Y) : ℝ :=
  ∑ ra, ∑ rb, μA.prob ra * μB.prob rb * wrong P (π.run (x, ra) (y, rb)) x y

/-- `P` has a private-coin protocol of cost `≤ c` and worst-case error `≤ ε`. -/
def HasPrivateCoinProtocol (P : Problem X Y) (ε : ℝ) (c : ℕ) : Prop :=
  ∃ (nA nB : ℕ) (μA : FinDist (Fin nA)) (μB : FinDist (Fin nB))
    (π : Protocol (X × Fin nA) (Y × Fin nB) Bool),
    π.depth ≤ c ∧ ∀ x y, (x, y) ∈ P.domain → privErrProb P μA μB π x y ≤ ε

/-- The error of a deterministic protocol averaged over an input distribution `ν`. -/
noncomputable def distErr [Fintype X] [Fintype Y] (P : Problem X Y) (ν : FinDist (X × Y))
    (π : Protocol X Y Bool) : ℝ :=
  ∑ p, ν.prob p * wrong P (π.run p.1 p.2) p.1 p.2

/-- `P` has a deterministic protocol of cost `≤ c` with `ν`-average error `≤ ε`. -/
def HasDistributionalProtocol [Fintype X] [Fintype Y] (P : Problem X Y) (ν : FinDist (X × Y))
    (ε : ℝ) (c : ℕ) : Prop :=
  ∃ π : Protocol X Y Bool, π.depth ≤ c ∧ distErr P ν π ≤ ε

/-- The one-point distribution, for embedding deterministic protocols. -/
noncomputable def pointDist : FinDist (Fin 1) :=
  FinDist.uniform Finset.univ Finset.univ_nonempty

/-! ### Embeddings and monotonicity -/

theorem HasProtocol.hasPublicCoin {ε : ℝ} {c : ℕ} (h : HasProtocol P c) (hε : 0 ≤ ε) :
    HasPublicCoinProtocol P ε c := by
  obtain ⟨π, hd, hπ⟩ := h
  refine ⟨1, pointDist, fun _ => π, fun _ _ => hd, fun x y hv => ?_⟩
  simp [errProb, wrong, hπ x y hv, hε]

theorem HasProtocol.hasOneSidedPublicCoin {ε : ℝ} {c : ℕ} (h : HasProtocol P c) (b : Bool)
    (hε : 0 ≤ ε) : HasOneSidedPublicCoinProtocol P b ε c := by
  obtain ⟨π, hd, hπ⟩ := h
  refine ⟨1, pointDist, fun _ => π, fun _ _ => hd, fun x y hv _ _ _ => hπ x y hv,
    fun x y hv _ => ?_⟩
  simp [errProb, wrong, hπ x y hv, hε]

theorem HasProtocol.hasPrivateCoin {ε : ℝ} {c : ℕ} (h : HasProtocol P c) (hε : 0 ≤ ε) :
    HasPrivateCoinProtocol P ε c := by
  obtain ⟨π, hd, hπ⟩ := h
  refine ⟨1, 1, pointDist, pointDist, π.comap Prod.fst Prod.fst, by simpa using hd,
    fun x y hv => ?_⟩
  simp [privErrProb, wrong, hπ x y hv, hε]

/-- One-sided error is a special case of two-sided error. -/
theorem HasOneSidedPublicCoinProtocol.hasPublicCoin {b : Bool} {ε : ℝ} {c : ℕ}
    (h : HasOneSidedPublicCoinProtocol P b ε c) (hε : 0 ≤ ε) : HasPublicCoinProtocol P ε c := by
  obtain ⟨n, μ, π, hd, hgood, hbad⟩ := h
  refine ⟨n, μ, π, hd, fun x y hv => ?_⟩
  by_cases hb : P.value x y = b
  · exact hbad x y hv hb
  · have : errProb P μ π x y = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : μ.prob r = 0
      · simp [hr]
      · simp [wrong, hgood x y hv hb r hr]
    rw [this]
    exact hε

theorem HasPublicCoinProtocol.mono {ε ε' : ℝ} {c c' : ℕ} (h : HasPublicCoinProtocol P ε c)
    (hε : ε ≤ ε') (hc : c ≤ c') : HasPublicCoinProtocol P ε' c' := by
  obtain ⟨n, μ, π, hd, herr⟩ := h
  exact ⟨n, μ, π, fun r hr => (hd r hr).trans hc, fun x y hv => (herr x y hv).trans hε⟩

theorem HasPrivateCoinProtocol.mono {ε ε' : ℝ} {c c' : ℕ} (h : HasPrivateCoinProtocol P ε c)
    (hε : ε ≤ ε') (hc : c ≤ c') : HasPrivateCoinProtocol P ε' c' := by
  obtain ⟨nA, nB, μA, μB, π, hd, herr⟩ := h
  exact ⟨nA, nB, μA, μB, π, hd.trans hc, fun x y hv => (herr x y hv).trans hε⟩

/-- Public-coin protocols pull back along local reductions. -/
theorem HasPublicCoinProtocol.of_reduction {Q : Problem X' Y'} (r : P.Reduction Q) {ε : ℝ}
    {c : ℕ} (h : HasPublicCoinProtocol Q ε c) : HasPublicCoinProtocol P ε c := by
  obtain ⟨n, μ, π, hd, herr⟩ := h
  refine ⟨n, μ, fun s => (π s).comap r.mapA r.mapB, fun s hs => by simpa using hd s hs,
    fun x y hv => ?_⟩
  have := herr _ _ (r.valid x y hv)
  simpa [errProb, wrong, r.value_eq x y hv] using this

/-! ### Private coins are simulated by public coins -/

/-- **Private to public coins.** Draw both private seeds publicly; each party then uses its
own. Error and cost are unchanged. -/
theorem HasPrivateCoinProtocol.hasPublicCoin {ε : ℝ} {c : ℕ} (h : HasPrivateCoinProtocol P ε c) :
    HasPublicCoinProtocol P ε c := by
  obtain ⟨nA, nB, μA, μB, π, hd, herr⟩ := h
  let e : Fin nA × Fin nB ≃ Fin (nA * nB) := finProdFinEquiv
  let ρ : Fin (nA * nB) → Protocol X Y Bool := fun r =>
    π.comap (fun x => (x, (e.symm r).1)) (fun y => (y, (e.symm r).2))
  refine ⟨nA * nB, (μA.prod μB).law e, ρ, fun r _ => by simpa [ρ] using hd, fun x y hv => ?_⟩
  have hsum : errProb P ((μA.prod μB).law e) ρ x y = privErrProb P μA μB π x y := by
    unfold errProb privErrProb
    rw [FinDist.sum_law_mul (μA.prod μB) e
      (fun r => wrong P ((ρ r).run x y) x y), Fintype.sum_prod_type]
    simp [ρ, FinDist.prod_prob]
  rw [hsum]
  exact herr x y hv

/-! ### Coin fixing: the easy direction of Yao's principle -/

/-- **Coin fixing.** A public-coin protocol with worst-case error `ε` gives, for every input
distribution `ν` supported on valid inputs, a deterministic protocol of the same cost with
`ν`-average error `≤ ε`. The expected `ν`-error over the seed is `≤ ε`, so some supported seed
achieves it. -/
theorem HasPublicCoinProtocol.hasDistributional [Fintype X] [Fintype Y] {ε : ℝ} {c : ℕ}
    (h : HasPublicCoinProtocol P ε c) (ν : FinDist (X × Y))
    (hν : ∀ p, ν.prob p ≠ 0 → p ∈ P.domain) : HasDistributionalProtocol P ν ε c := by
  obtain ⟨n, μ, π, hd, herr⟩ := h
  have hswap : ∑ r, μ.prob r * distErr P ν (π r) = ∑ p, ν.prob p * errProb P μ π p.1 p.2 := by
    simp only [distErr, errProb, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
  have havg : ∑ r, μ.prob r * distErr P ν (π r) ≤ ε := by
    rw [hswap]
    calc ∑ p, ν.prob p * errProb P μ π p.1 p.2 ≤ ∑ p, ν.prob p * ε :=
          Finset.sum_le_sum fun p _ => by
            by_cases hp : ν.prob p = 0
            · simp [hp]
            · exact mul_le_mul_of_nonneg_left (herr _ _ (hν p hp)) (ν.nonneg p)
      _ = ε := by rw [← Finset.sum_mul, ν.sum_eq_one, one_mul]
  obtain ⟨r, hr, hle⟩ : ∃ r, μ.prob r ≠ 0 ∧ distErr P ν (π r) ≤ ε := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r₀, hr₀⟩ : ∃ r₀, μ.prob r₀ ≠ 0 := by
      by_contra h0
      push Not at h0
      have := μ.sum_eq_one
      simp [h0] at this
    have hlt : ε < ∑ r, μ.prob r * distErr P ν (π r) := by
      calc ε = ∑ r, μ.prob r * ε := by rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
        _ < ∑ r, μ.prob r * distErr P ν (π r) := by
          refine Finset.sum_lt_sum (fun r _ => ?_) ⟨r₀, Finset.mem_univ _, ?_⟩
          · by_cases hr : μ.prob r = 0
            · simp [hr]
            · exact mul_le_mul_of_nonneg_left (hcon r hr).le (μ.nonneg r)
          · exact mul_lt_mul_of_pos_left (hcon r₀ hr₀)
              (lt_of_le_of_ne (μ.nonneg r₀) (Ne.symm hr₀))
    linarith
  exact ⟨π r, hd r hr, hle⟩

end CommunicationComplexity
