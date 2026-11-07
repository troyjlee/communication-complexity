import CommunicationComplexity
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Sanity checks for the bounded-round target statements

These examples test the definitions of `Rounds/Interfaces.lean`:

* `permAct` is a left action, and `chainPerm` lets the first pair act first;
* `ipPcPair` alternates between Alice's and Bob's pairs, and with identity permutations `ipPC`
  is the inner product of `X` and `Y`; a small value is computed;
* `cycleCount 1 = n`; the point mass at `σ` makes the left side of `CycleMomentBound` equal to
  `2^{mn}`, and the point mass at `(1, 1)` makes the left side of `CollisionGainBound` equal to
  `4^n`, so neither bound is vacuous;
* the round model: a protocol in which Alice sends one bit and Bob outputs is a 1-round protocol
  but not a 2-round one, since the receiver of round 2 is Alice; a protocol in which Bob speaks
  first needs 2 rounds;
* one-way protocols are 1-round protocols, so `HasRoundPublicCoinProtocol (ipPC n 1) 1 0 c`
  holds for some `c`;
* `GraphProp V Connected` is `Conn V`;
* padding for Theorem 6.2 depends on parity: the 4-cycle is bipartite but the 5-cycle (one edge
  subdivided) is not, while isolated vertices keep a graph bipartite on any larger vertex set,
  odd or even (plan §2 item 8).
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.Rounds Equiv

/-! ### Permutations acting on bit vectors -/

example {n : ℕ} (σ τ : Perm (Fin n)) (w : Fin n → Bool) :
    permAct (σ * τ) w = permAct σ (permAct τ w) := by
  funext j
  simp [permAct, mul_inv_rev]

/-- The bit at `i` moves to `σ i`. -/
example {n : ℕ} (σ : Perm (Fin n)) (w : Fin n → Bool) (i : Fin n) : permAct σ w (σ i) = w i := by
  simp [permAct]

/-- `chainPerm ![A₁, A₂] = A₂ * A₁`: the first permutation acts first. -/
example {n : ℕ} (a b : Perm (Fin n)) : chainPerm ![a, b] = b * a := by
  simp [chainPerm]

/-! ### `IP∘PC` -/

/-- Round 1 is Alice's, round 2 is Bob's, round 3 is Alice's. -/
example {n : ℕ} (α : IpPcAlice n 3) (β : IpPcBob n 3) :
    ipPcPair α β 0 = α 0 ∧ ipPcPair α β 1 = β.2.2 0 ∧ ipPcPair α β 2 = α 1 :=
  ⟨rfl, rfl, rfl⟩

theorem chainPerm_one {n r : ℕ} : chainPerm (fun _ : Fin r => (1 : Perm (Fin n))) = 1 := by
  simp [chainPerm]

/-- With identity permutations, `IP∘PC` is the inner product of `X` and `Y`. -/
example {n r : ℕ} (α : IpPcAlice n r) (β : IpPcBob n r) (hα : ∀ i, α i = (1, 1))
    (hβ : ∀ i, β.2.2 i = (1, 1)) :
    (ipPC n r).value α β = decide (Examples.dot β.1 β.2.1 = 1) := by
  have h : ∀ i, ipPcPair α β i = (1, 1) := fun i => by
    unfold ipPcPair
    split_ifs
    · exact hα _
    · exact hβ _
  simp only [ipPC, Problem.total, h, chainPerm_one]
  congr 2

/-- A small value: `n = 2`, `r = 1`, `A₁ = 1`, `B₁` the transposition. Then
`B₁ Y = (1, 0) = X`, and `⟨X, B₁ Y⟩ = 1`. -/
example : (ipPC 2 1).value (fun _ => (1, swap 0 1)) (![true, false], ![false, true], finZeroElim)
    = true := by
  simp only [ipPC, Problem.total, decide_eq_true_eq]
  decide

/-! ### Cycles -/

theorem cycleCount_one (n : ℕ) : cycleCount (1 : Perm (Fin n)) = n := by
  rw [cycleCount_eq]
  have hbij : Function.Bijective (Quotient.mk (Perm.SameCycle.setoid (1 : Perm (Fin n)))) := by
    refine ⟨fun x y hxy => ?_, Quotient.mk_surjective⟩
    have h : (1 : Perm (Fin n)).SameCycle x y := Quotient.exact hxy
    exact Perm.sameCycle_one.1 h
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The point mass at `σ` gives `2^{mn}` on the left of `CycleMomentBound`: every
`σᵢ⁻¹ σᵢ = 1` has `n` cycles. -/
example (n m : ℕ) (σ : Fin m → Perm (Fin n)) :
    ∑ τ, (FinDist.uniform {σ} (Finset.singleton_nonempty _)).prob τ *
        (2 : ℝ) ^ (∑ i, cycleCount ((σ i)⁻¹ * τ i)) = 2 ^ (m * n) := by
  rw [Finset.sum_eq_single σ (fun τ _ hτ => by simp [FinDist.uniform_prob, hτ]) (by simp)]
  simp [FinDist.uniform_prob, cycleCount_one]

/-- The point mass at `(1, 1)` gives `4^n` on the left of `CollisionGainBound`: each
`Q^{(w,z)}` is a point mass. -/
example (n : ℕ) :
    ∑ w : Fin n → Bool, ∑ z : Fin n → Bool,
        ∑ u, (((FinDist.uniform {((1 : Perm (Fin n)), (1 : Perm (Fin n)))}
          (Finset.singleton_nonempty _)).law fun p => (permAct p.1 w, permAct p.2 z)).prob u) ^ 2 =
      4 ^ n := by
  have hpt : ∀ (w z : Fin n → Bool) (u : (Fin n → Bool) × (Fin n → Bool)),
      ((FinDist.uniform {((1 : Perm (Fin n)), (1 : Perm (Fin n)))}
          (Finset.singleton_nonempty _)).law fun p => (permAct p.1 w, permAct p.2 z)).prob u =
        if u = (w, z) then 1 else 0 := by
    intro w z u
    rw [FinDist.law_prob]
    rw [Finset.sum_eq_single ((1 : Perm (Fin n)), (1 : Perm (Fin n))) (fun p _ hp => by
      simp [FinDist.uniform_prob, hp]) (by simp)]
    have h1 : permAct (1 : Perm (Fin n)) w = w := by funext j; simp [permAct]
    have h2 : permAct (1 : Perm (Fin n)) z = z := by funext j; simp [permAct]
    by_cases hu : u = (w, z)
    · simp [FinDist.uniform_prob, h1, h2, hu]
    · simp [h1, h2, hu, Ne.symm hu]
  simp only [hpt, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  rw [← mul_pow]
  norm_num

/-! ### The round model -/

/-- Alice sends her bit, and Bob outputs it. -/
def aliceBitRound : LProtocol Bool Unit Bool :=
  .alice id fun b => .outB fun _ => b

example : aliceBitRound.IsRoundProtocol 1 :=
  ⟨⟨le_rfl, fun _ => trivial⟩, fun _ => rfl⟩

/-- The receiver of round 2 is Alice, so `aliceBitRound` is not a 2-round protocol in the paper's
convention: Bob outputs. -/
example : ¬ aliceBitRound.IsRoundProtocol 2 := fun h => by
  have := h.2 false
  simp [LProtocol.OutputBy] at this

/-- Bob sends his bit, and Alice outputs it. -/
def bobBitRound : LProtocol Unit Bool Bool :=
  .bob id fun b => .outA fun _ => b

/-- Bob speaking first starts round 2, so one round is not enough. -/
example : ¬ bobBitRound.IsRoundProtocol 1 := fun h => by
  have := h.1.1
  omega

example : bobBitRound.IsRoundProtocol 2 :=
  ⟨⟨le_rfl, fun _ => trivial⟩, fun _ => rfl⟩

theorem withinRounds_one_of_isOneWay {X Y O : Type*} :
    ∀ {π : LProtocol X Y O}, π.IsOneWay → π.WithinRounds false 1
  | .outA _, h => h.elim
  | .outB _, _ => trivial
  | .alice _ _, h => ⟨le_rfl, fun β => withinRounds_one_of_isOneWay (h β)⟩
  | .bob _ _, h => h.elim

theorem outputBy_true_of_isOneWay {X Y O : Type*} :
    ∀ {π : LProtocol X Y O}, π.IsOneWay → π.OutputBy true
  | .outA _, h => h.elim
  | .outB _, _ => rfl
  | .alice _ _, h => fun β => outputBy_true_of_isOneWay (h β)
  | .bob _ _, h => h.elim

/-- One-way protocols are 1-round protocols. -/
theorem isRoundProtocol_one_of_isOneWay {X Y O : Type*} {π : LProtocol X Y O}
    (h : π.IsOneWay) : π.IsRoundProtocol 1 :=
  ⟨withinRounds_one_of_isOneWay h, outputBy_true_of_isOneWay h⟩

/-- A deterministic one-way protocol is a 1-round public-coin protocol with error `0`. -/
theorem hasRoundPublicCoin_of_hasOneWay {X Y : Type*} {P : Problem X Y} {c : ℕ}
    (h : HasOneWayProtocol P c) : HasRoundPublicCoinProtocol P 1 0 c := by
  obtain ⟨π, hd, hw, hπ⟩ := h
  refine ⟨1, pointDist, fun _ => π, fun _ _ => ⟨hd, isRoundProtocol_one_of_isOneWay hw⟩,
    fun x y hv => ?_⟩
  simp [oneWayErrProb, wrong, hπ x y hv]

/-- The hypothesis of the `IP∘PC` targets is satisfiable at `r = 1`: Alice sends her input in one
round. Every `r ≥ 1` is `Rounds.ipPC_hasRoundProtocol`, checked in `RoundsMain.lean`. -/
example (n : ℕ) : ∃ c, HasRoundPublicCoinProtocol (ipPC n 1) 1 0 c :=
  ⟨Fintype.card (IpPcAlice n 1),
    hasRoundPublicCoin_of_hasOneWay (hasOneWayProtocol_of_card_le _
      (Nat.lt_two_pow_self).le)⟩

/-! ### Graph properties -/

example (V : Type*) : (GraphProp V SimpleGraph.Connected).domain = (GraphConnectivity.Conn V).domain :=
  rfl

example (V : Type*) (G H : SimpleGraph V) :
    (GraphProp V SimpleGraph.Connected).value G H = (GraphConnectivity.Conn V).value G H := by
  rw [Bool.eq_iff_iff, graphProp_value_eq_true_iff, GraphConnectivity.conn_value_eq_true_iff]

/-! ### Padding and parity (plan §2 item 8) -/

/-- An even cycle is bipartite. -/
example : (SimpleGraph.cycleGraph 4).Colorable 2 :=
  SimpleGraph.IsBipartite.cycleGraph_of_even ⟨2, rfl⟩

/-- Subdividing one edge of the 4-cycle gives the 5-cycle, which is not bipartite. So padding by
subdivision must not be used for bipartiteness when the number of new vertices is odd. -/
example : ¬ (SimpleGraph.cycleGraph 5).Colorable 2 := by
  intro h
  have h3 := SimpleGraph.chromaticNumber_cycleGraph_of_odd 5 (by norm_num) ⟨2, rfl⟩
  have h2 := h.chromaticNumber_le
  rw [h3] at h2
  exact absurd h2 (by decide)

/-- Isolated vertices keep a graph bipartite, on any larger vertex set, odd or even. -/
example {N M : ℕ} (f : Fin N ↪ Fin M) (G : SimpleGraph (Fin N)) (h : G.Colorable 2) :
    (G.map f).Colorable 2 :=
  h.map f

end CommunicationComplexityChecks
