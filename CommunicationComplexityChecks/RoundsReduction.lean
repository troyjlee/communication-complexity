import CommunicationComplexity

/-!
# Sanity checks for the reduction of Section 6.1

These examples test `Rounds/Reduction.lean`:

* the `Fin 4` gadget: `σ_X` and `σ_Y` are involutions, `τ² = 1`, `σ_Y σ_X σ_Y σ_X = τ`
  (Equation (11)), `π` is a full cycle, and `π τ = (1 3)` is not;
* the layered lemma on a tiny instance, in both directions, and the failure of its conclusion
  for `K = 0`;
* the ownership of the layers: the round-`i` layers belong to the owner of round `i`, everything
  else to Bob;
* the reduction on small concrete inputs: the composite of the `13` layers on `Fin 2 × Fin 4`
  for `n = 2, r = 1`, and the whole reduction to `BConn 52` for `n = 1, r = 1`, for both answers
  (the latter by `decide +kernel`, which skips the elaborator's evaluation and lets the kernel
  check the computation directly);
* padding from `BConn 2` to `BConn 3`, for a connected and a disconnected input.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.Rounds
  CommunicationComplexity.GraphConnectivity Equiv

/-! ### The gadget on `Fin 4` -/

example : sigmaX * sigmaX = 1 := by decide
example : sigmaY * sigmaY = 1 := by decide
example : tau * tau = 1 := by decide
example : sigmaY * sigmaX * sigmaY * sigmaX = tau := by decide
example : IsFullCycle piCycle := by decide
example : piCycle * tau = swap 1 3 := by decide
example : ¬ IsFullCycle (piCycle * tau) := by decide
/-- `π τ` fixes `0` and `2`: three cycles, as in Lemma 6.5. -/
example : (piCycle * tau) 0 = 0 ∧ (piCycle * tau) 2 = 2 := by decide

/-! ### The layered lemma -/

/-- The composite of `ψ = (swap 0 1, 1)` is `swap 0 1`, a full cycle of `Fin 2`. -/
example : layerComp ![swap (0 : Fin 2) 1, 1] = swap 0 1 := by decide

example : IsFullCycle (layeredPerm ![swap (0 : Fin 2) 1, 1]) := by decide

example : IsFullCycle (layeredPerm ![swap (0 : Fin 2) 1, 1]) :=
  (isFullCycle_layered_iff (by norm_num) _).2 (by decide)

/-- With `ψ = (swap 0 1, swap 0 1)` the composite is the identity, and neither is a full
cycle. -/
example : ¬ IsFullCycle (layeredPerm ![swap (0 : Fin 2) 1, swap 0 1]) := by decide

example : ¬ IsFullCycle (layeredPerm ![swap (0 : Fin 2) 1, swap 0 1]) := by
  rw [isFullCycle_layered_iff (by norm_num)]
  decide

/-- For `K = 0` the layered permutation is a full cycle of the empty type, but the empty
composite is the identity of `Fin 2`: the hypothesis `1 ≤ K` is needed. -/
example : IsFullCycle (layeredPerm (Fin.elim0 : Fin 0 → Perm (Fin 2))) ∧
    ¬ IsFullCycle (layerComp (Fin.elim0 : Fin 0 → Perm (Fin 2))) := by
  decide

/-! ### Ownership of the layers -/

/-- For `r = 2`, each block is (product, round 1, round 2, round 2, round 1): the round-1 layers
are Alice's (`isLeft`), all others Bob's. -/
example : (ipPcLayers 2 2).map Sum.isLeft =
    [false, true, false, false, true, false, true, false, false, true,
      false, true, false, false, true, false, true, false, false, true, false] := by
  decide

example : (ipPcLayers 2 1).length = 13 := by decide

/-! ### The reduction on small inputs -/

/-- `n = 2, r = 1`: `A_1 = (0 1)`, `B_1 = 1`. -/
def smallAlice : IpPcAlice 2 1 := fun _ => (swap 0 1, 1)

/-- `X = 10`, `Y = 01`: `⟨A_1 X, Y⟩ = ⟨01, 01⟩ = 1`. -/
def smallBobOne : IpPcBob 2 1 := (![true, false], ![false, true], Fin.elim0)

/-- `X = 10`, `Y = 10`: `⟨A_1 X, Y⟩ = ⟨01, 10⟩ = 0`. -/
def smallBobZero : IpPcBob 2 1 := (![true, false], ![true, false], Fin.elim0)

example : (ipPC 2 1).value smallAlice smallBobOne = true := by decide
example : (ipPC 2 1).value smallAlice smallBobZero = false := by decide

/-- The composite `Θ` of the `13` layers is not a full cycle when the answer is `1`. -/
example : ¬ IsFullCycle ((ipPcLayers 2 1).map (Layer.eval smallAlice smallBobOne)).reverse.prod :=
  by decide

/-- The composite `Θ` is a full cycle when the answer is `0`. -/
example : IsFullCycle ((ipPcLayers 2 1).map (Layer.eval smallAlice smallBobZero)).reverse.prod :=
  by decide

/-- `n = 1, r = 1`, `A_1 = B_1 = 1`. -/
def tinyAlice : IpPcAlice 1 1 := fun _ => (1, 1)

/-- `X = Y = 1`: the answer is `1`. -/
def tinyBobOne : IpPcBob 1 1 := (![true], ![true], Fin.elim0)

/-- `X = 1`, `Y = 0`: the answer is `0`. -/
def tinyBobZero : IpPcBob 1 1 := (![true], ![false], Fin.elim0)

example : (ipPC 1 1).value tinyAlice tinyBobOne = true := by decide
example : (ipPC 1 1).value tinyAlice tinyBobZero = false := by decide

/-- The whole reduction to `BConn 52`, answer `1`: `b⁻¹ a` is not a full cycle, so the
complement of `BConn` answers `true`. -/
example : (BConn (4 * 1 * (8 * 1 + 5))).compl.value ((ipPcToBConn 1 1).mapA tinyAlice)
    ((ipPcToBConn 1 1).mapB tinyBobOne) = true := by
  decide +kernel

/-- The whole reduction to `BConn 52`, answer `0`: `b⁻¹ a` is a full cycle. -/
example : IsFullCycle (((ipPcToBConn 1 1).mapB tinyBobZero)⁻¹ *
    (ipPcToBConn 1 1).mapA tinyAlice) := by
  decide +kernel

example : (BConn (4 * 1 * (8 * 1 + 5))).compl.value ((ipPcToBConn 1 1).mapA tinyAlice)
    ((ipPcToBConn 1 1).mapB tinyBobZero) = false := by
  decide +kernel

/-- Round protocols for `BConn 52` give round protocols for `IP∘PC_{1,1}`. -/
example {ε : ℝ} {c : ℕ} (h : HasRoundPublicCoinProtocol (BConn 52) 1 ε c) :
    HasRoundPublicCoinProtocol (ipPC 1 1) 1 ε c :=
  h.compl.of_reduction (ipPcToBConn 1 1)

/-! ### Padding -/

/-- `b⁻¹ a = (0 1)` is a full cycle of `Fin 2`, and so is its padding on `Fin 3`. -/
example : IsFullCycle (((bconnPadSucc 1).mapB 1)⁻¹ * (bconnPadSucc 1).mapA (swap 0 1)) := by
  decide

/-- `b⁻¹ a = 1` is not a full cycle of `Fin 2`, and neither is its padding on `Fin 3`. -/
example : ¬ IsFullCycle (((bconnPadSucc 1).mapB 1)⁻¹ * (bconnPadSucc 1).mapA 1) := by
  decide

example : Nonempty ((BConn 2).Reduction (BConn 5)) :=
  nonempty_bconnPad (by norm_num) (by norm_num)

end CommunicationComplexityChecks
