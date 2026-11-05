import CommunicationComplexity

/-!
# Sanity checks for the INDEX bounds

These examples test `Information/Index.lean`:

* Alice's message in a small one-way protocol, the set of messages, and Bob's decoding;
* the hypothesis of `indexOneWayLowerBound` is satisfiable: `index n` has a one-way public-coin
  protocol of cost `n` with error `0`, hence with error `1/3`;
* at error `0` the lower bound gives `n ≤ c`, which matches the one-way upper bound `n`;
* at `n = 1024`: two-way, `11` bits suffice, while one-way with error `1/3` needs more than
  `68` bits.
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity

/-! ### Alice's message -/

/-- Alice sends her bit, and Bob outputs it. -/
def oneWaySendBit : LProtocol Bool Unit Bool :=
  .alice (fun x => x) fun b => .outB fun _ => b

example : oneWaySendBit.oneWayMessage true = [true] := rfl

example : oneWaySendBit.oneWayMessages = {[false], [true]} := by decide

example : oneWaySendBit.oneWayMessages.card ≤ 2 ^ oneWaySendBit.depth :=
  oneWaySendBit.card_oneWayMessages_le

example (x : Bool) :
    oneWaySendBit.oneWayOutput (oneWaySendBit.oneWayMessage x) () = oneWaySendBit.run x () :=
  LProtocol.oneWayOutput_oneWayMessage (π := oneWaySendBit) (fun _ => trivial) x ()

/-! ### The one-way model is not vacuous for INDEX -/

/-- `index n` has a one-way public-coin protocol of cost `n` with error `0`: one seed, on which
Alice sends `x`. -/
theorem index_hasOneWayPublicCoin_zero (n : ℕ) : HasOneWayPublicCoinProtocol (index n) 0 n := by
  obtain ⟨π, hd, hw, hπ⟩ := index_hasOneWayProtocol n
  refine ⟨1, pointDist, fun _ => π, fun _ _ => ⟨hd, hw⟩, fun x y hv => ?_⟩
  simp [oneWayErrProb, wrong, hπ x y hv]

/-- The same protocol has error at most `1/3`, so the hypothesis of the separation holds. -/
example (n : ℕ) : HasOneWayPublicCoinProtocol (index n) (1 / 3) n := by
  obtain ⟨m, μ, π, hπ, herr⟩ := index_hasOneWayPublicCoin_zero n
  exact ⟨m, μ, π, hπ, fun x y hv => (herr x y hv).trans (by norm_num)⟩

/-! ### Error `0`: the lower bound is tight -/

/-- With error `0` the bound reads `n ≤ c`, matching `index_hasOneWayProtocol`. -/
example (n c : ℕ) (h : HasOneWayPublicCoinProtocol (index n) 0 c) : n ≤ c := by
  have hb := indexOneWayLowerBound n 0 c le_rfl (by norm_num) h
  simp only [binEntropyBits, Real.binEntropy_zero, zero_div, sub_zero, mul_one] at hb
  exact_mod_cast hb

/-! ### A numerical instance of the separation -/

example : HasProtocol (index 1024) 11 := by
  have h : Nat.clog 2 1024 = 10 := by
    rw [show 1024 = 2 ^ 10 by norm_num]
    exact Nat.clog_pow 2 10 one_lt_two
  have := index_hasProtocol 1024
  rwa [h] at this

example (c : ℕ) (h : HasOneWayPublicCoinProtocol (index 1024) (1 / 3) c) : 68 < c := by
  have hb := (index_oneWay_twoWay_separation.2 1024).2 c h
  have hgap := index_oneThird_gap_gt
  have hlt : (68 : ℝ) < c := by
    push_cast at hb
    nlinarith
  exact_mod_cast hlt

end CommunicationComplexityChecks
