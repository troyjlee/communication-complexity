import CommunicationComplexity.Information.Transcripts
import CommunicationComplexity.Information.Index
import CommunicationComplexity.Information.AndBound
import CommunicationComplexity.Information.DisjointnessInfo

/-!
# Information-theoretic lower bounds: the unconditional theorems

Stage 7 of `INFORMATION_COMPLEXITY_PLAN.md`. This file discharges the last target of
`Information/Interfaces.lean` and states the final forms of the two lower bounds. The other four
targets are proved in their own files:

* `transcriptRectangle` and `infoLeCommunication` (`Information/Transcripts.lean`);
* `andInfoBound` (`Information/AndBound.lean`);
* `indexOneWayLowerBound` (`Information/Index.lean`).

`Information/DisjointnessInfo.lean` proves Disjointness conditionally on the first three
(`disj_infoCost_ge_of`, `disjInformationLowerBound_of`). Here they are supplied.

## Main results

* `disjInformationLowerBound : DisjInformationLowerBound`: **Disjointness by information
  complexity** (Bar-Yossef, Jayram, Kumar and Sivakumar). A public-coin protocol for
  `Examples.disjointness n` with error `ε ≤ 1/2` has cost at least `n (1 − 2ε)² / 16`.
* `informationTargets`: all five targets of `Information/Interfaces.lean`, without hypotheses.
* `disj_infoCost_ge`: the information-cost bound `I((X, Y); T | D) ≥ n (1 − 2ε)² / 16` under the
  hard distribution `hardDistInfo n`, and `disj_infoCost_between`, which adds `I ≤ c`.
* `disjInformation_privateCoin`: the same bound for private-coin protocols.
* `disjInformation_oneThird`, `disjInformation_privateCoin_oneThird`: `n / 144 ≤ c` at error
  `1/3`.
* `index_oneWay_oneThird`: a one-way public-coin protocol for `index n` with error `1/3` costs at
  least `n / 15` bits.
* `index_separation`: for every `n`, `index n` has a two-way protocol of cost
  `⌈log₂ n⌉ + 1` and a deterministic one-way protocol of cost `n`, and every one-way
  public-coin protocol with error `1/3` costs at least `n / 15`. So the one-way complexity is
  `Θ(n)` and the two-way complexity is `O(log n)`.

The library's first lower bound for randomized Disjointness, `disjointness_publicCoin_linear`
(`Examples/RandomizedDisjointness.lean`), goes through corruption and Razborov's lemma and has an
inexplicit constant. The proof here is independent of it and gives the explicit constant
`1/144` at error `1/3`, for every `n`.

No statement here assumes a target: every theorem is proved from the library alone.
-/

namespace CommunicationComplexity

/-! ### The targets -/

/-- **Disjointness by information complexity** (BJKS), the target statement of
`Information/Interfaces.lean`: a public-coin protocol for `Examples.disjointness n` with error
`ε ≤ 1/2` has cost at least `n (1 − 2ε)² / 16`. -/
theorem disjInformationLowerBound : DisjInformationLowerBound :=
  disjInformationLowerBound_of transcriptRectangle infoLeCommunication andInfoBound

/-- Every target of `Information/Interfaces.lean`, without hypotheses. -/
theorem informationTargets :
    TranscriptRectangle ∧ InfoLeCommunication ∧ AndInfoBound ∧ IndexOneWayLowerBound ∧
      DisjInformationLowerBound :=
  ⟨transcriptRectangle, infoLeCommunication, andInfoBound, indexOneWayLowerBound,
    disjInformationLowerBound⟩

/-! ### The information cost of Disjointness -/

/-- **The information cost of Disjointness** (BJKS). Let `(μ, π)` be a public-coin protocol for
bit-vector Disjointness of cost `c` and worst-case error at most `ε ≤ 1/2`. Draw the seed from
`μ` and `(D, X, Y)` from the hard distribution `hardDistInfo n`, independently. Then the full
transcript `T` reveals `I((X, Y); T | D) ≥ n (1 − 2ε)² / 16` bits about the inputs. -/
theorem disj_infoCost_ge {n m c : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 2) (μ : FinDist (Fin m))
    (π : Fin m → Protocol (Fin n → Bool) (Fin n → Bool) Bool)
    (hdepth : ∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c)
    (herr : ∀ x y, errProb (disjBits n) μ π x y ≤ ε) :
    (n : ℝ) * (1 - 2 * ε) ^ 2 / 16 ≤
      FinDist.condMutualInfo (μ.prod (hardDistInfo n)) (fun ω => (ω.2.2.1, ω.2.2.2))
        (fun ω => fullTranscript π c ω.1 ω.2.2.1 ω.2.2.2) (fun ω => ω.2.1) :=
  disj_infoCost_ge_of transcriptRectangle andInfoBound hε μ π hdepth herr

/-- The information cost of `disj_infoCost_ge` lies between the lower bound `n (1 − 2ε)² / 16`
and the cost `c` (`infoLeCommunication`). Together these are the proof of
`disjInformationLowerBound` for bit vectors. -/
theorem disj_infoCost_between {n m c : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 2) (μ : FinDist (Fin m))
    (π : Fin m → Protocol (Fin n → Bool) (Fin n → Bool) Bool)
    (hdepth : ∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c)
    (herr : ∀ x y, errProb (disjBits n) μ π x y ≤ ε) :
    (n : ℝ) * (1 - 2 * ε) ^ 2 / 16 ≤
        FinDist.condMutualInfo (μ.prod (hardDistInfo n)) (fun ω => (ω.2.2.1, ω.2.2.2))
          (fun ω => fullTranscript π c ω.1 ω.2.2.1 ω.2.2.2) (fun ω => ω.2.1) ∧
      FinDist.condMutualInfo (μ.prod (hardDistInfo n)) (fun ω => (ω.2.2.1, ω.2.2.2))
          (fun ω => fullTranscript π c ω.1 ω.2.2.1 ω.2.2.2) (fun ω => ω.2.1) ≤ c :=
  ⟨disj_infoCost_ge hε μ π hdepth herr, infoLeCommunication m c μ π hdepth (hardDistInfo n)⟩

/-! ### Private coins and error `1/3` -/

/-- **Disjointness by information complexity, private coins**: a private-coin protocol for
`Examples.disjointness n` with error `ε ≤ 1/2` has cost at least `n (1 − 2ε)² / 16`. -/
theorem disjInformation_privateCoin {n : ℕ} {ε : ℝ} {c : ℕ} (hε : ε ≤ 1 / 2)
    (h : HasPrivateCoinProtocol (Examples.disjointness n) ε c) :
    (n : ℝ) * (1 - 2 * ε) ^ 2 / 16 ≤ c :=
  disjInformationLowerBound n ε c hε h.hasPublicCoin

/-- At error `1/3`, a public-coin protocol for `Examples.disjointness n` costs at least `n / 144`
bits. -/
theorem disjInformation_oneThird {n c : ℕ}
    (h : HasPublicCoinProtocol (Examples.disjointness n) (1 / 3) c) : (n : ℝ) / 144 ≤ c := by
  have hb := disjInformationLowerBound n (1 / 3) c (by norm_num) h
  have he : (n : ℝ) * (1 - 2 * (1 / 3)) ^ 2 / 16 = n / 144 := by ring
  rwa [he] at hb

/-- At error `1/3`, a private-coin protocol for `Examples.disjointness n` costs at least
`n / 144` bits. -/
theorem disjInformation_privateCoin_oneThird {n c : ℕ}
    (h : HasPrivateCoinProtocol (Examples.disjointness n) (1 / 3) c) : (n : ℝ) / 144 ≤ c :=
  disjInformation_oneThird h.hasPublicCoin

/-! ### INDEX -/

/-- At error `1/3`, a one-way public-coin protocol for `index n` costs at least `n / 15` bits,
from `n (1 − h(1/3)) ≤ c` and `1/15 < 1 − h(1/3)` (`index_oneThird_gap_gt`). -/
theorem index_oneWay_oneThird {n c : ℕ}
    (h : HasOneWayPublicCoinProtocol (index n) (1 / 3) c) : (n : ℝ) / 15 ≤ c := by
  have hb := indexOneWayLowerBound n (1 / 3) c (by norm_num) (by norm_num) h
  have hgap := index_oneThird_gap_gt
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- **One-way versus two-way communication for INDEX.** Two-way, `⌈log₂ n⌉ + 1` bits suffice
(Bob sends his index, Alice answers). One-way from Alice to Bob, `n` bits suffice
deterministically, and every public-coin protocol with error `1/3` needs at least `n / 15`
bits. -/
theorem index_separation (n : ℕ) :
    HasProtocol (index n) (Nat.clog 2 n + 1) ∧ HasOneWayProtocol (index n) n ∧
      ∀ c : ℕ, HasOneWayPublicCoinProtocol (index n) (1 / 3) c → (n : ℝ) / 15 ≤ c :=
  ⟨index_hasProtocol n, index_hasOneWayProtocol n, fun _ h => index_oneWay_oneThird h⟩

end CommunicationComplexity
