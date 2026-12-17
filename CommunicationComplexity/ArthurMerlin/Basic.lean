import CommunicationComplexity.Probability.Events
import CommunicationComplexity.Randomized.Amplification
import CommunicationComplexity.Rectangle.Cover

/-!
# Arthur–Merlin and Merlin–Arthur communication

Public coins are finite and free. In AM, Merlin sees the seed and names an accepting
rectangle for that seed. We count the bits in its index. In MA, Merlin first sends one
proof to both players. It selects a public-coin verifier, which can be interactive.
We count the proof and the verifier communication separately.

The error guarantees apply only on the promise. In particular, the MA verifier for a
given proof has to reject every no input but need only accept the yes inputs for which
that proof works.
-/

namespace CommunicationComplexity

variable {X Y : Type*} {P : Problem X Y} {δ ε : ℝ} {a c : ℕ}

/-- AM with at most `k` rectangles for each of `n` seeds. The completeness error is
`δ` and the soundness error is `ε`. A seed's acceptance predicate is specified on
the entire product, so the cover describes precisely all inputs on which some proof works. -/
def HasAMCover (P : Problem X Y) (δ ε : ℝ) (n k : ℕ) : Prop :=
  ∃ (μ : FinDist (Fin n)) (accept : Fin n → X → Y → Bool),
    (∀ r, μ.prob r ≠ 0 → HasCover (Problem.total (accept r)) true k) ∧
    ∀ x y, (x, y) ∈ P.domain →
      μ.eventMass {r | accept r x y ≠ P.value x y} ≤ if P.value x y then δ else ε

/-- Arthur–Merlin communication with a `c`-bit rectangle index. -/
def HasAMProtocol (P : Problem X Y) (δ ε : ℝ) (c : ℕ) : Prop :=
  ∃ n, HasAMCover P δ ε n (2 ^ c)

theorem HasAMCover.hasAMProtocol {n k : ℕ} (h : HasAMCover P δ ε n k) (hk : k ≤ 2 ^ c) :
    HasAMProtocol P δ ε c := by
  obtain ⟨μ, accept, hcov, herr⟩ := h
  exact ⟨n, μ, accept, fun r hr => (hcov r hr).mono hk, herr⟩

/-- The public-coin verifier selected by one MA proof. Its coins are sampled after
the proof is fixed. Its cost is bounded on the support of the coin distribution. -/
structure PublicCoinVerifier (X Y : Type*) (c : ℕ) where
  /-- Number of seeds. -/
  n : ℕ
  /-- Distribution on seeds. -/
  coins : FinDist (Fin n)
  /-- Deterministic verification for each seed. -/
  protocol : Fin n → Protocol X Y Bool
  /-- Verification costs at most `c` bits. -/
  depth_le : ∀ r, coins.prob r ≠ 0 → (protocol r).depth ≤ c

/-- Error of one verifier on one input, including when the proof is unsuitable. -/
noncomputable def PublicCoinVerifier.error (V : PublicCoinVerifier X Y c) (P : Problem X Y)
    (x : X) (y : Y) : ℝ :=
  errProb P V.coins V.protocol x y

/-- Merlin–Arthur communication with an `a`-bit proof followed by `c` bits of verification.
Each yes input has a good proof. Every proof must be sound on every no input. -/
def HasMAProtocol (P : Problem X Y) (ε : ℝ) (a c : ℕ) : Prop :=
  ∃ V : (Fin a → Bool) → PublicCoinVerifier X Y c,
    (∀ x y, (x, y) ∈ P.domain → P.value x y = true → ∃ w, (V w).error P x y ≤ ε) ∧
    (∀ x y, (x, y) ∈ P.domain → P.value x y = false → ∀ w, (V w).error P x y ≤ ε)

/-- Repeat verification with fresh public randomness while retaining the same proof. -/
theorem HasMAProtocol.amplify (h : HasMAProtocol P ε a c)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (t : ℕ) :
    HasMAProtocol P (2 * ε * (4 * ε * (1 - ε)) ^ t) a ((2 * t + 1) * c) := by
  obtain ⟨V, hyes, hno⟩ := h
  let Q := fun w => P.restrict {p | (V w).error P p.1 p.2 ≤ ε}
  have hv (w) : HasPublicCoinProtocol (Q w) ε c :=
    ⟨(V w).n, (V w).coins, (V w).protocol, (V w).depth_le, fun _ _ hp => hp.2⟩
  have ha (w) : ∃ U : PublicCoinVerifier X Y ((2 * t + 1) * c),
      ∀ x y, (x, y) ∈ (Q w).domain →
        U.error P x y ≤ 2 * ε * (4 * ε * (1 - ε)) ^ t := by
    obtain ⟨n, μ, π, hd, herr⟩ := (hv w).amplify hε0 hε t
    exact ⟨⟨n, μ, π, hd⟩, herr⟩
  choose U hU using ha
  refine ⟨U, fun x y hp hy => ?_, fun x y hp hn w => hU w x y ⟨hp, hno x y hp hn w⟩⟩
  obtain ⟨w, hw⟩ := hyes x y hp hy
  exact ⟨w, hU w x y ⟨hp, hw⟩⟩

end CommunicationComplexity
