import CommunicationComplexity.ArthurMerlin.Reduction

/-!
# Equal-length binary inputs

Both communication models pull back along local reductions. Encode the addresses
and the tables into bit strings, decoding unused codes to an arbitrary input.
This makes the padded function total on every pair of bit strings.
-/

namespace CommunicationComplexity

variable {X Y X' Y' : Type*} {P : Problem X Y} {Q : Problem X' Y'}
    {δ ε : ℝ} {a c n b : ℕ}

/-- Push discrepancy through a local reduction by transporting the input
distribution. The maps need not be injective. Only the support must satisfy
the source promise. -/
theorem DiscBound.map_reduction [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    [DecidableEq (X' × Y')] {μ : FinDist (X × Y)} {γ : ℝ} (h : DiscBound P μ γ)
    (r : P.Reduction Q) (hs : ∀ p, μ.prob p ≠ 0 → p ∈ P.domain) :
    DiscBound Q (μ.law (fun p => (r.mapA p.1, r.mapB p.2))) γ := by
  classical
  intro A B
  let f (p : X × Y) := (r.mapA p.1, r.mapB p.2)
  let U (p : X' × Y') := if p.1 ∈ A ∧ p.2 ∈ B then sgn (Q.value p.1 p.2) else 0
  let A' := Finset.univ.filter (fun x => r.mapA x ∈ A)
  let B' := Finset.univ.filter (fun y => r.mapB y ∈ B)
  have he : rectBias Q (μ.law f) A B = rectBias P μ A' B' := by
    calc
      _ = ∑ p, (μ.law f).prob p * U p := by
        rw [Fintype.sum_prod_type]
        simp [U, ite_and, mul_ite, Finset.sum_ite_mem, rectBias]
      _ = ∑ p, μ.prob p * U (f p) := μ.sum_law_mul f U
      _ = ∑ p, μ.prob p *
          (if p.1 ∈ A' ∧ p.2 ∈ B' then sgn (P.value p.1 p.2) else 0) := by
        refine Finset.sum_congr rfl ?_
        rintro ⟨x,y⟩ _
        by_cases hp : μ.prob (x,y) = 0
        · simp [hp]
        · simp [f, U, A', B', r.value_eq x y (hs (x,y) hp)]
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp [ite_and, mul_ite, Finset.sum_ite_mem, rectBias]
  exact (congrArg abs he).trans_le (h A' B')

/-- Pull back the seed-wise covers under a local reduction. -/
theorem HasAMCover.of_reduction (r : P.Reduction Q) (h : HasAMCover Q δ ε n b) :
    HasAMCover P δ ε n b := by
  obtain ⟨μ, accept, hc, he⟩ := h
  refine ⟨μ, fun t x y => accept t (r.mapA x) (r.mapB y), fun t ht => ?_, fun x y hp => ?_⟩
  · let red : (Problem.total fun x y => accept t (r.mapA x) (r.mapB y)).Reduction
        (Problem.total (accept t)) := ⟨r.mapA, r.mapB, fun _ _ _ => trivial, fun _ _ _ => rfl⟩
    exact (hc t ht).of_reduction red
  · simpa only [r.value_eq x y hp] using he _ _ (r.valid x y hp)

/-- Pull back each MA verifier with its proof unchanged. -/
theorem HasMAProtocol.of_reduction (r : P.Reduction Q) (h : HasMAProtocol Q ε a c) :
    HasMAProtocol P ε a c := by
  obtain ⟨V, hy, hn⟩ := h
  let U : (Fin a → Bool) → PublicCoinVerifier X Y c := fun w =>
    ⟨(V w).n, (V w).coins, fun t => ((V w).protocol t).comap r.mapA r.mapB,
      fun t ht => by simpa using (V w).depth_le t ht⟩
  have he (w) (x y) (hv : (x, y) ∈ P.domain) :
      (U w).error P x y = (V w).error Q (r.mapA x) (r.mapB y) := by
    simp [PublicCoinVerifier.error, U, errProb, wrong, r.value_eq x y hv]
  refine ⟨U, fun x y hv hp => ?_, fun x y hv hp w => ?_⟩
  · obtain ⟨w, hw⟩ := hy _ _ (r.valid x y hv) ((r.value_eq x y hv).trans hp)
    exact ⟨w, (he w x y hv).trans_le hw⟩
  · exact (he w x y hv).trans_le (hn _ _ (r.valid x y hv) ((r.value_eq x y hv).trans hp) w)

namespace ArthurMerlin

/-- A total problem with small enough input alphabets can be encoded on equal-length
strings. There are local reductions in both directions, including on unused codes. -/
theorem exists_binary_encoding [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) (hX : Fintype.card X ≤ 2 ^ n) (hY : Fintype.card Y ≤ 2 ^ n) :
    ∃ F : (Fin n → Bool) → (Fin n → Bool) → Bool,
      Nonempty ((Problem.total F).Reduction (Problem.total f)) ∧
      Nonempty ((Problem.total f).Reduction (Problem.total F)) := by
  obtain ⟨e⟩ : Nonempty (X ↪ (Fin n → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hX)
  obtain ⟨g⟩ : Nonempty (Y ↪ (Fin n → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hY)
  let L := Function.invFun e
  let R := Function.invFun g
  refine ⟨fun x y => f (L x) (R y), ⟨⟨L, R, fun _ _ _ => trivial, fun _ _ _ => rfl⟩⟩,
    ⟨⟨e, g, fun _ _ _ => trivial, fun x y _ => ?_⟩⟩⟩
  exact congrArg₂ f (Function.leftInverse_invFun e.injective x)
    (Function.leftInverse_invFun g.injective y)

namespace Rows

/-- The conditional total-function separation on ordinary bit strings.
For example, take `M = 12*l` and `n = M*l` for a nonempty transcript. A polynomial
bound on `l,s,k,M` in `d` and constant arity `q` make the AM cost logarithmic. -/
theorem Layout.binary_bounds {m k l s q M d : ℕ} [NeZero m]
    {L : Layout (Fin l) m k s q} {E : Encoder m k l}
    (hM : 0 < M) (hn : M * l ≤ n)
    (hsize : 12 * l ≤ (d + 2) * M)
    (hwidth : (1285 * (2 * (d + 2))) ^ 2 ≤ k)
    (hrows : 2 * (d + 2) * Nat.clog 2 (l + 1) + (d + 1) ≤ m)
    (hL : L.Sound) (he : L.Honest E) (hp : Private E (2 * (d + 2))) :
    ∃ F : (Fin n → Bool) → (Fin n → Bool) → Bool,
      HasAMProtocol (Problem.total F) 0 (1 / 4) (Nat.clog 2 (s * M ^ q + k * M)) ∧
      (∃ ν, DiscBound (Problem.total F) ν ((2 ^ d : ℝ)⁻¹)) ∧
      ∀ a c, HasMAProtocol (Problem.total F) (1 / 3) a c → 4 * d ≤ 13 * (a + c + 2) ^ 2 := by
  let : NeZero M := ⟨hM.ne'⟩
  have hX : Fintype.card (Fin l → Fin M) ≤ 2 ^ n := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := M)).le l).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hn
  have hY : Fintype.card (Fin l → IndexLift.Table M) ≤ 2 ^ n := by
    simp only [IndexLift.Table, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_one,
      ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hn
  obtain ⟨F, ⟨rf⟩, ⟨rb⟩⟩ := exists_binary_encoding (L.indexProblem M).value hX hY
  obtain ⟨ham, ⟨ν, hν⟩, hma⟩ := Layout.bounds hM hsize hwidth hrows hL he hp
  exact ⟨F, (ham.of_reduction rf).hasAMProtocol (Nat.le_pow_clog Nat.one_lt_two _),
    ⟨_, hν.map_reduction rb (fun _ _ => trivial)⟩, fun a c h => hma a c (h.of_reduction rb)⟩

end Rows

end ArthurMerlin

end CommunicationComplexity
