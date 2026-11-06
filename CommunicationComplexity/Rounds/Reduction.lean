import CommunicationComplexity.Rounds.Interfaces

/-!
# The reduction from `IP∘PC` to connectivity (Zhang, Section 6.1)

This file is Stage 2c of `BOUNDED_ROUNDS_PLAN.md`. It proves the reduction of Section 6.1 of
`docs/nondeterministic.pdf` in permutation form (plan §2 item 7), and derives the connectivity
targets of Theorem 6.1 from the `IP∘PC` targets of Section 7.

## Closure of the round model

* `LProtocol.isRoundProtocol_comap`, `LProtocol.isRoundProtocol_map`: local maps on the inputs
  and maps on the outputs keep the round structure and the output owner.
* `HasRoundPublicCoinProtocol.of_reduction`, `.compl`, `.mono`: `r`-round public-coin
  protocols transfer along local reductions, to complements, and to larger error and cost.

## The reduction in permutation form

* **Layered full cycles** (`isFullCycle_layered_iff`). For `1 ≤ K`, the permutation
  `(k, v) ↦ (k + 1 mod K, ψ_k v)` of `Fin K × S` (`layeredPerm ψ`) is a full cycle iff the
  composite `ψ_{K−1} ∘ ⋯ ∘ ψ_0` (`layerComp ψ`) is a full cycle of `S`.
* **Layers to `BConn`** (`layersToBConn`). A list `D` of layers, each computed by one party
  (`Layer`), gives Alice the permutation `(k, v) ↦ (k, ψ^A_k v)` and Bob the permutation whose
  inverse is `(k, u) ↦ (k + 1, ψ^B_k u)`. A layer owned by one party is the identity for the
  other, so `b⁻¹ a` is the layered permutation of the layers, and the layered lemma applies.
* **The `IP∘PC` layers** (`ipPcLayers`), on `S = Fin n × Fin 4`: four blocks, each a product
  layer `σ_X^{X_j}` or `σ_Y^{Y_j}` (Bob's) followed by `A_1, …, A_r, B_r⁻¹, …, B_1⁻¹` (blocks 1
  and 3) or `B_1, …, B_r, A_r⁻¹, …, A_1⁻¹` (blocks 2 and 4) on the middle index, each owned by
  the owner of its round; then the fixed shift `(j, k) ↦ (j + 1, k)`, `(n − 1, k) ↦ (0, π k)`.
  There are `8r + 5` layers. By Equations (10) and (11), the composite is the layered
  permutation `Θ (j, k) = (j + 1, τ^{X_j Y_{C j}} k)`, with `π τ^{…}` at `j = n − 1`, where
  `C = (B_r ⋯ B_1)⁻¹ A_r ⋯ A_1` (`ipPcLayers_comp`). The layered lemma on `Fin n × Fin 4` reduces
  "`Θ` is a full cycle" to "`π τ^O` is a full cycle of `Fin 4`" with `O = ⟨A X, B Y⟩ mod 2`.
* In 0-indexed labels, `σ_X = (0 1)(2 3)`, `σ_Y = (1 2)`, `τ = (0 3)(1 2)` and `π = (0 1 2 3)`;
  `σ_Y σ_X σ_Y σ_X = τ`, `π` is a full cycle and `π τ = (1 3)` is not, all by `decide`.
* `ipPcToBConn n r : (ipPC n r).Reduction (BConn (4 * n * (8 * r + 5))).compl`, for every `n`
  and `r` (for `n = 0` both answers are `false`). `ipPcEquiv` identifies `Fin L × (Fin n × Fin 4)`
  with `Fin (4n(8r + 5))`, where `L = 8r + 5` is the number of layers.
* **Padding** (`nonempty_bconnPad`): `BConn m` reduces to `BConn m'` for `1 ≤ m ≤ m'`. Each step
  `bconnPadSucc` extends Bob's permutation by the identity, and composes the extension of
  Alice's with the transposition of `0` and the new point, which inserts the new point right
  after `0` in the cycle of `b⁻¹ a` through `0` (`isFullCycle_insert_iff`).

## Theorem 6.1 from Section 7

* `lowerBound_transfer`: the asymptotic bookkeeping, once. A size-`n` instance with
  `n = ⌊N / k(r)⌋` and `k(r) ≤ K r^d`, `d ≤ 1`, turns `a n log₂ n / r^e ≤ c` into
  `a' N log₂ N / r^{e+d} ≤ c`, with `a' = a / (4K)` and `b' = min (b/2) (1/(6K))`. The only
  analytic input is `log₂ x ≤ 3 √x`, which gives `n ≥ √N`, so `log₂ n ≥ (log₂ N)/2`.
* `bconnRoundLowerBound_of : IpPcLowerBound → BConnRoundLowerBound`, with `k(r) = 4(8r + 5)`,
  `K = 52`, `d = 1`;
* `connRoundLowerBound_of : BConnRoundLowerBound → ConnRoundLowerBound`, through `bconnToPort`,
  `Conn.relabel` and `padReduction` with `n = ⌊N/4⌋`;
* `bconnRoundLowerBound_weak_of`, `connRoundLowerBound_weak_of`: from `IpPcWeakLowerBound`, the
  same forms with `r²` in place of `r`.

No logarithm of a number below `1` and no division by a quantity that may vanish is used: the
divisions are by `r ≥ 1`, `K > 0` and `k(r) ≥ 1`.
-/

namespace CommunicationComplexity

/-! ### Closure of the round model -/

namespace LProtocol

universe u v w

variable {X : Type u} {Y : Type v} {O : Type w} {X' Y' O' : Type*}

/-- Precomposing with local maps keeps the round structure. -/
theorem withinRounds_comap (f : X' → X) (g : Y' → Y) (π : LProtocol X Y O) (s : Bool) (k : ℕ) :
    (π.comap f g).WithinRounds s k ↔ π.WithinRounds s k := by
  induction π generalizing s k with
  | outA h => cases s <;> exact Iff.rfl
  | outB h => cases s <;> exact Iff.rfl
  | alice h next ih => cases s <;> exact and_congr Iff.rfl (forall_congr' fun β => ih β _ _)
  | bob h next ih => cases s <;> exact and_congr Iff.rfl (forall_congr' fun β => ih β _ _)

/-- Precomposing with local maps keeps the output owner. -/
theorem outputBy_comap (f : X' → X) (g : Y' → Y) (π : LProtocol X Y O) (b : Bool) :
    (π.comap f g).OutputBy b ↔ π.OutputBy b := by
  induction π with
  | outA h => exact Iff.rfl
  | outB h => exact Iff.rfl
  | alice h next ih => exact forall_congr' fun β => ih β
  | bob h next ih => exact forall_congr' fun β => ih β

theorem isRoundProtocol_comap (f : X' → X) (g : Y' → Y) (π : LProtocol X Y O) (r : ℕ) :
    (π.comap f g).IsRoundProtocol r ↔ π.IsRoundProtocol r :=
  and_congr (withinRounds_comap f g π _ _) (outputBy_comap f g π _)

/-- Postcomposing the output keeps the round structure. -/
theorem withinRounds_map (h : O → O') (π : LProtocol X Y O) (s : Bool) (k : ℕ) :
    (π.map h).WithinRounds s k ↔ π.WithinRounds s k := by
  induction π generalizing s k with
  | outA f => cases s <;> exact Iff.rfl
  | outB g => cases s <;> exact Iff.rfl
  | alice f next ih => cases s <;> exact and_congr Iff.rfl (forall_congr' fun β => ih β _ _)
  | bob g next ih => cases s <;> exact and_congr Iff.rfl (forall_congr' fun β => ih β _ _)

/-- Postcomposing the output keeps the output owner. -/
theorem outputBy_map (h : O → O') (π : LProtocol X Y O) (b : Bool) :
    (π.map h).OutputBy b ↔ π.OutputBy b := by
  induction π with
  | outA f => exact Iff.rfl
  | outB g => exact Iff.rfl
  | alice f next ih => exact forall_congr' fun β => ih β
  | bob g next ih => exact forall_congr' fun β => ih β

theorem isRoundProtocol_map (h : O → O') (π : LProtocol X Y O) (r : ℕ) :
    (π.map h).IsRoundProtocol r ↔ π.IsRoundProtocol r :=
  and_congr (withinRounds_map h π _ _) (outputBy_map h π _)

end LProtocol

variable {X Y X' Y' : Type*} {P : Problem X Y}

/-- Round protocols are monotone in the error and the cost. -/
theorem HasRoundPublicCoinProtocol.mono {r : ℕ} {ε ε' : ℝ} {c c' : ℕ}
    (h : HasRoundPublicCoinProtocol P r ε c) (hε : ε ≤ ε') (hc : c ≤ c') :
    HasRoundPublicCoinProtocol P r ε' c' := by
  obtain ⟨m, μ, π, hd, herr⟩ := h
  exact ⟨m, μ, π, fun s hs => ⟨(hd s hs).1.trans hc, (hd s hs).2⟩,
    fun x y hv => (herr x y hv).trans hε⟩

/-- **Round protocols along local reductions.** A local reduction from `P` to `Q` turns an
`r`-round public-coin protocol for `Q` into one for `P` with the same rounds, output owner, cost
and error: each party applies its map first (`LProtocol.comap`). This is how Section 6.1 (proof
of Theorem 6.1) uses the graph instance. -/
theorem HasRoundPublicCoinProtocol.of_reduction {Q : Problem X' Y'} {r : ℕ} {ε : ℝ} {c : ℕ}
    (red : P.Reduction Q) (h : HasRoundPublicCoinProtocol Q r ε c) :
    HasRoundPublicCoinProtocol P r ε c := by
  obtain ⟨m, μ, π, hd, herr⟩ := h
  refine ⟨m, μ, fun s => (π s).comap red.mapA red.mapB, fun s hs => ?_, fun x y hv => ?_⟩
  · rw [LProtocol.depth_comap, LProtocol.isRoundProtocol_comap]
    exact hd s hs
  · have := herr _ _ (red.valid x y hv)
    simpa [oneWayErrProb, wrong, red.value_eq x y hv] using this

/-- **Round protocols for the complement.** The outputting party negates its answer
(`LProtocol.map not`), which changes neither the rounds nor the cost nor the error. -/
theorem HasRoundPublicCoinProtocol.compl {r : ℕ} {ε : ℝ} {c : ℕ}
    (h : HasRoundPublicCoinProtocol P r ε c) : HasRoundPublicCoinProtocol P.compl r ε c := by
  obtain ⟨m, μ, π, hd, herr⟩ := h
  refine ⟨m, μ, fun s => (π s).map (!·), fun s hs => ?_, fun x y hv => ?_⟩
  · rw [LProtocol.depth_map, LProtocol.isRoundProtocol_map]
    exact hd s hs
  · simpa [oneWayErrProb] using herr x y hv

theorem hasRoundPublicCoinProtocol_compl_iff {r : ℕ} {ε : ℝ} {c : ℕ} :
    HasRoundPublicCoinProtocol P.compl r ε c ↔ HasRoundPublicCoinProtocol P r ε c :=
  ⟨fun h => by simpa using h.compl, fun h => h.compl⟩

namespace Rounds

open Equiv GraphConnectivity Real

/-! ### Layered full cycles -/

section Layered

variable {S : Type*}

/-- `layerComp ψ = ψ (K - 1) * ⋯ * ψ 0`: the composite of the layers, `ψ 0` acting first. On
`S = Fin n` this is `chainPerm` (`chainPerm_eq_layerComp`). -/
def layerComp {K : ℕ} (ψ : Fin K → Perm S) : Perm S :=
  (List.ofFn ψ).reverse.prod

theorem chainPerm_eq_layerComp {n r : ℕ} (f : Fin r → Perm (Fin n)) :
    chainPerm f = layerComp f :=
  rfl

theorem layerComp_succ {K : ℕ} (ψ : Fin (K + 1) → Perm S) :
    layerComp ψ = ψ (Fin.last K) * layerComp fun i => ψ i.castSucc := by
  rw [layerComp, layerComp, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
    List.prod_append]
  simp

/-- The layered permutation `(k, v) ↦ (k + 1 mod K, ψ k v)` of `Fin K × S`. -/
def layeredPerm {K : ℕ} (ψ : Fin K → Perm S) : Perm (Fin K × S) :=
  Equiv.prodShear (finRotate K) ψ

@[simp] theorem layeredPerm_apply {K : ℕ} (ψ : Fin K → Perm S) (k : Fin K) (v : S) :
    layeredPerm ψ (k, v) = (finRotate K k, ψ k v) :=
  rfl

theorem layeredPerm_pow_fst {K : ℕ} (ψ : Fin K → Perm S) (j : ℕ) (z : Fin K × S) :
    ((layeredPerm ψ ^ j) z).1 = (finRotate K ^ j) z.1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ← ih]; rfl

theorem val_finRotate_pow_zero {K : ℕ} (j : ℕ) :
    (((finRotate (K + 1)) ^ j) 0 : ℕ) = j % (K + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one', Nat.add_mod_mod,
      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- The first `j ≤ K` steps from layer `0` apply the partial composite `ψ_{j−1} ∘ ⋯ ∘ ψ_0`. -/
theorem layeredPerm_pow_zero {K : ℕ} (ψ : Fin (K + 1) → Perm S) {j : ℕ} (hj : j ≤ K + 1)
    (v : S) : (layeredPerm ψ ^ j) (0, v) =
      ((finRotate (K + 1) ^ j) 0, ((List.ofFn ψ).take j).reverse.prod v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j < K + 1 := by omega
    have hval : (finRotate (K + 1) ^ j) 0 = ⟨j, hj'⟩ :=
      Fin.ext (by rw [val_finRotate_pow_zero, Nat.mod_eq_of_lt hj'])
    rw [pow_succ', Perm.mul_apply, ih hj'.le, layeredPerm_apply, pow_succ' (finRotate _),
      Perm.mul_apply, List.take_succ_eq_append_getElem (by simpa using hj'), List.reverse_append,
      List.prod_append, hval, List.getElem_ofFn]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons,
      List.prod_nil, mul_one, Perm.mul_apply]

/-- `K` steps from layer `0` apply the composite: `σ^{K m} (0, v) = (0, Θ^m v)`. -/
theorem layeredPerm_pow_card {K : ℕ} (ψ : Fin (K + 1) → Perm S) (m : ℕ) (v : S) :
    (layeredPerm ψ ^ ((K + 1) * m)) (0, v) = (0, (layerComp ψ ^ m) v) := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    have h1 : (layeredPerm ψ ^ (K + 1)) (0, v) = (0, layerComp ψ v) := by
      rw [layeredPerm_pow_zero ψ le_rfl, List.take_of_length_le (by simp)]
      refine Prod.ext (Fin.ext ?_) rfl
      rw [val_finRotate_pow_zero, Nat.mod_self]
      rfl
    rw [Nat.mul_succ, pow_add, Perm.mul_apply, h1, ih, pow_succ, Perm.mul_apply]

/-- **Layered full cycles** (plan §2 item 7). For `1 ≤ K`, the permutation
`(k, v) ↦ (k + 1 mod K, ψ_k v)` of `Fin K × S` is a full cycle iff `ψ_{K−1} ∘ ⋯ ∘ ψ_0` is a full
cycle of `S`. With `K = 0` the carrier is empty, so the left side holds vacuously while the
empty composite is the identity: the hypothesis `1 ≤ K` is needed. -/
theorem isFullCycle_layered_iff [Finite S] {K : ℕ} (hK : 1 ≤ K) (ψ : Fin K → Perm S) :
    IsFullCycle (layeredPerm ψ) ↔ IsFullCycle (layerComp ψ) := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [isFullCycle_iff_forall_sameCycle, isFullCycle_iff_forall_sameCycle]
  constructor
  · intro h u u'
    obtain ⟨i, hi⟩ := (h (0, u) (0, u')).exists_nat_pow_eq
    have hmod : i % (K + 1) = 0 := by
      have hfst := congrArg (fun z => (z.1 : ℕ)) hi
      simp only [layeredPerm_pow_fst, val_finRotate_pow_zero] at hfst
      exact hfst
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
    rw [layeredPerm_pow_card] at hi
    exact ⟨m, by simpa [zpow_natCast] using congrArg Prod.snd hi⟩
  · intro h
    have hreach : ∀ z : Fin (K + 1) × S, ∃ u, (layeredPerm ψ).SameCycle (0, u) z := by
      rintro ⟨k, v⟩
      refine ⟨(((List.ofFn ψ).take k).reverse.prod)⁻¹ v, k, ?_⟩
      rw [zpow_natCast, layeredPerm_pow_zero ψ k.isLt.le]
      refine Prod.ext (Fin.ext ?_) (by simp)
      rw [val_finRotate_pow_zero, Nat.mod_eq_of_lt k.isLt]
    have h0 : ∀ u u', (layeredPerm ψ).SameCycle (0, u) (0, u') := by
      intro u u'
      obtain ⟨m, hm⟩ := (h u u').exists_nat_pow_eq
      exact ⟨((K + 1) * m : ℕ), by rw [zpow_natCast, layeredPerm_pow_card, hm]⟩
    intro z z'
    obtain ⟨u, hu⟩ := hreach z
    obtain ⟨u', hu'⟩ := hreach z'
    exact hu.symm.trans ((h0 u u').trans hu')

theorem isFullCycle_permCongr_iff {α β : Type*} (e : α ≃ β) (σ : Perm α) :
    IsFullCycle (e.permCongr σ) ↔ IsFullCycle σ :=
  ⟨fun h => by simpa [← Equiv.permCongr_symm] using h.permCongr e.symm, fun h => h.permCongr e⟩

end Layered

/-! ### Layers to `BConn` -/

section Layers

variable {X Y S : Type*}

/-- A layer of the reduction: a permutation of `S` computed by Alice from her input (`inl`) or
by Bob from his (`inr`). In Section 6.1 every layer of edges is owned by one party. -/
abbrev Layer (X Y S : Type*) := (X → Perm S) ⊕ (Y → Perm S)

namespace Layer

/-- The permutation of the layer on the input `(x, y)`. -/
def eval (x : X) (y : Y) : Layer X Y S → Perm S
  | .inl f => f x
  | .inr g => g y

/-- Alice's part of the layer: her permutation, or the identity on Bob's layers. -/
def alicePart (x : X) : Layer X Y S → Perm S
  | .inl f => f x
  | .inr _ => 1

/-- Bob's part of the layer: his permutation, or the identity on Alice's layers. -/
def bobPart (y : Y) : Layer X Y S → Perm S
  | .inl _ => 1
  | .inr g => g y

theorem bobPart_mul_alicePart (x : X) (y : Y) (l : Layer X Y S) :
    l.bobPart y * l.alicePart x = l.eval x y := by
  cases l <;> simp [eval, alicePart, bobPart]

end Layer

/-- Alice's permutation `(k, v) ↦ (k, ψ^A_k v)` of `Fin L × S`. -/
def layersAlice (D : List (Layer X Y S)) (x : X) : Perm (Fin D.length × S) :=
  Equiv.prodShear (Equiv.refl _) fun k => (D.get k).alicePart x

/-- Bob's permutation of `Fin L × S`, whose inverse is `(k, u) ↦ (k + 1 mod L, ψ^B_k u)`. -/
def layersBob (D : List (Layer X Y S)) (y : Y) : Perm (Fin D.length × S) :=
  (layeredPerm fun k => (D.get k).bobPart y)⁻¹

theorem layersBob_inv_mul_layersAlice (D : List (Layer X Y S)) (x : X) (y : Y) :
    (layersBob D y)⁻¹ * layersAlice D x = layeredPerm fun k => (D.get k).eval x y := by
  ext ⟨k, v⟩ <;> simp [layersBob, layersAlice, ← Layer.bobPart_mul_alicePart]

theorem layerComp_eval (D : List (Layer X Y S)) (x : X) (y : Y) :
    layerComp (fun k => (D.get k).eval x y) = (D.map (Layer.eval x y)).reverse.prod := by
  rw [layerComp]
  congr 2
  exact List.ofFn_getElem_eq_map D _

/-- **Layers to `BConn`** (plan §2 item 7). If, on valid inputs, the composite of the layers `D`
is a full cycle exactly when the answer of `P` is `false`, then `P` reduces locally to the
complement of `BConn m`, where `e` identifies `Fin |D| × S` with `Fin m`. -/
def layersToBConn {m : ℕ} [Finite S] (P : Problem X Y) (D : List (Layer X Y S)) (hD : D ≠ [])
    (e : Fin D.length × S ≃ Fin m)
    (h : ∀ x y, (x, y) ∈ P.domain →
      (IsFullCycle (D.map (Layer.eval x y)).reverse.prod ↔ P.value x y = false)) :
    P.Reduction (BConn m).compl where
  mapA x := e.permCongr (layersAlice D x)
  mapB y := e.permCongr (layersBob D y)
  valid _ _ _ := Set.mem_univ _
  value_eq x y hxy := by
    have hL : 1 ≤ D.length := List.length_pos_iff.2 hD
    have key : IsFullCycle ((e.permCongr (layersBob D y))⁻¹ * e.permCongr (layersAlice D x)) ↔
        P.value x y = false := by
      have he : (e.permCongr (layersBob D y))⁻¹ * e.permCongr (layersAlice D x) =
          e.permCongr ((layersBob D y)⁻¹ * layersAlice D x) := by
        have hinv : (e.permCongr (layersBob D y))⁻¹ = e.permCongr (layersBob D y)⁻¹ := by
          rw [inv_eq_iff_mul_eq_one, ← Equiv.permCongr_mul, mul_inv_cancel]
          ext z
          simp [Equiv.permCongr_apply]
        rw [hinv, ← Equiv.permCongr_mul]
      rw [he, isFullCycle_permCongr_iff, layersBob_inv_mul_layersAlice,
        isFullCycle_layered_iff hL, layerComp_eval]
      exact h x y hxy
    have hb : (BConn m).value (e.permCongr (layersAlice D x)) (e.permCongr (layersBob D y)) =
        !P.value x y := by
      rw [Bool.eq_iff_iff, bconn_value_eq_true_iff, key]
      simp
    rw [Problem.compl_value, hb, Bool.not_not]

end Layers

/-! ### The gadget on `Fin 4` (Equation (11)) -/

/-- `σ_X = (0 1)(2 3)`, the paper's `(1 2)(3 4)`. -/
def sigmaX : Perm (Fin 4) := swap 0 1 * swap 2 3

/-- `σ_Y = (1 2)`, the paper's `(2 3)`. -/
def sigmaY : Perm (Fin 4) := swap 1 2

/-- `τ = (0 3)(1 2)`, the paper's `(1 4)(2 3)`. -/
def tau : Perm (Fin 4) := swap 0 3 * swap 1 2

/-- `π = (0 1 2 3)`, the paper's `(1 2 3 4)`. -/
def piCycle : Perm (Fin 4) := finRotate 4

/-- Equation (11) for `x = y = 1`: `σ_Y σ_X σ_Y σ_X = τ`. -/
theorem sigmaY_mul_sigmaX_mul_sigmaY_mul_sigmaX : sigmaY * sigmaX * sigmaY * sigmaX = tau := by
  decide

theorem isFullCycle_piCycle : IsFullCycle piCycle := by decide

/-- The last step of Lemma 6.5: `π τ = (1 3)`, the paper's `(2 4)`. -/
theorem piCycle_mul_tau : piCycle * tau = swap 1 3 := by decide

theorem not_isFullCycle_piCycle_mul_tau : ¬ IsFullCycle (piCycle * tau) := by decide

/-- `g^b` for a bit `b`. -/
def bitPerm (b : Bool) (g : Perm (Fin 4)) : Perm (Fin 4) := if b then g else 1

/-- `τ^z` for `z : ZMod 2` (`τ² = 1`). -/
def tauPow (z : ZMod 2) : Perm (Fin 4) := if z = 1 then tau else 1

theorem tauPow_add (z w : ZMod 2) : tauPow (z + w) = tauPow z * tauPow w := by
  revert z w
  decide

/-- **Equation (11)**: `σ_Y^{-y} σ_X^{-x} σ_Y^y σ_X^x = τ^{xy}`, with `σ_X⁻¹ = σ_X` and
`σ_Y⁻¹ = σ_Y`. -/
theorem bitPerm_gadget (x y : Bool) :
    bitPerm y sigmaY * bitPerm x sigmaX * bitPerm y sigmaY * bitPerm x sigmaX =
      tauPow (if (x && y) = true then 1 else 0) := by
  revert x y
  decide

theorem isFullCycle_piCycle_mul_tauPow_iff (z : ZMod 2) :
    IsFullCycle (piCycle * tauPow z) ↔ z = 0 := by
  revert z
  decide

theorem layerComp_tauPow {K : ℕ} (c : Fin K → ZMod 2) :
    layerComp (fun j => tauPow (c j)) = tauPow (∑ j, c j) := by
  induction K with
  | zero => rfl
  | succ K ih => rw [layerComp_succ, ih, Fin.sum_univ_castSucc, add_comm, tauPow_add]

/-! ### The `IP∘PC` layers on `Fin n × Fin 4` -/

/-- A layer acting on the last index only: `(j, k) ↦ (j, φ j k)`. -/
def fiberLayer {n : ℕ} (φ : Fin n → Perm (Fin 4)) : Perm (Fin n × Fin 4) :=
  Equiv.prodShear (Equiv.refl _) φ

@[simp] theorem fiberLayer_apply {n : ℕ} (φ : Fin n → Perm (Fin 4)) (j : Fin n) (k : Fin 4) :
    fiberLayer φ (j, k) = (j, φ j k) :=
  rfl

/-- A permutation edge layer of Section 6.1: `(j, k) ↦ (p j, k)`. -/
def midLayer {n : ℕ} (p : Perm (Fin n)) : Perm (Fin n × Fin 4) :=
  Equiv.prodCongr p (Equiv.refl _)

@[simp] theorem midLayer_apply {n : ℕ} (p : Perm (Fin n)) (j : Fin n) (k : Fin 4) :
    midLayer p (j, k) = (p j, k) :=
  rfl

/-- `midLayer` as a group homomorphism. -/
def midLayerHom (n : ℕ) : Perm (Fin n) →* Perm (Fin n × Fin 4) where
  toFun := midLayer
  map_one' := by ext ⟨j, k⟩ <;> rfl
  map_mul' _ _ := by ext ⟨j, k⟩ <;> rfl

theorem midLayerHom_apply {n : ℕ} (p : Perm (Fin n)) : midLayerHom n p = midLayer p :=
  rfl

/-- The fixed edges of Section 6.1: `(j, k) ↦ (j + 1, k)` for `j < n − 1` and
`(n − 1, k) ↦ (0, π k)`. -/
def shiftLayer (n : ℕ) : Perm (Fin n × Fin 4) :=
  layeredPerm fun j => if (j : ℕ) + 1 = n then piCycle else 1

variable {n r : ℕ}

/-- The layer `midLayer (sel (A_{i+1}, B_{i+1}))` of the round-`(i + 1)` pair, computed by the
owner of the pair: Alice for even `i` (odd rounds), Bob for odd `i`, as in `ipPcPair`. -/
def roundLayer (sel : Perm (Fin n) × Perm (Fin n) → Perm (Fin n)) (i : Fin r) :
    Layer (IpPcAlice n r) (IpPcBob n r) (Fin n × Fin 4) :=
  if h : i.val % 2 = 0 then .inl fun α => midLayer (sel (α ⟨i.val / 2, by have := i.isLt; omega⟩))
  else .inr fun β => midLayer (sel (β.2.2 ⟨i.val / 2, by have := i.isLt; omega⟩))

theorem eval_roundLayer (sel : Perm (Fin n) × Perm (Fin n) → Perm (Fin n)) (i : Fin r)
    (α : IpPcAlice n r) (β : IpPcBob n r) :
    (roundLayer sel i).eval α β = midLayer (sel (ipPcPair α β i)) := by
  unfold roundLayer ipPcPair
  split_ifs <;> rfl

/-- One block of Section 6.1: Bob's product layer `g^{bits_j}`, then the permutations
`fwd (A_1, B_1), …, fwd (A_r, B_r)`, then `bwd (A_r, B_r)⁻¹, …, bwd (A_1, B_1)⁻¹`. -/
def blockLayers (bits : IpPcBob n r → Fin n → Bool) (g : Perm (Fin 4))
    (fwd bwd : Perm (Fin n) × Perm (Fin n) → Perm (Fin n)) :
    List (Layer (IpPcAlice n r) (IpPcBob n r) (Fin n × Fin 4)) :=
  .inr (fun β => fiberLayer fun j => bitPerm (bits β j) g) ::
    (List.ofFn (roundLayer fwd) ++ (List.ofFn (roundLayer fun p => (bwd p)⁻¹)).reverse)

theorem length_blockLayers (bits : IpPcBob n r → Fin n → Bool) (g : Perm (Fin 4))
    (fwd bwd : Perm (Fin n) × Perm (Fin n) → Perm (Fin n)) :
    (blockLayers bits g fwd bwd).length = 2 * r + 1 := by
  simp [blockLayers]
  omega

/-- **Equation (10)**: a block composes to `midLayer ((bwd_r ⋯ bwd_1)⁻¹ fwd_r ⋯ fwd_1)` after
its product layer. -/
theorem blockLayers_comp (bits : IpPcBob n r → Fin n → Bool) (g : Perm (Fin 4))
    (fwd bwd : Perm (Fin n) × Perm (Fin n) → Perm (Fin n)) (α : IpPcAlice n r)
    (β : IpPcBob n r) :
    ((blockLayers bits g fwd bwd).map (Layer.eval α β)).reverse.prod =
      midLayer ((chainPerm fun i => bwd (ipPcPair α β i))⁻¹ *
          chainPerm fun i => fwd (ipPcPair α β i)) *
        fiberLayer fun j => bitPerm (bits β j) g := by
  have h1 : ((List.ofFn (roundLayer fwd)).map (Layer.eval α β)).reverse.prod =
      midLayer (chainPerm fun i => fwd (ipPcPair α β i)) := by
    have : (Layer.eval α β ∘ roundLayer fwd) =
        midLayerHom n ∘ fun i => fwd (ipPcPair α β i) :=
      funext fun i => eval_roundLayer fwd i α β
    rw [List.map_ofFn, this, ← List.map_ofFn, ← List.map_reverse, ← map_list_prod]
    rfl
  have h2 : ((List.ofFn (roundLayer fun p => (bwd p)⁻¹)).map (Layer.eval α β)).prod =
      midLayer (chainPerm fun i => bwd (ipPcPair α β i))⁻¹ := by
    have : (Layer.eval α β ∘ roundLayer fun p => (bwd p)⁻¹) =
        midLayerHom n ∘ fun i => (bwd (ipPcPair α β i))⁻¹ :=
      funext fun i => eval_roundLayer _ i α β
    rw [List.map_ofFn, this, ← List.map_ofFn, ← map_list_prod, chainPerm,
      List.prod_inv_reverse, List.map_reverse, List.reverse_reverse, List.map_ofFn]
    rfl
  rw [blockLayers, List.map_cons, List.map_append, List.map_reverse, List.reverse_cons,
    List.reverse_append, List.reverse_reverse, List.prod_append, List.prod_append, h1, h2]
  simp [Layer.eval, ← midLayerHom_apply, map_mul, mul_assoc]

variable (n r) in
/-- **The layers of Section 6.1**: blocks 1 and 3 (`σ_X^{X_j}`, then
`A_1, …, A_r, B_r⁻¹, …, B_1⁻¹`), blocks 2 and 4 (`σ_Y^{Y_j}`, then
`B_1, …, B_r, A_r⁻¹, …, A_1⁻¹`), and the fixed shift; `8r + 5` layers in all. -/
def ipPcLayers : List (Layer (IpPcAlice n r) (IpPcBob n r) (Fin n × Fin 4)) :=
  blockLayers (fun β => β.1) sigmaX Prod.fst Prod.snd ++
    blockLayers (fun β => β.2.1) sigmaY Prod.snd Prod.fst ++
    blockLayers (fun β => β.1) sigmaX Prod.fst Prod.snd ++
    blockLayers (fun β => β.2.1) sigmaY Prod.snd Prod.fst ++
    [.inr fun _ => shiftLayer n]

variable (n r) in
theorem length_ipPcLayers : (ipPcLayers n r).length = 8 * r + 5 := by
  simp only [ipPcLayers, List.length_append, length_blockLayers, List.length_singleton]
  ring

/-- Equation (10): `C = (B_r ⋯ B_1)⁻¹ A_r ⋯ A_1`. -/
def ipPcC (α : IpPcAlice n r) (β : IpPcBob n r) : Perm (Fin n) :=
  (chainPerm fun i => (ipPcPair α β i).2)⁻¹ * chainPerm fun i => (ipPcPair α β i).1

/-- The layer `j` of `Θ`: `τ^{X_j Y_{C j}}`, followed by `π` at `j = n − 1`. -/
def thetaLayer (α : IpPcAlice n r) (β : IpPcBob n r) (j : Fin n) : Perm (Fin 4) :=
  (if (j : ℕ) + 1 = n then piCycle else 1) *
    tauPow (Examples.dotTerm β.1 j (β.2.1 (ipPcC α β j)))

/-- **The composite of the layers** (Equations (10) and (11), proof of Lemma 6.5): the four
blocks map `(j, k)` to `(j, τ^{X_j Y_{C j}} k)`, so with the shift the composite is the layered
permutation `Θ` of `Fin n × Fin 4`. -/
theorem ipPcLayers_comp (α : IpPcAlice n r) (β : IpPcBob n r) :
    ((ipPcLayers n r).map (Layer.eval α β)).reverse.prod = layeredPerm (thetaLayer α β) := by
  have hC : (chainPerm fun i => (ipPcPair α β i).1)⁻¹ * (chainPerm fun i => (ipPcPair α β i).2) =
      (ipPcC α β)⁻¹ := by
    simp [ipPcC]
  have hC' : (chainPerm fun i => (ipPcPair α β i).2)⁻¹ * (chainPerm fun i => (ipPcPair α β i).1) =
      ipPcC α β := rfl
  simp only [ipPcLayers, List.map_append, List.reverse_append, List.prod_append, blockLayers_comp,
    List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_cons, List.prod_nil, mul_one, hC, hC']
  ext ⟨j, k⟩
  · simp [Layer.eval, shiftLayer]
  · have hg := congrArg (fun σ : Perm (Fin 4) => σ k)
      (bitPerm_gadget (β.1 j) (β.2.1 (ipPcC α β j)))
    simp only [Perm.mul_apply] at hg
    simp only [Layer.eval, shiftLayer, thetaLayer, Examples.dotTerm, Perm.mul_apply,
      fiberLayer_apply, midLayer_apply, Perm.coe_inv, symm_apply_apply, layeredPerm_apply, hg]

/-- The last step of Lemma 6.5: `∑_j X_j Y_{C j} = ⟨A_r ⋯ A_1 X, B_r ⋯ B_1 Y⟩ mod 2`. -/
theorem sum_dotTerm_eq_dot (α : IpPcAlice n r) (β : IpPcBob n r) :
    ∑ j, Examples.dotTerm β.1 j (β.2.1 (ipPcC α β j)) =
      Examples.dot (permAct (chainPerm fun i => (ipPcPair α β i).1) β.1)
        (permAct (chainPerm fun i => (ipPcPair α β i).2) β.2.1) := by
  rw [Examples.dot]
  refine Fintype.sum_equiv (chainPerm fun i => (ipPcPair α β i).1) _ _ fun j => ?_
  simp [Examples.dotTerm, permAct, ipPcC, Perm.mul_apply]

theorem layerComp_thetaLayer (α : IpPcAlice n r) (β : IpPcBob n r) (hn : 1 ≤ n) :
    layerComp (thetaLayer α β) =
      piCycle * tauPow (∑ j, Examples.dotTerm β.1 j (β.2.1 (ipPcC α β j))) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [layerComp_succ]
  have hrest : (fun i : Fin n => thetaLayer α β i.castSucc) =
      fun i => tauPow (Examples.dotTerm β.1 i.castSucc (β.2.1 (ipPcC α β i.castSucc))) := by
    funext i
    have : (i : ℕ) ≠ n := i.isLt.ne
    simp [thetaLayer, this]
  have hlast : thetaLayer α β (Fin.last n) =
      piCycle * tauPow (Examples.dotTerm β.1 (Fin.last n) (β.2.1 (ipPcC α β (Fin.last n)))) := by
    simp [thetaLayer]
  rw [hrest, layerComp_tauPow, Fin.sum_univ_castSucc, hlast, mul_assoc, ← tauPow_add, add_comm]

/-- **Lemma 6.5 in permutation form.** The composite of the layers is a full cycle iff the
answer of `IP∘PC_{n,r}` is `0`. For `n = 0` both sides hold. -/
theorem isFullCycle_ipPcLayers_iff (α : IpPcAlice n r) (β : IpPcBob n r) :
    IsFullCycle ((ipPcLayers n r).map (Layer.eval α β)).reverse.prod ↔
      (ipPC n r).value α β = false := by
  rw [ipPcLayers_comp, ipPC, Problem.total_value, decide_eq_false_iff_not, ← sum_dotTerm_eq_dot]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_ne_one, not_false_eq_true, iff_true]
    exact isFullCycle_iff_forall_sameCycle.2 fun x => x.1.elim0
  · rw [isFullCycle_layered_iff hn, layerComp_thetaLayer α β hn,
      isFullCycle_piCycle_mul_tauPow_iff]
    generalize ∑ j, Examples.dotTerm β.1 j (β.2.1 (ipPcC α β j)) = z
    revert z
    decide

variable (n r) in
/-- `Fin (8r + 5) × (Fin n × Fin 4) ≃ Fin (4n(8r + 5))`. -/
def ipPcEquiv : Fin (ipPcLayers n r).length × (Fin n × Fin 4) ≃ Fin (4 * n * (8 * r + 5)) :=
  (Equiv.prodAssoc _ _ _).symm.trans <|
    ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv).trans
      (finCongr (by rw [length_ipPcLayers]; ring))

variable (n r) in
/-- **The reduction of Section 6.1** (proof of Theorem 6.1), in permutation form:
`IP∘PC_{n,r}` reduces locally to the complement of `BConn (4n(8r + 5))`. The layers of the
round-`i` pair are computed by the owner of round `i`, and all other layers by Bob. -/
def ipPcToBConn : (ipPC n r).Reduction (BConn (4 * n * (8 * r + 5))).compl :=
  layersToBConn (ipPC n r) (ipPcLayers n r) (by simp [ipPcLayers]) (ipPcEquiv n r)
    fun α β _ => isFullCycle_ipPcLayers_iff α β

/-- **The reduction of Section 6.1** (Lemma 6.5 and the proof of Theorem 6.1): `IP∘PC_{n,r}`
reduces locally to the complement of `BConn (4n(8r + 5))`, for every `n` and `r`. -/
theorem nonempty_ipPcToBConn (n r : ℕ) :
    Nonempty ((ipPC n r).Reduction (BConn (4 * n * (8 * r + 5))).compl) :=
  ⟨ipPcToBConn n r⟩

/-! ### Padding `BConn` -/

section Padding

/-- Extend a permutation of `Fin m` to `Fin (m + 1)` by fixing the new last point. -/
def extLast {m : ℕ} (e : Perm (Fin m)) : Perm (Fin (m + 1)) :=
  (finSuccEquivLast.trans e.optionCongr).trans finSuccEquivLast.symm

@[simp] theorem extLast_castSucc {m : ℕ} (e : Perm (Fin m)) (i : Fin m) :
    extLast e i.castSucc = (e i).castSucc := by
  simp [extLast]

@[simp] theorem extLast_last {m : ℕ} (e : Perm (Fin m)) :
    extLast e (Fin.last m) = Fin.last m := by
  simp [extLast]

theorem extLast_inv_castSucc {m : ℕ} (e : Perm (Fin m)) (i : Fin m) :
    (extLast e)⁻¹ i.castSucc = (e⁻¹ i).castSucc :=
  Perm.inv_eq_iff_eq.2 (by simp)

theorem extLast_inv_last {m : ℕ} (e : Perm (Fin m)) : (extLast e)⁻¹ (Fin.last m) = Fin.last m :=
  Perm.inv_eq_iff_eq.2 (by simp)

/-- **Inserting a point into a cycle.** If `ρ'` agrees with `ρ` off `0`, and sends `0` to the
new point and the new point to `ρ 0`, then `ρ'` is a full cycle iff `ρ` is. -/
theorem isFullCycle_insert_iff {m : ℕ} (ρ : Perm (Fin (m + 1))) (ρ' : Perm (Fin (m + 2)))
    (h1 : ∀ i, i ≠ 0 → ρ' i.castSucc = (ρ i).castSucc)
    (h2 : ρ' (0 : Fin (m + 1)).castSucc = Fin.last (m + 1))
    (h3 : ρ' (Fin.last (m + 1)) = (ρ 0).castSucc) :
    IsFullCycle ρ' ↔ IsFullCycle ρ := by
  rw [isFullCycle_iff_forall_sameCycle, isFullCycle_iff_forall_sameCycle]
  constructor
  · intro h x y
    let p : Fin (m + 2) → Fin (m + 1) := fun z => Fin.lastCases 0 id z
    have hp : ∀ i : Fin (m + 1), p i.castSucc = i := fun i => by simp [p]
    have hstep : ∀ z, ρ.SameCycle (p z) (p (ρ' z)) := by
      intro z
      induction z using Fin.lastCases with
      | last => exact ⟨1, by simp [p, h3]⟩
      | cast i =>
        by_cases hi : i = 0
        · subst hi
          have hl : p (Fin.last (m + 1)) = 0 := by simp [p]
          rw [h2, hp, hl]
        · rw [h1 i hi, hp, hp]
          exact ⟨1, by simp⟩
    have hiter : ∀ (k : ℕ) z, ρ.SameCycle (p z) (p ((ρ' ^ k) z)) := by
      intro k
      induction k with
      | zero => exact fun z => Perm.SameCycle.refl _ _
      | succ k ih =>
        exact fun z => by rw [pow_succ', Perm.mul_apply]; exact (ih z).trans (hstep _)
    obtain ⟨k, hk⟩ := (h x.castSucc y.castSucc).exists_nat_pow_eq
    have := hiter k x.castSucc
    rwa [hk, hp, hp] at this
  · intro h
    have hstep : ∀ x, ρ'.SameCycle x.castSucc (ρ x).castSucc := by
      intro x
      by_cases hx : x = 0
      · subst hx
        exact ⟨2, by rw [zpow_ofNat, pow_two, Perm.mul_apply, h2, h3]⟩
      · exact ⟨1, by rw [zpow_one, h1 x hx]⟩
    have hiter : ∀ (k : ℕ) x, ρ'.SameCycle x.castSucc ((ρ ^ k) x).castSucc := by
      intro k
      induction k with
      | zero => exact fun x => Perm.SameCycle.refl _ _
      | succ k ih =>
        exact fun x => by rw [pow_succ', Perm.mul_apply]; exact (ih x).trans (hstep _)
    have hall : ∀ z, ρ'.SameCycle (0 : Fin (m + 1)).castSucc z := by
      intro z
      induction z using Fin.lastCases with
      | last => exact ⟨1, by rw [zpow_one, h2]⟩
      | cast i =>
        obtain ⟨k, hk⟩ := (h 0 i).exists_nat_pow_eq
        have := hiter k 0
        rwa [hk] at this
    exact fun z z' => (hall z).symm.trans (hall z')

/-- One padding step: `BConn (m + 1)` reduces to `BConn (m + 2)`. Bob extends `b` by the
identity; Alice extends `a` and composes with the transposition of `0` and the new point. -/
def bconnPadSucc (m : ℕ) : (BConn (m + 1)).Reduction (BConn (m + 2)) where
  mapA a := extLast a * swap (0 : Fin (m + 1)).castSucc (Fin.last (m + 1))
  mapB b := extLast b
  valid _ _ _ := Set.mem_univ _
  value_eq a b _ := by
    rw [Bool.eq_iff_iff, bconn_value_eq_true_iff, bconn_value_eq_true_iff]
    apply isFullCycle_insert_iff
    · intro i hi
      have h0 : i.castSucc ≠ (0 : Fin (m + 1)).castSucc := fun h => hi (Fin.castSucc_injective _ h)
      rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne h0 (Fin.castSucc_ne_last i),
        extLast_castSucc, extLast_inv_castSucc, Perm.mul_apply]
    · rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left, extLast_last, extLast_inv_last]
    · rw [Perm.mul_apply, Perm.mul_apply, swap_apply_right, extLast_castSucc, extLast_inv_castSucc,
        Perm.mul_apply]

/-- **Padding** (plan §2 item 7; footnote 16 of the paper pads the graph instead): for
`1 ≤ m ≤ m'`, `BConn m` reduces locally to `BConn m'`. The new points are inserted one at a time
into the cycle of `b⁻¹ a` through `0` (`bconnPadSucc`). -/
theorem nonempty_bconnPad {m m' : ℕ} (hm : 1 ≤ m) (h : m ≤ m') :
    Nonempty ((BConn m).Reduction (BConn m')) := by
  induction m', h using Nat.le_induction with
  | base => exact ⟨Problem.Reduction.id _⟩
  | succ k hk ih =>
    obtain ⟨red⟩ := ih
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact ⟨red.comp (bconnPadSucc j)⟩

end Padding

/-! ### The asymptotic transfer -/

section Transfer

/-- `log₂ x ≤ 3 √x` for `x > 0`, from `log y ≤ y − 1` at `y = √x` and `log 2 > 2/3`. -/
theorem logb_two_le_three_mul_sqrt {x : ℝ} (hx : 0 < x) : logb 2 x ≤ 3 * √x := by
  have hs : 0 < √x := Real.sqrt_pos.2 hx
  have h1 : Real.log √x ≤ √x - 1 := Real.log_le_sub_one_of_pos hs
  have hl2 : 2 / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  rw [Real.log_sqrt hx.le] at h1
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith

/-- `N / k - 1 ≤ ⌊N / k⌋` for `k ≥ 1`. -/
theorem natCast_div_ge {N k : ℕ} (hk : 1 ≤ k) : (N : ℝ) / k - 1 ≤ ((N / k : ℕ) : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h : N < (N / k + 1) * k := by
    have := Nat.lt_div_mul_add (a := N) (b := k) (by omega)
    nlinarith
  have h' : (N : ℝ) < ((N / k : ℕ) + 1) * k := by exact_mod_cast h
  rw [div_sub_one hk'.ne', div_le_iff₀ hk']
  nlinarith

/-- **The asymptotic transfer** shared by the theorems below (plan §2 item 7, "Constants"). Let
a cost-`c` protocol `G N r c` give a cost-`c` protocol `H n r c` on the size `n = ⌊N / k(r)⌋`,
where `1 ≤ k(r) ≤ K r^d` and `d ≤ 1`. Then a lower bound `a n log₂ n / r^e ≤ c` for `H` (for
`n ≥ n₀` and `1 ≤ r ≤ b log₂ n`) gives `a' N log₂ N / r^{e+d} ≤ c` for `G`, with
`a' = a / (4K)`, `b' = min (b/2) (1/(6K))` and `N₀ = n₀² + 1`. Indeed `r ≤ b' log₂ N` and
`log₂ N ≤ 3 √N` give `2 k(r) ≤ √N`, so `n ≥ N / k(r) − 1 ≥ √N`, `log₂ n ≥ (log₂ N)/2` and
`n ≥ N / (2 k(r))`. -/
theorem lowerBound_transfer {H G : ℕ → ℕ → ℕ → Prop} (k : ℕ → ℕ) {K : ℝ} (hK : 0 < K)
    {d e : ℕ} (hd : d ≤ 1) (hk1 : ∀ r, 1 ≤ r → 1 ≤ k r)
    (hk : ∀ r, 1 ≤ r → (k r : ℝ) ≤ K * r ^ d)
    (hred : ∀ N r c, 1 ≤ r → 1 ≤ N / k r → G N r c → H (N / k r) r c)
    (hsrc : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ b * logb 2 n → ∀ c : ℕ, H n r c → a * n * logb 2 n / r ^ e ≤ c) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ b * logb 2 N → ∀ c : ℕ, G N r c → a * N * logb 2 N / r ^ (e + d) ≤ c := by
  obtain ⟨a, b, ha, hb, n₀, hsrc⟩ := hsrc
  refine ⟨a / (4 * K), min (b / 2) (1 / (6 * K)), by positivity, by positivity, n₀ ^ 2 + 1, ?_⟩
  intro N hN r hr hrN c hG
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  have hs1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 hN1
  have hss : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hNpos.le
  have hlog3 := logb_two_le_three_mul_sqrt hNpos
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hlogpos : 0 ≤ logb 2 (N : ℝ) := Real.logb_nonneg one_lt_two hN1
  -- `2 K r ≤ √N`
  have hrs : 2 * K * r ≤ √(N : ℝ) := by
    have h1 : (r : ℝ) ≤ 1 / (6 * K) * logb 2 N :=
      hrN.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hlogpos)
    have h2 : 2 * K * (r : ℝ) ≤ logb 2 N / 3 := by
      calc 2 * K * (r : ℝ) ≤ 2 * K * (1 / (6 * K) * logb 2 N) := by gcongr
        _ = logb 2 N / 3 := by field_simp; ring
    linarith
  have hrd : (r : ℝ) ^ d ≤ r := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with rfl | rfl
    · simpa using hr1
    · simp
  have hk1' : (1 : ℝ) ≤ k r := by exact_mod_cast hk1 r hr
  have hkr : (k r : ℝ) ≤ K * r := (hk r hr).trans (by gcongr)
  have h2k : 2 * (k r : ℝ) ≤ √(N : ℝ) := by nlinarith
  have hNk : 2 * √(N : ℝ) ≤ (N : ℝ) / k r := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hn_ge := natCast_div_ge (N := N) (hk1 r hr)
  set n := N / k r with hn_def
  have hn_s : √(N : ℝ) ≤ n := by linarith
  have hn_half : (N : ℝ) / (2 * k r) ≤ n := by
    have : (N : ℝ) / (2 * k r) = (N : ℝ) / k r / 2 := by field_simp
    rw [this]
    linarith
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hn0 : n₀ ≤ n := by
    have h1 : ((n₀ : ℝ)) ^ 2 ≤ N := by exact_mod_cast (show n₀ ^ 2 ≤ N by omega)
    have h2 : (n₀ : ℝ) ≤ √(N : ℝ) := Real.le_sqrt_of_sq_le h1
    exact_mod_cast h2.trans hn_s
  have hlogn : logb 2 (N : ℝ) / 2 ≤ logb 2 (n : ℝ) := by
    have h1 : logb 2 √(N : ℝ) = logb 2 (N : ℝ) / 2 := by
      rw [Real.logb, Real.log_sqrt hNpos.le, Real.logb]
      ring
    rw [← h1]
    exact Real.logb_le_logb_of_le one_lt_two (by linarith) hn_s
  have hrn : (r : ℝ) ≤ b * logb 2 (n : ℝ) := by
    calc (r : ℝ) ≤ min (b / 2) (1 / (6 * K)) * logb 2 N := hrN
      _ ≤ b / 2 * logb 2 N := mul_le_mul_of_nonneg_right (min_le_left _ _) hlogpos
      _ = b * (logb 2 N / 2) := by ring
      _ ≤ b * logb 2 (n : ℝ) := by gcongr
  have key := hsrc n hn0 r hr hrn c (hred N r c hr hn1 hG)
  have hKrd : 0 < K * (r : ℝ) ^ d := by positivity
  have hnK : (N : ℝ) / (2 * (K * r ^ d)) ≤ n :=
    le_trans (div_le_div_of_nonneg_left hNpos.le (by positivity) (by linarith [hk r hr]))
      hn_half
  calc a / (4 * K) * N * logb 2 N / r ^ (e + d)
      = a * ((N : ℝ) / (2 * (K * r ^ d))) * (logb 2 N / 2) / r ^ e := by
        field_simp
        ring
    _ ≤ a * n * logb 2 (n : ℝ) / r ^ e := by gcongr
    _ ≤ c := key

end Transfer

/-! ### Theorem 6.1 from the `IP∘PC` bounds -/

section Theorem61

variable {ε : ℝ} {c : ℕ}

/-- The chain `IP∘PC_{n,r} → ¬BConn (4n(8r + 5)) → ¬BConn N` with `n = ⌊N / (4(8r + 5))⌋`. -/
theorem hasRoundPublicCoinProtocol_ipPC_of_bconn {N r : ℕ} (hn : 1 ≤ N / (4 * (8 * r + 5)))
    (h : HasRoundPublicCoinProtocol (BConn N) r ε c) :
    HasRoundPublicCoinProtocol (ipPC (N / (4 * (8 * r + 5))) r) r ε c := by
  set n := N / (4 * (8 * r + 5))
  have hm : 4 * n * (8 * r + 5) ≤ N := by
    have := Nat.div_mul_le_self N (4 * (8 * r + 5))
    calc 4 * n * (8 * r + 5) = n * (4 * (8 * r + 5)) := by ring
      _ ≤ N := this
  obtain ⟨pad⟩ := nonempty_bconnPad (m := 4 * n * (8 * r + 5)) (by nlinarith) hm
  exact h.compl.of_reduction ((ipPcToBConn n r).comp pad.compl)

/-- The chain `BConn n → Conn (PortVertex n) → Conn (Fin (4n)) → Conn (Fin N)` with
`n = ⌊N/4⌋`. -/
theorem hasRoundPublicCoinProtocol_bconn_of_conn {N r : ℕ} (hn : 1 ≤ N / 4)
    (h : HasRoundPublicCoinProtocol (Conn (Fin N)) r ε c) :
    HasRoundPublicCoinProtocol (BConn (N / 4)) r ε c := by
  have h4n : 4 * (N / 4) ≤ N := Nat.mul_div_le N 4
  have hcard : Fintype.card (PortVertex (N / 4)) = 4 * (N / 4) := by
    simp only [PortVertex, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_bool]
    ring
  exact h.of_reduction ((bconnToPort hn).comp
    ((Conn.relabel (Fintype.equivFinOfCardEq hcard)).comp (padReduction (by omega) h4n)))

/-- **Theorem 6.1 for `bConn_N`** from **Theorem 7.1** (proof of Theorem 6.1, Section 6.1):
`BConn n` with `r` rounds costs `Ω(n log n / r)` for `r ≤ b log₂ n`. -/
theorem bconnRoundLowerBound_of (h : IpPcLowerBound) : BConnRoundLowerBound := by
  intro ε hε
  obtain ⟨a, b, ha, hb, N₀, hT⟩ := lowerBound_transfer
    (H := fun n r c => HasRoundPublicCoinProtocol (ipPC n r) r ε c)
    (G := fun N r c => HasRoundPublicCoinProtocol (BConn N) r ε c)
    (fun r => 4 * (8 * r + 5)) (K := 52) (by norm_num) (d := 1) (e := 0) le_rfl
    (fun r _ => by omega)
    (fun r hr => by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      push_cast
      linarith)
    (fun N r c _ hn hG => hasRoundPublicCoinProtocol_ipPC_of_bconn hn hG)
    (by
      obtain ⟨a, b, ha, hb, n₀, h'⟩ := h ε hε
      exact ⟨a, b, ha, hb, n₀, fun n hn r hr hrn c hc => by
        rw [pow_zero, div_one]
        exact h' n hn r hr hrn c hc⟩)
  refine ⟨a, b, ha, hb, N₀, fun N hN r hr hrN c hc => ?_⟩
  have := hT N hN r hr hrN c hc
  rwa [zero_add, pow_one] at this

/-- **Theorem 6.1** (Theorem 1.3) for connectivity on `N` vertices, from the `bConn` form:
`n = ⌊N/4⌋`, the port gadget, relabeling and padding. -/
theorem connRoundLowerBound_of (h : BConnRoundLowerBound) : ConnRoundLowerBound := by
  intro ε hε
  obtain ⟨a, b, ha, hb, N₀, hT⟩ := lowerBound_transfer
    (H := fun n r c => HasRoundPublicCoinProtocol (BConn n) r ε c)
    (G := fun N r c => HasRoundPublicCoinProtocol (Conn (Fin N)) r ε c)
    (fun _ => 4) (K := 4) (by norm_num) (d := 0) (e := 1) zero_le_one
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun N r c _ hn hG => hasRoundPublicCoinProtocol_bconn_of_conn hn hG)
    (by
      obtain ⟨a, b, ha, hb, n₀, h'⟩ := h ε hε
      exact ⟨a, b, ha, hb, n₀, fun n hn r hr hrn c hc => by
        rw [pow_one]
        exact h' n hn r hr hrn c hc⟩)
  refine ⟨a, b, ha, hb, N₀, fun N hN r hr hrN c hc => ?_⟩
  have := hT N hN r hr hrN c hc
  rwa [add_zero, pow_one] at this

/-- **Theorem 6.1 for `bConn_N` from the weaker bound of Section 7.1**: `BConn n` with `r` rounds
costs `Ω(n log n / r²)` for `r ≤ b log₂ n`. -/
theorem bconnRoundLowerBound_weak_of (h : IpPcWeakLowerBound) :
    ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ b * Real.logb 2 n → ∀ c : ℕ, HasRoundPublicCoinProtocol (BConn n) r ε c →
        a * n * Real.logb 2 n / r ^ 2 ≤ c := by
  intro ε hε
  obtain ⟨a, b, ha, hb, N₀, hT⟩ := lowerBound_transfer
    (H := fun n r c => HasRoundPublicCoinProtocol (ipPC n r) r ε c)
    (G := fun N r c => HasRoundPublicCoinProtocol (BConn N) r ε c)
    (fun r => 4 * (8 * r + 5)) (K := 52) (by norm_num) (d := 1) (e := 1) le_rfl
    (fun r _ => by omega)
    (fun r hr => by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      push_cast
      linarith)
    (fun N r c _ hn hG => hasRoundPublicCoinProtocol_ipPC_of_bconn hn hG)
    (by
      obtain ⟨a, b, ha, hb, n₀, h'⟩ := h ε hε
      exact ⟨a, b, ha, hb, n₀, fun n hn r hr hrn c hc => by
        rw [pow_one]
        exact h' n hn r hr hrn c hc⟩)
  exact ⟨a, b, ha, hb, N₀, fun N hN r hr hrN c hc => hT N hN r hr hrN c hc⟩

/-- **Theorem 6.1 for connectivity from the weaker bound of Section 7.1**: connectivity on `N`
vertices with `r` rounds costs `Ω(N log N / r²)` for `r ≤ b log₂ N`. -/
theorem connRoundLowerBound_weak_of (h : IpPcWeakLowerBound) :
    ∀ ε : ℝ, ε < 1 / 2 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ b * Real.logb 2 N → ∀ c : ℕ,
        HasRoundPublicCoinProtocol (Conn (Fin N)) r ε c → a * N * Real.logb 2 N / r ^ 2 ≤ c := by
  intro ε hε
  exact lowerBound_transfer
    (H := fun n r c => HasRoundPublicCoinProtocol (BConn n) r ε c)
    (G := fun N r c => HasRoundPublicCoinProtocol (Conn (Fin N)) r ε c)
    (fun _ => 4) (K := 4) (by norm_num) (d := 0) (e := 2) zero_le_one
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun N r c _ hn hG => hasRoundPublicCoinProtocol_bconn_of_conn hn hG)
    (bconnRoundLowerBound_weak_of h ε hε)

end Theorem61

end Rounds

end CommunicationComplexity
