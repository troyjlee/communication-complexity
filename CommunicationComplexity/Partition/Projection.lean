import CommunicationComplexity.Partition.Interfaces
import CommunicationComplexity.Partition.Sampling

/-!
# The Projection Lemma

This file proves `projectionLemma : ProjectionLemma`, Lemma 7 of Göös, Pitassi and Watson,
*Deterministic Communication vs. Partition Number*, in the cardinality form pinned in
`Partition/Interfaces.lean`, along the route of `PARTITION_PLAN.md` §2.4, with `N₀ = 5`.

Fix `N ≥ 5`, `m = N^20`, `s = N^7`, `i ∈ I` and `b`. A sample is `j : Fin s → Fin m` (with
replacement), `U = image j` and `V = {w | ∀ a ∈ U, w a = b}`, so `U × V` is `b`-monochromatic for
every sample. The proof counts samples.

## The one-coordinate lemma

Following the risk mitigation of `PARTITION_PLAN.md` §8, the counting is done first for abstract
"right nodes" (`exists_good_sample`): finite sets `R_A`, `R_B` of right nodes, the neighbours
`L r ⊆ [m]` of `r ∈ R_A` (at least `N^17` of them) and `W r ⊆ {0,1}^m` of `r ∈ R_B`.
* Property (0) fails for at most `|R_A| m^s / 2^{N^4}` samples (`two_pow_mul_card_fail_le`,
  `Partition/Sampling.lean`).
* Property (3), `∑_r |W r| ≤ 2 · 2^m · #{r | V_j ∩ W r ≠ ∅}`, holds for at least
  `m^s / (8 · 2^{N²})` samples (`pow_le_card_goodSamples`). By Claim 9 a heavy right node
  (`2^m ≤ 2^{N^11} |W r|`) is hit by three quarters of the samples; the light ones carry at most
  an eighth of `∑_r |W r|`, by `|R_B| ≤ (2^m)^{n}` and `(2^m)^{n+1} ≤ 2^{N²} ∑_r |W r|`; and an
  averaging argument over the samples gives the bound.
* `8 · 2^{N²} |R_A| < 2^{N^4}` (`eight_mul_two_pow_mul_lt`, with `|R_A| ≤ (N^20)^N`), so some
  sample satisfies both.

## Transport to projections

The right nodes of `Graph_i(A_I)` are the elements `r` of `A_{I∖{i}}`, with neighbours
`rightFiber (I.erase i) i A r`; for `x ∈ A`, `fiberVals I i A x` is the neighbourhood of
`x|_{I∖{i}}` (`fiberVals_eq_rightFiber`, by `rfl`).
* `card_proj_eq_sum`: `|B_I| = ∑_{r ∈ B_{I∖{i}}} |rightFiber r|`, since `y|_I` is determined by
  `y|_{I∖{i}}` and `y i` (the edge bijection of §2.4).
* `card_proj_le`: `|A_J| ≤ |β|^{|J|}`.
* `proj_filter_eq`: property (0) holds when `U` meets every neighbourhood.
* `isThick_erase_of_proj_eq`: property (1) follows from (0), since
  `fiberVals I j A x ⊆ fiberVals (I∖{i}) j A^{i,U} x`.
* `proj_erase_filter_eq`: `B^{i,V}_{I∖{i}}` is the set of right nodes `r` with `V ∩ W_r ≠ ∅`.

The case `|I| = 1` needs no separate argument: then `I ∖ {i} = ∅`, `A_∅` and `B_∅` have at most
one element, and `|B_∅| ≤ (2^m)^0 = 1`.

## Main results

* `Proj.projectionLemma_of_five_le`: the lemma for every `N ≥ 5`, with explicit hypotheses
  (nonemptiness of `A` is not needed);
* `projectionLemma : ProjectionLemma`, with `N₀ = 5`.
-/

namespace CommunicationComplexity.Partition.Proj

open Finset

/-! ### Averaging over samples for property (3) -/

section Averaging

variable {σ : Type*} {m s : ℕ}

/-- The right nodes `r ∈ R` with `V_j ∩ W r ≠ ∅`, where `V_j = {w | ∀ t, w (j t) = b}`. -/
def hitNodes (b : Bool) (R : Finset σ) (W : σ → Finset (Fin m → Bool)) (j : Fin s → Fin m) :
    Finset σ :=
  R.filter fun r => ∃ w ∈ W r, ∀ t, w (j t) = b

/-- Double counting: `∑_j #{r ∈ R | V_j ∩ W r ≠ ∅} = ∑_{r ∈ R} #{j | V_j ∩ W r ≠ ∅}`. -/
theorem sum_card_hitNodes (b : Bool) (R : Finset σ) (W : σ → Finset (Fin m → Bool)) :
    ∑ j : Fin s → Fin m, (hitNodes b R W j).card = ∑ r ∈ R, (hitSet b s (W r)).card := by
  simp only [hitNodes, hitSet, card_filter]
  exact sum_comm

/-- **Property (3) for many samples.** Let `T = ∑_{r ∈ R} |W r|`. Suppose that every `W'` of
deficiency at most `K` (`2^m ≤ 2^K |W'|`) is hit by three quarters of the samples (Claim 9),
that `8 · 2^D ≤ 2^K`, `|R| ≤ (2^m)^n` and `(2^m)^{n+1} ≤ 2^D T`. Then at least
`m^s / (8 · 2^D)` samples `j` have `T ≤ 2 · 2^m · #{r ∈ R | V_j ∩ W r ≠ ∅}`. -/
theorem pow_le_card_goodSamples {K D n : ℕ} (b : Bool) (R : Finset σ)
    (W : σ → Finset (Fin m → Bool))
    (hClaim : ∀ W' : Finset (Fin m → Bool), 2 ^ m ≤ 2 ^ K * W'.card →
      3 * m ^ s ≤ 4 * (hitSet b s W').card)
    (hKD : 8 * 2 ^ D ≤ 2 ^ K) (hR : R.card ≤ (2 ^ m) ^ n)
    (hT : (2 ^ m) ^ (n + 1) ≤ 2 ^ D * ∑ r ∈ R, (W r).card) :
    m ^ s ≤ 8 * 2 ^ D * (univ.filter fun j : Fin s → Fin m =>
      ∑ r ∈ R, (W r).card ≤ 2 * 2 ^ m * (hitNodes b R W j).card).card := by
  set M := 2 ^ m with hM
  set T := ∑ r ∈ R, (W r).card
  set H := R.filter fun r => 2 ^ m ≤ 2 ^ K * (W r).card
  set Lt := R.filter fun r => ¬ 2 ^ m ≤ 2 ^ K * (W r).card
  set G := univ.filter fun j : Fin s → Fin m => T ≤ 2 * M * (hitNodes b R W j).card
  set Gc := univ.filter fun j : Fin s → Fin m => ¬ T ≤ 2 * M * (hitNodes b R W j).card
  set X := ∑ j : Fin s → Fin m, (hitNodes b R W j).card with hX
  have hWle : ∀ r, (W r).card ≤ M := fun r => by
    have := card_le_univ (W r)
    simpa [hM, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this
  -- Heavy right nodes are hit by three quarters of the samples.
  have f1 : 3 * m ^ s * H.card ≤ 4 * X := by
    calc 3 * m ^ s * H.card = ∑ _r ∈ H, 3 * m ^ s := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ ∑ r ∈ H, 4 * (hitSet b s (W r)).card :=
          sum_le_sum fun r hr => hClaim (W r) (mem_filter.1 hr).2
      _ = 4 * ∑ r ∈ H, (hitSet b s (W r)).card := (mul_sum ..).symm
      _ ≤ 4 * ∑ r ∈ R, (hitSet b s (W r)).card :=
          Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
      _ = 4 * X := by rw [hX, sum_card_hitNodes]
  -- Light right nodes carry at most an eighth of `T`.
  have hsplit : T = ∑ r ∈ H, (W r).card + ∑ r ∈ Lt, (W r).card :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hheavy : ∑ r ∈ H, (W r).card ≤ H.card * M := by
    calc ∑ r ∈ H, (W r).card ≤ ∑ _r ∈ H, M := sum_le_sum fun r _ => hWle r
      _ = H.card * M := by rw [sum_const, smul_eq_mul]
  have hlight : 2 ^ K * ∑ r ∈ Lt, (W r).card ≤ 2 ^ D * T := by
    calc 2 ^ K * ∑ r ∈ Lt, (W r).card = ∑ r ∈ Lt, 2 ^ K * (W r).card := mul_sum ..
      _ ≤ ∑ _r ∈ Lt, M := sum_le_sum fun r hr => (not_le.1 (mem_filter.1 hr).2).le
      _ = Lt.card * M := by rw [sum_const, smul_eq_mul]
      _ ≤ R.card * M := Nat.mul_le_mul_right _ (card_filter_le _ _)
      _ ≤ M ^ n * M := Nat.mul_le_mul_right _ hR
      _ = M ^ (n + 1) := (pow_succ _ _).symm
      _ ≤ 2 ^ D * T := hT
  have f2 : 7 * T ≤ 8 * (H.card * M) := by
    have h1 : 2 ^ K * T ≤ 2 ^ K * (H.card * M) + 2 ^ D * T := by
      calc 2 ^ K * T = 2 ^ K * ∑ r ∈ H, (W r).card + 2 ^ K * ∑ r ∈ Lt, (W r).card := by
            rw [← mul_add, ← hsplit]
        _ ≤ 2 ^ K * (H.card * M) + 2 ^ D * T := add_le_add (Nat.mul_le_mul_left _ hheavy) hlight
    have h2 : 8 * 2 ^ D * T ≤ 2 ^ K * T := Nat.mul_le_mul_right _ hKD
    have h3 : 2 ^ K * (7 * T) ≤ 2 ^ K * (8 * (H.card * M)) := by linarith
    exact Nat.le_of_mul_le_mul_left h3 (Nat.two_pow_pos K)
  -- Splitting the samples into good and bad ones.
  have f3 : 2 * M * X ≤ 2 * G.card * M ^ (n + 1) + m ^ s * T := by
    have hsplitX : X = ∑ j ∈ G, (hitNodes b R W j).card + ∑ j ∈ Gc, (hitNodes b R W j).card :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    have hin : ∑ j ∈ G, (hitNodes b R W j).card ≤ G.card * M ^ n := by
      calc ∑ j ∈ G, (hitNodes b R W j).card ≤ ∑ _j ∈ G, M ^ n :=
            sum_le_sum fun j _ => (card_filter_le _ _).trans hR
        _ = G.card * M ^ n := by rw [sum_const, smul_eq_mul]
    have hout : 2 * M * ∑ j ∈ Gc, (hitNodes b R W j).card ≤ m ^ s * T := by
      calc 2 * M * ∑ j ∈ Gc, (hitNodes b R W j).card =
            ∑ j ∈ Gc, 2 * M * (hitNodes b R W j).card := mul_sum ..
        _ ≤ ∑ _j ∈ Gc, T := sum_le_sum fun j hj => (not_le.1 (mem_filter.1 hj).2).le
        _ = Gc.card * T := by rw [sum_const, smul_eq_mul]
        _ ≤ m ^ s * T := by
            refine Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)
            rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc 2 * M * X = 2 * M * ∑ j ∈ G, (hitNodes b R W j).card +
          2 * M * ∑ j ∈ Gc, (hitNodes b R W j).card := by rw [← mul_add, ← hsplitX]
      _ ≤ 2 * M * (G.card * M ^ n) + m ^ s * T := add_le_add (Nat.mul_le_mul_left _ hin) hout
      _ = 2 * G.card * M ^ (n + 1) + m ^ s * T := by rw [pow_succ]; ring
  have hTpos : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h, mul_zero] at hT
      have : 0 < M ^ (n + 1) := by positivity
      omega
    · exact h
  -- Combining: `21 m^s T ≤ 24 m^s |H| 2^m ≤ 32 · 2^m X ≤ 32 |G| (2^m)^{n+1} + 16 m^s T`.
  have e1 : 3 * m ^ s * (7 * T) ≤ 3 * m ^ s * (8 * (H.card * M)) := Nat.mul_le_mul_left _ f2
  have e2 : 8 * M * (3 * m ^ s * H.card) ≤ 8 * M * (4 * X) := Nat.mul_le_mul_left _ f1
  have e3 : 16 * (2 * M * X) ≤ 16 * (2 * G.card * M ^ (n + 1) + m ^ s * T) :=
    Nat.mul_le_mul_left _ f3
  have e4 : 32 * G.card * M ^ (n + 1) ≤ 32 * G.card * (2 ^ D * T) := Nat.mul_le_mul_left _ hT
  have key : T * (5 * m ^ s) ≤ T * (32 * (2 ^ D * G.card)) := by
    have : 5 * m ^ s * T ≤ 32 * G.card * (2 ^ D * T) := by
      have := e1.trans_eq (by ring : 3 * m ^ s * (8 * (H.card * M)) = 8 * M * (3 * m ^ s * H.card))
      linarith
    calc T * (5 * m ^ s) = 5 * m ^ s * T := by ring
      _ ≤ 32 * G.card * (2 ^ D * T) := this
      _ = T * (32 * (2 ^ D * G.card)) := by ring
  have h5 := Nat.le_of_mul_le_mul_left key hTpos
  have : m ^ s ≤ 8 * (2 ^ D * G.card) := by omega
  calc m ^ s ≤ 8 * (2 ^ D * G.card) := this
    _ = 8 * 2 ^ D * G.card := by ring

end Averaging

/-! ### The one-coordinate lemma -/

/-- **The Projection Lemma for abstract right nodes.** Let `N ≥ 5`. Let `R_A` be a set of at
most `(N^20)^N` right nodes, each with at least `N^17` neighbours `L r ⊆ [N^20]`, and let `R_B`
be a set of at most `(2^m)^n` right nodes with neighbourhoods `W r ⊆ {0,1}^m`, `m = N^20`, such
that `(2^m)^{n+1} ≤ 2^{N²} ∑_r |W r|`. Then some sample `j : Fin (N^7) → Fin m` meets every
`L r`, and `∑_r |W r| ≤ 2 · 2^m · #{r ∈ R_B | V_j ∩ W r ≠ ∅}`. -/
theorem exists_good_sample {ρ σ : Type*} {N : ℕ} (hN : 5 ≤ N) (b : Bool)
    (RA : Finset ρ) (L : ρ → Finset (Fin (N ^ 20)))
    (hL : ∀ r ∈ RA, N ^ 17 ≤ (L r).card) (hRA : RA.card ≤ (N ^ 20) ^ N)
    (RB : Finset σ) (W : σ → Finset (Fin (N ^ 20) → Bool)) (n : ℕ)
    (hRB : RB.card ≤ (2 ^ N ^ 20) ^ n)
    (hT : (2 ^ N ^ 20) ^ (n + 1) ≤ 2 ^ N ^ 2 * ∑ r ∈ RB, (W r).card) :
    ∃ j : Fin (N ^ 7) → Fin (N ^ 20), (∀ r ∈ RA, ∃ t, j t ∈ L r) ∧
      ∑ r ∈ RB, (W r).card ≤ 2 * 2 ^ N ^ 20 * (hitNodes b RB W j).card := by
  have hN1 : 1 ≤ N := by omega
  have hm : 0 < N ^ 20 := by positivity
  set F0 := univ.filter fun j : Fin (N ^ 7) → Fin (N ^ 20) => ∃ r ∈ RA, ∀ t, j t ∉ L r
  set G := univ.filter fun j : Fin (N ^ 7) → Fin (N ^ 20) =>
    ∑ r ∈ RB, (W r).card ≤ 2 * 2 ^ N ^ 20 * (hitNodes b RB W j).card
  have hA : 2 ^ N ^ 4 * F0.card ≤ RA.card * (N ^ 20) ^ N ^ 7 :=
    two_pow_mul_card_fail_le hN1 RA L hL
  have hB : (N ^ 20) ^ N ^ 7 ≤ 8 * 2 ^ N ^ 2 * G.card :=
    pow_le_card_goodSamples (K := N ^ 11) b RB W
      (fun W' hW' => three_mul_pow_le_four_mul_card_hitSet b hm (twentyfour_mul_le hN) W' hW')
      (eight_mul_two_pow_le (by omega)) hRB hT
  have hC := eight_mul_two_pow_mul_lt hN
  have hGpos : 0 < G.card := by
    rcases Nat.eq_zero_or_pos G.card with h | h
    · rw [h, mul_zero] at hB
      have : 0 < (N ^ 20) ^ N ^ 7 := by positivity
      omega
    · exact h
  have hlt : F0.card < G.card := by
    by_contra hge
    replace hge := le_of_not_gt hge
    have : 2 ^ N ^ 4 * G.card < 2 ^ N ^ 4 * G.card :=
      calc 2 ^ N ^ 4 * G.card ≤ 2 ^ N ^ 4 * F0.card := Nat.mul_le_mul_left _ hge
        _ ≤ RA.card * (N ^ 20) ^ N ^ 7 := hA
        _ ≤ (N ^ 20) ^ N * (8 * 2 ^ N ^ 2 * G.card) := Nat.mul_le_mul hRA hB
        _ = 8 * 2 ^ N ^ 2 * (N ^ 20) ^ N * G.card := by ring
        _ < 2 ^ N ^ 4 * G.card := Nat.mul_lt_mul_of_pos_right hC hGpos
    exact lt_irrefl _ this
  obtain ⟨j, hjG, hjF⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨j, fun r hr => ?_, (mem_filter.1 hjG).2⟩
  by_contra h
  exact hjF (mem_filter.2 ⟨mem_univ _, r, hr, fun t ht => h ⟨t, ht⟩⟩)

/-! ### Projections and right nodes -/

section Plumbing

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- The neighbours in `Graph_i(A_I)` of the right node `r` (for `J = I ∖ {i}`): the values at `i`
of the elements of `A` whose restriction to `J` is `r`. -/
def rightFiber (J : Finset ι) (i : ι) (A : Finset (ι → β)) (r : ι → Option β) : Finset β :=
  (A.filter fun x' => restrictTo J x' = r).image fun x' => x' i

theorem mem_rightFiber {J : Finset ι} {i : ι} {A : Finset (ι → β)} {r : ι → Option β} {a : β} :
    a ∈ rightFiber J i A r ↔ ∃ x' ∈ A, restrictTo J x' = r ∧ x' i = a := by
  simp [rightFiber, and_assoc]

/-- `fiberVals I i A x` is the neighbourhood of the right node `x|_{I∖{i}}`. -/
theorem fiberVals_eq_rightFiber (I : Finset ι) (i : ι) (A : Finset (ι → β)) (x : ι → β) :
    fiberVals I i A x = rightFiber (I.erase i) i A (restrictTo (I.erase i) x) :=
  rfl

/-- `|A_J| ≤ |β|^{|J|}`. -/
theorem card_proj_le [Fintype β] (J : Finset ι) (A : Finset (ι → β)) :
    (proj J A).card ≤ Fintype.card β ^ J.card := by
  let ext : (J → β) → ι → Option β := fun f k => if h : k ∈ J then some (f ⟨k, h⟩) else none
  have hsub : proj J A ⊆ univ.image ext := by
    intro p hp
    obtain ⟨x, -, rfl⟩ := mem_image.1 hp
    refine mem_image.2 ⟨fun k => x k, mem_univ _, ?_⟩
    funext k
    by_cases hk : k ∈ J <;> simp [ext, restrictTo, hk]
  calc (proj J A).card ≤ (univ.image ext).card := card_le_card hsub
    _ ≤ (univ : Finset (J → β)).card := card_image_le
    _ = Fintype.card β ^ J.card := by rw [card_univ, Fintype.card_fun, Fintype.card_coe]

/-- Two maps that identify the same pairs of points of `s` have images of the same size. -/
theorem card_image_eq_of_iff {α γ δ : Type*} [DecidableEq γ] [DecidableEq δ] (s : Finset α)
    (f : α → γ) (g : α → δ) (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) :
    (s.image f).card = (s.image g).card := by
  have h1 : s.image f = (s.image fun x => (f x, g x)).image Prod.fst := by
    rw [image_image]
    rfl
  have h2 : s.image g = (s.image fun x => (f x, g x)).image Prod.snd := by
    rw [image_image]
    rfl
  rw [h1, h2, card_image_of_injOn (f := Prod.fst), card_image_of_injOn (f := Prod.snd)]
  · rintro _ hp _ hq hpq
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hp)
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hq)
    simp only at hpq
    rw [(h x hx y hy).2 hpq, hpq]
  · rintro _ hp _ hq hpq
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 hp)
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hq)
    simp only at hpq
    rw [(h x hx y hy).1 hpq, hpq]

/-- **The edge bijection.** For `i ∈ I`, `|B_I| = ∑_{r ∈ B_{I∖{i}}} |W_r|`, where `W_r` is the
neighbourhood of `r` in `Graph_i(B_I)`: an element `y|_I` of `B_I` is determined by the right
node `y|_{I∖{i}}` and the value `y i`. -/
theorem card_proj_eq_sum {I : Finset ι} {i : ι} (hi : i ∈ I) (B : Finset (ι → β)) :
    (proj I B).card = ∑ r ∈ proj (I.erase i) B, (rightFiber (I.erase i) i B r).card := by
  let P : (ι → Option β) → ι → Option β := fun p k => if k ∈ I.erase i then p k else none
  have hP : ∀ y : ι → β, P (restrictTo I y) = restrictTo (I.erase i) y := by
    intro y
    funext k
    by_cases hk : k ∈ I.erase i
    · simp only [P, restrictTo, hk, mem_of_mem_erase hk, ↓reduceIte]
    · simp only [P, restrictTo, hk, ↓reduceIte]
  rw [card_eq_sum_card_fiberwise (f := P) (t := proj (I.erase i) B)]
  · refine sum_congr rfl fun r _ => ?_
    rw [proj, filter_image, rightFiber]
    have : (B.filter fun y => P (restrictTo I y) = r) =
        B.filter fun y => restrictTo (I.erase i) y = r :=
      filter_congr fun y _ => by rw [hP]
    rw [this]
    apply card_image_eq_of_iff
    intro x hx y hy
    have hxy := (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
    constructor
    · intro h
      have := congrFun h i
      simpa [restrictTo, hi] using this
    · intro h
      funext k
      by_cases hk : k = i
      · subst hk
        simp [restrictTo, h]
      · by_cases hkI : k ∈ I
        · have := congrFun hxy k
          simpa [restrictTo, hk, hkI] using this
        · simp [restrictTo, hkI]
  · intro p hp
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 hp)
    rw [mem_coe, hP]
    exact mem_image_of_mem _ hy

/-- **Property (0).** If `U` meets the neighbourhood of every right node, then
`A^{i,U}_J = A_J`. -/
theorem proj_filter_eq {J : Finset ι} {i : ι} {A : Finset (ι → β)} {U : Finset β}
    (h : ∀ r ∈ proj J A, ∃ a ∈ U, a ∈ rightFiber J i A r) :
    proj J (A.filter fun x => x i ∈ U) = proj J A := by
  refine subset_antisymm (image_subset_image (filter_subset _ _)) fun r hr => ?_
  obtain ⟨a, haU, ha⟩ := h r hr
  obtain ⟨x', hx'A, hx'r, rfl⟩ := mem_rightFiber.1 ha
  exact mem_image.2 ⟨x', mem_filter.2 ⟨hx'A, haU⟩, hx'r⟩

/-- **Property (1).** If `A' ⊆ A`, `A_I` is `τ`-thick and `A'_{I∖{i}} = A_{I∖{i}}`, then
`A'_{I∖{i}}` is `τ`-thick: for `j ∈ I ∖ {i}` and `x ∈ A'`,
`fiberVals I j A x ⊆ fiberVals (I ∖ {i}) j A' x`. -/
theorem isThick_erase_of_proj_eq {τ : ℝ} {I : Finset ι} {i : ι} {A A' : Finset (ι → β)}
    (hsub : A' ⊆ A) (hA : IsThick τ I A) (h0 : proj (I.erase i) A' = proj (I.erase i) A) :
    IsThick τ (I.erase i) A' := by
  intro j hj x hx
  refine le_trans (hA j (mem_of_mem_erase hj) x (hsub hx)) ?_
  refine Nat.cast_le.2 (card_le_card fun a ha => ?_)
  obtain ⟨x', hx'A, hx'r, rfl⟩ := mem_fiberVals.1 ha
  have hmem : restrictTo (I.erase i) x' ∈ proj (I.erase i) A' := h0 ▸ mem_image_of_mem _ hx'A
  obtain ⟨x'', hx''A', hx''⟩ := mem_image.1 hmem
  refine mem_fiberVals.2 ⟨x'', hx''A', ?_, ?_⟩
  · funext k
    by_cases hk : k ∈ (I.erase i).erase j
    · have hki : k ∈ I.erase i := mem_of_mem_erase hk
      have hkj : k ∈ I.erase j :=
        mem_erase.2 ⟨ne_of_mem_erase hk, mem_of_mem_erase hki⟩
      have e1 := congrFun hx'' k
      have e2 := congrFun hx'r k
      simp only [restrictTo, hki, hkj, hk, ↓reduceIte, Option.some.injEq] at e1 e2 ⊢
      rw [e1, e2]
    · simp [restrictTo, hk]
  · have := congrFun hx'' j
    simpa [restrictTo, hj] using this

/-- **Property (3), the right nodes.** `B^{i,V}_J` is the set of right nodes `r ∈ B_J` whose
neighbourhood meets `V`. -/
theorem proj_erase_filter_eq (J : Finset ι) (i : ι) (B : Finset (ι → β)) (V : Finset β) :
    proj J (B.filter fun y => y i ∈ V) =
      (proj J B).filter fun r => ∃ w ∈ rightFiber J i B r, w ∈ V := by
  ext r
  simp only [proj, mem_image, mem_filter, mem_rightFiber]
  constructor
  · rintro ⟨y, ⟨hy, hyV⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, y i, ⟨y, hy, rfl, rfl⟩, hyV⟩
  · rintro ⟨-, w, ⟨y, hy, rfl, rfl⟩, hwV⟩
    exact ⟨y, ⟨hy, hwV⟩, rfl⟩

end Plumbing

/-- **Lemma 7 (Projection Lemma), explicitly with `N₀ = 5`.** For `N ≥ 5`, `m = N^20`,
`|I| ≤ N`, an `N^17`-thick `A` and `B` with `(2^m)^{|I|} ≤ 2^{N²} |B_I|`: for every `i ∈ I` and
`b` there is a `b`-monochromatic rectangle `U × V` of the gadget with
`A^{i,U}_{I∖{i}} = A_{I∖{i}}`, `A^{i,U}_{I∖{i}}` thick, and
`|B_I| ≤ 2 · 2^m · |B^{i,V}_{I∖{i}}|`. The sets are
`U = image j` and `V = {w | ∀ a ∈ U, w a = b}` for a sample `j : Fin (N^7) → Fin m` given by
`exists_good_sample`. (Nonemptiness of `A` is not needed.) -/
theorem projectionLemma_of_five_le (N : ℕ) (hN : 5 ≤ N) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (I : Finset ι) (hI : I.card ≤ N) (A : Finset (ι → Fin (N ^ 20)))
    (B : Finset (ι → Fin (N ^ 20) → Bool)) (hthick : IsThick ((N : ℝ) ^ 17) I A)
    (hB : (2 ^ N ^ 20) ^ I.card ≤ 2 ^ N ^ 2 * (proj I B).card) (i : ι) (hi : i ∈ I)
    (b : Bool) :
    ∃ (U : Finset (Fin (N ^ 20))) (V : Finset (Fin (N ^ 20) → Bool)),
      (∀ a ∈ U, ∀ w ∈ V, w a = b) ∧
      proj (I.erase i) (A.filter fun x => x i ∈ U) = proj (I.erase i) A ∧
      IsThick ((N : ℝ) ^ 17) (I.erase i) (A.filter fun x => x i ∈ U) ∧
      (proj I B).card ≤ 2 * 2 ^ N ^ 20 * (proj (I.erase i) (B.filter fun y => y i ∈ V)).card := by
  have hJ : (I.erase i).card + 1 = I.card := card_erase_add_one hi
  have hL : ∀ r ∈ proj (I.erase i) A, N ^ 17 ≤ (rightFiber (I.erase i) i A r).card := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hr
    have := hthick i hi x hx
    rw [fiberVals_eq_rightFiber] at this
    exact_mod_cast this
  have hRA : (proj (I.erase i) A).card ≤ (N ^ 20) ^ N := by
    calc (proj (I.erase i) A).card ≤ Fintype.card (Fin (N ^ 20)) ^ (I.erase i).card :=
          card_proj_le _ _
      _ ≤ (N ^ 20) ^ N := by
          rw [Fintype.card_fin]
          exact Nat.pow_le_pow_right (by positivity) (by omega)
  have hRB : (proj (I.erase i) B).card ≤ (2 ^ N ^ 20) ^ (I.erase i).card := by
    have := card_proj_le (I.erase i) B
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this
  have hT : (2 ^ N ^ 20) ^ ((I.erase i).card + 1) ≤
      2 ^ N ^ 2 * ∑ r ∈ proj (I.erase i) B, (rightFiber (I.erase i) i B r).card := by
    rw [hJ, ← card_proj_eq_sum hi B]
    exact hB
  obtain ⟨j, hj0, hj3⟩ := exists_good_sample hN b (proj (I.erase i) A)
    (rightFiber (I.erase i) i A) hL hRA (proj (I.erase i) B) (rightFiber (I.erase i) i B)
    (I.erase i).card hRB hT
  set U : Finset (Fin (N ^ 20)) := univ.image j with hU
  set V : Finset (Fin (N ^ 20) → Bool) := univ.filter fun w => ∀ a ∈ U, w a = b with hV
  have h0 : proj (I.erase i) (A.filter fun x => x i ∈ U) = proj (I.erase i) A := by
    apply proj_filter_eq
    intro r hr
    obtain ⟨t, ht⟩ := hj0 r hr
    exact ⟨j t, mem_image_of_mem _ (mem_univ _), ht⟩
  refine ⟨U, V, fun a ha w hw => (mem_filter.1 hw).2 a ha, h0,
    isThick_erase_of_proj_eq (filter_subset _ _) hthick h0, ?_⟩
  rw [card_proj_eq_sum hi B, proj_erase_filter_eq]
  have hVj : ∀ w : Fin (N ^ 20) → Bool, w ∈ V ↔ ∀ t, w (j t) = b := by
    intro w
    simp [hV, hU]
  have : ((proj (I.erase i) B).filter fun r => ∃ w ∈ rightFiber (I.erase i) i B r, w ∈ V) =
      hitNodes b (proj (I.erase i) B) (rightFiber (I.erase i) i B) j := by
    simp only [hitNodes, hVj]
  rw [this]
  exact hj3

end CommunicationComplexity.Partition.Proj

namespace CommunicationComplexity.Partition

/-- **Lemma 7 (Projection Lemma)**, in the cardinality form of `ProjectionLemma`, with
`N₀ = 5` (`Proj.projectionLemma_of_five_le`). -/
theorem projectionLemma : ProjectionLemma :=
  ⟨5, fun N hN _ _ _ I hI A B _ hthick hB i hi b =>
    Proj.projectionLemma_of_five_le N hN I hI A B hthick hB i hi b⟩

end CommunicationComplexity.Partition
