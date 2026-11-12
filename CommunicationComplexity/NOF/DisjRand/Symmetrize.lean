import CommunicationComplexity.NOF.DisjRand.SymCount
import CommunicationComplexity.NOF.Randomized

/-!
# The symmetrization of [RY15] (Lemmas 8–9)

Stage 3 of `NOF_DISJ_RAND_PLAN.md` (§2.3.1–3). Source: [RY15] A. Rao and A. Yehudayoff,
*Simplified lower bounds on the multiparty communication complexity of disjointness*, CCC 2015
(ECCC TR14-060 rev. 1), §2.2: the function `f` of (4), the protocol `τ_{π,j}` of Figure 3,
Lemma 8 and Lemma 9. The distribution `γ` (Figure 2) is [She13]'s `π_{k,t}` (§4.3).

## Definitions

* `numDisj x`: the number of disjoint blocks of an input `x` of the block game.
* `acceptProb μ π x`: the probability that the public-coin protocol `(μ, π)` outputs `true`.
* `acceptGiven k t m μ π s`: [RY15] (4), `f(s) = Pr_{γ^m}[π = 1 | Σᵢ Disjoint(Fᵢ) = s]`, as a
  ratio of finite sums. The denominator is `C(m, s) / 2^m > 0` for `k ≥ 1` and `s ≤ m`
  (`Sym.sum_numDisj_eq`).

## Main results

* `acceptGiven_mem_Icc`: `f(s)` is an average of acceptance probabilities on inputs with `s`
  disjoint blocks.
* `parityCorr_acceptGiven_pow_four_le` ([RY15] Lemma 9): if every cylinder intersection of the
  block game on `j` blocks has `γ^j`-correlation at most `(B^j)^{1/4}` with `∏ disjSign`, then
  `parityCorr m j f ^ 4 ≤ 2^{4c} B^j` for a public-coin protocol of cost `c` on `m = 2^{μ'}` blocks.

## Route

1. **`γ` given its bit** (`SymCount.lean`): each class of `γ` has mass `1/2` and `γ` is uniform on
   it; the disjointness bit is a fair coin (`Sym.sum_gamma_isDisj`); permuting the columns of a
   block of a class uniformly gives `γ` conditioned on the bit (`Sym.sum_colPerm_class`).
2. **Conditioning `γ^m`** (`Sym.sum_dvec_eq`, `Sym.sum_numDisj_eq`, `Sym.sum_gamma_mul_dvec`):
   under `γ^m` the disjointness vector is uniform on `{0,1}^m`, so
   `Σ_{numDisj x = s} γ^m(x) = C(m,s)/2^m`.
3. **The law of the scrambled input** (`Sym.sum_scramble_eq`): for a list `G` of `m` blocks, each in
   a class, and a uniform seed `ω = (η, ρ)` (a permutation `η` of the blocks and a permutation `ρ i`
   of the columns of each block), `scramble G ω` (block `i` is `G (η i)` with columns permuted by
   `ρ i`) has the law of `γ^m` conditioned on `numDisj = #{i | G i disjoint}`.
4. **Lemma 8** (`Sym.sum_seed_acceptProb`): hence the seed average of `acceptProb` on
   `scramble G ω` is `acceptGiven` at that number.
5. **The protocol `τ`** (`Sym.liftProtocol`): from `j` blocks `F`, the list `G` holds each `Fₐ`
   `m / J` times (`J = pow2Ceil j`) and the filler `E` (a fixed block of the non-disjoint class)
   elsewhere; then `scramble`. Row `p` of the result depends only on row `p` of `F`, so running a
   protocol on it is a protocol on `j` blocks of the same depth (`NOFProtocol.comap`).
6. **Lemma 9**: `parityCorr m j f = Σ_F γ^j(F) f((m/J) numDisj F) ∏ᵢ disjSign(Fᵢ)` by 2; by 4 this
   is the seed average of `Σ_F γ^j(F) ∏ disjSign(Fᵢ) 1[τ(F) = true]`; writing
   `1[true] = (1 + sgn)/2`, `abs_sum_mul_sgn_run_le` and `hdisc` at `C = univ` bound each term by
   `2^c (B^j)^{1/4}`.

**Departure from Figure 3.** The `J − j` extra blocks are one fixed block `E` of the class
`b = true` instead of fresh samples of `γ | not disjoint`: each copy is re-randomized by its own
`ρ i`, so the law of the result is the same, and the seed is just `(η, ρ)`.
-/

namespace CommunicationComplexity.NOF.DisjRand

open Finset

variable {k m ℓ : ℕ}

/-- The number of disjoint blocks of an input of the block game: blocks `i` with no all-ones
column, i.e. [RY15]'s `Σᵢ Disjoint(Fᵢ)`. -/
def numDisj (x : Fin k → Fin m × Fin ℓ → Bool) : ℕ :=
  (univ.filter fun i => ¬ ∃ u, ∀ p, block x i p u = true).card

theorem numDisj_def (x : Fin k → Fin m × Fin ℓ → Bool) :
    numDisj x = (univ.filter fun i => ¬ ∃ u, ∀ p, block x i p u = true).card :=
  rfl

/-- The acceptance probability of the public-coin protocol `(μ, π)` on `x`: the `μ`-probability
of a seed `r` with `(π r).run x = true`. -/
noncomputable def acceptProb {N : ℕ} (μ : FinDist (Fin N))
    (π : Fin N → NOFProtocol (fun _ : Fin k => Fin m × Fin ℓ → Bool) Bool)
    (x : Fin k → Fin m × Fin ℓ → Bool) : ℝ :=
  ∑ r, μ.prob r * if (π r).run x then 1 else 0

theorem acceptProb_def {N : ℕ} (μ : FinDist (Fin N))
    (π : Fin N → NOFProtocol (fun _ : Fin k => Fin m × Fin ℓ → Bool) Bool)
    (x : Fin k → Fin m × Fin ℓ → Bool) :
    acceptProb μ π x = ∑ r, μ.prob r * if (π r).run x then 1 else 0 :=
  rfl

/-- [RY15] (4): `f(s)`, the probability that `(μ, π)` outputs `true` on `γ^m` conditioned on
exactly `s` disjoint blocks. The denominator `Σ_{numDisj x = s} γ^m(x)` is `C(m, s) / 2^m`, positive
for `k ≥ 1` and `s ≤ m` (`Sym.sum_numDisj_eq`). -/
noncomputable def acceptGiven (k t m : ℕ) {N : ℕ} (μ : FinDist (Fin N))
    (π : Fin N → NOFProtocol (fun _ : Fin k => Fin m × Fin (gammaLen k t) → Bool) Bool)
    (s : ℕ) : ℝ :=
  (∑ x : Fin k → Fin m × Fin (gammaLen k t) → Bool,
      if numDisj x = s then (∏ i, gamma k t (block x i)) * acceptProb μ π x else 0) /
    ∑ x : Fin k → Fin m × Fin (gammaLen k t) → Bool,
      if numDisj x = s then ∏ i, gamma k t (block x i) else 0

theorem acceptGiven_def (k t m : ℕ) {N : ℕ} (μ : FinDist (Fin N))
    (π : Fin N → NOFProtocol (fun _ : Fin k => Fin m × Fin (gammaLen k t) → Bool) Bool)
    (s : ℕ) :
    acceptGiven k t m μ π s =
      (∑ x : Fin k → Fin m × Fin (gammaLen k t) → Bool,
          if numDisj x = s then (∏ i, gamma k t (block x i)) * acceptProb μ π x else 0) /
        ∑ x : Fin k → Fin m × Fin (gammaLen k t) → Bool,
          if numDisj x = s then ∏ i, gamma k t (block x i) else 0 :=
  rfl

namespace Sym

/-! ### Conditioning `γ^m` on the number of disjoint blocks -/

/-- The disjointness vector of an input of the block game. -/
def dvec (x : Fin k → Fin m × Fin ℓ → Bool) : Fin m → Bool :=
  fun i => isDisj (block x i)

theorem dvec_def (x : Fin k → Fin m × Fin ℓ → Bool) : dvec x = fun i => isDisj (block x i) :=
  rfl

theorem numDisj_eq_card_dvec (x : Fin k → Fin m × Fin ℓ → Bool) :
    numDisj x = (univ.filter fun i => dvec x i = true).card := by
  simp only [numDisj, dvec, isDisj, decide_eq_true_eq]

/-- An input of the block game as its tuple of blocks. -/
def blockEquiv : (Fin k → Fin m × Fin ℓ → Bool) ≃ (Fin m → Fin k → Fin ℓ → Bool) where
  toFun x i := block x i
  invFun y p iu := y iu.1 p iu.2
  left_inv _ := rfl
  right_inv _ := rfl

variable {t : ℕ}

/-- Under `γ^m` the disjointness vector is uniform: for `k ≥ 1`, every `c : Fin m → Bool` has
probability `2^{−m}`. -/
theorem sum_dvec_eq (hk : 1 ≤ k) (c : Fin m → Bool) :
    ∑ x : Fin k → Fin m × Fin (gammaLen k t) → Bool,
      (if dvec x = c then ∏ i, gamma k t (block x i) else 0) = (1 / 2) ^ m := by
  have h1 : ∀ x : Fin k → Fin m × Fin (gammaLen k t) → Bool,
      (if dvec x = c then ∏ i, gamma k t (block x i) else 0) =
        ∏ i, (if isDisj (blockEquiv x i) = c i then gamma k t (blockEquiv x i) else 0) := by
    intro x
    by_cases h : dvec x = c
    · rw [ite_eq_left h]
      exact Finset.prod_congr rfl fun i _ => (ite_eq_left (congrFun h i)).symm
    · obtain ⟨i, hi⟩ : ∃ i, dvec x i ≠ c i := by
        by_contra hc
        push Not at hc
        exact h (funext hc)
      rw [ite_eq_right h]
      exact (Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  rw [Finset.sum_congr rfl fun x _ => h1 x,
    Equiv.sum_comp blockEquiv
      (fun y => ∏ i, if isDisj (y i) = c i then gamma k t (y i) else 0),
    ← Fintype.prod_sum (fun i z => if isDisj z = c i then gamma k t z else 0)]
  simp only [sum_gamma_isDisj hk, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Conditioning on the number of disjoint blocks** ([RY15] §2.2): for `k ≥ 1`,
`Σ_{numDisj x = s} γ^m(x) = C(m, s) / 2^m`. -/
theorem sum_numDisj_eq (hk : 1 ≤ k) (s : ℕ) :
    ∑ x : Fin k → Fin m × Fin (gammaLen k t) → Bool,
      (if numDisj x = s then ∏ i, gamma k t (block x i) else 0) = (m.choose s : ℝ) / 2 ^ m := by
  rw [← Finset.sum_fiberwise univ dvec]
  have h : ∀ c : Fin m → Bool,
      ∑ x ∈ univ.filter (fun x : Fin k → Fin m × Fin (gammaLen k t) → Bool => dvec x = c),
        (if numDisj x = s then ∏ i, gamma k t (block x i) else 0) =
          if (univ.filter fun i => c i = true).card = s then (1 / 2) ^ m else 0 := by
    intro c
    rw [Finset.sum_filter]
    split_ifs with hc
    · rw [← sum_dvec_eq hk c]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : dvec x = c
      · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left (by rw [numDisj_eq_card_dvec, hx, hc])]
      · rw [ite_eq_right hx, ite_eq_right hx]
    · refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : dvec x = c
      · rw [ite_eq_left hx, ite_eq_right (by rw [numDisj_eq_card_dvec, hx]; exact hc)]
      · rw [ite_eq_right hx]
  rw [Finset.sum_congr rfl fun c _ => h c, ← Finset.sum_filter, Finset.sum_const,
    card_boolVec_eq_choose, nsmul_eq_mul, one_div, inv_pow, div_eq_mul_inv]

/-- Expectations of functions of the disjointness vector under `γ^m`: for `k ≥ 1`,
`Σ_x γ^m(x) Φ(dvec x) = 2^{−m} Σ_c Φ(c)`. -/
theorem sum_gamma_mul_dvec (hk : 1 ≤ k) (Φ : (Fin m → Bool) → ℝ) :
    ∑ x : Fin k → Fin m × Fin (gammaLen k t) → Bool,
      (∏ i, gamma k t (block x i)) * Φ (dvec x) = (∑ c, Φ c) / 2 ^ m := by
  rw [← Finset.sum_fiberwise univ dvec]
  have h : ∀ c : Fin m → Bool,
      ∑ x ∈ univ.filter (fun x : Fin k → Fin m × Fin (gammaLen k t) → Bool => dvec x = c),
        (∏ i, gamma k t (block x i)) * Φ (dvec x) = Φ c / 2 ^ m := by
    intro c
    rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], ← Finset.sum_mul,
      Finset.sum_filter, sum_dvec_eq hk c, one_div, inv_pow, div_eq_mul_inv, mul_comm]
  rw [Finset.sum_congr rfl fun c _ => h c, Finset.sum_div]

/-- `∏ᵢ disjSign(blockᵢ) = (−1)^{numDisj}`. -/
theorem prod_disjSign (x : Fin k → Fin m × Fin ℓ → Bool) :
    ∏ i, disjSign (block x i) = (-1 : ℝ) ^ numDisj x := by
  simp only [disjSign, numDisj]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]

/-! ### The law of the scrambled input -/

/-- The seeds of the symmetrization: a permutation `η` of the `m` blocks and a permutation of the
columns of each block. -/
abbrev Seed (m ℓ : ℕ) := Equiv.Perm (Fin m) × (Fin m → Equiv.Perm (Fin ℓ))

theorem card_seed (m ℓ : ℕ) : Fintype.card (Seed m ℓ) = m.factorial * ℓ.factorial ^ m := by
  simp [Seed, Fintype.card_prod, Fintype.card_perm, Fintype.card_pi]

/-- Block `i` of `scramble G ω` is block `ω.1 i` of `G` with its columns permuted by `ω.2 i`. -/
def scramble (G : Fin m → Fin k → Fin ℓ → Bool) (ω : Seed m ℓ) : Fin k → Fin m × Fin ℓ → Bool :=
  fun p iu => G (ω.1 iu.1) p (ω.2 iu.1 iu.2)

theorem scramble_def (G : Fin m → Fin k → Fin ℓ → Bool) (ω : Seed m ℓ) :
    scramble G ω = fun p iu => G (ω.1 iu.1) p (ω.2 iu.1 iu.2) :=
  rfl

theorem block_scramble (G : Fin m → Fin k → Fin ℓ → Bool) (ω : Seed m ℓ) (i : Fin m) :
    block (scramble G ω) i = colPerm (G (ω.1 i)) (ω.2 i) :=
  rfl

theorem scramble_eq_iff (G : Fin m → Fin k → Fin ℓ → Bool) (ω : Seed m ℓ)
    (y : Fin k → Fin m × Fin ℓ → Bool) :
    scramble G ω = y ↔ ∀ i, colPerm (G (ω.1 i)) (ω.2 i) = block y i := by
  constructor
  · rintro rfl i
    rfl
  · intro h
    funext p iu
    exact congrFun (congrFun (h iu.1) p) iu.2

/-- Two Boolean vectors have the same fiber sizes iff they have the same number of `true`s. -/
theorem fib_eq_fib_iff (c d : Fin m → Bool) :
    fib c = fib d ↔
      (univ.filter fun i => c i = true).card = (univ.filter fun i => d i = true).card := by
  constructor
  · intro h
    exact congrFun h true
  · intro h
    funext b
    cases b
    · have hc := Finset.card_filter_add_card_filter_not (s := univ) (fun i => c i = true)
      have hd := Finset.card_filter_add_card_filter_not (s := univ) (fun i => d i = true)
      simp only [Bool.not_eq_true] at hc hd
      simp only [fib]
      omega
    · exact h

/-- **The law of the scrambled input** ([RY15] §2.2). Let `G` be a list of `m` blocks, each in
a class of `γ`, with `s` disjoint blocks. Then for a uniform seed `ω`, `scramble G ω` has the law
of `γ^m` conditioned on `numDisj = s`:
`#{ω | scramble G ω = y} · C(m, s) = m! ℓ!^m 2^m · 1[numDisj y = s] γ^m(y)`, where
`|Seed| = m! ℓ!^m` and `Σ_{numDisj = s} γ^m = C(m, s) / 2^m` (`sum_numDisj_eq`). -/
theorem sum_scramble_eq (hk : 1 ≤ k) {G : Fin m → Fin k → Fin (gammaLen k t) → Bool}
    (hG : ∀ i, ∃ b, hist (G i) = gammaHist k t b) {s : ℕ}
    (hs : (univ.filter fun i => isDisj (G i) = true).card = s)
    (y : Fin k → Fin m × Fin (gammaLen k t) → Bool) :
    (∑ ω : Seed m (gammaLen k t), if scramble G ω = y then (1 : ℝ) else 0) * m.choose s =
      m.factorial * (gammaLen k t).factorial ^ m * 2 ^ m *
        (if numDisj y = s then ∏ i, gamma k t (block y i) else 0) := by
  set d : Fin m → Bool := fun i => isDisj (G i) with hd
  -- the sum over the column permutations, for a fixed permutation `η` of the blocks
  have hρ : ∀ η : Equiv.Perm (Fin m),
      (∑ ρ : Fin m → Equiv.Perm (Fin (gammaLen k t)),
          if scramble G (η, ρ) = y then (1 : ℝ) else 0) =
        (gammaLen k t).factorial ^ m * 2 ^ m * (∏ i, gamma k t (block y i)) *
          if d ∘ η = dvec y then 1 else 0 := by
    intro η
    have e1 : ∀ ρ : Fin m → Equiv.Perm (Fin (gammaLen k t)),
        (if scramble G (η, ρ) = y then (1 : ℝ) else 0) =
          ∏ i, (if colPerm (G (η i)) (ρ i) = block y i then (1 : ℝ) else 0) := by
      intro ρ
      rw [Fintype.prod_boole]
      by_cases h : scramble G (η, ρ) = y
      · rw [ite_eq_left h, ite_eq_left ((scramble_eq_iff G (η, ρ) y).mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt (scramble_eq_iff G (η, ρ) y).mpr h)]
    rw [Finset.sum_congr rfl fun ρ _ => e1 ρ,
      ← Fintype.prod_sum (fun i σ => if colPerm (G (η i)) σ = block y i then (1 : ℝ) else 0),
      Finset.prod_congr rfl fun i _ => (by
        obtain ⟨b, hb⟩ := hG (η i)
        exact sum_colPerm_class hk hb (block y i)),
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_const, Fintype.prod_boole, Finset.card_univ,
      Fintype.card_fin]
    have hiff : (∀ i, isDisj (block y i) = isDisj (G (η i))) ↔ d ∘ η = dvec y := by
      rw [funext_iff]
      exact forall_congr' fun i => eq_comm
    by_cases h : d ∘ η = dvec y
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
      ring
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h)]
      ring
  have hclass : (univ.filter fun c : Fin m → Bool => fib c = fib d).card = m.choose s := by
    rw [← card_boolVec_eq_choose m s]
    congr 1
    ext c
    simp only [mem_filter, mem_univ, true_and, fib_eq_fib_iff, hd, hs]
  have hiff : fib (dvec y) = fib d ↔ numDisj y = s := by
    rw [fib_eq_fib_iff, hs, numDisj_eq_card_dvec]
  have hsm : s ≤ m := hs ▸ (Finset.card_filter_le _ _).trans (by simp)
  have hC : (0 : ℝ) < m.choose s := by exact_mod_cast Nat.choose_pos hsm
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun η _ => hρ η, ← Finset.mul_sum,
    sum_perm_comp_eq d (dvec y), hclass, Fintype.card_fin]
  by_cases hy : numDisj y = s
  · rw [ite_eq_left (hiff.mpr hy), ite_eq_left hy]
    field_simp
  · rw [ite_eq_right (mt hiff.mp hy), ite_eq_right hy]
    simp

/-- A sum over seeds of a function of `F ω`, as a sum over the values weighted by the number of
seeds. -/
theorem sum_comp_eq_sum_mul {S X : Type*} [Fintype S] [Fintype X] [DecidableEq X] (F : S → X)
    (g : X → ℝ) : ∑ ω, g (F ω) = ∑ x, g x * ∑ ω, if F ω = x then (1 : ℝ) else 0 := by
  rw [← Finset.sum_fiberwise univ F (fun ω => g (F ω))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.mp hω).2], Finset.sum_const,
    Finset.sum_boole, nsmul_eq_mul, mul_comm]

/-- **[RY15] Lemma 8, for a scrambled list.** If `G` is a list of `m` blocks, each in a class of
`γ`, with `s` disjoint blocks, then the seed average of the acceptance probability on
`scramble G ω` is `f(s) = acceptGiven k t m μ π s`. -/
theorem sum_seed_acceptProb (hk : 1 ≤ k) {G : Fin m → Fin k → Fin (gammaLen k t) → Bool}
    (hG : ∀ i, ∃ b, hist (G i) = gammaHist k t b) {s : ℕ}
    (hs : (univ.filter fun i => isDisj (G i) = true).card = s) {N : ℕ} (μ : FinDist (Fin N))
    (π : Fin N → NOFProtocol (fun _ : Fin k => Fin m × Fin (gammaLen k t) → Bool) Bool) :
    (∑ ω : Seed m (gammaLen k t), acceptProb μ π (scramble G ω)) /
        (m.factorial * (gammaLen k t).factorial ^ m) = acceptGiven k t m μ π s := by
  have hsm : s ≤ m := hs ▸ (Finset.card_filter_le _ _).trans (by simp)
  have hC : (0 : ℝ) < m.choose s := by exact_mod_cast Nat.choose_pos hsm
  have hW : (0 : ℝ) < m.factorial * (gammaLen k t).factorial ^ m := by positivity
  have hP : ∀ x : Fin k → Fin m × Fin (gammaLen k t) → Bool,
      acceptProb μ π x * (∑ ω : Seed m (gammaLen k t), if scramble G ω = x then (1 : ℝ) else 0) =
        (m.factorial * (gammaLen k t).factorial ^ m) * (2 ^ m / m.choose s) *
          (if numDisj x = s then (∏ i, gamma k t (block x i)) * acceptProb μ π x else 0) := by
    intro x
    have h := sum_scramble_eq hk hG hs x
    rw [← eq_div_iff hC.ne'] at h
    rw [h]
    split_ifs
    · field_simp
    · simp
  rw [acceptGiven, sum_numDisj_eq hk s, sum_comp_eq_sum_mul (scramble G) (acceptProb μ π),
    Finset.sum_congr rfl fun x _ => hP x, ← Finset.mul_sum]
  field_simp

/-! ### The protocol `τ` of [RY15] Figure 3 -/

variable {j : ℕ}

/-- The list of `m` blocks built from `j` blocks `F`: `Fₐ` where `φ i = some a`, and the filler
`E` where `φ i = none`. -/
def liftList (φ : Fin m → Option (Fin j)) (E : Fin k → Fin ℓ → Bool)
    (F : Fin k → Fin j × Fin ℓ → Bool) : Fin m → Fin k → Fin ℓ → Bool :=
  fun i => (φ i).elim E (block F)

theorem liftList_def (φ : Fin m → Option (Fin j)) (E : Fin k → Fin ℓ → Bool)
    (F : Fin k → Fin j × Fin ℓ → Bool) : liftList φ E F = fun i => (φ i).elim E (block F) :=
  rfl

/-- The input on `m` blocks that `τ` feeds to `π` on the seed `ω`. -/
def liftInput (φ : Fin m → Option (Fin j)) (E : Fin k → Fin ℓ → Bool) (ω : Seed m ℓ)
    (F : Fin k → Fin j × Fin ℓ → Bool) : Fin k → Fin m × Fin ℓ → Bool :=
  scramble (liftList φ E F) ω

theorem liftInput_def (φ : Fin m → Option (Fin j)) (E : Fin k → Fin ℓ → Bool) (ω : Seed m ℓ)
    (F : Fin k → Fin j × Fin ℓ → Bool) : liftInput φ E ω F = scramble (liftList φ E F) ω :=
  rfl

/-- Row `p` of the lifted input depends only on row `p` of `F`: player `p`'s part of the new
input is computed from player `p`'s part of the old one. -/
theorem liftInput_apply_eq (φ : Fin m → Option (Fin j)) (E : Fin k → Fin ℓ → Bool)
    (ω : Seed m ℓ) {F F' : Fin k → Fin j × Fin ℓ → Bool} {p : Fin k} (h : F p = F' p) :
    liftInput φ E ω F p = liftInput φ E ω F' p := by
  funext iu
  simp only [liftInput, scramble, liftList]
  cases φ (ω.1 iu.1) with
  | none => rfl
  | some a => simp [block, h]

/-- **The protocol `τ`** of [RY15] Figure 3 on the seed `ω`: run `π` on the lifted input. No
communication is added (`NOFProtocol.comap` along the row-local map `liftInput`). -/
def liftProtocol (φ : Fin m → Option (Fin j)) (E : Fin k → Fin ℓ → Bool) (ω : Seed m ℓ)
    (π : NOFProtocol (fun _ : Fin k => Fin m × Fin ℓ → Bool) Bool) :
    NOFProtocol (fun _ : Fin k => Fin j × Fin ℓ → Bool) Bool :=
  π.comap id (liftInput φ E ω) fun _ _ _ h p hp => liftInput_apply_eq φ E ω (h p hp)

@[simp] theorem run_liftProtocol (φ : Fin m → Option (Fin j)) (E : Fin k → Fin ℓ → Bool)
    (ω : Seed m ℓ) (π : NOFProtocol (fun _ : Fin k => Fin m × Fin ℓ → Bool) Bool)
    (F : Fin k → Fin j × Fin ℓ → Bool) :
    (liftProtocol φ E ω π).run F = π.run (liftInput φ E ω F) :=
  NOFProtocol.run_comap _ _ _ π F

@[simp] theorem depth_liftProtocol (φ : Fin m → Option (Fin j)) (E : Fin k → Fin ℓ → Bool)
    (ω : Seed m ℓ) (π : NOFProtocol (fun _ : Fin k => Fin m × Fin ℓ → Bool) Bool) :
    (liftProtocol φ E ω π).depth = π.depth :=
  NOFProtocol.depth_comap _ _ _ π

/-- If every `Fₐ` appears `r` times in the lifted list and the filler is not disjoint, the lifted
list has `r · numDisj F` disjoint blocks. -/
theorem card_isDisj_liftList {φ : Fin m → Option (Fin j)} {r : ℕ}
    (hφ : ∀ a, (univ.filter fun i => φ i = some a).card = r) {E : Fin k → Fin ℓ → Bool}
    (hE : isDisj E = false) (F : Fin k → Fin j × Fin ℓ → Bool) :
    (univ.filter fun i => isDisj (liftList φ E F i) = true).card = r * numDisj F := by
  have h0 : ∀ o : Option (Fin j), (if isDisj (o.elim E (block F)) = true then 1 else 0) =
      ∑ a, if o = some a then (if isDisj (block F a) = true then 1 else 0) else 0 := by
    intro o
    cases o with
    | none => simp [hE]
    | some a₀ =>
      simp only [Option.some.injEq, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
      rfl
  have h1 : ∀ i, (if isDisj (liftList φ E F i) = true then 1 else 0) =
      ∑ a, if φ i = some a then (if isDisj (block F a) = true then 1 else 0) else 0 :=
    fun i => h0 (φ i)
  rw [Finset.card_filter, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm,
    numDisj_eq_card_dvec, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, hφ a, smul_eq_mul]
  rfl

theorem liftList_class {φ : Fin m → Option (Fin j)} {E : Fin k → Fin (gammaLen k t) → Bool}
    (hE : hist E = gammaHist k t true) {F : Fin k → Fin j × Fin (gammaLen k t) → Bool}
    (hF : ∀ a, ∃ b, hist (block F a) = gammaHist k t b) (i : Fin m) :
    ∃ b, hist (liftList φ E F i) = gammaHist k t b := by
  simp only [liftList]
  cases φ i with
  | none => exact ⟨true, hE⟩
  | some a => exact hF a

/-- **[RY15] Lemma 8.** Let `φ` repeat every one of the `j` blocks `r` times, with a filler `E` of
the non-disjoint class elsewhere. For every input `F` on `j` blocks whose blocks lie in the
classes of `γ` (e.g. `γ^j(F) ≠ 0`), the seed average of the acceptance probability of `τ` on `F`
is `f(r · Σᵢ Disjoint(Fᵢ))`. -/
theorem sum_seed_acceptProb_lift (hk : 1 ≤ k) {φ : Fin m → Option (Fin j)} {r : ℕ}
    (hφ : ∀ a, (univ.filter fun i => φ i = some a).card = r)
    {E : Fin k → Fin (gammaLen k t) → Bool} (hE : hist E = gammaHist k t true)
    {F : Fin k → Fin j × Fin (gammaLen k t) → Bool}
    (hF : ∀ a, ∃ b, hist (block F a) = gammaHist k t b) {N : ℕ} (μ : FinDist (Fin N))
    (π : Fin N → NOFProtocol (fun _ : Fin k => Fin m × Fin (gammaLen k t) → Bool) Bool) :
    (∑ ω : Seed m (gammaLen k t), acceptProb μ π (liftInput φ E ω F)) /
        (m.factorial * (gammaLen k t).factorial ^ m) = acceptGiven k t m μ π (r * numDisj F) :=
  sum_seed_acceptProb hk (liftList_class hE hF)
    (card_isDisj_liftList hφ (by rw [isDisj_of_hist hE, Bool.not_true]) F) μ π

/-- The repetition pattern of Figure 3: if `j ≤ J` and `J r = m`, some `φ : Fin m → Option (Fin j)`
hits every `a` exactly `r` times. -/
theorem exists_rep {J r : ℕ} (hjJ : j ≤ J) (hm : J * r = m) :
    ∃ φ : Fin m → Option (Fin j), ∀ a, (univ.filter fun i => φ i = some a).card = r := by
  let e : Fin m ≃ Fin J × Fin r := (finCongr hm.symm).trans finProdFinEquiv.symm
  refine ⟨fun i => if h : ((e i).1 : ℕ) < j then some ⟨(e i).1, h⟩ else none, fun a => ?_⟩
  have h1 : ∀ i, ((if h : ((e i).1 : ℕ) < j then some ⟨(e i).1, h⟩ else none) = some a) ↔
      (e i).1 = Fin.castLE hjJ a := by
    intro i
    split_ifs with h
    · simp [Fin.ext_iff]
    · simp only [false_iff]
      intro h'
      apply h
      rw [h']
      simp
  rw [Finset.filter_congr fun i _ => h1 i,
    Finset.card_equiv e (t := univ.filter fun q : Fin J × Fin r => q.1 = Fin.castLE hjJ a)
      (fun i => by simp), Finset.card_filter, Fintype.sum_prod_type]
  show ∑ x : Fin J, ∑ _y : Fin r, (if x = Fin.castLE hjJ a then 1 else 0) = r
  simp

/-! ### [RY15] Lemma 9 -/

/-- From `X⁴ ≤ B'` to `|X| ≤ B'^{1/4}`, written with square roots. -/
theorem abs_le_sqrt_sqrt_of_pow_four_le {X B' : ℝ} (h : X ^ 4 ≤ B') :
    |X| ≤ Real.sqrt (Real.sqrt B') := by
  have hB' : 0 ≤ B' := (by positivity : (0 : ℝ) ≤ X ^ 4).trans h
  have h4 : Real.sqrt (Real.sqrt B') ^ 4 = B' := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hB']
  rw [← pow_le_pow_iff_left₀ (abs_nonneg X) (Real.sqrt_nonneg _) (by norm_num : (4 : ℕ) ≠ 0),
    h4, Even.pow_abs (by decide)]
  exact h

/-- A protocol of depth at most `c` against a weight `ψ` whose mass on every cylinder
intersection is at most `β`: `|Σₓ ψ(x) 1[π x = true]| ≤ 2^c β`. Write `1[true] = (1 + sgn)/2`;
the constant part is the mass of `univ`, the other part is `abs_sum_mul_sgn_run_le`. -/
theorem abs_sum_mul_accept_le {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] (τ : NOFProtocol X Bool) {ψ : (∀ i, X i) → ℝ} {β : ℝ}
    (hβ : ∀ C : Set (∀ i, X i), IsCylIntersection C → |cylMass ψ C| ≤ β) {c : ℕ}
    (hc : τ.depth ≤ c) : |∑ x, ψ x * if τ.run x then 1 else 0| ≤ 2 ^ c * β := by
  have hβ0 := nonneg_of_cylMass_le hβ
  have h1 : |∑ x, ψ x| ≤ β := by
    simpa [cylMass] using hβ Set.univ isCylIntersection_univ
  have h2 := abs_sum_mul_sgn_run_le τ hβ
  have hpow : (2 : ℝ) ^ τ.depth ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) hc
  have h1c : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
  have hsplit : ∑ x, ψ x * (if τ.run x then 1 else 0) =
      (∑ x, ψ x + ∑ x, ψ x * sgn (τ.run x)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases τ.run x <;> simp [sgn]
  rw [hsplit, abs_div, abs_two]
  calc |∑ x, ψ x + ∑ x, ψ x * sgn (τ.run x)| / 2 ≤ (β + 2 ^ τ.depth * β) / 2 := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ (2 ^ c * β + 2 ^ c * β) / 2 := by
        gcongr
        nlinarith
    _ = 2 ^ c * β := by ring

end Sym

/-- `f(s)` is an average of acceptance probabilities on inputs with `s` disjoint blocks: if they
all lie in `[a, b]`, so does `acceptGiven k t m μ π s` (for `k ≥ 1` and `s ≤ m`, where the
conditioning event has probability `C(m, s) / 2^m > 0`). -/
theorem acceptGiven_mem_Icc {k t m N : ℕ} (hk : 1 ≤ k) (μ : FinDist (Fin N))
    (π : Fin N → NOFProtocol (fun _ : Fin k => Fin m × Fin (gammaLen k t) → Bool) Bool)
    {s : ℕ} (hs : s ≤ m) {a b : ℝ}
    (h : ∀ x, numDisj x = s → a ≤ acceptProb μ π x ∧ acceptProb μ π x ≤ b) :
    a ≤ acceptGiven k t m μ π s ∧ acceptGiven k t m μ π s ≤ b := by
  have hD : (0 : ℝ) < ∑ x : Fin k → Fin m × Fin (gammaLen k t) → Bool,
      if numDisj x = s then ∏ i, gamma k t (block x i) else 0 := by
    rw [Sym.sum_numDisj_eq hk s]
    exact div_pos (by exact_mod_cast Nat.choose_pos hs) (by positivity)
  have hγ : ∀ x : Fin k → Fin m × Fin (gammaLen k t) → Bool, 0 ≤ ∏ i, gamma k t (block x i) :=
    fun x => Finset.prod_nonneg fun i _ => Sym.gamma_nonneg _
  rw [acceptGiven]
  constructor
  · rw [le_div_iff₀ hD, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hx
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (h x hx).1 (hγ x)
    · rw [mul_zero]
  · rw [div_le_iff₀ hD, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hx
    · rw [mul_comm b]
      exact mul_le_mul_of_nonneg_left (h x hx).2 (hγ x)
    · rw [mul_zero]

/-- **[RY15] Lemma 9**, without the hypothesis `1 ≤ j` (at `j = 0` the parity is constant and the
same argument applies). See `parityCorr_acceptGiven_pow_four_le`. -/
theorem Sym.parityCorr_acceptGiven_pow_four_le_of {k t μ' j c N : ℕ} (hk : 1 ≤ k)
    (hjm : j ≤ 2 ^ μ') {B : ℝ} (hB : 0 ≤ B)
    (hdisc : ∀ C : Set (Fin k → Fin j × Fin (gammaLen k t) → Bool), IsCylIntersection C →
      (∑ x, C.indicator (fun x => (∏ i, gamma k t (block x i)) *
        ∏ i, disjSign (block x i)) x) ^ 4 ≤ B ^ j)
    (μ : FinDist (Fin N))
    (π : Fin N → NOFProtocol (fun _ : Fin k => Fin (2 ^ μ') × Fin (gammaLen k t) → Bool) Bool)
    (hπ : ∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c) :
    parityCorr (2 ^ μ') j (acceptGiven k t (2 ^ μ') μ π) ^ 4 ≤ 2 ^ (4 * c) * B ^ j := by
  -- the repetition pattern of Figure 3 and a filler block of the non-disjoint class
  have hjJ : j ≤ pow2Ceil j := Nat.le_pow_clog one_lt_two j
  have hJ : pow2Ceil j ∣ 2 ^ μ' := Nat.pow_dvd_pow 2 (Nat.clog_le_of_le_pow hjm)
  obtain ⟨φ, hφ⟩ := Sym.exists_rep hjJ (Nat.mul_div_cancel' hJ)
  obtain ⟨E, hE⟩ := Sym.exists_hist_eq (gammaHist k t true) (Sym.sum_gammaHist hk true)
  set f := acceptGiven k t (2 ^ μ') μ π with hf
  set r := 2 ^ μ' / pow2Ceil j with hr
  set W : ℝ := ((2 ^ μ').factorial : ℝ) * ((gammaLen k t).factorial : ℝ) ^ (2 ^ μ') with hW
  have hW0 : 0 < W := by positivity
  set ψ : (Fin k → Fin j × Fin (gammaLen k t) → Bool) → ℝ :=
    fun F => (∏ i, gamma k t (block F i)) * ∏ i, disjSign (block F i) with hψ
  set β := Real.sqrt (Real.sqrt (B ^ j)) with hβ
  have hβ4 : β ^ 4 = B ^ j := by
    rw [hβ, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have hcyl : ∀ C : Set (Fin k → Fin j × Fin (gammaLen k t) → Bool), IsCylIntersection C →
      |cylMass ψ C| ≤ β :=
    fun C hC => Sym.abs_le_sqrt_sqrt_of_pow_four_le (hdisc C hC)
  -- the correlation with parity as a `γ^j`-expectation
  have h1 : parityCorr (2 ^ μ') j f = ∑ F, ψ F * f (r * numDisj F) := by
    rw [parityCorr, ← Sym.sum_gamma_mul_dvec hk (fun y =>
      f (r * (univ.filter fun i => y i = true).card) *
        (-1) ^ (univ.filter fun i => y i = true).card)]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [hψ]
    dsimp only
    rw [Sym.prod_disjSign, Sym.numDisj_eq_card_dvec]
    ring
  -- Lemma 8 on every `F` with `γ^j(F) ≠ 0`
  have h2 : ∀ F, ψ F * f (r * numDisj F) = ψ F *
      ((∑ ω : Sym.Seed (2 ^ μ') (gammaLen k t), acceptProb μ π (Sym.liftInput φ E ω F)) / W) := by
    intro F
    by_cases hF : ∏ i, gamma k t (block F i) = 0
    · simp only [hψ, hF, zero_mul]
    · have hcls : ∀ a, ∃ b, hist (block F a) = gammaHist k t b := fun a =>
        Sym.exists_hist_of_gamma_ne_zero fun h => hF (Finset.prod_eq_zero (mem_univ a) h)
      rw [hW, Sym.sum_seed_acceptProb_lift hk hφ hE hcls μ π]
  -- move the averages over the seeds outside
  have h3 : ∑ F, ψ F *
      ((∑ ω : Sym.Seed (2 ^ μ') (gammaLen k t), acceptProb μ π (Sym.liftInput φ E ω F)) / W) =
        (∑ ω : Sym.Seed (2 ^ μ') (gammaLen k t), ∑ q, μ.prob q *
          ∑ F, ψ F * if (Sym.liftProtocol φ E ω (π q)).run F then 1 else 0) / W := by
    simp only [Sym.run_liftProtocol, acceptProb, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun ω _ => ?_)
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun F _ => ?_)
    ring
  -- each seed: a protocol of depth `≤ c` on `j` blocks
  have h4 : ∀ (ω : Sym.Seed (2 ^ μ') (gammaLen k t)) q,
      |μ.prob q * ∑ F, ψ F * if (Sym.liftProtocol φ E ω (π q)).run F then 1 else 0| ≤
        μ.prob q * (2 ^ c * β) := by
    intro ω q
    rw [abs_mul, abs_of_nonneg (μ.nonneg q)]
    by_cases hq : μ.prob q = 0
    · simp [hq]
    · exact mul_le_mul_of_nonneg_left (Sym.abs_sum_mul_accept_le _ hcyl
        (by rw [Sym.depth_liftProtocol]; exact hπ q hq)) (μ.nonneg q)
  have habs : |parityCorr (2 ^ μ') j f| ≤ 2 ^ c * β := by
    rw [h1, Finset.sum_congr rfl fun F _ => h2 F, h3, abs_div, abs_of_pos hW0, div_le_iff₀ hW0]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => h4 ω q))).trans ?_
    rw [Finset.sum_congr rfl fun ω _ => by rw [← Finset.sum_mul, μ.sum_eq_one, one_mul],
      Finset.sum_const, Finset.card_univ, Sym.card_seed, nsmul_eq_mul, hW]
    push_cast
    exact le_of_eq (by ring)
  calc parityCorr (2 ^ μ') j f ^ 4 = |parityCorr (2 ^ μ') j f| ^ 4 :=
        (Even.pow_abs (by decide) _).symm
    _ ≤ (2 ^ c * β) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
    _ = 2 ^ (4 * c) * B ^ j := by rw [mul_pow, hβ4, ← pow_mul, mul_comm c 4]

/-- **[RY15] Lemma 9.** Let `m = 2^{μ'}`, `1 ≤ j ≤ m`, `J = pow2Ceil j`, and let `f` be the
acceptance function (4) of a public-coin protocol `(μ, π)` of cost `c` on `m` blocks. If every
cylinder intersection of the block game on `j` blocks has `γ^j`-correlation at most `(B^j)^{1/4}`
with `∏ᵢ disjSign(Fᵢ)` (`hdisc`, the form of `GammaXorDiscBound`), then
`(𝔼_Y f((m/J)|Y|) (−1)^{|Y|})⁴ ≤ 2^{4c} B^j`. Proof (`Sym.parityCorr_acceptGiven_pow_four_le_of`,
which does not need `1 ≤ j`): the disjointness bits of `F ∼ γ^j` are fair coins, so the
correlation is `Σ_F γ^j(F) ∏ disjSign(Fᵢ) f((m/J) numDisj F)`; by Lemma 8
(`Sym.sum_seed_acceptProb_lift`) it is the seed average of the correlation of the protocol `τ`
(depth `≤ c`) on `j` blocks, and `Sym.abs_sum_mul_accept_le` bounds each one by
`2^c (B^j)^{1/4}`. -/
theorem parityCorr_acceptGiven_pow_four_le {k t μ' j c N : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j)
    (hjm : j ≤ 2 ^ μ') {B : ℝ} (hB : 0 ≤ B)
    (hdisc : ∀ C : Set (Fin k → Fin j × Fin (gammaLen k t) → Bool), IsCylIntersection C →
      (∑ x, C.indicator (fun x => (∏ i, gamma k t (block x i)) *
        ∏ i, disjSign (block x i)) x) ^ 4 ≤ B ^ j)
    (μ : FinDist (Fin N))
    (π : Fin N → NOFProtocol (fun _ : Fin k => Fin (2 ^ μ') × Fin (gammaLen k t) → Bool) Bool)
    (hπ : ∀ r, μ.prob r ≠ 0 → (π r).depth ≤ c) :
    parityCorr (2 ^ μ') j (acceptGiven k t (2 ^ μ') μ π) ^ 4 ≤ 2 ^ (4 * c) * B ^ j := by
  -- `hj` is not used: the bound also holds at `j = 0`
  have := hj
  exact Sym.parityCorr_acceptGiven_pow_four_le_of hk hjm hB hdisc μ π hπ

end CommunicationComplexity.NOF.DisjRand
