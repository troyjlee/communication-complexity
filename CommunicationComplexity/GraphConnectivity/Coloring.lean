import CommunicationComplexity.GraphConnectivity.PermutationProblem
import CommunicationComplexity.Combinatorics.MatchingUniqueness
import CommunicationComplexity.Probability.HittingSet

/-!
# The colouring of Lemma 4.6

This file contains two ingredients of the proof of Lemma 4.6 (Zhang, Section 4.1; plan §4.D,
parts 2–3).

**Colouring** (`exists_coloring`). Every ordered pair `(u, v)` of vertices gets a colour
`⟨i, j⟩`. The group `i = ⌊log₂ (|𝒲_{(u,v)}(b)| + 1)⌋` is below `⌊log₂ n⌋ + 1`. For each group,
a hitting tuple of length `t i ≈ (n / 2^i)(2 ln n + 1)` meets every set `𝒲_{(u,v)}(b) ∪ {u}` of
that group, and `j` is an index at which it does. The witness of a colour `⟨i, j⟩` is the `j`-th
point of the `i`-th tuple. This differs from the paper in two inessential ways. The tuples come
from `exists_hitting_tuple`, a counting union bound, rather than from sampling with a Chernoff
bound. The colouring is defined on all ordered pairs, including `u = v`, which is harmless
because only cycle edges are ever coloured.

**Reconstruction** (`eq_of_colors_eq`). Suppose every `b⁻¹ a`, `a ∈ A`, is a full cycle. Then
the outgoing colours `u ↦ color u (C u)` and the incoming colours `v ↦ color (C⁻¹ v) v` of
`C = b⁻¹ a` determine `a`. Fix a colour `c` with witness `w`. Its edges in `C` form a bijection
from `U = {u | color u (C u) = c}` onto `V = {v | color (C⁻¹ v) v = c}`. Every edge of colour `c`
is compatible with `w` along `C`, because `𝒲` quantifies over all of `A`. Matching uniqueness
(`matching_eqOn_of_cyclicOrder`) then forces any other cycle with the same colours to agree
with `C` on `U`.
-/

namespace CommunicationComplexity.GraphConnectivity

open Equiv Real

/-- **The colouring of Lemma 4.6.** For `n ≥ 2` and any `A`, `b` there are group sizes `t i`,
a colouring of all ordered pairs by colours `⟨i, j⟩` with `i < ⌊log₂ n⌋ + 1` and `j < t i`,
and a witness map on colours, with two properties. The witness of the colour of `(u, v)` lies
in `𝒲_{(u,v)}(b) ∪ {u}`, and `t_i · (|𝒲_{(u,v)}(b)| + 1) ≤ 4n(ln n + 1)` for its group `i`. -/
theorem exists_coloring {n : ℕ} (hn : 2 ≤ n) (A : Finset (Perm (Fin n))) (b : Perm (Fin n)) :
    ∃ (t : Fin (Nat.log 2 n + 1) → ℕ)
      (color : Fin n → Fin n → Σ i : Fin (Nat.log 2 n + 1), Fin (t i))
      (witness : (Σ i : Fin (Nat.log 2 n + 1), Fin (t i)) → Fin n),
      (∀ u v, witness (color u v) = u ∨ witness (color u v) ∈ compatibleSet A b u v) ∧
      (∀ u v, (t (color u v).1 : ℝ) * ((compatibleSet A b u v).ncard + 1) ≤
        4 * n * (Real.log n + 1)) := by
  classical
  -- The hitting sets `𝒲_{(u,v)}(b) ∪ {u}`.
  let hit : Fin n → Fin n → Finset (Fin n) := fun u v =>
    insert u (Finset.univ.filter (· ∈ compatibleSet A b u v))
  have hcard : ∀ u v, (hit u v).card = (compatibleSet A b u v).ncard + 1 := by
    intro u v
    have hnot : u ∉ Finset.univ.filter (· ∈ compatibleSet A b u v) :=
      fun h => (Finset.mem_filter.1 h).2.1 rfl
    rw [Finset.card_insert_of_notMem hnot, ← Set.ncard_coe_finset]
    congr 2
    ext w
    simp
  have hle : ∀ u v, (hit u v).card ≤ n := fun u v =>
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hpos : ∀ u v, (hit u v).card ≠ 0 := fun u v =>
    (Finset.card_pos.2 ⟨u, Finset.mem_insert_self _ _⟩).ne'
  -- Groups, sample sizes, and the family to hit in each group.
  let grp : Fin n → Fin n → Fin (Nat.log 2 n + 1) := fun u v =>
    ⟨Nat.log 2 (hit u v).card, Nat.lt_succ_of_le (Nat.log_mono_right (hle u v))⟩
  let t : Fin (Nat.log 2 n + 1) → ℕ := fun i =>
    ⌈((n : ℝ) / 2 ^ (i : ℕ)) * (2 * Real.log n + 1)⌉₊ + 1
  let F : Fin (Nat.log 2 n + 1) → Finset (Finset (Fin n)) := fun i =>
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => grp p.1 p.2 = i).image
      fun p => hit p.1 p.2
  have hF : ∀ i, ∃ w : Fin (t i) → Fin n, ∀ S ∈ F i, ∃ j, w j ∈ S := by
    intro i
    refine exists_hitting_tuple (m := n ^ 2) (k := 2 ^ (i : ℕ)) (by omega) (F i) ?_
      (by positivity) ?_ ?_
    · calc (F i).card ≤ _ := Finset.card_image_le
        _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
        _ = n ^ 2 := by simp [sq]
    · intro S hS
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hS
      have hgi : Nat.log 2 (hit p.1 p.2).card = i := congrArg Fin.val (Finset.mem_filter.1 hp).2
      rw [← hgi]
      exact Nat.pow_log_le_self 2 (hpos _ _)
    · have hlog : Real.log ((n ^ 2 : ℕ) : ℝ) = 2 * Real.log n := by
        push_cast
        rw [Real.log_pow]
        norm_num
      rw [hlog, Nat.cast_pow, Nat.cast_ofNat]
      have := Nat.le_ceil (((n : ℝ) / 2 ^ (i : ℕ)) * (2 * Real.log n + 1))
      show _ ≤ ((⌈((n : ℝ) / 2 ^ (i : ℕ)) * (2 * Real.log n + 1)⌉₊ + 1 : ℕ) : ℝ)
      push_cast
      linarith
  choose w hw using hF
  have hhit : ∀ u v, ∃ j, w (grp u v) j ∈ hit u v := fun u v =>
    hw (grp u v) (hit u v)
      (Finset.mem_image.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  refine ⟨t, fun u v => ⟨grp u v, (hhit u v).choose⟩, fun c => w c.1 c.2, fun u v => ?_,
    fun u v => ?_⟩
  · rcases Finset.mem_insert.1 (hhit u v).choose_spec with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_filter.1 h).2
  · -- With `c = |𝒲| + 1` and `i = ⌊log₂ c⌋`: `t i ≤ (n / 2^i)(2 ln n + 1) + 2` and `c < 2^(i+1)`.
    set c := (hit u v).card with hc
    set i := Nat.log 2 c with hi
    have hcW : ((compatibleSet A b u v).ncard : ℝ) + 1 = c := by
      rw [hc, hcard]
      push_cast
      ring
    rw [hcW]
    show ((⌈((n : ℝ) / 2 ^ i) * (2 * Real.log n + 1)⌉₊ + 1 : ℕ) : ℝ) * c ≤ _
    have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h2i : (0 : ℝ) < 2 ^ i := by positivity
    have hx0 : 0 ≤ ((n : ℝ) / 2 ^ i) * (2 * Real.log n + 1) := by positivity
    have hceil := Nat.ceil_lt_add_one hx0
    have hclt : (c : ℝ) < 2 * 2 ^ i := by
      have := Nat.lt_pow_succ_log_self one_lt_two c
      rw [Nat.succ_eq_add_one, pow_succ] at this
      have : (c : ℝ) < ((2 ^ i * 2 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    have hcn : (c : ℝ) ≤ n := by exact_mod_cast hle u v
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have hdiv : (c : ℝ) / 2 ^ i ≤ 2 := by
      rw [div_le_iff₀ h2i]
      linarith
    push_cast
    calc ((⌈((n : ℝ) / 2 ^ i) * (2 * Real.log n + 1)⌉₊ : ℝ) + 1) * c
        ≤ (((n : ℝ) / 2 ^ i) * (2 * Real.log n + 1) + 2) * c :=
          mul_le_mul_of_nonneg_right (by linarith) hc0
      _ = (n * (2 * Real.log n + 1)) * (c / 2 ^ i) + 2 * c := by
          field_simp
      _ ≤ (n * (2 * Real.log n + 1)) * 2 + 2 * n :=
          add_le_add (mul_le_mul_of_nonneg_left hdiv (by positivity)) (by linarith)
      _ = 4 * n * (Real.log n + 1) := by ring

/-- **Reconstruction.** Let `n ≥ 2`, let every `b⁻¹ a` with `a ∈ A` be a full cycle, and let
the witness of each colour lie in `𝒲_{(u,v)}(b) ∪ {u}`. If `a, a' ∈ A` give `b⁻¹ a` and
`b⁻¹ a'` the same outgoing and incoming colours, then `a = a'`. -/
theorem eq_of_colors_eq {n : ℕ} (hn : 2 ≤ n) {A : Finset (Perm (Fin n))} {b : Perm (Fin n)}
    (hA : ∀ a ∈ A, IsFullCycle (b⁻¹ * a)) {κ : Type*} (color : Fin n → Fin n → κ)
    (witness : κ → Fin n)
    (hwit : ∀ u v, witness (color u v) = u ∨ witness (color u v) ∈ compatibleSet A b u v)
    {a a' : Perm (Fin n)} (ha : a ∈ A) (ha' : a' ∈ A)
    (hout : ∀ u, color u ((b⁻¹ * a) u) = color u ((b⁻¹ * a') u))
    (hin : ∀ v, color ((b⁻¹ * a)⁻¹ v) v = color ((b⁻¹ * a')⁻¹ v) v) : a = a' := by
  classical
  set C := b⁻¹ * a with hCdef
  set C' := b⁻¹ * a' with hC'def
  have hC : IsFullCycle C := hA a ha
  have hC' : IsFullCycle C' := hA a' ha'
  have hcard : 1 < Fintype.card (Fin n) := by simp; omega
  suffices h : C = C' by
    have := congrArg (b * ·) h
    simpa [hCdef, hC'def] using this
  refine Equiv.ext fun x => ?_
  set c := color x (C x)
  set U := Finset.univ.filter fun y => color y (C y) = c
  set V := Finset.univ.filter fun y => color (C⁻¹ y) y = c
  -- Any permutation with `C`'s colours maps `U` bijectively onto `V`.
  have hbij : ∀ D : Perm (Fin n), (∀ y, color y (D y) = color y (C y)) →
      (∀ y, color (D⁻¹ y) y = color (C⁻¹ y) y) → Set.BijOn D U V := by
    intro D hDout hDin
    refine ⟨fun y hy => ?_, D.injective.injOn, fun y hy => ⟨D⁻¹ y, ?_, by simp⟩⟩
    · have hy' : color y (C y) = c := (Finset.mem_filter.1 hy).2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      have hinv : D⁻¹ (D y) = y := by simp
      rw [← hDin, hinv, hDout, hy']
    · have hy' : color (C⁻¹ y) y = c := (Finset.mem_filter.1 hy).2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      have hinv : D (D⁻¹ y) = y := by simp
      rw [← hDout, hinv, hDin, hy']
  have hCUV := hbij C (fun _ => rfl) (fun _ => rfl)
  have hC'UV := hbij C' (fun y => (hout y).symm) (fun y => (hin y).symm)
  -- Every edge of colour `c` is compatible with the witness along `C`.
  have hcompat : ∀ D : Perm (Fin n), IsFullCycle D → ∀ y, color y (D y) = c →
      EdgeCompatible C (witness c) y (D y) := by
    intro D hD y hy
    refine ⟨(hD.apply_ne hcard y).symm, ?_⟩
    rcases hwit y (D y) with h | h
    · exact Or.inl (hy ▸ h)
    · exact Or.inr ((hy ▸ h).2.2 a ha)
  have key := matching_eqOn_of_cyclicOrder hC (witness c) hCUV
    (fun y hy => hcompat C hC y (Finset.mem_filter.1 hy).2) hC'UV
    (fun y hy => hcompat C' hC' y ((hout y).symm.trans (Finset.mem_filter.1 hy).2))
  exact (key x (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)).symm

end CommunicationComplexity.GraphConnectivity
