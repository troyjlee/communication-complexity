import CommunicationComplexity.SBP.Weight.Privacy

/-!
# A total Boolean problem from a private system of equations

The public word contains the raw bits, every shared variable, the sparse
flow values and the Boolean instruction traces. Only the analysis uses
the dense random tape.
-/

namespace CommunicationComplexity.SBP.Weight
open Finset Counting ArthurMerlin.Parity
noncomputable section
open scoped Classical

variable {l r k n d : ℕ} {W J I Q : Type}

def totalize (raw : Fin (l^2) → I) (check : Bits I → Q → Prop) (z : Bits I) :=
  decide (¬ ∀ j, check z j) || (problem l).value (z ∘ raw)

private theorem upper [Fintype Q] (hl : 0 < l) (raw : Fin (l^2) → I)
    (check : Bits I → Q → Prop) (hc : ∀ j, Reads (fun z => check z j) 6)
    (hs : ∀ z, (∀ j, check z j) → z ∘ raw ∈ (problem l).domain) :
    HasSBPQueryAt (total (totalize raw check)) (1 / ((l : ℝ) + Fintype.card Q)) 6 := by
  let bad (j : Q) (z : Bits I) := decide (¬ check z j)
  have ht (j : Q) : Reads (bad j) 6 := (hc j).map fun p => decide (¬ p)
  choose T hu he using fun j => (ht j).tree
  let S := Fin (l^2) ⊕ Q × Fin l
  let : Nonempty S := ⟨.inl ⟨0, by positivity⟩⟩
  let tree : S → DTree I Bool Bool := Sum.elim
    (fun i => .query (raw i) (fun b => .leaf b)) (fun p => T p.1)
  have hn : (l : ℝ) / Fintype.card S = 1 / ((l : ℝ) + Fintype.card Q) := by
    have : (0 : ℝ) < l := by exact_mod_cast hl
    simp only [S, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow]
    field_simp
  have hcount (z : Bits I) : (∑ s, bit ((tree s).eval z)) =
      (weight (z ∘ raw) : ℝ) + l * ∑ j, bit (bad j z) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    · exact sum_boole (fun i => z (raw i) = true) univ
    · simp only [tree, Sum.elim_inr, he, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sum]
  have hd (s) : (tree s).depth ≤ 6 := by
    rcases s with i | ⟨j,_⟩
    · exact DTree.depth_query_le (d := 5) fun _ => by simp
    · exact hu j
  rw [← hn]
  apply of_seed_count tree hl hd
  · intro z _ hz
    rw [hcount]
    have hnonneg (j) : 0 ≤ bit (bad j z) := by unfold bit; split <;> norm_num
    by_cases hv : ∀ j, check z j
    · have hw : l ≤ weight (z ∘ raw) := by simpa [total, totalize, hv, problem] using hz
      exact le_add_of_le_of_nonneg (by exact_mod_cast hw)
        (mul_nonneg (by positivity) (sum_nonneg fun j _ => hnonneg j))
    · obtain ⟨j,hj⟩ := not_forall.mp hv
      have ho : 1 ≤ ∑ j, bit (bad j z) := by
        simpa [bad, bit, hj] using
          (single_le_sum (f := fun i => bit (bad i z)) (fun i _ => hnonneg i) (mem_univ j))
      exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right (by positivity) ho)
  · intro z _ hz
    have hn' : (∀ j, check z j) ∧ ¬ l ≤ weight (z ∘ raw) := by
      simpa [total, totalize, problem] using hz
    have hw : weight (z ∘ raw) ≤ l/2 := Or.resolve_left (hs z hn'.1) hn'.2
    rw [hcount]
    simp [bad, bit, hn'.1]
    exact (Nat.cast_le.mpr hw).trans Nat.cast_div_le

theorem Reads.relabel {A : Sort*} {L : ℕ} {f : Bits I → A} (h : Reads f d) (e : I → Fin L) :
    Reads (fun z => f (z ∘ e)) d := by
  obtain ⟨s, hs, he⟩ := h
  exact ⟨s.map e, by simpa, fun x y hxy =>
    he _ _ (fun i hi => hxy _ (List.mem_map_of_mem hi))⟩

/-- A single total function and honest encoder for all probe budgets.
Each probed bit needs at most three operands, each costing at most two raw
bits. The SBP test uses six queries and has inverse threshold at most 2L. -/
def Certificate (l L : ℕ) : Prop :=
  ∃ (f : Word L → Bool) (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (run : Word (l^2) → Ω → Word L) (α : ℝ),
    0 < L ∧ Honest (problem l) (total f) run ∧
    (∀ d, 6*d ≤ l / 32 → Private (problem l) run d (6*d)) ∧
    HasSBPQueryAt (total f) α 6 ∧ 1 / (2 * (L : ℝ)) ≤ α

variable [NeZero n] [NeZero l] [Fintype W] [Fintype J]

abbrev Width (W J : Type) [Fintype W] [Fintype J] (l k n r : ℕ) :=
  Fintype.card (Loc (l^2) r (Var W J l k n) (J × Fin n) (Internal J k n))

theorem compile (P : System W J (l^2) r l n) (a : Word (l^2) → W → R r)
    (hr : 0 < r) (hk : n ≤ 2^k) (hp : Sparse P) (ha : HonestShares P a)
    (hs : ∀ u v, Balanced P u v → u ∈ (problem l).domain) :
    Certificate l (Width W J l k n r) := by
  classical
  let L := Width W J l k n r
  let I := Loc (l^2) r (Var W J l k n) (J × Fin n) (Internal J k n)
  let Q := Checks (J × Fin n) (Internal J k n) r
  let e : I ≃ Fin L := Fintype.equivFin _
  let raw : Fin (l^2) → Fin L := fun i => e (.inl i)
  let check (z : Word L) (q : Q) := test (network P k) (z ∘ e) q
  let run (u) (t : Draw W J l n r) := write (network P k) u (encode P k a u t) ∘ e.symm
  have hl := NeZero.pos l
  have hL : l^2 ≤ L := by
    change l^2 ≤ Fintype.card I
    simp [I, Loc]
  have hq : Fintype.card Q ≤ L := by
    have ht : Fintype.card (Test r) ≤ Fintype.card (Aux r) := by
      simp only [Test, Aux, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      nlinarith
    change Fintype.card (Checks (J × Fin n) (Internal J k n) r) ≤ Fintype.card I
    unfold I Loc Checks
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]
    refine le_trans ?_ (Nat.le_add_left _ _)
    refine le_trans ?_ (Nat.le_add_left _ _)
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin] at ht ⊢
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ht) le_rfl
  refine ⟨totalize raw check, Draw W J l n r, inferInstance, inferInstance, run,
    1 / ((l : ℝ) + Fintype.card Q), (by change 0 < L; nlinarith), ?_, ?_, ?_, ?_⟩
  · intro u hu t
    have he : run u t ∘ e = write (network P k) u (encode P k a u t) := by
      funext i
      simp [run]
    have hc (q) : check (run u t) q := by
      unfold check
      rw [he]
      exact write_passes _ (network_simple P k) _ _ (network_complete P hk u _ _
        (ha u hu _ (fun w => sum_share (0 : Fin l) (a u w) (t.1 w)))) q
    have hr' : run u t ∘ raw = u := funext fun i => congrFun he (.inl i)
    refine ⟨trivial, ?_⟩
    change totalize raw check (run u t) = _
    simp [totalize, hc, hr']
  · intro d hd A hA
    obtain ⟨B, hb, hB⟩ := cover A
      (fun i => (deps (network P k) (e.symm i)).toFinset)
      (d := 3) (fun i => (List.toFinset_card_le _).trans (deps_length _ _))
    obtain ⟨D, hD, h⟩ := private_operands P a hp ha B (by omega)
    refine ⟨D, by omega, fun u v hu hv heq => ?_⟩
    obtain ⟨σ,hσ⟩ := h u v hu hv heq
    exact ⟨σ, fun t i hi => write_eq _ hr _ (fun j hj => hσ t j
      (hB i hi _ (List.mem_toFinset.mpr hj)))⟩
  · exact upper hl raw check (fun q => (test_reads _ q).relabel e)
      (fun z hz => hs _ _ (network_sound P _ _ (test_sound _ (network_simple P k) _ hz)))
  · apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show l + Fintype.card Q ≤ 2 * L by nlinarith)

end
end CommunicationComplexity.SBP.Weight
