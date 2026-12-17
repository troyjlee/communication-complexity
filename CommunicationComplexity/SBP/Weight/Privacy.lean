import CommunicationComplexity.SBP.Weight.Network

/-!
# Privacy for every probe budget

For each observed arithmetic trace we protect its three input operands.
We first couple shares at the necessary indices, then couple the random
flows conditioned on the share tapes. This gives a single permutation
of the whole tape for every pair of promised inputs.
-/

namespace CommunicationComplexity.SBP.Weight
open Finset ArthurMerlin.Parity Counting
noncomputable section

variable {l r k n : ℕ} {W J : Type}

theorem cover {A B : Type} (T : Finset A) (f : A → Finset B) {d : ℕ}
    (h : ∀ x, (f x).card ≤ d) :
    ∃ S : Finset B, S.card ≤ T.card*d ∧ ∀ i ∈ T, ∀ j ∈ f i, j ∈ S := by
  classical
  refine ⟨T.biUnion f, card_biUnion_le.trans ?_, fun i hi j hj => mem_biUnion.mpr ⟨i,hi,hj⟩⟩
  simpa using (sum_le_sum (s := T) fun i _ => h i)

variable (P : System W J (l^2) r l n)

/-- Per source, simultaneously across all equations, it suffices to fix
one raw bit and two share indices. The set of wires can be arbitrary. -/
structure Sparse : Prop where
  localize : ∀ x, ∃ (D : Finset (Fin (l^2))) (I : Finset (Fin l)),
    D.card ≤ 1 ∧ I.card ≤ 2 ∧
    ∀ (u u' : Word (l^2)) (v v' : Share W l → R r),
    (∀ j ∈ D, u j = u' j) → (∀ i ∈ I, ∀ w, v (w,i) = v' (w,i)) →
    ∀ j, (P j x).eval u v = (P j x).eval u' v'

abbrev Draw (W J : Type) (l n r : ℕ) := (W → Fin l → R r) × RandomFlows J n r

variable [NeZero l] [NeZero n]

def encode (k : ℕ) (a : Word (l^2) → W → R r) (u : Word (l^2)) (t : Draw W J l n r) :=
  fill P k u (fun s => shares 0 (a u) t.1 s.1 s.2) t.2

abbrev Addr (W J : Type) (l r k n : ℕ) := Arg (l^2) r (Var W J l k n)

private def probes : Addr W J l r k n → Finset (Place n)
  | .inr (.inr (.inr (_,_,i,x))) => {(i.val,x)}
  | _ => ∅

private def rawProbes : Addr W J l r k n → Finset (Fin (l^2))
  | .inr (.inl i) => {i}
  | _ => ∅

private def shareProbes : Addr W J l r k n → Finset (Fin l)
  | .inr (.inr (.inl (_,i))) => {i}
  | _ => ∅

private theorem routed_eq {w w' : Tape (Fin n) (R r)} {p : Place n}
    (h : view w p = view w' p) (s : Option Bool) :
    routed w s p.1 p.2 = routed w' s p.1 p.2 := by
  rcases p with ⟨i,x⟩
  rcases s with _ | (_ | _) <;> simp only [routed, mass, move, stay, h]

variable (a : Word (l^2) → W → R r)

def HonestShares : Prop :=
  ∀ u ∈ (problem l).domain, ∀ v : Share W l → R r,
    (∀ w, ∑ i, v (w,i) = a u w) → Balanced P u v

/-- Choose the raw coordinates before the inputs. Direct probes use at most
one raw bit and one share column per operand. Routing costs at most one
additional raw bit and two additional share columns per operand. -/
theorem private_operands (hp : Sparse P) (ha : HonestShares P a)
    (A : Finset (Addr W J l r k n)) (hA : 3*A.card < l) :
    ∃ D : Finset (Fin (l^2)), D.card ≤ 2*A.card ∧
      ∀ u u', u ∈ (problem l).domain → u' ∈ (problem l).domain →
      (∀ i ∈ D, u i = u' i) →
      ∃ e : Equiv.Perm (Draw W J l n r), ∀ t p, p ∈ A →
        get u (encode P k a u t) p = get u' (encode P k a u' (e t)) p := by
  obtain ⟨S, hs, hS⟩ := cover A probes (d := 1) (by
    rintro (_ | _ | _ | ⟨j,s,i,x⟩) <;> simp [probes])
  obtain ⟨U, hu, hU⟩ := cover A rawProbes (d := 1) (by
    rintro (_ | _ | _) <;> simp [rawProbes])
  obtain ⟨L, hl, hL⟩ := cover A shareProbes (d := 1) (by
    rintro (_ | _ | ⟨w,i⟩ | _) <;> simp [shareProbes])
  obtain ⟨T, ht, hT⟩ := couple (G := R r) S
  choose D I hd hi hv using hp.localize
  obtain ⟨E, he, hE⟩ := cover T D hd
  obtain ⟨B, hb, hB⟩ := cover T I hi
  have hcard : (L ∪ B).card < Fintype.card (Fin l) := by
    rw [Fintype.card_fin]
    exact (card_union_le _ _).trans_lt (by omega)
  refine ⟨U ∪ E, (card_union_le _ _).trans (by omega), fun u u' h₁ h₂ heq => ?_⟩
  choose p h using fun w => share_coupling (0 : Fin l) (a u w) (a u' w) (L ∪ B) hcard
  let σ := Equiv.piCongrRight p
  let v (b : Word (l^2)) (t : W → Fin l → R r) (s : Share W l) := shares 0 (a b) t s.1 s.2
  have hij (t) (i) (hi : i ∈ L ∪ B) (w : W) :
      v u t (w,i) = v u' (σ t) (w,i) := h w (t w) i hi
  have hbal (b) (hdom : b ∈ (problem l).domain) (t) : Balanced P b (v b t) :=
    ha b hdom _ (fun w => sum_share (0 : Fin l) (a b w) (t w))
  have hfix (t) (x) (hx : x ∈ T) (j) :
      (P j x).eval u (v u t) = (P j x).eval u' (v u' (σ t)) :=
    hv x _ _ _ _ (fun i h' => heq _ (mem_union_right _ (hE x hx i h')))
      (fun i h' => hij _ _ (mem_union_right _ (hB x hx i h'))) j
  choose q hq using fun t j => hT _ _ (hbal u h₁ t j) (hbal u' h₂ (σ t) j)
    (fun x hx => hfix t x hx j)
  let τ (t) := Equiv.piCongrRight (q t)
  refine ⟨Equiv.prodShear σ τ, ?_⟩
  rintro ⟨t,f⟩ (c | i | ⟨w,i⟩ | ⟨j,s,i,x⟩) hmem
  · rfl
  · have he' := hU _ hmem i (by simp [rawProbes])
    simp only [get, heq i (mem_union_left _ he')]
  · exact hij t i (mem_union_left _ (hL _ hmem i (by simp [shareProbes]))) w
  · exact routed_eq (hq t j (f j) (i.val,x) (hS _ hmem _ (by simp [probes]))) s

end
end CommunicationComplexity.SBP.Weight
