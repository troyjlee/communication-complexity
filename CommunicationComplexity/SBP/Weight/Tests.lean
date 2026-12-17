import CommunicationComplexity.SBP.Weight.Multiply

/-!
# Bit probes for arithmetic instructions

Each instruction is checked by at most 4(r+1)² Boolean tests. A cell
of a controlled adder reads six bits, including both carries.
-/

namespace CommunicationComplexity.SBP.Weight
open Finset
noncomputable section

variable {I : Type} {A B C : Sort*} {d e r : ℕ}

def Reads (f : Bits I → A) (d : ℕ) : Prop :=
  ∃ s : List I, s.length ≤ d ∧ ∀ x y : Bits I, (∀ i ∈ s, x i = y i) → f x = f y

theorem read_one (i : I) : Reads (fun x => x i) 1 :=
  ⟨[i], le_rfl, fun _ _ h => h i (by simp)⟩

theorem read_const (a : A) : Reads (fun _ : Bits I => a) 1 :=
  ⟨[], by simp, fun _ _ _ => rfl⟩

theorem Reads.mono {f : Bits I → A} (h : Reads f d) (hd : d ≤ e) : Reads f e := by
  obtain ⟨s, hs, hv⟩ := h
  exact ⟨s, hs.trans hd, hv⟩

theorem Reads.map {f : Bits I → A} (h : Reads f d) (g : A → B) :
    Reads (fun x => g (f x)) d := by
  obtain ⟨s, hs, hv⟩ := h
  exact ⟨s, hs, fun x y he => congrArg g (hv x y he)⟩

theorem Reads.join {f : Bits I → A} {g : Bits I → B}
    (hf : Reads f d) (hg : Reads g e) (op : A → B → C) :
    Reads (fun x => op (f x) (g x)) (d+e) := by
  obtain ⟨s, hs, hv⟩ := hf
  obtain ⟨t, ht, hw⟩ := hg
  exact ⟨s ++ t, by simpa using Nat.add_le_add hs ht, fun x y h =>
    congrArg₂ op (hv x y fun i hi => h i (List.mem_append_left _ hi))
      (hw x y fun i hi => h i (List.mem_append_right _ hi))⟩

theorem Reads.tree {f : Bits I → Bool} (h : Reads f d) :
    ∃ T : DTree I Bool Bool, T.depth ≤ d ∧ ∀ z, T.eval z = f z := by
  classical
  obtain ⟨s, hs, hv⟩ := h
  refine ⟨DTree.queryAll f s (fun _ => false), (DTree.depth_queryAll_le _ _ _).trans hs, fun z => ?_⟩
  rw [DTree.eval_queryAll]
  exact hv _ _ (fun i hi => ite_eq_left hi)

abbrev Test (r : ℕ) := (Bool × Fin r) ⊕ Fin r ⊕ (Bool × Fin r) ⊕ (Bool × Fin r × Fin r)

def passes (y x b c : Word r) (a : Trace r) : Test r → Prop
  | .inl (s,i) => reg a s 0 i = (if s then c i else x i)
  | .inr (.inl i) => reg a false (Fin.last r) i = y i
  | .inr (.inr (.inl (s,i))) => a (true,s,i.castSucc,0) = false
  | .inr (.inr (.inr (s,i,j))) =>
      Cell (reg a s i.castSucc j) (addend s (b i) (reg a true i.castSucc) j)
        (a (true,s,i.castSucc,j.castSucc)) (reg a s i.succ j) (a (true,s,i.castSucc,j.succ))

theorem passes_iff (y x b c : Word r) (a : Trace r) :
    (∀ t, passes y x b c a t) ↔ Works y x b c a := by
  constructor
  · intro h
    exact ⟨funext fun i => h (.inl (false,i)), funext fun i => h (.inl (true,i)),
      funext fun i => h (.inr (.inl i)), fun s i =>
        ⟨h (.inr (.inr (.inl (s,i)))), fun j => h (.inr (.inr (.inr (s,i,j))))⟩⟩
  · rintro ⟨hx, hc, hy, ha⟩ (⟨s,i⟩ | i | ⟨s,i⟩ | ⟨s,i,j⟩)
    · cases s
      · exact congrFun hx i
      · exact congrFun hc i
    · exact congrFun hy i
    · exact (ha s i).1
    · exact (ha s i).2 j

theorem local_test {y x b c : Bits I → Word r} {a : Bits I → Trace r}
    (hy : ∀ i, Reads (fun z => y z i) 1) (hx : ∀ i, Reads (fun z => x z i) 1)
    (hb : ∀ i, Reads (fun z => b z i) 1) (hc : ∀ i, Reads (fun z => c z i) 1)
    (ha : ∀ i, Reads (fun z => a z i) 1) (t : Test r) :
    Reads (fun z => passes (y z) (x z) (b z) (c z) (a z) t) 6 := by
  rcases t with ⟨s,i⟩ | i | ⟨s,i⟩ | ⟨s,i,j⟩
  · cases s
    · exact ((ha (false,false,0,i.castSucc)).join (hx i) Eq).mono (by decide)
    · exact ((ha (false,true,0,i.castSucc)).join (hc i) Eq).mono (by decide)
  · exact ((ha (false,false,Fin.last r,i.castSucc)).join (hy i) Eq).mono (by decide)
  · exact ((ha (true,s,i.castSucc,0)).map (· = false)).mono (by decide)
  · have hm := (hb i).join (ha (false,true,i.castSucc,j.castSucc)) (fun u v => (s || u) && v)
    exact ((((ha (false,s,i.castSucc,j.castSucc)).join hm Cell).join
      (ha (true,s,i.castSucc,j.castSucc)) (fun f v => f v)).join
      (ha (false,s,i.succ,j.castSucc)) (fun f v => f v)).join
      (ha (true,s,i.castSucc,j.succ)) (fun f v => f v)

end
end CommunicationComplexity.SBP.Weight
