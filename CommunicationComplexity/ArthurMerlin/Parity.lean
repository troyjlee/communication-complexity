import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-!
# Local checks for a private sum constraint

Work over an additive commutative group, with `ZMod 2` in mind. A wire is
represented by additive shares. To certify that a list of terminals sums to
zero, supply directed edge values with the given divergences. Prefix sums
let each vertex check its divergence one edge at a time.

A probe at a vertex may reveal the whole list of incident edges and every
prefix sum there. When the terminal values at those vertices stay fixed, a
permutation of the random tape preserves all the revealed information.
-/

namespace CommunicationComplexity.ArthurMerlin.Parity

variable {G I : Type*} [AddCommGroup G] [Fintype I] [DecidableEq I]

private def translate {H : Type*} [AddCommGroup H] (x : H) : H ≃ H where
  toFun y := y + x
  invFun y := y - x
  left_inv y := add_sub_cancel_right y x
  right_inv y := sub_add_cancel y x

/-- Correct one random coordinate to get shares summing to the wire value. -/
def share (h : I) (b : G) (r : I → G) (i : I) : G :=
  r i + if i = h then b - ∑ j, r j else 0

theorem sum_share (h : I) (b : G) (r : I → G) : ∑ i, share h b r i = b := by
  simp [share, Finset.sum_add_distrib]

/-- Any proper subset of the shares can be fixed while changing the secret.
The adjusted tape coordinate need not be the coordinate corrected by the encoder. -/
theorem share_coupling (h : I) (a b : G) (S : Finset I) (hs : S.card < Fintype.card I) :
    ∃ e : (I → G) ≃ (I → G), ∀ r i, i ∈ S → share h a r i = share h b (e r) i := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (Finset.univ : Finset I).card by simpa using hs)
  let δ := fun i => if i = j then b - a else 0
  have hd : ∑ i, δ i = b - a := by simp [δ]
  refine ⟨translate δ, fun r i hi => ?_⟩
  change share h a r i = share h b (r + δ) i
  have hz : δ i = 0 := ite_eq_right (fun (hij : i = j) => hj (hij ▸ hi))
  have hr : b - ∑ j, (r + δ) j = a - ∑ j, r j := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, hd]
    abel
  rw [share, share, hr, Pi.add_apply, hz, add_zero]

/-- One group element for each directed edge. -/
abbrev Tape (I G : Type*) := I → I → G

/-- Net flow out of each vertex. -/
def div (r : Tape I G) (i : I) : G := ∑ j, (r i j - r j i)

omit [DecidableEq I] in
theorem sum_div (r : Tape I G) : ∑ i, div r i = 0 := by
  simp only [div, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr Finset.sum_comm

omit [DecidableEq I] in
theorem div_add (r t : Tape I G) : div (r + t) = div r + div t := by
  funext i
  simp only [div, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by abel

/-- Route a correction through a single hub. -/
def star (h : I) (a : I → G) : Tape I G := fun i j => if j = h then a i else 0

theorem div_star (h : I) {a : I → G} (ha : ∑ i, a i = 0) : div (star h a) = a := by
  funext i
  simp only [div, star, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_irrel, ha]
  simp

/-- The honest encoder uses a fixed hub. The uniform tape is corrected so
the resulting graph has the prescribed divergences when their sum is zero. -/
def flow (h : I) (a : I → G) (r : Tape I G) : Tape I G := r + star h (a - div r)

theorem div_flow (h : I) {a : I → G} (ha : ∑ i, a i = 0) (r : Tape I G) :
    div (flow h a r) = a := by
  have hz : ∑ i, (a - div r) i = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, ha, sum_div, sub_zero]
  rw [flow, div_add, div_star h hz, add_sub_cancel]

/-- A translation on the tape carries one set of terminal values to another.
Choose its hub outside the probed vertices, preserving both directions of
every incident edge. If all vertices are probed, the two inputs coincide. -/
theorem flow_coupling (h : I) {a b : I → G} (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0)
    (S : Finset I) (hs : ∀ i ∈ S, a i = b i) :
    ∃ e : Tape I G ≃ Tape I G, ∀ r i, i ∈ S → ∀ j,
      flow h a r i j = flow h b (e r) i j ∧ flow h a r j i = flow h b (e r) j i := by
  by_cases hall : ∀ i, i ∈ S
  · have he : a = b := funext fun i => hs i (hall i)
    subst b
    exact ⟨Equiv.refl _, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨k, hk⟩ := not_forall.mp hall
  let δ := star k (b - a)
  have hd : div δ = b - a :=
    div_star k (by simp only [Pi.sub_apply, Finset.sum_sub_distrib, hb, ha, sub_zero])
  have he (r : Tape I G) : flow h b (r + δ) = flow h a r + δ := by
    have eq : b - div (r + δ) = a - div r := by rw [div_add, hd]; abel
    rw [flow, eq, flow, add_right_comm]
  refine ⟨translate δ, fun r i hi j => ?_⟩
  have hk' : i ≠ k := fun hik => hk (hik ▸ hi)
  change flow h a r i j = flow h b (r + δ) i j ∧ flow h a r j i = flow h b (r + δ) j i
  rw [he]
  simp [δ, star, hs i hi, hk']

variable {n : ℕ}

/-- A vertex lists the partial sums of its net edge values. -/
def scan (r : Tape (Fin n) G) (i : Fin n) (t : Fin (n + 1)) : G :=
  ∑ j : Fin n, if j.val < t.val then r i j - r j i else 0

theorem scan_step (r : Tape (Fin n) G) (i j : Fin n) :
    scan r i j.succ = scan r i j.castSucc + (r i j - r j i) := by
  have he (k : Fin n) :
      (if k.val < j.succ.val then r i k - r k i else 0) =
        (if k.val < j.castSucc.val then r i k - r k i else 0) +
          if k = j then r i k - r k i else 0 := by
    by_cases hk : k = j
    · subst k
      simp
    · have hlt : k.val < j.succ.val ↔ k.val < j.castSucc.val := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        omega
      simp only [hlt, ite_eq_right hk, add_zero]
  simp only [scan, he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Each initial or terminal equality is checked separately. Each internal
equation reads two prefix values and two directed edges, four bits over ℤ/2. -/
def Checks (a : Fin n → G) (r : Tape (Fin n) G) (p : Fin n → Fin (n + 1) → G) : Prop :=
  (∀ i, p i 0 = 0) ∧
  (∀ i j, p i (Fin.succ j) = p i (Fin.castSucc j) + (r i j - r j i)) ∧
  (∀ i, p i (Fin.last n) = a i)

private theorem scan_last (r : Tape (Fin n) G) (i : Fin n) :
    scan r i (Fin.last n) = div r i := by
  simp [scan, div]

/-- No passing assignment can certify a false parity constraint. -/
theorem Checks.sum_eq_zero {a : Fin n → G} {r : Tape (Fin n) G}
    {p : Fin n → Fin (n + 1) → G} (hp : Checks a r p) : ∑ i, a i = 0 := by
  have he (i : Fin n) (t : Fin (n + 1)) : p i t = scan r i t := by
    induction t using Fin.induction with
    | zero => simp [hp.1, scan]
    | succ j ih => rw [hp.2.1, ih, scan_step]
  have ha : a = div r := funext fun i => (hp.2.2 i).symm.trans
    ((he i (Fin.last n)).trans (scan_last r i))
  rw [ha, sum_div]

/-- Every honest tape gives a passing assignment. -/
theorem checks_flow (h : Fin n) {a : Fin n → G} (ha : ∑ i, a i = 0) (r : Tape (Fin n) G) :
    Checks a (flow h a r) (scan (flow h a r)) :=
  ⟨fun i => by simp [scan], scan_step _, fun i => by rw [scan_last, div_flow h ha]⟩

/-- The complete view of one vertex, including all values used by its checks. -/
def view (r : Tape (Fin n) G) (i : Fin n) :=
  (r i, (fun j => r j i), scan r i)

/-- One permutation protects all probes into the selected vertices, including
intermediate values of the local checks. -/
theorem view_coupling (h : Fin n) {a b : Fin n → G} (ha : ∑ i, a i = 0)
    (hb : ∑ i, b i = 0) (S : Finset (Fin n)) (hs : ∀ i ∈ S, a i = b i) :
    ∃ e : Tape (Fin n) G ≃ Tape (Fin n) G, ∀ r i, i ∈ S →
      view (flow h a r) i = view (flow h b (e r)) i := by
  obtain ⟨e, he⟩ := flow_coupling h ha hb S hs
  refine ⟨e, fun r i hi => ?_⟩
  have ho (j) := (he r i hi j).1
  have hin (j) := (he r i hi j).2
  have hscan : scan (flow h a r) i = scan (flow h b (e r)) i := by
    funext t
    simp only [scan, ho, hin]
  exact Prod.ext (funext ho) (Prod.ext (funext hin) hscan)

end CommunicationComplexity.ArthurMerlin.Parity
