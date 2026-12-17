import CommunicationComplexity.QMA.LowerBound
import CommunicationComplexity.SBP.Simulation
import CommunicationComplexity.ArthurMerlin.Bitstrings

/-!
# Ordinary inner product blocks and binary inputs

Restricting one of Alice's coordinates to 1 gives the extra independent
sign used in the lower bound. A block query is simulated by sending
Alice's word and returning one bit.
-/

namespace CommunicationComplexity

variable {X Y X' Y' : Type*} {a c : ℕ}

theorem HasQMAProtocol.swap_iff {f : X → Y → Bool} :
    HasQMAProtocol (flip f) a c ↔ HasQMAProtocol f a c :=
  or_comm

private def QMA.Verifier.pull {H : Type} [Fintype H] (V : QMA.Verifier X Y H a c)
    (u : X' → X) (v : Y' → Y) : QMA.Verifier X' Y' H a c where
  prior := V.prior
  unit := V.unit
  left := V.left ∘ u
  right := V.right ∘ v
  left_bound x := V.left_bound (u x)
  right_bound y := V.right_bound (v y)
  local_actions x y := V.local_actions (u x) (v y)

theorem HasQMAProtocol.of_reduction {f : X → Y → Bool} {g : X' → Y' → Bool}
    (r : (Problem.total g).Reduction (Problem.total f)) (h : HasQMAProtocol f a c) :
    HasQMAProtocol g a c := by
  have he (x y) : f (r.mapA x) (r.mapB y) = g x y := r.value_eq x y trivial
  rcases h with ⟨H, i, V, hv⟩ | ⟨H, i, V, hv⟩
  · refine .inl ⟨H, i, V.pull r.mapA r.mapB, fun x y => ?_⟩
    rw [← he]
    exact hv _ _
  · refine .inr ⟨H, i, V.pull r.mapB r.mapA, fun y x => ?_⟩
    rw [flip, ← he]
    exact hv _ _

namespace QMA
open NOF NOF.Walsh Finset SBP
noncomputable section

variable {w b L d N ℓ t : ℕ} {f : Word L → Bool}

/-- Bob's word is represented by the set of its nonzero coordinates. -/
def ipLift (w : ℕ) (f : Word L → Bool) (x : Fin L → Word w)
    (y : Fin L → Finset (Fin w)) := f fun i => decide (chi (y i) (x i) = -1)

private def restriction (hw : 4*b + 1 ≤ w) (f : Word L → Bool) :
    (Problem.total (lift b f)).Reduction (Problem.total (ipLift w f)) := by
  let e : Fin (4*b) ↪ Fin w := Fin.castLEEmb (by omega)
  let j : Fin w := ⟨4*b, hw⟩
  let u (x : Left b) (i : Fin w) := if h : i.val < 4*b then x ⟨i.val, h⟩ else true
  let v (y : Right b) := if y.2 then insert j (y.1.map e) else y.1.map e
  have he (x : Left b) (y : Right b) : chi (v y) (u x) = chi y.1 x * sg y.2 := by
    have hn : j ∉ y.1.map e := by
      intro h
      obtain ⟨i, _, hi⟩ := mem_map.mp h
      exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val hi)
    have hu (i : Fin (4*b)) : u x (e i) = x i := dite_eq_left i.isLt
    have hj : u x j = true := dite_eq_right (lt_irrefl _)
    rw [chi_eq_prod_sg, chi_eq_prod_sg]
    unfold v
    split <;> rename_i hy
    · rw [prod_insert hn, hj, prod_map]
      simp [sg, hu, hy, mul_comm]
    · rw [prod_map]
      simp [sg, hu, hy]
  refine ⟨fun x i => u (x i), fun y i => v (y i), fun _ _ _ => trivial, fun x y _ => ?_⟩
  change ipLift w f (fun i => u (x i)) (fun i => v (y i)) = lift b f x y
  simp only [ipLift, he]
  rfl

/-- The combined cost bound of Section 4 of the QMA draft. The full
inner-product width is w, with 4b data coordinates and an extra sign
available on the restriction. -/
theorem ip_lower {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {run : Word (ℓ ^ 2) → Ω → Word L}
    (hh : Honest (Counting.problem ℓ) (total f) run)
    (hp : ∀ d, t * d ≤ ℓ / 32 → Private (Counting.problem ℓ) run d (t * d))
    (ht : 1 ≤ t) (hℓ : 2^30 * t^2 ≤ ℓ) (hb : 1 ≤ b) (hb' : b ≤ ℓ)
    (hL : 6 * L ≤ 2 ^ b) (hw : 4*b+1 ≤ w) (h : HasQMAProtocol (ipLift w f) a c) :
    b * ℓ ≤ (2^26 * t * (a+c+1))^2 :=
  lower_bound hh hp ht hℓ hb hb' hL (h.of_reduction (restriction hw _))

theorem ip_upper {α : ℝ} (h : HasSBPQueryAt (total f) α d) (hα : (2 ^ b : ℝ)⁻¹ ≤ α) :
    HasSBPProtocol (Problem.total (ipLift w f)) (b + (w+1)*d) := by
  obtain ⟨e⟩ : Nonempty (Word w ↪ Fin (2 ^ w)) :=
    Function.Embedding.nonempty_of_card_le (by simp [Word, Bits])
  apply HasSBPProtocol.of_reduction _ (Index.upper h (le_refl (2 ^ w)) hα)
  refine ⟨fun x i => e (x i), fun y i j => decide (chi (y i) (Function.invFun e j) = -1),
    fun _ _ _ => trivial, fun x y _ => ?_⟩
  apply congrArg f
  funext i
  change decide (chi (y i) (Function.invFun e (e (x i))) = -1) = decide (chi (y i) (x i) = -1)
  rw [Function.leftInverse_invFun e.injective (x i)]

/-- Both estimates on the same total binary function, allowing arbitrary padding. -/
theorem binary_bounds {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {run : Word (ℓ ^ 2) → Ω → Word L} {α : ℝ}
    (hh : Honest (Counting.problem ℓ) (total f) run)
    (hp : ∀ d, t * d ≤ ℓ / 32 → Private (Counting.problem ℓ) run d (t * d))
    (ht : 1 ≤ t) (hℓ : 2^30 * t^2 ≤ ℓ) (hb : 1 ≤ b) (hb' : b ≤ ℓ)
    (hL : 6 * L ≤ 2 ^ b) (hw : 4*b+1 ≤ w) (hn : w * L ≤ N)
    (hs : HasSBPQueryAt (total f) α d) (hα : (2 ^ b : ℝ)⁻¹ ≤ α) :
    ∃ F : Word N → Word N → Bool,
      HasSBPProtocol (Problem.total F) (b + (w+1)*d) ∧
      ∀ a c, HasQMAProtocol F a c → b * ℓ ≤ (2^26 * t * (a+c+1))^2 := by
  have hc : (2 ^ w) ^ L ≤ 2 ^ N := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hn
  have hx : Fintype.card (Fin L → Word w) ≤ 2 ^ N := by
    simpa only [Word, Bits, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hc
  have hy : Fintype.card (Fin L → Finset (Fin w)) ≤ 2 ^ N := by
    simpa only [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin] using hc
  obtain ⟨F, ⟨r⟩, ⟨r'⟩⟩ := ArthurMerlin.exists_binary_encoding (ipLift w f) hx hy
  exact ⟨F, (ip_upper hs hα).of_reduction r, fun _ _ h =>
    ip_lower hh hp ht hℓ hb hb' hL hw (h.of_reduction r')⟩

end
end QMA
end CommunicationComplexity
