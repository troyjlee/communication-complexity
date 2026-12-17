import CommunicationComplexity.QMA.InnerProduct
import CommunicationComplexity.ArthurMerlin.Classes

/-!
# Translating private encoding sizes to communication exponents

These results are conditional on a family of private encodings with
specified length and query depth. They include the choice of a dyadic
scale and padding at all sufficiently large binary input lengths.
-/

namespace CommunicationComplexity.QMA
open Filter SBP ArthurMerlin
noncomputable section

/-- At scale ℓ = 2^m the transcript uses at most K ℓ^p m^j bits.
Its SBP test uses at most K m^e queries and threshold at least 1/(2L).
The loss t includes any constant reduction of the privacy budget. -/
def Encodings (K t p j e : ℕ) : Prop :=
  1 ≤ K ∧ 1 ≤ t ∧ ∀ᶠ m : ℕ in atTop,
    ∃ (L : ℕ) (f : Word L → Bool) (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (run : Word ((2^m) ^ 2) → Ω → Word L) (α : ℝ),
      0 < L ∧ L ≤ K * (2^m)^p * m^j ∧
      Honest (Counting.problem (2^m)) (total f) run ∧
      (∀ d, t*d ≤ 2^m / 32 → Private (Counting.problem (2^m)) run d (t*d)) ∧
      HasSBPQueryAt (total f) α (K*m^e) ∧ 1 / (2 * (L : ℝ)) ≤ α

/-- An upper bound C (log N)^u for SBP, and N < C (a+c+1)^v (log N)^s
for every QMA verifier of the same total function. -/
def Bounds (u v s : ℕ) : Prop :=
  ∃ (F : Family) (C : ℕ), ∀ᶠ N in atTop,
    HasSBPProtocol (Problem.total (F N)) (C * (Nat.clog 2 N)^u) ∧
    ∀ a c, HasQMAProtocol (F N) a c → N < C * (a+c+1)^v * (Nat.clog 2 N)^s

variable {K t p j e s : ℕ}

private theorem dyadic (hK : 1 ≤ K) (hp : 1 ≤ p) (j M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, M ≤ m ∧ m ≤ Nat.clog 2 N ∧ Nat.clog 2 N ≤ 2^m ∧
      6*K*(Nat.clog 2 N)^(j+1)*(2^m)^p ≤ N ∧
      N < 6*K*(Nat.clog 2 N)^(j+1)*(2^(m+1))^p := by
  filter_upwards [eventually_gt_atTop (2^(2^M)),
    eventually_polylog_lt (6*K*2^p) (j+1+p)] with N hN hn
  let b := Nat.clog 2 N
  have hm : 2^M < b := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hN
  have hb : 1 < b := (Nat.one_le_pow _ _ (by decide : 0 < 2)).trans_lt hm
  let R (m : ℕ) := 6*K*b^(j+1)*(2^m)^p
  have h₁ : (2 : ℕ) ^ Nat.clog 2 b ≤ 2*b := by
    have hu := Nat.pow_pred_clog_lt_self Nat.one_lt_two hb
    have he := Nat.clog_pos Nat.one_lt_two hb
    rw [← Nat.succ_pred_eq_of_pos he, pow_succ]
    simpa only [mul_comm] using Nat.mul_le_mul_left 2 hu.le
  have h₂ : R (Nat.clog 2 b) ≤ N := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ p)).trans (le_trans ?_ hn.le)
    change 6*K*b^(j+1)*(2*b)^p ≤ 6*K*2^p*b^(j+1+p)
    rw [mul_pow, pow_add]
    exact le_of_eq (by ring)
  have h₃ (m : ℕ) : 2^m ≤ R m :=
    (Nat.le_self_pow (by omega : p ≠ 0) _).trans (Nat.le_mul_of_pos_left _
      (by positivity))
  let P (m : ℕ) := R m ≤ N
  let : DecidablePred P := fun _ => inferInstanceAs (Decidable (_ ≤ _))
  let m := Nat.findGreatest P N
  have hl : Nat.clog 2 b ≤ N := Nat.lt_two_pow_self.le.trans ((h₃ _).trans h₂)
  have hm' : Nat.clog 2 b ≤ m := Nat.le_findGreatest hl h₂
  have hf : R m ≤ N := Nat.findGreatest_spec (P := P) hl h₂
  have hmN := (h₃ m).trans hf
  exact ⟨m, ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hm).le.trans hm',
    (Nat.le_log_of_pow_le Nat.one_lt_two hmN).trans (Nat.log_le_clog _ _),
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp hm', hf, lt_of_not_ge
      (Nat.findGreatest_is_greatest (P := P) (k := m+1) (Nat.lt_succ_self m)
        (Nat.lt_two_pow_self.trans_le hmN))⟩

private theorem family {u v s C : ℕ} (h : ∀ᶠ N : ℕ in atTop,
    ∃ F : Word N → Word N → Bool,
      HasSBPProtocol (Problem.total F) (C * (Nat.clog 2 N)^u) ∧
      ∀ a c, HasQMAProtocol F a c → N < C * (a+c+1)^v * (Nat.clog 2 N)^s) :
    Bounds u v s := by
  obtain ⟨M, hm⟩ := eventually_atTop.mp h
  have hex (N : ℕ) : ∃ F : Word N → Word N → Bool, M ≤ N →
      HasSBPProtocol (Problem.total F) (C * (Nat.clog 2 N)^u) ∧
      ∀ a c, HasQMAProtocol F a c → N < C * (a+c+1)^v * (Nat.clog 2 N)^s := by
    by_cases hN : M ≤ N
    · obtain ⟨F, hh⟩ := hm N hN
      exact ⟨F, fun _ => hh⟩
    exact ⟨fun _ _ => false, fun hn => (hN hn).elim⟩
  choose F hf using hex
  exact ⟨F, C, eventually_atTop.mpr ⟨M, hf⟩⟩

/-- The IP block costs one extra logarithm. The square in the
communication lower bound doubles the polynomial exponent. -/
theorem Encodings.bounds (h : Encodings K t p j e) (hp : 1 ≤ p) (hj : j+1 = p+s) :
    Bounds (e+1) (2*p) s := by
  obtain ⟨hK, ht, he⟩ := h
  obtain ⟨M, hm⟩ := eventually_atTop.mp he
  let D := 6*K*2^p*(2^26*t)^(2*p)
  let C := max (1+6*K) D
  apply family (C := C)
  filter_upwards [dyadic hK hp j M, eventually_gt_atTop (2^(2^30*t^2))]
    with N hN hn
  let b := Nat.clog 2 N
  obtain ⟨m, hmM, hmb, hbℓ, hlo, hhi⟩ := hN
  obtain ⟨L, f, Ω, i, ne, run, α, hL, hs, hh, hpr, hu, hα⟩ := hm m hmM
  have hb' : 2^30*t^2 < b := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr hn
  have hb : 1 ≤ b := by omega
  have hfit : (4*b+1)*L ≤ N := by
    calc
      _ ≤ 6*b * (K*(2^m)^p*b^j) :=
        Nat.mul_le_mul (by omega) (hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmb j)))
      _ = 6*K*b^(j+1)*(2^m)^p := by ring
      _ ≤ _ := hlo
  have hl : 6*L ≤ 2^b := (Nat.mul_le_mul_right _ (show 6 ≤ 4*b+1 by nlinarith)).trans
    (hfit.trans (Nat.le_pow_clog Nat.one_lt_two N))
  have ha : (2^b : ℝ)⁻¹ ≤ α := by
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (show 2*L ≤ 2^b by omega))).trans hα
  obtain ⟨F, hsbp, hq⟩ := binary_bounds hh hpr ht (hb'.le.trans hbℓ) hb hbℓ hl le_rfl hfit hu ha
  refine ⟨F, hsbp.mono ?_, fun a c hv => hhi.trans_le ?_⟩
  · change b + (4*b+1+1)*(K*m^e) ≤ C * b^(e+1)
    calc
      _ ≤ b * b^e + 6*b*(K*b^e) := Nat.add_le_add
        (Nat.le_mul_of_pos_right _ (pow_pos hb _))
        (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hmb _)))
      _ = (1+6*K) * b^(e+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_left _ _)
  · calc
      _ = 6*K*2^p*(b*2^m)^p*b^s := by
        rw [hj, pow_add, pow_succ (2 : ℕ) m, mul_pow, mul_pow]
        ring
      _ ≤ 6*K*2^p*((2^26*t*(a+c+1))^2)^p*b^s :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hq a c hv) p))
      _ = D * (a+c+1)^(2*p) * b^s := by
        rw [← pow_mul, mul_pow (2^26*t)]
        unfold D
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))

/-- Packed lengths O(ℓ³ log³ ℓ) give QMA cost Ω((N/log N)^(1/6)). -/
theorem packed (h : Encodings K t 3 3 0) : Bounds 1 6 1 :=
  h.bounds (by decide) (by decide)

/-- Field grid lengths O(ℓ² log⁴ ℓ) give QMA cost Ω((N/log³ N)^(1/4)). -/
theorem field_grid (h : Encodings K t 2 4 1) : Bounds 2 4 3 :=
  h.bounds (by decide) (by decide)

/-- Boolean grid lengths O(ℓ² log⁵ ℓ) give QMA cost Ω(N^(1/4)/log N). -/
theorem boolean_grid (h : Encodings K t 2 5 0) : Bounds 1 4 4 :=
  h.bounds (by decide) (by decide)

end
end CommunicationComplexity.QMA
