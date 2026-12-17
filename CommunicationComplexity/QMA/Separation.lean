import CommunicationComplexity.QMA.InnerProduct
import CommunicationComplexity.SBP.Sizes
import CommunicationComplexity.SBP.CommunicationClasses

/-!
# A total SBP family outside QMA

Instantiate the inner product lift with the graph certificate. Choosing
ℓ dyadically makes the result hold at every sufficiently large length.
-/

namespace CommunicationComplexity.QMA
open SBP SBP.Counting ArthurMerlin Filter
noncomputable section

variable {N : ℕ}

private theorem log_half {n : ℕ} (h : 6 ≤ n) : Nat.log 2 n ≤ n/2 := by
  have aux (k : ℕ) (hk : 3 ≤ k) : 2*k+1 ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  exact (Nat.log_le_clog _ _).trans (Nat.clog_le_of_le_pow
    ((show n ≤ 2*(n/2)+1 by omega).trans (aux _ (by omega))))

private theorem dyadic_growth (k : ℕ) (hk : 30 ≤ k) : 24 * (k+1) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private theorem parameters (hN : 2 ^ 800 ≤ N) :
    ∃ ℓ : ℕ, 2 ^ 30 ≤ ℓ ∧ Nat.clog 2 N ≤ ℓ ∧
      2 ^ 12 * Nat.clog 2 N * ℓ ^ 11 ≤ N ∧ N < 2 ^ 24 * Nat.clog 2 N * ℓ ^ 11 := by
  let b := Nat.clog 2 N
  have hn : N ≠ 0 := by omega
  have hl := Nat.le_log_of_pow_le Nat.one_lt_two hN
  have hb₁ : Nat.log 2 N ≤ b := Nat.log_le_clog _ _
  have hb₂ : b ≤ Nat.log 2 N + 1 := Nat.clog_le_of_le_pow
    (Nat.lt_pow_succ_log_self Nat.one_lt_two N).le
  have hb := log_half (n := b) (by omega)
  let p := (Nat.log 2 N - Nat.log 2 b - 13) / 11
  have hp : 30 ≤ p := by unfold p; omega
  refine ⟨2^p, Nat.pow_le_pow_right (by decide) hp,
    (show b ≤ 24*(p+1) by unfold p; omega).trans (dyadic_growth p hp), ?_, ?_⟩
  · refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.lt_pow_succ_log_self Nat.one_lt_two b).le)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show 12 + (Nat.log 2 b).succ + p*11 ≤ Nat.log 2 N
      by unfold p; omega)).trans (Nat.pow_log_le_self 2 hn)
  · refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_log_le_self 2 (show b ≠ 0 by omega))))
    rw [← pow_mul, ← pow_add, ← pow_add]
    exact (Nat.lt_pow_succ_log_self Nat.one_lt_two N).trans_le
      (Nat.pow_le_pow_right (by decide) (show (Nat.log 2 N).succ ≤ 24 + Nat.log 2 b + p*11 by
        unfold p; omega))

private theorem threshold {b ℓ : ℕ} (hpos : 0 < ℓ) (hL : 6 * length ℓ ≤ 2^b) :
    (2 ^ b : ℝ)⁻¹ ≤ 1 / ((ℓ : ℝ) + checks ℓ) := by
  rw [← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have hl := length_ge ℓ
  have hc := checks_le ℓ
  exact_mod_cast (show ℓ + checks ℓ ≤ 2^b by nlinarith)

set_option synthInstance.maxSize 2048 in
/-- The single-copy bound at the draft's block width 100 ⌈log₂(2L)⌉,
for the concrete graph certificate on ℓ² raw bits. -/
theorem counting_ip {ℓ : ℕ} [NeZero ℓ] (hℓ : 2^30 ≤ ℓ) :
    let F := ipLift (100 * Nat.clog 2 (2 * length ℓ)) (answer ℓ)
    HasSBPProtocol (Problem.total F) (5000 * Nat.clog 2 ℓ) ∧
    ∀ a c, HasQMAProtocol F a c → Nat.clog 2 ℓ * ℓ ≤ (2^26 * (a+c+1))^2 := by
  classical
  intro F
  let b := Nat.clog 2 (6 * length ℓ)
  let w := Nat.clog 2 (2 * length ℓ)
  have hpos : 0 < ℓ := by omega
  have hl : ℓ ≤ length ℓ := (show ℓ ≤ ℓ^2 by nlinarith).trans (length_ge ℓ)
  have hx : 30 ≤ Nat.log 2 ℓ := Nat.le_log_of_pow_le Nat.one_lt_two hℓ
  have hy := hx.trans (Nat.log_le_clog _ _)
  have hz : Nat.clog 2 ℓ ≤ w := Nat.clog_mono_right _ (by omega)
  have hw : w ≤ b := Nat.clog_mono_right _ (by omega)
  have hb : b ≤ w + 2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have he : 2 * length ℓ ≤ 2^w := Nat.le_pow_clog Nat.one_lt_two _
    omega
  have hb' : b ≤ 12 * Nat.clog 2 ℓ := by
    refine le_trans (b := 11 + Nat.clog 2 ℓ * 11) (Nat.clog_le_of_le_pow ?_) (by omega)
    rw [pow_add, pow_mul]
    have hs := Nat.mul_le_mul_left 6 (length_le hpos)
    exact hs.trans (by
      rw [← mul_assoc]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _))
  have hbℓ : b ≤ ℓ := by
    have hc : Nat.clog 2 ℓ ≤ Nat.log 2 ℓ + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le
    exact (show b ≤ 24 * (Nat.log 2 ℓ + 1) by omega).trans
      ((dyadic_growth _ hx).trans (Nat.pow_log_le_self 2 hpos.ne'))
  have hL : 6 * length ℓ ≤ 2^b := Nat.le_pow_clog Nat.one_lt_two _
  refine ⟨(ip_upper (w := 100*w) (answer_upper ℓ) (threshold hpos hL)).mono (by omega),
    fun a c h => ?_⟩
  have he := ip_lower (t := 1) honest
    (by simpa only [one_mul] using
      (fun (d : ℕ) (hd : d ≤ ℓ / 32) => private_run_of_le hd))
    (by decide) (by simpa using hℓ) (show 1 ≤ b by omega) hbℓ hL
    (show 4*b+1 ≤ 100*w by omega) h
  rw [mul_one] at he
  exact (Nat.mul_le_mul_right _ (hz.trans hw)).trans he

set_option synthInstance.maxSize 2048 in
/-- Quantitative separation with the explicit graph-and-share encoding.
The cost is at least order N^(1/22) (log N)^(5/11). -/
theorem communication_bounds (hN : 2 ^ 800 ≤ N) :
    ∃ F : Word N → Word N → Bool,
      HasSBPProtocol (Problem.total F) (18 * Nat.clog 2 N) ∧
      ∀ a c, HasQMAProtocol F a c → N * (Nat.clog 2 N)^10 < (2^28 * (a+c+1))^22 := by
  classical
  let b := Nat.clog 2 N
  have hb : 800 ≤ b := (Nat.le_log_of_pow_le Nat.one_lt_two hN).trans (Nat.log_le_clog _ _)
  obtain ⟨ℓ, hℓ, hbℓ, hlo, hhi⟩ := parameters hN
  have hpos : 0 < ℓ := by omega
  let : NeZero ℓ := ⟨hpos.ne'⟩
  have hn : (4*b+1)*length ℓ ≤ N := by
    refine le_trans (Nat.mul_le_mul_left _ (length_le hpos)) (le_trans ?_ hlo)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (show (4*b+1)*224 ≤ 2^12*b by omega)
  have hL : 6 * length ℓ ≤ 2 ^ b :=
    (Nat.mul_le_mul_right _ (show 6 ≤ 4*b+1 by omega)).trans
      (hn.trans (Nat.le_pow_clog Nat.one_lt_two N))
  have hα := threshold hpos hL
  obtain ⟨F, hs, hq⟩ := binary_bounds (t := 1) honest
    (by simpa only [one_mul] using
      (fun (d : ℕ) (hd : d ≤ ℓ / 32) => private_run_of_le hd))
    (by decide) (by simpa using hℓ) (show 1 ≤ b by omega) hbℓ hL le_rfl hn (answer_upper ℓ) hα
  refine ⟨F, hs.mono (show b + (4*b+1+1)*4 ≤ 18*b by omega), fun a c h => ?_⟩
  have he := hq a c h
  rw [mul_one] at he
  calc
    _ < 2^24 * b * ℓ^11 * b^10 :=
      Nat.mul_lt_mul_of_pos_right hhi (pow_pos (by omega : 0 < b) _)
    _ = 2^24 * (b * ℓ)^11 := by ring
    _ ≤ 2^24 * ((2^26 * (a+c+1))^2)^11 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)
    _ ≤ _ := by
      rw [← pow_mul, mul_pow, mul_pow (2^28), ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)

/-- Polylogarithmic combined proof length and communication. -/
def InQMA (F : Family) : Prop :=
  ∃ C k : ℕ, ∀ᶠ N in atTop,
    ∃ a c, a + c ≤ C * Nat.clog 2 N ^ k ∧ HasQMAProtocol (F N) a c

/-- A single family defeats each fixed polylogarithmic budget at every
sufficiently large input length. -/
theorem communication_hard_family :
    ∃ F : Family, InSBP F ∧
      ∀ C k : ℕ, ∀ᶠ N in atTop, ∀ a c, HasQMAProtocol (F N) a c →
        C * Nat.clog 2 N ^ k < a + c := by
  have hex (N : ℕ) : ∃ F : Word N → Word N → Bool, 2 ^ 800 ≤ N →
      HasSBPProtocol (Problem.total F) (18 * Nat.clog 2 N) ∧
      ∀ a c, HasQMAProtocol F a c → N * (Nat.clog 2 N)^10 < (2^28 * (a+c+1))^22 := by
    by_cases h : 2 ^ 800 ≤ N
    · obtain ⟨F, hf⟩ := communication_bounds h
      exact ⟨F, fun _ => hf⟩
    exact ⟨fun _ _ => false, fun hN => (h hN).elim⟩
  choose F h using hex
  refine ⟨F, ⟨18, 1, ?_⟩, fun C k => ?_⟩
  · filter_upwards [eventually_ge_atTop (2 ^ 800)] with N hN
    rw [pow_one]
    exact (h N hN).1
  · filter_upwards [eventually_ge_atTop (2 ^ 800), eventually_gt_atTop 1,
      eventually_polylog_lt ((2^28 * (C+1))^22) (k*22)] with N hN hn hsmall
    intro a c ha
    by_contra! hc
    have hp := Nat.clog_pos Nat.one_lt_two hn
    have hl : 1 ≤ Nat.clog 2 N ^ k := Nat.one_le_pow _ _ hp
    have hb : a+c+1 ≤ (C+1) * Nat.clog 2 N ^ k := by rw [add_mul]; omega
    have he := ((h N hN).2 a c ha).trans_le
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hb) _)
    rw [← mul_assoc, mul_pow, ← pow_mul] at he
    exact (he.trans hsmall).not_ge (Nat.le_mul_of_pos_right N (pow_pos hp _))

/-- **SBP communication is not contained in QMA on total Boolean functions.** -/
theorem exists_inSBP_not_inQMA : ∃ F : Family, InSBP F ∧ ¬ InQMA F := by
  obtain ⟨F, hF, hh⟩ := communication_hard_family
  refine ⟨F, hF, ?_⟩
  rintro ⟨C, k, h⟩
  obtain ⟨_, ⟨a, c, hac, ha⟩, hn⟩ := (h.and (hh C k)).exists
  exact (hn a c ha).not_ge hac

end
end CommunicationComplexity.QMA
