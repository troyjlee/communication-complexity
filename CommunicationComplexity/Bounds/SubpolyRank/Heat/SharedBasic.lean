import CommunicationComplexity.Bounds.SubpolyRank.Heat.Pins
import CommunicationComplexity.Bounds.SubpolyRank.Heat.ProductRule

/-!
# Tools for the correction `S` of §3.3

Facts about the Fock model of `Heat/FockModel.lean` used for the correction for shared arguments
(Luo, §3.3, source lines 375–414): the bound on `S` (`sharedSmallStep`, `Heat/SharedSmall.lean`)
and (3.8) (`Heat/Shared.lean`).

* `fock_gw_mul`: insertion is the Fock adjoint of the ordered derivative,
  `⟨g^ι a, b⟩ = ⟨a, ∂_ι b⟩`; `sum_fock_sq_le`: Cauchy–Schwarz for the Fock form.
* `fockSq_ins_le`: the insertion bound of source lines 316–320, `‖∑_ι g^ι Z_ι‖² ≤ d^h ∑_ι ‖Z_ι‖²`
  when the left side has degree at most `d` (the paper's `(2D)^{h/2}` for `d = 2D`). It is
  derived from Lemma 3.2 with `q = 1` (`sum_fockSq_dw_mul_le`) by the adjoint relation, as the
  milestone-0 report suggests (F13).
* `SqBound M c`: the matrix `M` has squared operator norm at most `c`. `sum_fockSq_apply_le`
  applies such a matrix to one index of a family of polynomials (the "partial operator" lemma);
  `sqBound_pi` multiplies bounds under tensor products; `sqBound_mul` is the hypothesis that
  multiplication on `V⁺` has norm at most four, and `sqBound_mu0_pow` gives `‖μ₀^{⊗h}‖ ≤ 4^h`.
* `sig A h P Q = Σ_h(P, Q) = ⟨g^{⊗h}, μ₀^{⊗h}(∇^h P ⊗ ∇^h Q)⟩`, written with the linear
  polynomials `m_{ik} = ⟨g, μ₀(e_i ⊗ e_k)⟩` (`mlin`) as `∑_{k,k'} (∏_r m_{k_r k'_r}) ∂_k P ∂_{k'} Q`;
  `S = ∑_{h=1}^{D} ζ^{-h/2}/h! Σ_h(f, f)` (`sFock_eq`). `fockSq_sig_le` bounds `‖Σ_h(P, Q)‖²`
  by `d^h 16^h ∑_{k,k'} ‖∂_k P ∂_{k'} Q‖²`.
* `sum_mono_le`, `norm_embH_sq_le`, `norm_embH_sq`: the normalized coordinates capture at most
  the Fock norm, and all of it in degree at most `2D`.
-/

namespace CommunicationComplexity.SubpolyRank.Heat.Shared

open MvPolynomial Finset
open scoped InnerProductSpace

variable {n : ℕ}

/-! ### The Fock form: adjoints, norms, Cauchy–Schwarz -/

/-- `fockSq` as a weighted sum of squares over any finite set containing the support. -/
theorem fockSq_eq_sum {p : Pol n} {s : Finset (Fin n →₀ ℕ)} (hs : p.support ⊆ s) :
    fockSq p = ∑ α ∈ s, (mfact α : ℝ) * p.coeff α ^ 2 := by
  rw [fockSq, fock_eq_left hs]
  exact Finset.sum_congr rfl fun α _ => by ring

/-- `⟨g^ι a, b⟩ = ⟨a, ∂_ι b⟩`: insertion is the Fock adjoint of the ordered derivative. -/
theorem fock_gw_mul {h : ℕ} (ι : Fin h → Fin n) (a b : Pol n) :
    fock (gw ι * a) b = fock a (dw ι b) := by
  induction h generalizing a b with
  | zero => simp [gw]
  | succ h ih =>
    rw [gw, Fin.prod_univ_succ, mul_assoc, fock_X_mul]
    have e : ∏ r : Fin h, X (ι r.succ) = gw (Fin.tail ι) := rfl
    rw [e, ih, dw_succ ι b, dw_pderiv]

/-- Cauchy–Schwarz for the Fock form, summed over a finite family. -/
theorem sum_fock_sq_le {κ : Type*} [Fintype κ] (a b : κ → Pol n) :
    (∑ i, fock (a i) (b i)) ^ 2 ≤ (∑ i, fockSq (a i)) * ∑ i, fockSq (b i) := by
  classical
  set s : Finset (Fin n →₀ ℕ) := univ.biUnion fun i => (a i).support ∪ (b i).support
  have ha : ∀ i, (a i).support ⊆ s := fun i =>
    subset_union_left.trans (subset_biUnion_of_mem (fun i => (a i).support ∪ (b i).support)
      (mem_univ i))
  have hb : ∀ i, (b i).support ⊆ s := fun i =>
    subset_union_right.trans (subset_biUnion_of_mem (fun i => (a i).support ∪ (b i).support)
      (mem_univ i))
  have e1 : ∑ i, fock (a i) (b i) = ∑ x ∈ (univ : Finset κ) ×ˢ s,
      (√(mfact x.2 : ℝ) * (a x.1).coeff x.2) * (√(mfact x.2 : ℝ) * (b x.1).coeff x.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fock_eq_left (ha i)]
    refine Finset.sum_congr rfl fun α _ => ?_
    have := Real.mul_self_sqrt (mfact_pos α).le
    linear_combination (a i).coeff α * (b i).coeff α * this.symm
  have e2 : ∀ c : κ → Pol n, (∀ i, (c i).support ⊆ s) → ∑ i, fockSq (c i) =
      ∑ x ∈ (univ : Finset κ) ×ˢ s, (√(mfact x.2 : ℝ) * (c x.1).coeff x.2) ^ 2 := by
    intro c hc
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fockSq_eq_sum (hc i)]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [mul_pow, Real.sq_sqrt (mfact_pos α).le]
  rw [e1, e2 a ha, e2 b hb]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- `∑_ι ‖∂_ι p‖² ≤ d^h ‖p‖²` for `deg p ≤ d`. -/
theorem sum_fockSq_dw_le {p : Pol n} {d : ℕ} (hp : p.totalDegree ≤ d) (h : ℕ) :
    ∑ ι : Fin h → Fin n, fockSq (dw ι p) ≤ (d : ℝ) ^ h * fockSq p := by
  have := sum_fockSq_dw_mul_le (degLT_of_totalDegree_le hp) (1 : Pol n) h
  simp only [mul_one] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (fockSq_nonneg p))
  exact_mod_cast Nat.descFactorial_le_pow d h

/-- **Insertion** (the paper's "Gaussian insertion", lines 316–320): if
`p = ∑_ι g^ι Z_ι` has degree at most `d`, then `‖p‖² ≤ d^h ∑_ι ‖Z_ι‖²`. -/
theorem fockSq_ins_le {h d : ℕ} (Z : (Fin h → Fin n) → Pol n)
    (hp : (∑ ι, gw ι * Z ι).totalDegree ≤ d) :
    fockSq (∑ ι, gw ι * Z ι) ≤ (d : ℝ) ^ h * ∑ ι, fockSq (Z ι) := by
  set p := ∑ ι, gw ι * Z ι
  have e : fockSq p = ∑ ι, fock (Z ι) (dw ι p) := by
    rw [fockSq]
    conv_lhs => rw [show p = ∑ ι, gw ι * Z ι from rfl]
    rw [fock_sum_left]
    exact Finset.sum_congr rfl fun ι _ => fock_gw_mul ι (Z ι) p
  have cs := sum_fock_sq_le Z (fun ι => dw ι p)
  have hd := sum_fockSq_dw_le hp h
  rw [← e] at cs
  have h0 := fockSq_nonneg p
  have hZ : 0 ≤ ∑ ι, fockSq (Z ι) := Finset.sum_nonneg fun ι _ => fockSq_nonneg _
  have hdh : (0 : ℝ) ≤ (d : ℝ) ^ h := by positivity
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have : fockSq p ^ 2 ≤ fockSq p * ((d : ℝ) ^ h * ∑ ι, fockSq (Z ι)) := by
      calc fockSq p ^ 2 ≤ (∑ ι, fockSq (Z ι)) * ∑ ι, fockSq (dw ι p) := cs
        _ ≤ (∑ ι, fockSq (Z ι)) * ((d : ℝ) ^ h * fockSq p) := mul_le_mul_of_nonneg_left hd hZ
        _ = fockSq p * ((d : ℝ) ^ h * ∑ ι, fockSq (Z ι)) := by ring
    nlinarith

/-! ### Linear maps of bounded norm acting on families of polynomials -/

/-- The matrix `M` (inputs `β`, outputs `γ`) has squared operator norm at most `c`. -/
def SqBound {β γ : Type*} [Fintype β] [Fintype γ] (M : β → γ → ℝ) (c : ℝ) : Prop :=
  ∀ x : β → ℝ, ∑ g, (∑ b, M b g * x b) ^ 2 ≤ c * ∑ b, x b ^ 2

/-- A matrix of squared norm at most `c` acting on the index `β` of a family of polynomials
(the other index `ω` carried along) multiplies the summed squared Fock norm by at most `c`. -/
theorem sum_fockSq_apply_le {β γ ω : Type*} [Fintype β] [Fintype γ] [Fintype ω]
    {M : β → γ → ℝ} {c : ℝ} (hM : SqBound M c) (F : β → ω → Pol n) :
    ∑ g, ∑ w, fockSq (∑ b, M b g • F b w) ≤ c * ∑ b, ∑ w, fockSq (F b w) := by
  classical
  set s : Finset (Fin n →₀ ℕ) := univ.biUnion fun bw : β × ω => (F bw.1 bw.2).support
  have hs : ∀ b w, (F b w).support ⊆ s := fun b w =>
    subset_biUnion_of_mem (fun bw : β × ω => (F bw.1 bw.2).support) (mem_univ (b, w))
  have hs' : ∀ g w, (∑ b, M b g • F b w).support ⊆ s := fun g w => by
    refine (MvPolynomial.support_sum).trans ?_
    refine Finset.biUnion_subset.mpr fun b _ => ?_
    exact (support_smul).trans (hs b w)
  simp only [fun g w => fockSq_eq_sum (hs' g w), fun b w => fockSq_eq_sum (hs b w),
    coeff_sum, coeff_smul, smul_eq_mul]
  calc ∑ g, ∑ w, ∑ α ∈ s, (mfact α : ℝ) * (∑ b, M b g * (F b w).coeff α) ^ 2
      = ∑ w, ∑ α ∈ s, ∑ g, (mfact α : ℝ) * (∑ b, M b g * (F b w).coeff α) ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_comm
    _ ≤ ∑ w, ∑ α ∈ s, ∑ b, c * ((mfact α : ℝ) * (F b w).coeff α ^ 2) := by
        refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun α _ => ?_
        have := hM (fun b => (F b w).coeff α)
        have hm := (mfact_pos α).le
        calc ∑ g, (mfact α : ℝ) * (∑ b, M b g * (F b w).coeff α) ^ 2
            = (mfact α : ℝ) * ∑ g, (∑ b, M b g * (F b w).coeff α) ^ 2 := by rw [Finset.mul_sum]
          _ ≤ (mfact α : ℝ) * (c * ∑ b, (F b w).coeff α ^ 2) :=
              mul_le_mul_of_nonneg_left this hm
          _ = ∑ b, c * ((mfact α : ℝ) * (F b w).coeff α ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ w, ∑ b, ∑ α ∈ s, c * ((mfact α : ℝ) * (F b w).coeff α ^ 2) :=
        Finset.sum_congr rfl fun w _ => Finset.sum_comm
    _ = ∑ b, ∑ w, ∑ α ∈ s, c * ((mfact α : ℝ) * (F b w).coeff α ^ 2) := Finset.sum_comm
    _ = c * ∑ b, ∑ w, ∑ α ∈ s, (mfact α : ℝ) * (F b w).coeff α ^ 2 := by
        simp only [Finset.mul_sum]

theorem sqBound_mono {β γ : Type*} [Fintype β] [Fintype γ] {M : β → γ → ℝ} {c c' : ℝ}
    (hM : SqBound M c) (hc : c ≤ c') : SqBound M c' := fun x =>
  (hM x).trans (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Reindexing the inputs by an equivalence. -/
theorem SqBound.equiv {β β' γ : Type*} [Fintype β] [Fintype β'] [Fintype γ] {M : β → γ → ℝ}
    {c : ℝ} (hM : SqBound M c) (e : β' ≃ β) : SqBound (fun b' g => M (e b') g) c := by
  intro x
  have h := hM (fun b => x (e.symm b))
  have e1 : ∀ g, ∑ b', M (e b') g * x b' = ∑ b, M b g * x (e.symm b) := fun g =>
    Fintype.sum_equiv e _ _ fun b' => by simp
  have e2 : ∑ b', x b' ^ 2 = ∑ b, x (e.symm b) ^ 2 :=
    Fintype.sum_equiv e _ _ fun b' => by simp
  simp only [e1, e2]
  exact h

/-- Splitting a function on `Fin (h + 1)` into its value at `0` and its tail. -/
theorem sum_cons {M : Type*} [AddCommMonoid M] {δ : Type*} [Fintype δ] {h : ℕ}
    (F : (Fin (h + 1) → δ) → M) :
    ∑ k, F k = ∑ a, ∑ k : Fin h → δ, F (Fin.cons a k) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => δ)) _ _ fun x => rfl).symm

/-- Tensor products of matrices: the squared norm bounds multiply. -/
theorem sqBound_pi {β γ : Type*} [Fintype β] [Fintype γ] {h : ℕ} (M : Fin h → β → γ → ℝ)
    (c : Fin h → ℝ) (hM : ∀ r, SqBound (M r) (c r)) (hc : ∀ r, 0 ≤ c r) :
    SqBound (fun (k : Fin h → β) (ι : Fin h → γ) => ∏ r, M r (k r) (ι r)) (∏ r, c r) := by
  induction h with
  | zero =>
    intro x
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fintype.sum_unique]
    exact le_rfl
  | succ h ih =>
    intro x
    set y : β → (Fin h → γ) → ℝ := fun b ι' =>
      ∑ k' : Fin h → β, (∏ r : Fin h, M r.succ (k' r) (ι' r)) * x (Fin.cons b k')
    have hy := ih (fun r => M r.succ) (fun r => c r.succ) (fun r => hM r.succ)
      (fun r => hc r.succ)
    have e1 : ∀ a ι', ∑ k : Fin (h + 1) → β,
        (∏ r, M r (k r) ((Fin.cons a ι' : Fin (h + 1) → γ) r)) * x k =
        ∑ b, M 0 b a * y b ι' := by
      intro a ι'
      rw [sum_cons]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    calc ∑ ι : Fin (h + 1) → γ, (∑ k : Fin (h + 1) → β, (∏ r, M r (k r) (ι r)) * x k) ^ 2
        = ∑ ι' : Fin h → γ, ∑ a, (∑ b, M 0 b a * y b ι') ^ 2 := by
          rw [sum_cons, Finset.sum_comm]
          exact Finset.sum_congr rfl fun ι' _ => Finset.sum_congr rfl fun a _ => by rw [e1]
      _ ≤ ∑ ι' : Fin h → γ, c 0 * ∑ b, y b ι' ^ 2 :=
          Finset.sum_le_sum fun ι' _ => hM 0 (fun b => y b ι')
      _ = c 0 * ∑ b, ∑ ι' : Fin h → γ, y b ι' ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ c 0 * ∑ b, (∏ r : Fin h, c r.succ) * ∑ k' : Fin h → β, x (Fin.cons b k') ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hy (fun k' => x (Fin.cons b k')))
            (hc 0)
      _ = (∏ r, c r) * ∑ k, x k ^ 2 := by
          rw [Fin.prod_univ_succ, sum_cons (fun k => x k ^ 2), ← Finset.mul_sum, mul_assoc]

/-- Multiplication `V⁺ ⊗ V⁺ → V⁺` has squared norm at most `16` (the hypothesis on `V⁺`). -/
theorem sqBound_mul (A : HeatAlg n) :
    SqBound (fun (p : Option (Fin n) × Option (Fin n)) (k : Option (Fin n)) => A.c p.1 p.2 k)
      16 := by
  intro x
  have h := A.norm_mul_le (WithLp.toLp 2 x)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
  have h16 : (4 : ℝ) ^ 2 = 16 := by norm_num
  rw [h16] at h2
  simpa only [mul_comm] using h2

/-- Masking inputs does not increase the norm. -/
theorem SqBound.mask {β γ : Type*} [Fintype β] [Fintype γ] {M : β → γ → ℝ} {c : ℝ}
    (hM : SqBound M c) (hc : 0 ≤ c) (P : β → Prop) [DecidablePred P] :
    SqBound (fun b g => if P b then M b g else 0) c := by
  intro x
  have h := hM (fun b => if P b then x b else 0)
  have e1 : ∀ g, ∑ b, (if P b then M b g else 0) * x b =
      ∑ b, M b g * (if P b then x b else 0) := fun g =>
    Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  simp only [e1]
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) hc)
  split_ifs <;> simp [sq_nonneg]

/-- Restricting inputs and outputs along injections does not increase the norm. -/
theorem SqBound.comap {β γ β' γ' : Type*} [Fintype β] [Fintype γ] [Fintype β'] [Fintype γ']
    [DecidableEq β] {M : β → γ → ℝ} {c : ℝ} (hM : SqBound M c) (e : β' ↪ β) (f : γ' ↪ γ) :
    SqBound (fun b' g' => M (e b') (f g')) c := by
  classical
  intro x
  set x' : β → ℝ := fun b => ∑ b', if e b' = b then x b' else 0
  have hx' : ∀ b', x' (e b') = x b' := fun b' => by
    simp only [x']
    rw [Finset.sum_eq_single b']
    · simp
    · intro b'' _ hb; simp [e.injective.ne hb]
    · simp
  have e1 : ∀ g, ∑ b, M b g * x' b = ∑ b', M (e b') g * x b' := fun g => by
    simp only [x', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_eq_single (e b')]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have e2 : ∑ b, x' b ^ 2 = ∑ b', x b' ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
    · rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun b' _ => by rw [hx']
    · intro b _ hb
      have : x' b = 0 := by
        simp only [x']
        refine Finset.sum_eq_zero fun b' _ => ?_
        have : e b' ≠ b := fun h => hb (Finset.mem_map.mpr ⟨b', Finset.mem_univ _, h⟩)
        simp [this]
      rw [this]; ring
  have h := hM x'
  rw [e2] at h
  refine le_trans ?_ h
  calc ∑ g', (∑ b', M (e b') (f g') * x b') ^ 2 = ∑ g ∈ Finset.univ.map f,
        (∑ b, M b g * x' b) ^ 2 := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun g' _ => by rw [e1]
    _ ≤ ∑ g, (∑ b, M b g * x' b) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

/-- The pairs of `V`-coordinates inside `V⁺ × V⁺`. -/
def embSomeSome : Fin n × Fin n ↪ Option (Fin n) × Option (Fin n) where
  toFun p := (some p.1, some p.2)
  inj' p q h := by
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact Prod.ext h.1 h.2

/-- The `V`-coordinates inside `V⁺`. -/
def embSome : Fin n ↪ Option (Fin n) := ⟨some, Option.some_injective _⟩

/-- `μ₀ : V ⊗ V → V` has squared norm at most `16`. -/
theorem sqBound_mu0 (A : HeatAlg n) :
    SqBound (fun (p : Fin n × Fin n) (k : Fin n) => A.c (some p.1) (some p.2) (some k)) 16 := by
  intro x
  exact (sqBound_mul A).comap embSomeSome embSome x

/-- `μ₀^{⊗h}`, with the two inputs of each slot given as two words. -/
theorem sqBound_mu0_pow (A : HeatAlg n) (h : ℕ) :
    SqBound (fun (kk : (Fin h → Fin n) × (Fin h → Fin n)) (ι : Fin h → Fin n) =>
      ∏ r, A.c (some (kk.1 r)) (some (kk.2 r)) (some (ι r))) (16 ^ h) := by
  have := (sqBound_pi (fun _ : Fin h => fun (p : Fin n × Fin n) (k : Fin n) =>
    A.c (some p.1) (some p.2) (some k)) (fun _ => 16) (fun _ => sqBound_mu0 A)
    (fun _ => by norm_num)).equiv (Equiv.arrowProdEquivProdArrow (Fin h) (fun _ => Fin n)
      (fun _ => Fin n)).symm
  simpa using this

/-! ### The bilinear forms `Σ_h` of the correction `S` -/

/-- `m_{ik} = ⟨g, μ₀(e_i ⊗ e_k)⟩`, a linear polynomial. -/
noncomputable def mlin (A : HeatAlg n) (i k : Fin n) : Pol n :=
  ∑ ι, A.c (some i) (some k) (some ι) • X ι

/-- The bilinear form of order `h` in the definition of `S` (source line 379):
`Σ_h(P, Q) = ⟨g^{⊗h}, μ₀^{⊗h}(∇^h P ⊗ ∇^h Q)⟩ = ∑_{k,k'} (∏_r m_{k_r k'_r}) ∂_k P ∂_{k'} Q`. -/
noncomputable def sig (A : HeatAlg n) (h : ℕ) (P Q : Pol n) : Pol n :=
  ∑ k : Fin h → Fin n, ∑ k' : Fin h → Fin n, (∏ r, mlin A (k r) (k' r)) * (dw k P * dw k' Q)

theorem prod_smul_X {h : ℕ} (a : Fin h → ℝ) (ι : Fin h → Fin n) :
    ∏ r, (a r • X (ι r) : Pol n) = (∏ r, a r) • gw ι := by
  simp only [smul_eq_C_mul, Finset.prod_mul_distrib, map_prod, gw]

theorem prod_mlin (A : HeatAlg n) {h : ℕ} (k k' : Fin h → Fin n) :
    ∏ r, mlin A (k r) (k' r) =
      ∑ ι : Fin h → Fin n, (∏ r, A.c (some (k r)) (some (k' r)) (some (ι r))) • gw ι := by
  classical
  simp only [mlin]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun ι _ => prod_smul_X _ ι

/-- `Σ_h` in insertion form: `Σ_h(P, Q) = ∑_ι g^ι Z_ι` with `Z = μ₀^{⊗h}(∇^h P ⊗ ∇^h Q)`. -/
theorem sig_eq_ins (A : HeatAlg n) (h : ℕ) (P Q : Pol n) :
    sig A h P Q = ∑ ι : Fin h → Fin n, gw ι * ∑ k : Fin h → Fin n, ∑ k' : Fin h → Fin n,
      (∏ r, A.c (some (k r)) (some (k' r)) (some (ι r))) • (dw k P * dw k' Q) := by
  simp only [sig, prod_mlin, Finset.sum_mul, Finset.mul_sum]
  calc ∑ k : Fin h → Fin n, ∑ k' : Fin h → Fin n, ∑ ι : Fin h → Fin n,
        (∏ r, A.c (some (k r)) (some (k' r)) (some (ι r))) • gw ι * (dw k P * dw k' Q)
      = ∑ k : Fin h → Fin n, ∑ ι : Fin h → Fin n, ∑ k' : Fin h → Fin n,
        (∏ r, A.c (some (k r)) (some (k' r)) (some (ι r))) • gw ι * (dw k P * dw k' Q) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = _ := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun ι _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun k' _ => ?_
        rw [smul_mul_assoc, mul_smul_comm]

theorem mlin_comm (A : HeatAlg n) (i k : Fin n) : mlin A i k = mlin A k i := by
  simp only [mlin, A.comm (some i) (some k)]

theorem sig_symm (A : HeatAlg n) (h : ℕ) (P Q : Pol n) : sig A h P Q = sig A h Q P := by
  unfold sig
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  rw [mul_comm (dw k' P)]
  congr 1
  exact Finset.prod_congr rfl fun r _ => mlin_comm A _ _

theorem sig_add_left (A : HeatAlg n) (h : ℕ) (P P' Q : Pol n) :
    sig A h (P + P') Q = sig A h P Q + sig A h P' Q := by
  simp only [sig, dw_add, add_mul, mul_add, Finset.sum_add_distrib]

theorem sig_smul_left (A : HeatAlg n) (h : ℕ) (c : ℝ) (P Q : Pol n) :
    sig A h (c • P) Q = c • sig A h P Q := by
  simp only [sig, dw_smul, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]

theorem sig_zero_left (A : HeatAlg n) (h : ℕ) (Q : Pol n) : sig A h 0 Q = 0 := by
  simpa using sig_smul_left A h 0 0 Q

theorem sig_sum_left (A : HeatAlg n) (h : ℕ) {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (P : ι → Pol n) (Q : Pol n) :
    sig A h (∑ i ∈ s, w i • P i) Q = ∑ i ∈ s, w i • sig A h (P i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sig_zero_left]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, sig_add_left, sig_smul_left, ih]

theorem sig_add_right (A : HeatAlg n) (h : ℕ) (P Q Q' : Pol n) :
    sig A h P (Q + Q') = sig A h P Q + sig A h P Q' := by
  rw [sig_symm, sig_add_left, sig_symm, sig_symm A h Q']

theorem sig_smul_right (A : HeatAlg n) (h : ℕ) (c : ℝ) (P Q : Pol n) :
    sig A h P (c • Q) = c • sig A h P Q := by
  rw [sig_symm, sig_smul_left, sig_symm]

/-! ### Degrees -/

theorem totalDegree_gw {h : ℕ} (ι : Fin h → Fin n) : (gw ι).totalDegree ≤ h := by
  unfold gw
  exact (totalDegree_finsetProd _ _).trans (by simp)

theorem totalDegree_dw {p : Pol n} {d : ℕ} (hp : p.totalDegree ≤ d) {h : ℕ}
    (ι : Fin h → Fin n) : (dw ι p).totalDegree ≤ d - h := by
  apply Finset.sup_le
  exact fun α hα => Nat.le_of_lt_succ (degLT_dw_sub (degLT_of_totalDegree_le hp) ι α hα)

theorem totalDegree_pderiv_le (p : Pol n) (i : Fin n) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  have := totalDegree_dw (le_refl p.totalDegree) (Fin.cons i Fin.elim0 : Fin 1 → Fin n)
  rw [dw_cons, dw_zero] at this
  omega

theorem totalDegree_mlin (A : HeatAlg n) (i k : Fin n) : (mlin A i k).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun ι _ =>
    (totalDegree_smul_le _ _).trans (by rw [totalDegree_X])

theorem dw_eq_zero_of_lt {p : Pol n} {d h : ℕ} (hp : p.totalDegree ≤ d) (hd : d < h)
    (ι : Fin h → Fin n) : dw ι p = 0 :=
  dw_eq_zero ((degLT_of_totalDegree_le hp).mono hd) ι

theorem totalDegree_sig (A : HeatAlg n) (h : ℕ) {P Q : Pol n} {a b : ℕ}
    (hP : P.totalDegree ≤ a) (hQ : Q.totalDegree ≤ b) :
    (sig A h P Q).totalDegree ≤ a + b - h := by
  refine totalDegree_finsetSum_le fun k _ => totalDegree_finsetSum_le fun k' _ => ?_
  by_cases ha : a < h
  · rw [dw_eq_zero_of_lt hP ha, zero_mul, mul_zero]; simp
  by_cases hb : b < h
  · rw [dw_eq_zero_of_lt hQ hb k', mul_zero, mul_zero]; simp
  have h1 : (∏ r, mlin A (k r) (k' r)).totalDegree ≤ h :=
    (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun r _ => totalDegree_mlin A _ _).trans (by simp))
  refine (totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add h1 ((totalDegree_mul _ _).trans
    (Nat.add_le_add (totalDegree_dw hP k) (totalDegree_dw hQ k')))).trans ?_
  omega

/-! ### The bound on `Σ_h` (Lemma 3.2, `μ₀^{⊗h}` and insertion) -/

/-- `‖Σ_h(P, Q)‖² ≤ d^h 16^h ∑_{k,k'} ‖∂_k P ∂_{k'} Q‖²` when `Σ_h(P, Q)` has degree at most
`d`. -/
theorem fockSq_sig_le (A : HeatAlg n) (h : ℕ) (P Q : Pol n) {d : ℕ}
    (hd : (sig A h P Q).totalDegree ≤ d) :
    fockSq (sig A h P Q) ≤ (d : ℝ) ^ h * 16 ^ h *
      ∑ k : Fin h → Fin n, ∑ k' : Fin h → Fin n, fockSq (dw k P * dw k' Q) := by
  rw [sig_eq_ins] at hd ⊢
  refine (fockSq_ins_le _ hd).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := sum_fockSq_apply_le (sqBound_mu0_pow A h)
    (fun kk (_ : Unit) => dw kk.1 P * dw kk.2 Q)
  simp only [Fintype.sum_unique, Fintype.sum_prod_type] at this
  exact this

/-! ### Normalized coordinates -/

/-- The coordinates of degree at most `d` capture at most the Fock norm. -/
theorem sum_mono_le (d : ℕ) (p : Pol n) :
    ∑ α : Mono n d, (mfact α.1 : ℝ) * p.coeff α.1 ^ 2 ≤ fockSq p := by
  classical
  set e : Mono n d ↪ (Fin n →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
  rw [fockSq_eq_sum (s := Finset.univ.map e ∪ p.support) subset_union_right]
  calc ∑ α : Mono n d, (mfact α.1 : ℝ) * p.coeff α.1 ^ 2
      = ∑ α ∈ Finset.univ.map e, (mfact α : ℝ) * p.coeff α ^ 2 := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg subset_union_left fun α _ _ =>
        mul_nonneg (mfact_pos α).le (sq_nonneg _)

/-- ... with equality for polynomials of degree at most `d`. -/
theorem sum_mono_eq {d : ℕ} {p : Pol n} (hp : p.totalDegree ≤ d) :
    ∑ α : Mono n d, (mfact α.1 : ℝ) * p.coeff α.1 ^ 2 = fockSq p := by
  classical
  set e : Mono n d ↪ (Fin n →₀ ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
  have hs : p.support ⊆ Finset.univ.map e := fun α hα =>
    Finset.mem_map.mpr ⟨⟨α, (le_totalDegree hα).trans hp⟩, Finset.mem_univ _, rfl⟩
  rw [fockSq_eq_sum hs, Finset.sum_map]
  rfl

theorem norm_embH_sq_le (E : ℕ) (p : Pol n) : ‖embH E p‖ ^ 2 ≤ fockSq p := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun α _ => ?_) (sum_mono_le (2 * dD E) p)
  simp only [embH, PiLp.toLp_apply]
  rw [mul_pow, Real.sq_sqrt (mfact_pos _).le]

theorem norm_embH_sq (E : ℕ) {p : Pol n} (hp : p.totalDegree ≤ 2 * dD E) :
    ‖embH E p‖ ^ 2 = fockSq p := by
  rw [EuclideanSpace.real_norm_sq_eq, ← sum_mono_eq hp]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [embH, PiLp.toLp_apply]
  rw [mul_pow, Real.sq_sqrt (mfact_pos _).le]

theorem embH_smul (E : ℕ) (c : ℝ) (p : Pol n) : embH E (c • p) = c • embH E p := by
  ext α
  simp only [embH, coeff_smul, smul_eq_mul, PiLp.toLp_apply, PiLp.smul_apply]
  ring

theorem embH_sum (E : ℕ) {ι : Type*} (s : Finset ι) (p : ι → Pol n) :
    embH E (∑ i ∈ s, p i) = ∑ i ∈ s, embH E (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext α; simp [embH]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, embH_add, ih]

/-! ### The model: degrees and `S` as a sum of `Σ_h` -/

section Model

variable {μ : ℕ → Type} [∀ u, Fintype (μ u)]

theorem totalDegree_fFock (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (t : ℝ) : (fFock E Φ T t).totalDegree ≤ dD E := by
  apply totalDegree_finsetSum_le
  intro s hs
  refine (totalDegree_smul_le _ _).trans ?_
  apply totalDegree_finsetSum_le
  intro ι _
  exact (totalDegree_smul_le _ _).trans ((totalDegree_gw ι).trans (Finset.mem_Icc.mp hs).2)

theorem totalDegree_xFock (E : ℕ) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u) (T : ∀ s, VT n s)
    (t : ℝ) : (xFock E Φ T t).totalDegree ≤ 2 * dD E :=
  (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (totalDegree_fFock E Φ T t))

/-- `S = ∑_{h=1}^{D} ζ^{-h/2}/h! Σ_h(f, f)`. -/
theorem sFock_eq (E : ℕ) (A : HeatAlg n) (Φ : ∀ u, VT n u →L[ℝ] Cod n (μ u) u)
    (T : ∀ s, VT n s) (t : ℝ) :
    sFock E A Φ T t = ∑ h ∈ Finset.Icc 1 (dD E), ((dD E : ℝ) ^ (20 * h) * h.factorial)⁻¹ •
      sig A h (fFock E Φ T t) (fFock E Φ T t) := by
  simp only [sFock, sig_eq_ins]

end Model

/-! ### Constants -/

theorem twenty_le_dD' {E : ℕ} (hE : 1 ≤ E) : (20 : ℝ) ≤ dD E := by
  have : 20 ≤ dD E := by unfold dD; omega
  exact_mod_cast this

/-- `ζ^{-h/2}/h! · D^{3h} ≤ D^{-3}` for `h ≥ 1`. -/
theorem coeff_le {D : ℝ} (hD : 1 ≤ D) {h : ℕ} (hh : 1 ≤ h) :
    (D ^ (20 * h) * h.factorial)⁻¹ * D ^ (3 * h) ≤ (D ^ 3)⁻¹ := by
  have hD0 : 0 < D := by linarith
  have hf : (1 : ℝ) ≤ h.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero h)
  have h1 : D ^ (3 * h) * D ^ 3 ≤ D ^ (20 * h) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hD (by omega)
  rw [inv_mul_le_iff₀ (by positivity)]
  calc D ^ (3 * h) = D ^ (3 * h) * D ^ 3 * (D ^ 3)⁻¹ := by field_simp
    _ ≤ D ^ (20 * h) * h.factorial * (D ^ 3)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc D ^ (3 * h) * D ^ 3 ≤ D ^ (20 * h) := h1
          _ ≤ D ^ (20 * h) * h.factorial := le_mul_of_one_le_right (by positivity) hf

/-- `(2D)^h 16^h (D)_h² ≤ (D^{3h})²` for `D ≥ 20`. -/
theorem sig_const_le {D : ℕ} (hD : 20 ≤ D) (h : ℕ) :
    ((2 * D : ℕ) : ℝ) ^ h * 16 ^ h * ((D.descFactorial h : ℝ) * (D.descFactorial h : ℝ)) ≤
      ((D : ℝ) ^ (3 * h)) ^ 2 := by
  have hd : (D.descFactorial h : ℝ) ≤ (D : ℝ) ^ h := by exact_mod_cast Nat.descFactorial_le_pow D h
  have hD' : (20 : ℝ) ≤ D := by exact_mod_cast hD
  have h32 : (2 * (D : ℝ)) * 16 * ((D : ℝ) * D) ≤ (D : ℝ) ^ 6 := by
    have h8 : (20 : ℝ) ^ 3 ≤ (D : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hD' 3
    have : (32 : ℝ) ≤ (D : ℝ) ^ 3 := by norm_num at h8; linarith
    have hD3 : (0 : ℝ) ≤ (D : ℝ) ^ 3 := by positivity
    nlinarith
  calc ((2 * D : ℕ) : ℝ) ^ h * 16 ^ h * ((D.descFactorial h : ℝ) * (D.descFactorial h : ℝ))
      ≤ ((2 * D : ℕ) : ℝ) ^ h * 16 ^ h * ((D : ℝ) ^ h * (D : ℝ) ^ h) := by
        gcongr
    _ = ((2 * (D : ℝ)) * 16 * ((D : ℝ) * D)) ^ h := by
        rw [mul_pow, mul_pow, mul_pow]; push_cast; ring
    _ ≤ ((D : ℝ) ^ 6) ^ h := pow_le_pow_left₀ (by positivity) h32 h
    _ = ((D : ℝ) ^ (3 * h)) ^ 2 := by ring

end CommunicationComplexity.SubpolyRank.Heat.Shared
