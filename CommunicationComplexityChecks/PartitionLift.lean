import CommunicationComplexity

/-!
# Sanity checks for the lifting upper bounds

These examples test Stage 3 of `PARTITION_PLAN.md` (`Partition/LiftUpper.lean`) on the index
gadget `liftIndex m f`:

* `liftIndex_detComplexity_le` at concrete sizes: the dictator on `Fin 1` and `Fin 2` lifts to
  `D ≤ ⌈log₂ m⌉ + 1`, a constant function to `D = 0`; at `m = 0` and `m = 1` and for empty `ι`;
* together with Yao's bound, `le_liftIndex_partitionNumber` gives `⌈log₂ m⌉ ≤ D` for every
  nonconstant `f`, so the upper bound for the dictator is tight up to one bit;
* `liftIndex_partitionNumber_le`: its hypothesis `HasUnambCerts` is satisfiable, by explicit
  width-`1` families for the dictator (both values `b`), by width-`0` families for constant
  functions, and in general by `hasUnambCerts_card`; at `m = 0` it gives `χ_b ≤ 1`;
* `le_liftIndex_partitionNumber` is a real lower bound: `4 ≤ χ_b` for the lifted dictator at
  `m = 4`, so `m ≤ χ_b ≤ 2 |ι| m + 1` there; at `m = 1` it gives `1 ≤ χ_b`; the nonconstancy
  hypothesis cannot be dropped (a constant `false` function has `χ_true = 0`).
-/

namespace CommunicationComplexityChecks

open CommunicationComplexity CommunicationComplexity.Partition PartialAssignment

/-! ### Small functions -/

/-- The dictator on `Fin 1` needs one query. -/
theorem queryComplexity_dict1_le : queryComplexity (fun z : Fin 1 → Bool => z 0) ≤ 1 :=
  queryComplexity_le
    ⟨DTree.query 0 fun a => DTree.leaf a, DTree.depth_query_le fun _ => by simp, fun _ => rfl⟩

/-- The dictator on `Fin 2` needs one query. -/
theorem queryComplexity_dict2_le : queryComplexity (fun z : Fin 2 → Bool => z 0) ≤ 1 :=
  queryComplexity_le
    ⟨DTree.query 0 fun a => DTree.leaf a, DTree.depth_query_le fun _ => by simp, fun _ => rfl⟩

/-- A constant function needs no query. -/
theorem queryComplexity_const_eq_zero {ι : Type} [Fintype ι] (b : Bool) :
    queryComplexity (fun _ : ι → Bool => b) = 0 :=
  Nat.eq_zero_of_le_zero (queryComplexity_le ⟨DTree.leaf b, by simp, fun _ => rfl⟩)

/-- The dictator is nonconstant. -/
theorem dict2_nonconst : ∃ z z' : Fin 2 → Bool, (fun z : Fin 2 → Bool => z 0) z ≠
    (fun z : Fin 2 → Bool => z 0) z' :=
  ⟨fun _ => true, fun _ => false, by decide⟩

/-! ### Deterministic communication -/

/-- The lifted dictator on `Fin 2`: `D ≤ ⌈log₂ m⌉ + 1`. -/
theorem detComplexity_liftDict_le (m : ℕ) :
    detComplexity (liftIndex m fun z : Fin 2 → Bool => z 0) ≤ Nat.clog 2 m + 1 :=
  (liftIndex_detComplexity_le m _).trans
    ((Nat.mul_le_mul_right _ queryComplexity_dict2_le).trans (by rw [one_mul]))

/-- At `m = 4`: three bits (two for the position, one for the bit). -/
example : detComplexity (liftIndex 4 fun z : Fin 1 → Bool => z 0) ≤ 3 :=
  (liftIndex_detComplexity_le 4 _).trans
    ((Nat.mul_le_mul_right _ queryComplexity_dict1_le).trans (by decide))

/-- A lifted constant function needs no communication. -/
example (m : ℕ) (b : Bool) : detComplexity (liftIndex m fun _ : Fin 2 → Bool => b) = 0 := by
  have h := liftIndex_detComplexity_le m fun _ : Fin 2 → Bool => b
  rw [queryComplexity_const_eq_zero, zero_mul] at h
  omega

/-- `m = 1`: the position needs no bits, so one bit per query. -/
example : detComplexity (liftIndex 1 fun z : Fin 2 → Bool => z 0) ≤ 1 :=
  (detComplexity_liftDict_le 1).trans (by decide)

/-- `m = 0`: the bound reads `D ≤ P^dt(f)`. -/
example (f : (Fin 2 → Bool) → Bool) :
    detComplexity (liftIndex 0 f) ≤ queryComplexity f := by
  simpa using liftIndex_detComplexity_le 0 f

/-- Empty `ι`: every function is constant and `D = 0`. -/
example (m : ℕ) (f : (Fin 0 → Bool) → Bool) : detComplexity (liftIndex m f) = 0 := by
  have hf : f = fun _ => f Fin.elim0 := funext fun z => congrArg f (Subsingleton.elim _ _)
  have hq : queryComplexity f = 0 := by
    rw [hf]
    exact queryComplexity_const_eq_zero _
  have h := liftIndex_detComplexity_le m f
  rw [hq, zero_mul] at h
  omega

/-- **The upper bound is tight up to one bit**: by `le_liftIndex_partitionNumber` and Yao's
`χ_b ≤ 2^D`, every nonconstant `f` has `⌈log₂ m⌉ ≤ D(liftIndex m f)`. -/
theorem clog_le_detComplexity_liftIndex {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)
    {f : (ι → Bool) → Bool} (hf : ∃ z z', f z ≠ f z') :
    Nat.clog 2 m ≤ detComplexity (liftIndex m f) :=
  Nat.clog_le_of_le_pow ((le_liftIndex_partitionNumber m hf true).trans
    (partitionNumber_le_two_pow_detComplexity _ true))

/-- For the lifted dictator, `⌈log₂ m⌉ ≤ D ≤ ⌈log₂ m⌉ + 1`. -/
example (m : ℕ) :
    Nat.clog 2 m ≤ detComplexity (liftIndex m fun z : Fin 2 → Bool => z 0) ∧
      detComplexity (liftIndex m fun z : Fin 2 → Bool => z 0) ≤ Nat.clog 2 m + 1 :=
  ⟨clog_le_detComplexity_liftIndex m dict2_nonconst, detComplexity_liftDict_le m⟩

/-- At `m = 4` the lifted dictator needs at least two bits. -/
example : 2 ≤ detComplexity (liftIndex 4 fun z : Fin 2 → Bool => z 0) :=
  clog_le_detComplexity_liftIndex 4 dict2_nonconst

/-! ### Unambiguous certificates for the hypotheses -/

/-- The dictator on `Fin 2` has an unambiguous width-`1` family for each value `b`: the single
certificate `z₀ = b`. -/
theorem hasUnambCerts_dict2 (b : Bool) : HasUnambCerts (fun z : Fin 2 → Bool => z 0) b 1 := by
  refine ⟨{fun i => if i = 0 then some b else none}, fun ρ hρ => ?_, fun ρ hρ z hz => ?_,
    fun z hz => ⟨fun i => if i = 0 then some b else none, ⟨by simp, ?_⟩, ?_⟩⟩
  · rw [Finset.mem_singleton.1 hρ]
    cases b <;> decide
  · rw [Finset.mem_singleton.1 hρ] at hz
    exact hz 0 b (by simp)
  · intro i a hi
    fin_cases i
    · simp_all
    · simp at hi
  · rintro ρ ⟨hρ, -⟩
    exact Finset.mem_singleton.1 hρ

/-- A constant function has an unambiguous width-`0` family for its value: the empty
certificate. -/
theorem hasUnambCerts_const_self {ι : Type} [Fintype ι] (b : Bool) :
    HasUnambCerts (fun _ : ι → Bool => b) b 0 := by
  refine ⟨{fun _ => none}, fun ρ hρ => ?_, fun _ _ _ _ => rfl,
    fun z _ => ⟨fun _ => none, ⟨by simp, fun i a h => by simp at h⟩, ?_⟩⟩
  · rw [Finset.mem_singleton.1 hρ]
    simp [width, support]
  · rintro ρ ⟨hρ, -⟩
    exact Finset.mem_singleton.1 hρ

/-- A constant function has the empty family for the other value. -/
theorem hasUnambCerts_const_not {ι : Type} [Fintype ι] (b : Bool) :
    HasUnambCerts (fun _ : ι → Bool => b) (!b) 0 :=
  ⟨∅, by simp, by simp, fun z hz => by cases b <;> simp at hz⟩

/-! ### Partition numbers -/

/-- The lifted dictator: `χ_b ≤ 2 · 2 · m + 1`. -/
theorem partitionNumber_liftDict_le (m : ℕ) (b : Bool) :
    partitionNumber (liftIndex m fun z : Fin 2 → Bool => z 0) b ≤ 4 * m + 1 := by
  have h := liftIndex_partitionNumber_le m (hasUnambCerts_dict2 b)
  simpa [pow_one, Fintype.card_fin, show 2 * 2 * m = 4 * m by ring] using h

/-- **The fooling-set bound is a real lower bound**: for the lifted dictator at `m = 4`,
`4 ≤ χ_b ≤ 17` for both `b`. -/
example (b : Bool) : 4 ≤ partitionNumber (liftIndex 4 fun z : Fin 2 → Bool => z 0) b ∧
    partitionNumber (liftIndex 4 fun z : Fin 2 → Bool => z 0) b ≤ 17 :=
  ⟨le_liftIndex_partitionNumber 4 dict2_nonconst b, partitionNumber_liftDict_le 4 b⟩

/-- In general, `m ≤ χ_b ≤ 4m + 1` for the lifted dictator on `Fin 2`. -/
example (m : ℕ) (b : Bool) :
    m ≤ partitionNumber (liftIndex m fun z : Fin 2 → Bool => z 0) b ∧
      partitionNumber (liftIndex m fun z : Fin 2 → Bool => z 0) b ≤ 4 * m + 1 :=
  ⟨le_liftIndex_partitionNumber m dict2_nonconst b, partitionNumber_liftDict_le m b⟩

/-- `m = 1`: a nonconstant lifted function still needs one rectangle for each value. -/
example (b : Bool) : 1 ≤ partitionNumber (liftIndex 1 fun z : Fin 2 → Bool => z 0) b :=
  le_liftIndex_partitionNumber 1 dict2_nonconst b

/-- `m = 0`: the bound reads `χ_b ≤ 1`. -/
example (b : Bool) : partitionNumber (liftIndex 0 fun z : Fin 2 → Bool => z 0) b ≤ 1 := by
  simpa using liftIndex_partitionNumber_le 0 (hasUnambCerts_dict2 b)

/-- A lifted constant function: `χ_b ≤ 1` for both `b`, from width-`0` families. -/
example (m : ℕ) (b : Bool) :
    partitionNumber (liftIndex m fun _ : Fin 2 → Bool => b) b ≤ 1 ∧
      partitionNumber (liftIndex m fun _ : Fin 2 → Bool => b) (!b) ≤ 1 := by
  constructor
  · simpa using liftIndex_partitionNumber_le m (hasUnambCerts_const_self (ι := Fin 2) b)
  · simpa using liftIndex_partitionNumber_le m (hasUnambCerts_const_not (ι := Fin 2) b)

/-- The trivial family always applies: `χ_b ≤ (2 |ι| m + 1) ^ |ι|` for every `f`. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (f : (ι → Bool) → Bool) (b : Bool) :
    partitionNumber (liftIndex m f) b ≤ (2 * Fintype.card ι * m + 1) ^ Fintype.card ι :=
  liftIndex_partitionNumber_le m (hasUnambCerts_card f b)

/-- The nonconstancy hypothesis of `le_liftIndex_partitionNumber` is needed: a constant `false`
function has no `true`-inputs, so `χ_true = 0 < 3`. -/
example : partitionNumber (liftIndex 3 fun _ : Fin 1 → Bool => false) true = 0 :=
  Nat.eq_zero_of_le_zero (partitionNumber_le
    ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun _ _ _ h => by simp at h⟩, fun i => i.elim0⟩)

end CommunicationComplexityChecks
