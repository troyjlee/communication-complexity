import CommunicationComplexity.ArthurMerlin.Totalization

/-!
# The nonempty-rows total function

There are `m` rows with `k` bits each, plus auxiliary bits of a proposed transcript.
Each bit is decoded from a pair of gadget inputs. A check reads `q` decoded bits.
The total answer is yes if some test fails or every row is nonempty.

The upper bound needs just the implication from passing all checks to the row
promise. The lower bound will need a distribution of honest transcripts.
-/

namespace CommunicationComplexity.ArthurMerlin.Rows

variable {m k q s : ℕ} {X Y I A B : Type*}

/-- A row is hit when it has a one in some column. -/
def hit (u : Fin m → Fin k → Bool) (i : Fin m) : Bool :=
  decide (∃ j, u i j = true)

/-- Number of nonempty rows. -/
def count (u : Fin m → Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun i => hit u i = true).card

/-- All rows are nonempty. -/
def full (u : Fin m → Fin k → Bool) : Bool :=
  decide (∀ i, hit u i = true)

/-- The row promise separates full matrices from matrices with at most a
quarter of their rows hit. -/
def promise (u : Fin m → Fin k → Bool) : Prop :=
  full u = true ∨ 4 * count u ≤ m

/-- The partial problem on an arbitrary pair of encodings of the data. -/
def partialRows (u : X → Y → Fin m → Fin k → Bool) : Problem X Y where
  domain := {p | promise (u p.1 p.2)}
  value x y := full (u x y)

/-- Publicly sample a row, then ask for a certificate that it contains a one. -/
theorem partialRows_hasAMCover [NeZero m] (u : X → Y → Fin m → Fin k → Bool) {b : ℕ}
    (hrow : ∀ i, HasCover (Problem.total fun x y => hit (u x y) i) true b) :
    HasAMCover (partialRows u) 0 (1 / 4) m b := by
  let μ : FinDist (Fin m) := FinDist.uniform Finset.univ Finset.univ_nonempty
  refine ⟨μ, fun i x y => hit (u x y) i, fun i _ => hrow i, fun x y hv => ?_⟩
  change promise (u x y) at hv
  change μ.eventMass {i | hit (u x y) i ≠ full (u x y)} ≤
    if full (u x y) then 0 else 1 / 4
  cases hx : full (u x y) with
  | true =>
    have hall : ∀ i, hit (u x y) i = true := of_decide_eq_true hx
    simp [hall]
  | false =>
    have hc : 4 * count (u x y) ≤ m := hv.resolve_left (by simp [hx])
    have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    have hs : {i | hit (u x y) i ≠ false} = {i | hit (u x y) i = true} := by
      ext i
      simp
    rw [hs, FinDist.eventMass_uniform]
    simp only [Finset.card_univ, Fintype.card_fin, Bool.false_eq_true, ite_false]
    change (count (u x y) : ℝ) / m ≤ 1 / 4
    rw [div_le_div_iff₀ hm (by norm_num), one_mul, mul_comm]
    exact_mod_cast hc

/-- A list of positions for the data bits and `s` tests of arity `q`. Repeated
positions allow smaller tests to use the same arity. -/
structure Layout (I : Type*) (m k s q : ℕ) where
  /-- Data position in a decoded string. -/
  cell : Fin m → Fin k → I
  /-- Position of each bit read by a test. -/
  read : Fin s → Fin q → I
  /-- True means the test has found a violation. -/
  fails : Fin s → (Fin q → Bool) → Bool

namespace Layout

variable (L : Layout I m k s q)

/-- Extract the data matrix from the string containing both data and proof bits. -/
def data (z : I → Bool) : Fin m → Fin k → Bool := fun i j => z (L.cell i j)

/-- A local violation has been detected. -/
def bad (z : I → Bool) : Bool := decide (∃ t, L.fails t (z ∘ L.read t) = true)

/-- Passing transcripts certify the row promise. -/
def Sound : Prop := ∀ z, L.bad z = false → promise (L.data z)

/-- The Boolean function before the gadget lift, defined on every string. -/
def answer (z : I → Bool) : Bool := L.bad z || full (L.data z)

/-- The total communication problem with one independent gadget per position. -/
def problem (g : A → B → Bool) : Problem (I → A) (I → B) :=
  Problem.total fun x y => L.answer fun i => g (x i) (y i)

/-- A failing test is certified by its index and Alice's `q` gadget inputs. -/
theorem bad_hasCover [Fintype A] (g : A → B → Bool) :
    HasCover (Problem.total fun (x : I → A) (y : I → B) =>
      L.bad (fun i => g (x i) (y i))) true (s * Fintype.card A ^ q) := by
  have h := hasCover_local_tests
    (f := fun (x : I → A) (y : I → B) => L.bad fun i => g (x i) (y i))
    (fun t x => x ∘ L.read t)
    (fun t v y => L.fails t (fun j => g (v j) (y (L.read t j))) = true)
    (fun _ _ => decide_eq_true_iff)
  simpa [Fintype.card_fun] using h

/-- With `m` public seeds, the total function has perfect completeness, soundness
error at most `1/4`, and a finite budget for failed tests and row witnesses. -/
theorem hasAMCover [NeZero m] [Fintype A] (hL : L.Sound) (g : A → B → Bool) :
    HasAMCover (L.problem g) 0 (1 / 4) m (s * Fintype.card A ^ q + k * Fintype.card A) := by
  let z := fun (x : I → A) (y : I → B) i => g (x i) (y i)
  let u := fun x y => L.data (z x y)
  have hrow (i) : HasCover (Problem.total fun x y => hit (u x y) i) true
      (k * Fintype.card A) := by
    have h := hasCover_local_tests (f := fun x y => hit (u x y) i)
      (fun j x => x (L.cell i j)) (fun j v y => g v (y (L.cell i j)) = true)
      (fun _ _ => decide_eq_true_iff)
    simpa using h
  exact (partialRows_hasAMCover u hrow).totalize le_rfl id id
    (fun x y => hL (z x y)) (L.bad_hasCover g)

end Layout

end CommunicationComplexity.ArthurMerlin.Rows
