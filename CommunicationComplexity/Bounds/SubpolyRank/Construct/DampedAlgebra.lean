import CommunicationComplexity.Bounds.SubpolyRank.Construct.DampedNorm
import CommunicationComplexity.Bounds.SubpolyRank.Construct.Pins

/-!
# The damped algebra is a `Heat.HeatAlg` (§4.3)

Luo §4.3, lines 584–593: the positive-degree base monomials `d_l p_ν` of grade at most `g₀`,
`d_l = 8^{-l}/(1 + l)`, with the unit adjoined, multiplied by discarding grades above `g₀`, form
a commutative associative algebra `V⁺ = ℝ1 ⊕ V` with `V` an ideal, whose multiplication has norm
at most four on the Hilbert tensor product. This file proves the pinned part `DampedAlgebra`:
the structure constants `dc gr base g` of `Maps.lean` are those of a `Heat.HeatAlg`.

The proof is in `DampedBasic.lean` (unit, commutativity, associativity, ideal) and
`DampedNorm.lean` (the norm). Associativity uses that the coordinates of `V⁺` (the unit, i.e. the
constant monomial `0`, together with `monSet gr base g`) are closed under passing to smaller
monomials (`Damped.exists_omon_of_le`): the discarded monomials are those outside
`{0} ∪ monSet gr base g`. (The proof sketch in `Pins.lean` speaks of the complement of
`Mon gr base g`; since `Mon` excludes the constant monomial, the span of that complement is not
an ideal. The definition `dc` keeps the unit, and the proof here discards exactly the monomials
outside `{0} ∪ monSet gr base g`.)

The norm bound proved is `‖μ(x)‖² ≤ 8 ‖x‖²` (`Damped.dc_sum_sq_le`), which gives the field
`‖μ(x)‖ ≤ 4 ‖x‖` of `HeatAlg` (`Damped.dc_norm_mul_le`): for each output monomial `ν` of degree
`l`, the squared entries of the output row sum to `∑_{i=0}^{l} (d_i d_{l-i}/d_l)² ≤ 8`
(multivariate Vandermonde), and each input pair feeds one output. No hypothesis on the grades
`gr`, the base or `g` is needed.
-/

namespace CommunicationComplexity.SubpolyRank.Construct

open Heat

/-- **The damped algebra** (§4.3, lines 584–593): for all grades, bases and grade bounds, the
structure constants `dc gr base g` are those of a `Heat.HeatAlg`. -/
theorem dampedAlgebra : DampedAlgebra := by
  intro τ _ _ gr base g
  exact ⟨{ c := dc gr base g
           unit_mul := Damped.dc_unit gr base g
           comm := Damped.dc_comm gr base g
           assoc := Damped.dc_assoc gr base g
           ideal := Damped.dc_ideal gr base g
           norm_mul_le := Damped.dc_norm_mul_le gr base g }, rfl⟩

end CommunicationComplexity.SubpolyRank.Construct
