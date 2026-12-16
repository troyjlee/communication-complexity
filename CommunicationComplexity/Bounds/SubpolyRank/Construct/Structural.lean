import CommunicationComplexity.Bounds.SubpolyRank.Construct.Structural.Dom

/-!
# The structural hypotheses of Proposition 3.1 (§4.3)

Luo §4.3, lines 594–662 and (4.5), with the grade truncation of `𝒜_u^*` of the milestone-0 report
(`sec4a-setup.md`, F34). This proves the pinned part `StructuralMaps` (`Construct/Pins.lean`): for
any local sets `loc` (with `loc 0 = base`, increasing up to `e_max`) and any operators `R̄_u`,
`P̄_{i,f}` with `‖R̄_u‖ ≤ 1`, `‖P̄‖ ≤ 1`, `‖I - P̄‖ ≤ 1` and the domination
`‖(I - P̄_{i,f}) m‖ ≤ ‖R̄_i m‖` for `f < e_i`, the maps `Φ_u = (R̄_u ⊗ I) 𝒜_u` (`phiMap`):

* are contractions (`norm_anaM_le_one`: `‖𝒜_u‖ ≤ 1`; `‖R̄_u ⊗ I‖ ≤ ‖R̄_u‖`);
* intertwine slot permutations (`phiMap_permT`);
* have the module property (3.2) for the damped, grade-truncated algebra (`phiMap_module`);
* factor as in (3.3) for every split `a + b ≤ 2D`, with the maps `fU1, fV1, fU2, fV2, fLab`
  (`factorFacts_of`, from (4.5) `norm_d2G_le_one`, the factorization `anaM_split` and the
  domination `norm_dom`).

The proof is in `Construct/Structural/`: `Basic` (matrix tools), `Comb` (monomials, Vandermonde's
identity, the coefficients), `Module` (coordinates, symmetry, (3.2)), `Factor` (the
factorization), `Norm` (the norm bounds), `Dom` (domination and (3.3)).

The hypothesis `1 ≤ E` of `StructuralMaps` is not used.
-/

namespace CommunicationComplexity.SubpolyRank.Construct

open Heat Structural

/-- **The structural hypotheses of Proposition 3.1** (§4.3, lines 594–662, (4.5)): `Φ_u` are
contractions, intertwine slot permutations, have the module property (3.2) for the damped algebra,
and every split `a + b ≤ 2D` has the factorization (3.3). -/
theorem structuralMaps : StructuralMaps := by
  intro E G τ _ _ gr base loc Rb Pb _ h0 hmono hRb hPb hdom
  refine ⟨fun u hu hu' => ?_, fun u _ _ σ x => phiMap_permT base Rb u σ x,
    fun A hA u _ _ m w => phiMap_module base Rb u A hA m w,
    fun a b ha hb hab => factorFacts_of Rb Pb h0 hmono hRb hPb hdom a b ha hb hab⟩
  exact norm_tensIdL_comp_le _ _ (hRb u hu hu')
    (norm_anaM_le_one (gr := gr) (base := base) (g := g0 E G) _ _ u hu)

end CommunicationComplexity.SubpolyRank.Construct
