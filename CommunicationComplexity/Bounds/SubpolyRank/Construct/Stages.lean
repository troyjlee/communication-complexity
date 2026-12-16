import CommunicationComplexity.Bounds.SubpolyRank.Construct.Stages.Regime

/-!
# The stage process (Luo, §4.1–§4.2 and §4.7)

`stageProcess : StageProcess`, the pinned statement of `Construct/Pins.lean`: in the regime, the
stages, run from the initial points `P⁰` and fed by the pinned cycle outcomes (stage one has no
appends: `Stages/Final.lean` initializes it from the linear fit; stages two through `m` run `N_*`
cycles each, `Stages/Step.lean`; the count `m N_*` used in the accounting is a conservative bound
on the number of cycles), end with points `P` of norm at most `2` on `n` coordinates (`ln n ≤ k⁵`) and, for each
anchor `x`, a set of surviving columns of mass at least `exp(-k L^{10})` on which the restricted
fits have norm at most `2 R^E / 2^m` (the bound (4.4) `a_m ≤ R^E 2^{1-m}`).

The proof is split over `Construct/Stages/`:

* `Fits`: minimal fits, their uniqueness, Pythagoras and locality; zero extension and rescaling;
* `Layout`: the coordinate layout of §4.1 (initial variables and the rooms of the cycles);
* `Loop`, `Step`: the invariants of the process and one cycle step (the maximization argument of
  §4.2, run forward: `a_j ≤ 2 R^E / 2^j` for every surviving pair);
* `Final`: the start (`P⁰` from the basis representation) and the end (`FinalFits`);
* `Variables`: the names `(j, c, g, i)` of the coordinates and their count;
* `Assembly`: `StageProcess` from the parameter facts `StageParams` in the regime;
* `Bounds`, `Regime`: the parameter facts (§4.7 accounting, lines 839–857) in the regime.
-/

namespace CommunicationComplexity.SubpolyRank.Construct

universe u v

/-- **The stage process (Luo, §4.1–§4.2, (4.4) and §4.7).** -/
theorem stageProcess : StageProcess.{u, v} :=
  Stages.stageProcess_of_params Stages.stageParams_regime

end CommunicationComplexity.SubpolyRank.Construct
