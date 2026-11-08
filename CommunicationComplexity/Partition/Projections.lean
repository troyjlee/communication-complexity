import CommunicationComplexity.Partition.Interfaces

/-!
# Shared facts about projections

Counting facts about the projections `A_I = proj I A` of `Partition/Interfaces.lean` that more
than one stage of `PARTITION_PLAN.md` uses. Stage 7 moved them here (plan §8, risk
"Projections"), replacing the identical copies that Stage 5 (`Partition/Projection.lean`) and
Stage 6 (`Partition/Simulation.lean`) had proved independently.

* `card_proj_le`: `|A_J| ≤ |β|^{|J|}` (formerly `Proj.card_proj_le` and
  `Sim.card_proj_le_pow`).
-/

namespace CommunicationComplexity.Partition

open Finset

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- `|A_J| ≤ |β|^{|J|}`: an element of `A_J` is determined by its values on `J`. -/
theorem card_proj_le [Fintype β] (J : Finset ι) (A : Finset (ι → β)) :
    (proj J A).card ≤ Fintype.card β ^ J.card := by
  let ext : (J → β) → ι → Option β := fun f k => if h : k ∈ J then some (f ⟨k, h⟩) else none
  have hsub : proj J A ⊆ univ.image ext := by
    intro p hp
    obtain ⟨x, -, rfl⟩ := mem_image.1 hp
    refine mem_image.2 ⟨fun k => x k, mem_univ _, ?_⟩
    funext k
    by_cases hk : k ∈ J <;> simp [ext, restrictTo, hk]
  calc (proj J A).card ≤ (univ.image ext).card := card_le_card hsub
    _ ≤ (univ : Finset (J → β)).card := card_image_le
    _ = Fintype.card β ^ J.card := by rw [card_univ, Fintype.card_fun, Fintype.card_coe]

end CommunicationComplexity.Partition
