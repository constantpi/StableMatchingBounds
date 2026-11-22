import Mathlib.Probability.Distributions.Uniform
import StableMatchingBounds.Reveal

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

/-- 公開履歴で条件づけたときの男性 `m` の境界値の分布。 -/
noncomputable def conditionalBoundaryDistribution {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) :
    PMF ℕ := by
  let equiv := (Rotation.stableMatchingOrderIsoLowerSet (smp := smp)).symm
  letI : Finite (LowerSet (Rotation smp)) := Finite.of_injective equiv equiv.injective
  letI : Fintype (LowerSet (Rotation smp)) := Fintype.ofFinite _
  letI : Nonempty (LowerSet (Rotation smp)) := ⟨D⟩
  let p := PMF.uniformOfFintype (LowerSet (Rotation smp))
  exact (p.filter {E | revealHistory E U m = revealHistory D U m}
      ⟨D, rfl, PMF.mem_support_uniformOfFintype D⟩).map
        (fun E => boundaryVector E m)

/-- 条件付き分布の台は、公開履歴と整合する候補値の集合に等しい。 -/
theorem support_conditionalBoundaryDistribution {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) :
    (conditionalBoundaryDistribution D U m).support = candidateBoundaries D U m := by
  rw [candidateBoundaries_eq_image_of_revealHistory]
  simp [conditionalBoundaryDistribution, PMF.support_map, PMF.support_filter]

end StableMatchingBounds
