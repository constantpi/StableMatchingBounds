import Mathlib.Probability.Distributions.Uniform
import StableMatchingBounds.Preliminaries.FiniteEntropy
import StableMatchingBounds.Reveal

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

-- 原稿: Entropy bound（証明中）
/-- 公開履歴で条件づけたときの男性 `m` の境界値の分布。 -/
noncomputable def conditionalBoundaryDistribution {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) :
    PMF ℕ := by
  letI : Nonempty (LowerSet (Rotation smp)) := ⟨D⟩
  let p := PMF.uniformOfFintype (LowerSet (Rotation smp))
  exact (p.filter {E | revealHistory E U m = revealHistory D U m}
      ⟨D, rfl, PMF.mem_support_uniformOfFintype D⟩).map
        (fun E => boundaryVector E m)

-- 原稿: Entropy bound（証明中）
/-- 条件付き分布の台は、公開履歴と整合する候補値の集合に等しい。 -/
theorem support_conditionalBoundaryDistribution {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) :
    (conditionalBoundaryDistribution D U m).support = candidateBoundaries D U m := by
  rw [candidateBoundaries_eq_image_of_revealHistory]
  simp [conditionalBoundaryDistribution, PMF.support_map, PMF.support_filter]

-- 原稿: Entropy bound（証明中）
/-- 観測された公開履歴の下での男性 `m` の境界値のエントロピー。 -/
noncomputable def conditionalBoundaryEntropy {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) : ℝ :=
  finiteEntropy (conditionalBoundaryDistribution D U m) (by
    rw [support_conditionalBoundaryDistribution]
    exact Set.finite_of_ncard_pos (candidateCount_pos D U m))

-- 原稿: Entropy bound（証明中）
/-- 各公開履歴における境界値のエントロピーは、候補数の自然対数以下である。 -/
theorem conditionalBoundaryEntropy_le_log_candidateCount {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) :
    conditionalBoundaryEntropy D U m ≤ Real.log (candidateCount D U m : ℝ) := by
  have hFinite : (conditionalBoundaryDistribution D U m).support.Finite := by
    rw [support_conditionalBoundaryDistribution]
    exact Set.finite_of_ncard_pos (candidateCount_pos D U m)
  simpa only [conditionalBoundaryEntropy, support_conditionalBoundaryDistribution, candidateCount]
    using finiteEntropy_le_log_ncard_support (conditionalBoundaryDistribution D U m) hFinite

-- 原稿: Entropy bound（下方閉集合についての一様平均）
/-- 下方閉集合を一様に選んだときの `f` の平均。 -/
noncomputable def averageOverDownsets {n : ℕ} {smp : SMP n}
    (f : LowerSet (Rotation smp) → ℝ) : ℝ :=
  (∑ D, f D) / (Fintype.card (LowerSet (Rotation smp)) : ℝ)

-- 原稿: Entropy bound（証明中）
/-- 男性 `m` の条件付きエントロピーの平均は、候補数の対数の平均以下である。 -/
theorem average_conditionalBoundaryEntropy_le_average_log_candidateCount
    {n : ℕ} {smp : SMP n} (U : RevealPriority smp) (m : smp.Man) :
    averageOverDownsets (fun D => conditionalBoundaryEntropy D U m) ≤
      averageOverDownsets (fun D => Real.log (candidateCount D U m : ℝ)) := by
  unfold averageOverDownsets
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun D _ => conditionalBoundaryEntropy_le_log_candidateCount D U m)
    (Nat.cast_nonneg _)

end StableMatchingBounds
