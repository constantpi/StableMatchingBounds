import StableMatchingBounds.BasicSavings.BasicCredit
import StableMatchingBounds.Numerics.CreditBudgets

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n}

/-- 正の深さでの基準節約量は、非負の被積分関数の積分である。 -/
private theorem savingDelta_nonneg_of_pos {k : ℕ} (hk : 0 < k) :
    0 ≤ savingDelta k := by
  rw [← integral_mul_pow_tailDeficitWeight_eq_savingDelta k hk]
  apply setIntegral_nonneg measurableSet_Icc
  intro x hx
  have hWeight : 0 ≤ tailDeficitWeight x k := by
    by_cases h : x ∈ Set.Ioo (0 : ℝ) 1
    · exact (tailDeficitWeight_bounds h hk).1
    · simp [tailDeficitWeight, h]
  exact mul_nonneg (mul_nonneg hx.1 (pow_nonneg (sub_nonneg.mpr hx.2) k)) hWeight

/-- 深さごとの節約は常に非負である。 -/
private theorem supportSizeSaving_nonneg
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (k : ℕ) (hk : 0 < k) :
    0 ≤ supportSizeSaving D dir m k := by
  have hDelta := savingDelta_nonneg_of_pos hk
  unfold supportSizeSaving
  split_ifs <;> positivity

/-- support が深さより2人以上多ければ、その深さの基準節約量を確保できる。 -/
private theorem savingDelta_le_supportSizeSaving
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (k : ℕ) (hk : 0 < k)
    (hSize : ((k + 2 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m k) :
    savingDelta k ≤ supportSizeSaving D dir m k := by
  unfold supportSizeSaving
  split_ifs
  · apply le_mul_of_one_le_left (savingDelta_nonneg_of_pos hk)
    exact le_add_of_nonneg_right (by positivity)
  · exact le_rfl

/-- support が深さより3人以上多いときの節約量。 -/
private theorem supportSizeSaving_eq_of_large_support
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (k : ℕ) (hSize : ((k + 3 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m k) :
    supportSizeSaving D dir m k = (1 + (k + 1 : ℝ) / (k + 4 : ℝ)) * savingDelta k := by
  rw [supportSizeSaving, if_pos hSize]

-- 原稿: lem:additional-savings
/-- 一方向の基本クレジットと追加クレジットは、深さ1から4で得られる節約量以下である。 -/
theorem basicCredit_add_additionalCredit_le_sum_supportSizeSaving
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    basicCredit D dir m + additionalCredit D dir m ≤
      ∑ k ∈ Finset.Icc (1 : ℕ) 4, supportSizeSaving D dir m k := by
  classical
  have hDepths : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
  rw [hDepths]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  have hBasic := basicCredit_le_supportSizeSaving_one_add_two D dir m
  have hThreeNonneg := supportSizeSaving_nonneg D dir m 3 (by decide)
  have hFourNonneg := supportSizeSaving_nonneg D dir m 4 (by decide)
  have hSizeMono := Cone.kthSupportSize_mono D dir m
  by_cases hSimple : IsSelfSufficientSimple D dir m
  · rw [additionalCredit, if_pos hSimple, creditUnit]
    rcases hSimple.2 with hSize | hSize
    · have hThree := savingDelta_le_supportSizeSaving D dir m 3 (by decide) hSize
      have hDelta : savingDelta 4 ≤ savingDelta 3 := by
        have hAlpha := savingAlpha_lower_bounds.2.2
        change (1 / 210 : ℝ) ≤ savingDelta 3 - savingDelta 4 at hAlpha
        linarith
      linarith only [hBasic, hThree, hDelta, hFourNonneg]
    · have hFour := savingDelta_le_supportSizeSaving D dir m 4 (by decide) hSize
      linarith only [hBasic, hFour, hThreeNonneg]
  by_cases hImage : IsSelfSufficientImage D dir m
  · have hNotSimple : ¬ IsSimple D dir m :=
      fun h => (Set.disjoint_left.mp (disjoint_classI_simple D dir)) hImage.1 h
    have hMember : m ∈ classB D dir ∪ classI D dir := Or.inr hImage.1
    have hBasicEq : basicCredit D dir m = savingDelta 1 + savingDelta 2 := by
      simp [basicCredit, hNotSimple, hMember]
    have hSizes : Cone.kthSupportSize D dir m 1 = 3 ∧
        4 ≤ Cone.kthSupportSize D dir m 2 := by
      obtain ⟨a, rfl⟩ := hImage.1
      exact kthSupportSize_imageOfC D dir a
    have hOne := savingDelta_le_supportSizeSaving D dir m 1 (by decide) hSizes.1.ge
    rw [additionalCredit, if_neg hSimple, if_pos hImage, hBasicEq]
    rcases hImage.2 with hSize | hSize
    · have hTwo := supportSizeSaving_eq_of_large_support D dir m 2 hSize
      have hThree := savingDelta_le_supportSizeSaving D dir m 3 (by decide)
        (hSize.trans (hSizeMono (show 2 ≤ 3 by decide)))
      have hCredit := creditBudget_inequalities.1
      norm_num at hTwo
      linarith only [hOne, hTwo, hThree, hFourNonneg, hCredit]
    · have hTwo := savingDelta_le_supportSizeSaving D dir m 2 (by decide) hSizes.2
      have hThree := supportSizeSaving_eq_of_large_support D dir m 3 hSize
      have hFour := savingDelta_le_supportSizeSaving D dir m 4 (by decide)
        (hSize.trans (hSizeMono (show 3 ≤ 4 by decide)))
      have hCredit := creditBudget_inequalities.2.1
      norm_num at hThree
      linarith only [hOne, hTwo, hThree, hFour, hCredit]
  by_cases hStrong : IsStrong D dir m
  · have hNotSimple : ¬ IsSimple D dir m := by
      intro h
      have hSize := hStrong.1
      rw [show Cone.kthSupportSize D dir m 1 = 2 from h] at hSize
      norm_num at hSize
    have hNotMember : m ∉ classB D dir ∪ classI D dir := by
      rintro (hB | ⟨a, rfl⟩)
      · exact hNotSimple hB.1
      · have hSize := hStrong.1
        rw [(kthSupportSize_imageOfC D dir a).1] at hSize
        norm_num at hSize
    have hBasicEq : basicCredit D dir m = savingDelta 1 := by
      simp [basicCredit, hNotSimple, hNotMember]
    have hOne := supportSizeSaving_eq_of_large_support D dir m 1 hStrong.1
    have hTwo := savingDelta_le_supportSizeSaving D dir m 2 (by decide)
      (hStrong.1.trans (hSizeMono (show 1 ≤ 2 by decide)))
    have hCredit := creditBudget_inequalities.2.2.1
    rw [additionalCredit, if_neg hSimple, if_neg hImage, if_pos hStrong, hBasicEq]
    norm_num at hOne
    linarith only [hOne, hTwo, hThreeNonneg, hFourNonneg, hCredit]
  rw [additionalCredit, if_neg hSimple, if_neg hImage, if_neg hStrong]
  linarith only [hBasic, hThreeNonneg, hFourNonneg]

-- 原稿: lem:basic-additional-credits（固定した D と m での評価）
/-- 両方向の基本・追加クレジットを、候補数の対数期待値の基準上界から引ける。 -/
theorem expected_log_candidateCount_le_C0_sub_basicAndAdditionalCredits
    (D : LowerSet (Rotation smp)) (m : smp.Man) :
    (revealPriorityMeasure smp)[fun U =>
      Real.log (candidateCount D U m : ℝ)] ≤
      geometricBenchmarkC0 -
        (basicCredit D .forward m + basicCredit D .backward m +
          additionalCredit D .forward m + additionalCredit D .backward m) := by
  classical
  let dirs : Finset OutwardDirection := {.forward, .backward}
  let depths := Finset.Icc (1 : ℕ) 4
  have hDepth : ∀ p ∈ dirs.product depths, 0 < p.2 := by
    intro p hp
    exact (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
  apply (expected_log_candidateCount_le_C0_sub_sum_supportSizeSaving D m
    (dirs.product depths) hDepth).trans
  apply sub_le_sub_left
  have hSum : (∑ p ∈ dirs.product depths, supportSizeSaving D p.1 m p.2) =
      ∑ dir ∈ dirs, ∑ k ∈ depths, supportSizeSaving D dir m k :=
    Finset.sum_product dirs depths (fun p => supportSizeSaving D p.1 m p.2)
  rw [hSum]
  simp [dirs, depths]
  linarith only [basicCredit_add_additionalCredit_le_sum_supportSizeSaving D .forward m,
    basicCredit_add_additionalCredit_le_sum_supportSizeSaving D .backward m]

end StableMatchingBounds
