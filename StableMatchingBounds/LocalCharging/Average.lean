import StableMatchingBounds.BasicSavings.Average
import StableMatchingBounds.LocalCharging.TotalCredits
import StableMatchingBounds.Numerics.CreditBudgets

open StableMatching StableMatching.SMP MeasureTheory
open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ}

-- 原稿: Averaging Credits and the Main Theorem（g_add の定義）
/-- 両方向の追加クレジットの合計を、下方閉集合と男性について一様に平均する。 -/
noncomputable def averageAdditionalCredit (smp : SMP n) : ℝ :=
  𝔼 D : LowerSet (Rotation smp), 𝔼 m : smp.Man,
    (additionalCredit D .forward m + additionalCredit D .backward m)

/-- 指示関数の一様平均を、集合の濃度と全体の濃度の比で表す。 -/
private theorem expect_indicator_eq_ncard_div_card {α : Type*} [Fintype α] (S : Set α)
    [DecidablePred (· ∈ S)] :
    (𝔼 x : α, (if x ∈ S then (1 : ℝ) else 0)) = (S.ncard : ℝ) / Fintype.card α := by
  have hFilter : (Finset.univ.filter fun x => x ∈ S) = (Set.toFinite S).toFinset := by
    ext x
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨And.right, fun hx => ⟨Finset.mem_univ _, hx⟩⟩
  rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_filter, hFilter, Finset.sum_const,
    nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card S (Set.toFinite S)]

-- 原稿: lem:additional-credits-average
/-- 平均追加クレジットを simple の方向数とクラス C の頻度で下から抑える。 -/
theorem averageAdditionalCredit_lower_bound (smp : SMP n) :
    creditUnit * expectedSimpleDirections smp +
      8 * creditUnit * backwardCProbability smp ≤ averageAdditionalCredit smp := by
  classical
  let simple (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) : ℝ :=
    if IsSimple D dir m then 1 else 0
  let image (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) : ℝ :=
    if m ∈ classI D dir then 1 else 0
  have hSimple (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
      (𝔼 m, simple D dir m) =
        ((classB D dir).ncard + (classC D dir).ncard : ℝ) / n := by
    let S : Set smp.Man := {m | IsSimple D dir m}
    have hSet : S = classB D dir ∪ classC D dir :=
      Set.ext fun m => isSimple_iff_mem_classB_or_classC D dir m
    change (𝔼 m : smp.Man, (if m ∈ S then (1 : ℝ) else 0)) = _
    rw [expect_indicator_eq_ncard_div_card S, hSet, Set.ncard_union_eq (disjoint_classB_classC D dir),
      Nat.cast_add, SMP.card_man]
  have hImage (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
      (𝔼 m, image D dir m) = ((classI D dir).ncard : ℝ) / n := by
    change (𝔼 m : smp.Man, (if m ∈ classI D dir then (1 : ℝ) else 0)) = _
    rw [expect_indicator_eq_ncard_div_card, SMP.card_man]
  have hDirection (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
      creditUnit * (𝔼 m, simple D dir m) + 4 * creditUnit * (𝔼 m, image D dir m) ≤
        𝔼 m : smp.Man, additionalCredit D dir m := by
    rw [hSimple, hImage, Fintype.expect_eq_sum_div_card, SMP.card_man, ← mul_div_assoc,
      ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (sum_additionalCredit_ge_requiredCredits D dir) (Nat.cast_nonneg n)
  have hSimpleBoth :
      (𝔼 D, 𝔼 m, (simple D .forward m + simple D .backward m)) =
        expectedSimpleDirections smp := by
    unfold expectedSimpleDirections
    rw [← Finset.univ_product_univ, Finset.expect_product]
  have hImageOne (dir : OutwardDirection) :
      (𝔼 D, 𝔼 m, image D dir m) = backwardCProbability smp := by
    have h := expect_mem_classI_eq_backwardCProbability smp dir
    change (𝔼 p : PointedMatching smp, image p.1 dir p.2) = _ at h
    rw [← Finset.univ_product_univ, Finset.expect_product] at h
    exact h
  have hImageBoth :
      (𝔼 D, 𝔼 m, (image D .forward m + image D .backward m)) =
        backwardCProbability smp + backwardCProbability smp := by
    simp only [Finset.expect_add_distrib, hImageOne]
  have hAverage :
      (𝔼 D, (creditUnit * (𝔼 m, (simple D .forward m + simple D .backward m)) +
        4 * creditUnit * (𝔼 m, (image D .forward m + image D .backward m)))) ≤
        averageAdditionalCredit smp := by
    unfold averageAdditionalCredit
    apply Finset.expect_le_expect
    intro D _
    simp only [Finset.expect_add_distrib, mul_add]
    linarith only [hDirection D .forward, hDirection D .backward]
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect,
    hSimpleBoth, hImageBoth] at hAverage
  convert hAverage using 1
  ring

/-- 追加クレジットの単位は非負である。 -/
private theorem creditUnit_nonneg : 0 ≤ creditUnit := by
  rw [creditUnit, ← integral_mul_pow_tailDeficitWeight_eq_savingDelta 4 (by decide)]
  apply setIntegral_nonneg measurableSet_Icc
  intro x hx
  have hWeight : 0 ≤ tailDeficitWeight x 4 := by
    by_cases h : x ∈ Set.Ioo (0 : ℝ) 1
    · exact (tailDeficitWeight_bounds h (by decide)).1
    · simp [tailDeficitWeight, h]
  exact mul_nonneg (mul_nonneg hx.1 (pow_nonneg (sub_nonneg.mpr hx.2) 4)) hWeight

-- 原稿: lem:credits-average
/-- 基本・追加クレジットの合計の平均を、原稿の節約量で下から抑える。 -/
theorem basicAndAdditionalSavings_le_averageCredits (smp : SMP n) (hn : 0 < n) :
    (2 / 3 : ℝ) * (savingDelta 1 + 2 * savingDelta 2) + 4 * savingDelta 4 ≤
      averageBasicCredit smp + averageAdditionalCredit smp := by
  have hFrequencies := expectedSimpleDirections_bounds smp
  have hC : expectedSimpleDirections smp - 1 ≤ backwardCProbability smp := by
    linarith only [hFrequencies.1]
  have ht := creditUnit_nonneg
  have hWeightedC := mul_le_mul_of_nonneg_left hC (show 0 ≤ 8 * creditUnit by positivity)
  have hCoefficient := creditBudget_inequalities.2.2.2
  have hWeightedSimple := mul_le_mul_of_nonneg_left hFrequencies.2.2 hCoefficient.le
  have hAdditional := averageAdditionalCredit_lower_bound smp
  rw [averageBasicCredit_eq_sub_expectedSimpleDirections smp hn]
  change (2 / 3 : ℝ) * (savingDelta 1 + 2 * savingDelta 2) + 4 * creditUnit ≤ _
  linarith only [hWeightedC, hWeightedSimple, hAdditional]

end StableMatchingBounds
