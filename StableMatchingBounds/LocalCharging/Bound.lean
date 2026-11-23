import StableMatchingBounds.LocalCharging.Average
import StableMatchingBounds.LocalCharging.AvailableSavings
import StableMatchingBounds.Reveal.RandomEntropy

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ}

-- 原稿: lem:basic-additional-credits
/-- 平均基本クレジットと平均追加クレジットを引いた基準値で、安定マッチング数の対数を抑える。 -/
theorem log_card_stableMatching_le_mul_C0_sub_averageCredits
    (smp : SMP n) :
    Real.log (Fintype.card smp.StableMatching : ℝ) ≤
      (n : ℝ) *
        (geometricBenchmarkC0 - averageBasicCredit smp - averageAdditionalCredit smp) := by
  let μ := revealPriorityMeasure smp
  let score (D : LowerSet (Rotation smp)) (m : smp.Man) (U : RevealPriority smp) : ℝ :=
    Real.log (candidateCount D U m : ℝ)
  let credits (D : LowerSet (Rotation smp)) (m : smp.Man) : ℝ :=
    (basicCredit D .forward m + basicCredit D .backward m) +
      (additionalCredit D .forward m + additionalCredit D .backward m)
  have hAverage (m : smp.Man) :
      μ[fun U => 𝔼 D, score D m U] ≤ 𝔼 D, (geometricBenchmarkC0 - credits D m) := by
    simp only [Fintype.expect_eq_sum_div_card]
    rw [integral_div, integral_finset_sum _ (fun D _ => integrable_log_candidateCount D m)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro D _
    simpa only [score, credits, add_assoc] using
      expected_log_candidateCount_le_C0_sub_basicAndAdditionalCredits D m
  have hCredits :
      (𝔼 D, 𝔼 m, credits D m) = averageBasicCredit smp + averageAdditionalCredit smp := by
    simp only [credits, averageBasicCredit, averageAdditionalCredit, Finset.expect_add_distrib]
  calc
    _ ≤ ∑ m : smp.Man, μ[fun U => 𝔼 D, score D m U] :=
      log_card_stableMatching_le_sum_expected_log_candidateCount smp
    _ ≤ ∑ m : smp.Man, 𝔼 D, (geometricBenchmarkC0 - credits D m) :=
      Finset.sum_le_sum fun m _ => hAverage m
    _ = 𝔼 D, (∑ m : smp.Man, (geometricBenchmarkC0 - credits D m)) :=
      (Finset.expect_sum_comm _ _ (fun D m => geometricBenchmarkC0 - credits D m)).symm
    _ = 𝔼 D, ((n : ℝ) * geometricBenchmarkC0 - (n : ℝ) * (𝔼 m, credits D m)) := by
      apply Finset.expect_congr rfl
      intro D _
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Fintype.card_mul_expect, SMP.card_man]
    _ = _ := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect, hCredits]
      ring

-- 原稿: thm:main（付録Bの数値評価を適用する前の対数上界）
/-- 基本・追加クレジットの下界を用いた安定マッチング数の対数上界。 -/
theorem log_card_stableMatching_le_mul_C0_sub_basicAndAdditionalSavings
    (smp : SMP n) :
    Real.log (Fintype.card smp.StableMatching : ℝ) ≤
      (n : ℝ) * (geometricBenchmarkC0 -
        (2 / 3 : ℝ) * (savingDelta 1 + 2 * savingDelta 2) -
        4 * savingDelta 4) := by
  have hBound := log_card_stableMatching_le_mul_C0_sub_averageCredits smp
  by_cases hn : 0 < n
  · apply hBound.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    linarith only [basicAndAdditionalSavings_le_averageCredits smp hn]
  · have hnReal : (n : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos hn
    simpa only [hnReal, zero_mul] using hBound

end StableMatchingBounds
