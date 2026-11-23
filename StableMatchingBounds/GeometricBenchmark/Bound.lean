import StableMatchingBounds.ConeCandidates.CandidateBound
import StableMatchingBounds.GeometricBenchmark.Comparison
import StableMatchingBounds.Numerics.GeometricBenchmark
import StableMatchingBounds.Reveal.RandomEntropy

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace StableMatchingBounds

-- 原稿: thm:geometric-benchmark（証明中の固定した下方閉集合での上界）
/-- 固定した下方閉集合と男性について、候補数の対数の期待値を幾何分布の基準値で抑える。 -/
theorem expected_log_candidateCount_le_geometricBenchmarkC0
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (m : smp.Man) :
    (revealPriorityMeasure smp)[fun U =>
      Real.log (candidateCount D U m : ℝ)] ≤ geometricBenchmarkC0 := by
  let μ := revealPriorityMeasure smp
  let unitInterval := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  let score (U : RevealPriority smp) := Cone.logOneAddDepths D U U m
  have hScore : Integrable score μ :=
    integrable_logOneAddDepths μ D m measurable_id measurable_id
  have hCandidate :
      (fun U : RevealPriority smp => Real.log (candidateCount D U m : ℝ)) ≤ᶠ[ae μ] score := by
    change ∀ᵐ U ∂μ, Real.log (candidateCount D U m : ℝ) ≤ score U
    filter_upwards [ae_injective_revealPriority smp] with U hU
    apply Real.log_le_log (by exact_mod_cast candidateCount_pos D U m)
    change (candidateCount D U m : ℝ) ≤
      1 + (Cone.maxUnrevealedDepth D .backward U m : ℝ) +
        (Cone.maxUnrevealedDepth D .forward U m : ℝ)
    exact_mod_cast candidateCount_le_one_add_maxUnrevealedDepth D U m hU
  have hInside : ∀ᵐ x ∂unitInterval, x ∈ Set.Ioo (0 : ℝ) 1 := by
    unfold unitInterval
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hFixed :
      (fun x => (revealPriorityMeasureWithFixed m x)[score])
        ≤ᶠ[ae unitInterval] geometricLogExpectation := by
    change ∀ᵐ x ∂unitInterval,
      (revealPriorityMeasureWithFixed m x)[score] ≤ geometricLogExpectation x
    filter_upwards [hInside] with x hx
    exact expected_logOneAddDepths_le_geometricLogExpectation D m x hx
  have hBound :
      (∫ x, (revealPriorityMeasureWithFixed m x)[score] ∂unitInterval) ≤
        ∫ x, geometricLogExpectation x ∂unitInterval :=
    integral_mono_ae (integrable_expected_revealPriorityMeasureWithFixed m hScore)
      integrable_geometricLogExpectation hFixed
  rw [average_geometricLogExpectation_eq_geometricBenchmarkC0] at hBound
  have hScoreBound : μ[score] ≤ geometricBenchmarkC0 := by
    rw [integral_revealPriorityMeasure_eq_integral_withFixed m hScore]
    exact hBound
  exact (integral_mono_ae (g := score) (integrable_log_candidateCount D m) hScore hCandidate).trans
    hScoreBound

-- 原稿: thm:geometric-benchmark（証明中の対数上界）
/-- 安定マッチング数の対数は、男性の人数と幾何分布の基準値の積以下である。 -/
theorem log_card_stableMatching_le_mul_geometricBenchmarkC0
    {n : ℕ} (smp : SMP n) :
    Real.log (Fintype.card smp.StableMatching : ℝ) ≤
      (n : ℝ) * geometricBenchmarkC0 := by
  let μ := revealPriorityMeasure smp
  have hAverage (m : smp.Man) :
      μ[fun U : RevealPriority smp =>
        𝔼 D, Real.log (candidateCount D U m : ℝ)] ≤ geometricBenchmarkC0 := by
    simp only [Fintype.expect_eq_sum_div_card]
    rw [integral_div, integral_finset_sum _ (fun D _ => integrable_log_candidateCount D m)]
    let count := Fintype.card (LowerSet (Rotation smp))
    have hCount : (count : ℝ) ≠ 0 := by
      have hPos : 0 < count := Fintype.card_pos
      exact_mod_cast hPos.ne'
    calc
      _ ≤ (∑ _D : LowerSet (Rotation smp), geometricBenchmarkC0) / (count : ℝ) :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun D _ => expected_log_candidateCount_le_geometricBenchmarkC0 D m)
          (Nat.cast_nonneg _)
      _ = geometricBenchmarkC0 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_div_cancel_left₀ _ hCount
  calc
    _ ≤ ∑ m : smp.Man, μ[fun U : RevealPriority smp =>
        𝔼 D, Real.log (candidateCount D U m : ℝ)] :=
      log_card_stableMatching_le_sum_expected_log_candidateCount smp
    _ ≤ ∑ _m : smp.Man, geometricBenchmarkC0 := Finset.sum_le_sum (fun m _ => hAverage m)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, SMP.card_man, nsmul_eq_mul]

-- 原稿: thm:geometric-benchmark
/-- 男性が少なくとも一人いるとき、安定マッチング数は 3.332 の n 乗より小さい。 -/
theorem card_stableMatching_lt_pow_3332
    {n : ℕ} (smp : SMP n) (hn : 0 < n) :
    (Fintype.card smp.StableMatching : ℝ) < (3.332 : ℝ) ^ n := by
  have hCard : 0 < (Fintype.card smp.StableMatching : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card smp.StableMatching)
  apply (Real.log_lt_log_iff hCard (by positivity)).mp
  rw [Real.log_pow]
  exact (log_card_stableMatching_le_mul_geometricBenchmarkC0 smp).trans_lt
    (mul_lt_mul_of_pos_left geometricBenchmarkC0_lt_log_3332 (Nat.cast_pos.mpr hn))

-- 原稿: thm:geometric-benchmark（非狭義の上界）
/-- 安定マッチング数は、男性が零人の場合も含めて 3.332 の n 乗以下である。 -/
theorem card_stableMatching_le_pow_3332
    {n : ℕ} (smp : SMP n) :
    (Fintype.card smp.StableMatching : ℝ) ≤ (3.332 : ℝ) ^ n := by
  have hCard : 0 < (Fintype.card smp.StableMatching : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card smp.StableMatching)
  apply (Real.log_le_log_iff hCard (by positivity)).mp
  rw [Real.log_pow]
  exact (log_card_stableMatching_le_mul_geometricBenchmarkC0 smp).trans
    (mul_le_mul_of_nonneg_left geometricBenchmarkC0_lt_log_3332.le (Nat.cast_nonneg n))

end StableMatchingBounds
