import StableMatchingBounds.Numerics.BasicSavings

open scoped BigOperators

namespace StableMatchingBounds

-- 原稿: lem:numerical-thresholds（証明中の R₆）
/-- 基本・追加クレジットを引いた基準値に対する付録Bの有理数上界 R₆。 -/
def localChargingUpperCertificate : ℚ :=
  geometricBenchmarkSubDeltaTwoUpperCertificate 6 -
    logApproxLower 6 2 / 18 +
    (logApproxUpper 6 2 + logApproxUpper 6 (3 / 2)) / 15

-- 原稿: lem:numerical-thresholds（δ₂ と δ₄ の差）
/-- 深さ2と4の基準節約量の差は log 3 の60分の1である。 -/
theorem savingDelta_two_sub_four :
    savingDelta 2 - savingDelta 4 = Real.log (3 : ℝ) / 60 := by
  have hTwo := savingDelta_sub_succ 2 (by decide)
  have hThree := savingDelta_sub_succ 3 (by decide)
  norm_num at hTwo hThree
  have hThreeHalves : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hFourThirds : Real.log (4 / 3 : ℝ) = Real.log 4 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have hFour : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith only [hTwo, hThree, hThreeHalves, hFourThirds, hFour]

-- 原稿: lem:numerical-thresholds（2.999 の行）
/-- 付録Bの 2.999 の行で用いる有理数の大小を厳密に比較する。 -/
private theorem localChargingUpperCertificate_lt_logThresholdLowerCertificate :
    localChargingUpperCertificate < logThresholdLowerCertificate (2999 / 1000) := by
  norm_num [localChargingUpperCertificate, geometricBenchmarkSubDeltaTwoUpperCertificate,
    logThresholdLowerCertificate, logApproxUpper, logApproxLower, Finset.sum_range_succ]

-- 原稿: lem:numerical-thresholds（第3不等式）
/-- 基本・追加クレジットの下界を引いた基準値は log 2.999 より小さい。 -/
theorem geometricBenchmarkC0_sub_basicAndAdditionalSavings_lt_log_2999 :
    geometricBenchmarkC0 - (2 / 3 : ℝ) * (savingDelta 1 + 2 * savingDelta 2) -
      4 * savingDelta 4 < Real.log (2.999 : ℝ) := by
  have hQ : geometricBenchmarkC0 - 6 * savingDelta 2 <
      (geometricBenchmarkSubDeltaTwoUpperCertificate 6 : ℝ) :=
    geometricBenchmarkC0_sub_mul_savingDelta_two_lt_upperCertificate 6 (by decide)
  have hTwo := logApprox_bounds 6 (2 : ℚ) (by norm_num)
  have hThreeHalves := (logApprox_bounds 6 (3 / 2 : ℚ) (by norm_num)).2
  norm_num at hTwo hThreeHalves
  have hLogThree : Real.log (3 : ℝ) = Real.log 2 + Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    norm_num
  have hR : geometricBenchmarkC0 - (2 / 3 : ℝ) * (savingDelta 1 + 2 * savingDelta 2) -
      4 * savingDelta 4 < (localChargingUpperCertificate : ℝ) := by
    unfold localChargingUpperCertificate
    push_cast
    linarith only [hQ, hTwo.1, hTwo.2, hThreeHalves, hLogThree,
      savingDelta_one_sub_two, savingDelta_two_sub_four]
  have hLower := logThresholdLowerCertificate_lt_log (2999 / 1000) (by norm_num)
  have hCast : ((2999 / 1000 : ℚ) : ℝ) = (2.999 : ℝ) := by norm_num
  rw [hCast] at hLower
  exact hR.trans
    ((Rat.cast_lt.mpr localChargingUpperCertificate_lt_logThresholdLowerCertificate).trans hLower)

end StableMatchingBounds
