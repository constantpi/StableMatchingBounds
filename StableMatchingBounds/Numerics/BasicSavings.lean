import StableMatchingBounds.AdditiveSavings.IntegratedSavings
import StableMatchingBounds.Numerics.GeometricBenchmark

open Filter Topology Asymptotics
open scoped BigOperators

namespace StableMatchingBounds

/-- 付録Bの残差下界に現れる有理式を、望遠和として足し上げる。 -/
private theorem hasSum_savingDeltaTwo_remainder (N : ℕ) :
    HasSum (fun i : ℕ =>
      let j : ℝ := (N : ℝ) + (i : ℝ) + 1
      2 / ((j + 1) * (j + 2) * (j + 3) * (j + 4)))
      (2 / (3 * (N + 2 : ℝ) * (N + 3 : ℝ) * (N + 4 : ℝ))) := by
  let remainder (i : ℕ) :=
    2 / (3 * ((N : ℝ) + (i : ℝ) + 2) * ((N : ℝ) + (i : ℝ) + 3) *
      ((N : ℝ) + (i : ℝ) + 4))
  have hDiff (i : ℕ) :
      remainder i - remainder (i + 1) =
        let j : ℝ := (N : ℝ) + (i : ℝ) + 1
        2 / ((j + 1) * (j + 2) * (j + 3) * (j + 4)) := by
    simp only [remainder, Nat.cast_add, Nat.cast_one]
    field_simp
    ring_nf
  have hInv (c : ℝ) : Tendsto (fun i : ℕ => ((i : ℝ) + c)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hTendsto : Tendsto remainder atTop (𝓝 0) := by
    have h := (((hInv ((N : ℝ) + 2)).mul (hInv ((N : ℝ) + 3))).mul
      (hInv ((N : ℝ) + 4))).const_mul (2 / 3)
    simp only [mul_zero] at h
    convert h using 1
    ext i
    dsimp only [remainder]
    field_simp
    ring_nf
  have hPartial (K : ℕ) : (∑ i ∈ Finset.range K, (remainder i - remainder (i + 1))) =
      remainder 0 - remainder K := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  have hSum : HasSum (fun i => remainder i - remainder (i + 1)) (remainder 0) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => ?_) _).mpr
    · simp_rw [hPartial]
      simpa only [sub_zero] using (tendsto_const_nhds.sub hTendsto :
        Tendsto (fun K => remainder 0 - remainder K) atTop (𝓝 (remainder 0 - 0)))
    · rw [hDiff]
      positivity
  simp only [hDiff, remainder, Nat.cast_zero, add_zero] at hSum
  exact hSum

-- 原稿: lem:delta2-lower-bound
/-- 深さ2の節約量は、最初の部分和に付録Bの残差下界を加えた値より大きい。 -/
theorem partialSum_add_remainder_lt_savingDelta_two (N : ℕ) (hN : 2 ≤ N) :
    (∑ i ∈ Finset.range (N - 1),
      let j : ℝ := (i : ℝ) + 2
      2 * Real.log (1 + 1 / j) / ((j + 1) * (j + 2) * (j + 3))) +
      2 / (3 * (N + 2 : ℝ) * (N + 3 : ℝ) * (N + 4 : ℝ)) <
        savingDelta 2 := by
  let term (i : ℕ) :=
    let j : ℝ := (i : ℝ) + 2
    2 * Real.log (1 + 1 / j) / ((j + 1) * (j + 2) * (j + 3))
  have hRewrite (i : ℕ) :
      (let j : ℝ := (2 : ℕ) + (i : ℝ)
       2 * Real.log ((j + 1) / j) / ((j + 1) * (j + 2) * (j + 3))) = term i := by
    let j : ℝ := (i : ℝ) + 2
    have hj : 0 < j := by positivity
    have hRatio : (j + 1) / j = 1 + 1 / j := by
      rw [add_div, div_self hj.ne']
    simp only [term, Nat.cast_ofNat, add_comm (2 : ℝ) (i : ℝ)]
    change 2 * Real.log ((j + 1) / j) / ((j + 1) * (j + 2) * (j + 3)) = _
    rw [hRatio]
  have hTotal : savingDelta 2 = ∑' i, term i := tsum_congr hRewrite
  have hSummable : Summable term := (summable_savingDelta_terms 2 (by decide)).congr hRewrite
  have hTail : Summable (fun i => term (i + (N - 1))) :=
    (summable_nat_add_iff (N - 1)).mpr hSummable
  let bound (i : ℕ) :=
    let j : ℝ := (N : ℝ) + (i : ℝ) + 1
    2 / ((j + 1) * (j + 2) * (j + 3) * (j + 4))
  have hBound : HasSum bound (2 / (3 * (N + 2 : ℝ) * (N + 3 : ℝ) * (N + 4 : ℝ))) :=
    hasSum_savingDeltaTwo_remainder N
  have hStrict (i : ℕ) : bound i < term (i + (N - 1)) := by
    let j : ℝ := (N : ℝ) + (i : ℝ) + 1
    have hj : 0 < j := by positivity
    have hIndex : ((i + (N - 1) : ℕ) : ℝ) + 2 = j := by
      have hOne : 1 ≤ N := by omega
      simp only [j, Nat.cast_add, Nat.cast_sub hOne, Nat.cast_one]
      ring
    have hLog : 1 / (j + 1) ≤ Real.log (1 + 1 / j) := by
      have hPos : 0 < 1 + 1 / j := by positivity
      have hRatio : 1 - (1 + 1 / j)⁻¹ = 1 / (j + 1) := by
        field_simp
      simpa only [hRatio] using Real.one_sub_inv_le_log_of_pos hPos
    have hInv : 1 / (j + 4) < 1 / (j + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    change 2 / ((j + 1) * (j + 2) * (j + 3) * (j + 4)) < term (i + (N - 1))
    dsimp only [term]
    rw [hIndex]
    rw [show 2 / ((j + 1) * (j + 2) * (j + 3) * (j + 4)) =
        (2 * (1 / (j + 4))) / ((j + 1) * (j + 2) * (j + 3)) by
          field_simp
          ring_nf]
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (hInv.trans_le hLog) (by norm_num)) (by positivity)
  have hRemainder := Summable.tsum_lt_tsum (i := 0) (fun i => (hStrict i).le) (hStrict 0)
    hBound.summable hTail
  rw [hBound.tsum_eq] at hRemainder
  rw [hTotal, ← hSummable.sum_add_tsum_nat_add (N - 1)]
  exact add_lt_add_left hRemainder _

-- 原稿: lem:numerical-thresholds（証明中の Q_k）
/-- 付録Bの有理数上界 Q_k。共通する対数の係数をまとめた上で近似する。 -/
def geometricBenchmarkSubDeltaTwoUpperCertificate (k : ℕ) : ℚ :=
  (2 / 3 : ℚ) * logApproxUpper 6 2 +
    (∑ i ∈ Finset.range 23,
      let j : ℚ := (i : ℚ) + 2
      (2 / (j + 2)) * (1 - (k : ℚ) / ((j + 1) * (j + 3))) *
        logApproxUpper 6 (1 + 1 / j)) +
    101 / 1300 - (k : ℚ) / 29484

-- 原稿: lem:numerical-thresholds（証明中の R₂）
/-- 3.060 の上界に使う付録Bの有理数 R₂。 -/
def basicSavingsUpperCertificate : ℚ :=
  geometricBenchmarkSubDeltaTwoUpperCertificate 2 - logApproxLower 6 2 / 18

-- 原稿: lem:numerical-thresholds（C₀ − kδ₂ の上界）
/-- 付録Bの共通の有理数計算で、基準値から kδ₂ を引いた値を上から抑える。 -/
theorem geometricBenchmarkC0_sub_mul_savingDelta_two_lt_upperCertificate
    (k : ℕ) (hk : k ≤ 6) :
    geometricBenchmarkC0 - (k : ℝ) * savingDelta 2 <
      (geometricBenchmarkSubDeltaTwoUpperCertificate k : ℝ) := by
  let geometricTerm (i : ℕ) :=
    let j : ℝ := (i : ℝ) + 1
    2 * Real.log (1 + 1 / j) / (j + 2)
  let deltaTerm (i : ℕ) :=
    let j : ℝ := (i : ℝ) + 2
    2 * Real.log (1 + 1 / j) / ((j + 1) * (j + 2) * (j + 3))
  let coefficient (j : ℝ) := (2 / (j + 2)) * (1 - (k : ℝ) / ((j + 1) * (j + 3)))
  have hGeometric :
      geometricBenchmarkC0 < (∑ i ∈ Finset.range 24, geometricTerm i) + 101 / 1300 := by
    convert geometricBenchmarkC0_lt_partialSum_add_remainder 24 (by decide) using 1
    simp only [geometricTerm, show ∀ i : ℕ, (i : ℝ) + 1 + 2 = (i : ℝ) + 3 by
      intro i
      ring]
    ring
  have hDelta :
      (∑ i ∈ Finset.range 23, deltaTerm i) + 1 / 29484 < savingDelta 2 := by
    convert partialSum_add_remainder_lt_savingDelta_two 24 (by decide) using 1
    norm_num [deltaTerm]
  have hHead : geometricTerm 0 = (2 / 3 : ℝ) * Real.log 2 := by
    norm_num [geometricTerm]
    ring
  have hSplit : (∑ i ∈ Finset.range 24, geometricTerm i) =
      (2 / 3 : ℝ) * Real.log 2 + ∑ i ∈ Finset.range 23, geometricTerm (i + 1) := by
    rw [Finset.sum_range_succ', hHead, add_comm]
  have hCombine :
      (∑ i ∈ Finset.range 23, geometricTerm (i + 1)) -
        (∑ i ∈ Finset.range 23, (k : ℝ) * deltaTerm i) =
      ∑ i ∈ Finset.range 23,
        let j : ℝ := (i : ℝ) + 2
        coefficient j * Real.log (1 + 1 / j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [geometricTerm, deltaTerm, coefficient, Nat.cast_add, Nat.cast_one]
    rw [show (i : ℝ) + 1 + 1 = (i : ℝ) + 2 by ring]
    field_simp
    ring
  have hCombined : geometricBenchmarkC0 - (k : ℝ) * savingDelta 2 <
      (2 / 3 : ℝ) * Real.log 2 +
        (∑ i ∈ Finset.range 23,
          let j : ℝ := (i : ℝ) + 2
          coefficient j * Real.log (1 + 1 / j)) +
        101 / 1300 - (k : ℝ) / 29484 := by
    calc
      _ < ((∑ i ∈ Finset.range 24, geometricTerm i) + 101 / 1300) -
          (k : ℝ) * ((∑ i ∈ Finset.range 23, deltaTerm i) + 1 / 29484) :=
        (sub_lt_sub_right hGeometric _).trans_le
          (sub_le_sub_left (mul_le_mul_of_nonneg_left hDelta.le (Nat.cast_nonneg k)) _)
      _ = _ := by
        rw [hSplit, mul_add, Finset.mul_sum]
        linarith only [hCombine]
  have hCoefficient (i : ℕ) : 0 ≤ coefficient ((i : ℝ) + 2) := by
    let j : ℝ := (i : ℝ) + 2
    have hj : 2 ≤ j := le_add_of_nonneg_left (Nat.cast_nonneg i)
    have hkReal : (k : ℝ) ≤ 6 := by exact_mod_cast hk
    change 0 ≤ (2 / (j + 2)) * (1 - (k : ℝ) / ((j + 1) * (j + 3)))
    apply mul_nonneg (by positivity)
    apply sub_nonneg.mpr ((div_le_one (by positivity)).mpr ?_)
    calc
      (k : ℝ) ≤ 6 := hkReal
      _ ≤ (3 : ℝ) * 5 := by norm_num
      _ ≤ (j + 1) * (j + 3) := by gcongr <;> linarith
  have hApprox :
      (∑ i ∈ Finset.range 23,
        let j : ℝ := (i : ℝ) + 2
        coefficient j * Real.log (1 + 1 / j)) ≤
      ∑ i ∈ Finset.range 23,
        coefficient ((i : ℝ) + 2) *
          (logApproxUpper 6 (1 + 1 / ((i : ℚ) + 2)) : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    have hLog := (logApprox_bounds 6 (1 + 1 / ((i : ℚ) + 2))
      (lt_add_of_pos_right 1 (by positivity))).2.le
    push_cast at hLog
    exact mul_le_mul_of_nonneg_left hLog (hCoefficient i)
  have hLogTwo := (logApprox_bounds 6 (2 : ℚ) (by norm_num)).2.le
  norm_num at hLogTwo
  apply hCombined.trans_le
  unfold geometricBenchmarkSubDeltaTwoUpperCertificate
  push_cast
  simp only [coefficient] at hApprox ⊢
  linarith only [hApprox, hLogTwo]

-- 原稿: lem:numerical-thresholds（3.060 の行）
/-- 付録Bの 3.060 の行に現れる有理数の大小を厳密に比較する。 -/
private theorem basicSavingsUpperCertificate_lt_logThresholdLowerCertificate :
    basicSavingsUpperCertificate < logThresholdLowerCertificate (3060 / 1000) := by
  norm_num [basicSavingsUpperCertificate, geometricBenchmarkSubDeltaTwoUpperCertificate,
    logThresholdLowerCertificate, logApproxUpper, logApproxLower, Finset.sum_range_succ]

-- 原稿: lem:numerical-thresholds（第2不等式）
/-- 基本クレジットの下界を引いた基準値は log 3.060 より小さい。 -/
theorem geometricBenchmarkC0_sub_basicSavings_lt_log_3060 :
    geometricBenchmarkC0 - (2 / 3 : ℝ) * (savingDelta 1 + 2 * savingDelta 2) <
      Real.log (3.060 : ℝ) := by
  have hQ : geometricBenchmarkC0 - 2 * savingDelta 2 <
      (geometricBenchmarkSubDeltaTwoUpperCertificate 2 : ℝ) :=
    geometricBenchmarkC0_sub_mul_savingDelta_two_lt_upperCertificate 2 (by decide)
  have hLogTwo := (logApprox_bounds 6 (2 : ℚ) (by norm_num)).1
  norm_num at hLogTwo
  have hR : geometricBenchmarkC0 - (2 / 3 : ℝ) * (savingDelta 1 + 2 * savingDelta 2) <
      (basicSavingsUpperCertificate : ℝ) := by
    unfold basicSavingsUpperCertificate
    push_cast
    linarith only [hQ, hLogTwo, savingDelta_one_sub_two]
  have hLower := logThresholdLowerCertificate_lt_log (3060 / 1000) (by norm_num)
  have hCast : ((3060 / 1000 : ℚ) : ℝ) = (3.060 : ℝ) := by norm_num
  rw [hCast] at hLower
  exact hR.trans
    ((Rat.cast_lt.mpr basicSavingsUpperCertificate_lt_logThresholdLowerCertificate).trans hLower)

end StableMatchingBounds
