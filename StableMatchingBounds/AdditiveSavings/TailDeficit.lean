import StableMatchingBounds.ConeCandidates.DepthProbability
import StableMatchingBounds.GeometricBenchmark.Independent

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace StableMatchingBounds

-- 原稿: Tail-probability deficits and weights
/-- 幾何分布の裾確率から、指定方向の最大未公開深度の裾確率を引いた値。 -/
noncomputable def tailProbabilityDeficit {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (x : ℝ) (k : ℕ) : ℝ :=
  (1 - x) ^ k -
    (revealPriorityMeasureWithFixed m x
      {U | k ≤ Cone.maxUnrevealedDepth D dir U m}).toReal

-- 原稿: Tail-probability deficits and weights
/-- 幾何分布に関する深さ `k` の対数の増分の期待値。 -/
noncomputable def tailDeficitWeight (x : ℝ) (k : ℕ) : ℝ :=
  if hx : x ∈ Set.Ioo (0 : ℝ) 1 then
    (geometricMeasure hx.1 hx.2.le)[fun g : ℕ =>
      Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k))]
  else 0

-- 原稿: Tail-probability deficits and weights
/-- 裾確率の不足分は非負であり、幾何分布の裾確率以下である。 -/
theorem tailProbabilityDeficit_bounds {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k) :
    0 ≤ tailProbabilityDeficit D dir m x k ∧
      tailProbabilityDeficit D dir m x k ≤ (1 - x) ^ k := by
  unfold tailProbabilityDeficit
  refine ⟨sub_nonneg.mpr ?_, sub_le_self _ ENNReal.toReal_nonneg⟩
  have hBase : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  have hTail := (measure_maxUnrevealedDepth_ge_withFixed D dir m x hx k hk).2
  rw [← ENNReal.ofReal_pow hBase] at hTail
  simpa only [ENNReal.toReal_ofReal (pow_nonneg hBase k)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hTail

/-- 正の深さにおける対数の増分は、零以上 `log 2` 以下である。 -/
private theorem logRatio_bounds {k : ℕ} (hk : 0 < k) (g : ℕ) :
    0 ≤ Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k)) ∧
      Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k)) ≤ Real.log 2 := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hg : 0 ≤ (g : ℝ) := Nat.cast_nonneg g
  have hDenom : 0 < (g : ℝ) + k := by linarith
  have hLower : 1 ≤ ((g : ℝ) + k + 1) / ((g : ℝ) + k) :=
    (le_div_iff₀ hDenom).mpr (by linarith)
  have hUpper : ((g : ℝ) + k + 1) / ((g : ℝ) + k) ≤ 2 :=
    (div_le_iff₀ hDenom).mpr (by linarith)
  exact ⟨Real.log_nonneg hLower, Real.log_le_log (zero_lt_one.trans_le hLower) hUpper⟩

/-- 対数の増分は、どの確率測度に関しても可積分である。 -/
private theorem integrable_logRatio (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) :
    Integrable (fun g : ℕ => Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k))) μ := by
  have hMeas : Measurable (fun g : ℕ =>
      Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k))) := Measurable.of_discrete
  apply (integrable_const (Real.log 2)).mono' hMeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun g => by
    rw [Real.norm_of_nonneg (logRatio_bounds hk g).1]
    exact (logRatio_bounds hk g).2

-- 原稿: Tail-probability deficits and weights（重みの範囲）
/-- 正の深さの重みは非負であり、`log 2` 以下である。 -/
theorem tailDeficitWeight_bounds
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k) :
    0 ≤ tailDeficitWeight x k ∧ tailDeficitWeight x k ≤ Real.log 2 := by
  rw [tailDeficitWeight, dif_pos hx]
  let μ := geometricMeasure hx.1 hx.2.le
  letI : IsProbabilityMeasure μ := isProbabilityMeasureGeometric hx.1 hx.2.le
  refine ⟨integral_nonneg (fun g => (logRatio_bounds hk g).1), ?_⟩
  have h := integral_mono (integrable_logRatio μ hk)
    (integrable_const (Real.log 2)) (fun g => (logRatio_bounds hk g).2)
  simpa [Measure.real_def] using h

-- 原稿: Integrated savings（証明中の重みの級数表示）
/-- 重みの期待値を幾何分布の確率質量を用いた級数で表す。 -/
theorem tailDeficitWeight_eq_tsum
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k) :
    tailDeficitWeight x k =
      ∑' g : ℕ, x * (1 - x) ^ g *
        Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k)) := by
  rw [tailDeficitWeight, dif_pos hx]
  let μ := geometricMeasure hx.1 hx.2.le
  letI : IsProbabilityMeasure μ := isProbabilityMeasureGeometric hx.1 hx.2.le
  change (∫ g : ℕ, Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k)) ∂μ) = _
  rw [integral_countable' (integrable_logRatio μ hk)]
  apply tsum_congr
  intro g
  have hMass : μ {g} = ENNReal.ofReal ((1 - x) ^ g * x) := by
    change (geometricPMF hx.1 hx.2.le).toMeasure {g} = _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rfl
  rw [smul_eq_mul, Measure.real_def, hMass,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.2.le) _) hx.1.le),
    mul_comm ((1 - x) ^ g) x]

/-- support のサイズから、固定優先度のもとでの裾確率を抑える。 -/
private theorem fixedDepthTail_le_pow_of_supportSize
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k r : ℕ} (hk : 0 < k)
    (hSize : ((r + 1 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m k) :
    (revealPriorityMeasureWithFixed m x
      {U | k ≤ Cone.maxUnrevealedDepth D dir U m}).toReal ≤ (1 - x) ^ r := by
  have hTail := (measure_maxUnrevealedDepth_ge_withFixed D dir m x hx k hk).1
  have hBase : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  cases hSupport : Cone.kthSupport D dir m k with
  | none =>
    rw [hSupport] at hTail
    rw [hTail, ENNReal.toReal_zero]
    exact pow_nonneg hBase _
  | some S =>
    rw [hSupport] at hTail
    simp only [Cone.kthSupportSize, hSupport] at hSize
    rw [← (Set.toFinite S).cast_ncard_eq] at hSize
    have hSizeNat : r + 1 ≤ S.ncard := by exact_mod_cast hSize
    have hWitnesses : r ≤ (S \ {m}).ncard :=
      (Nat.le_sub_of_add_le hSizeNat).trans (Set.pred_ncard_le_ncard_diff_singleton S m)
    rw [hTail]
    change (ENNReal.ofReal (1 - x) ^ (S \ {m}).ncard).toReal ≤ (1 - x) ^ r
    rw [← ENNReal.ofReal_pow hBase, ENNReal.toReal_ofReal (pow_nonneg hBase _)]
    exact pow_le_pow_of_le_one hBase (by linarith [hx.1]) hWitnesses

-- 原稿: Savings from support sizes（証明中の第一の不足分下界）
/-- support のサイズが `k + 2` 以上なら、裾確率の不足分は `x * (1 - x)^k` 以上である。 -/
theorem tailProbabilityDeficit_ge_of_supportSize_ge_add_two
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k)
    (hSize : ((k + 2 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m k) :
    x * (1 - x) ^ k ≤ tailProbabilityDeficit D dir m x k := by
  have hTail := fixedDepthTail_le_pow_of_supportSize D dir m hx hk (r := k + 1) hSize
  calc
    _ = (1 - x) ^ k - (1 - x) ^ (k + 1) := by rw [pow_succ]; ring
    _ ≤ _ := sub_le_sub_left hTail _

-- 原稿: Savings from support sizes（証明中の第二の不足分下界）
/-- support のサイズが `k + 3` 以上なら、不足分に次の深さの項も加わる。 -/
theorem tailProbabilityDeficit_ge_of_supportSize_ge_add_three
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k)
    (hSize : ((k + 3 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m k) :
    x * (1 - x) ^ k + x * (1 - x) ^ (k + 1) ≤
      tailProbabilityDeficit D dir m x k := by
  have hTail := fixedDepthTail_le_pow_of_supportSize D dir m hx hk (r := k + 2) hSize
  calc
    _ = (1 - x) ^ k - (1 - x) ^ (k + 2) := by simp only [pow_add, pow_one, pow_two]; ring
    _ ≤ _ := sub_le_sub_left hTail _

end StableMatchingBounds
