import StableMatchingBounds.AdditiveSavings.TailDeficit
import StableMatchingBounds.GeometricBenchmark.Comparison

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace StableMatchingBounds

/-- 裾和公式を、収束する実数値級数の等式に移す。 -/
private theorem integral_eq_add_tsum_nat_tail
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (f : ℕ → ℝ) (hf : Monotone f) (h0 : 0 ≤ f 0) (hInt : Integrable f μ) :
    let term (k : ℕ) := μ.real (Set.Ici (k + 1)) * (f (k + 1) - f k)
    Summable term ∧ μ[f] = f 0 + ∑' k, term k := by
  let term (k : ℕ) := μ.real (Set.Ici (k + 1)) * (f (k + 1) - f k)
  let mass (k : ℕ) := ENNReal.ofReal (f (k + 1) - f k) * μ (Set.Ici (k + 1))
  have hJump (k : ℕ) : 0 ≤ f (k + 1) - f k := sub_nonneg.mpr (hf (Nat.le_succ k))
  have hNonneg : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall fun k => h0.trans (hf (Nat.zero_le k))
  have hSum : ENNReal.ofReal (μ[f]) = ENNReal.ofReal (f 0) + ∑' k, mass k :=
    (ofReal_integral_eq_lintegral_ofReal hInt hNonneg).trans (lintegral_eq_tsum_nat_tail μ f hf h0)
  have hFinite : (∑' k, mass k) ≠ ⊤ := by
    intro h
    rw [h, add_top] at hSum
    exact ENNReal.ofReal_ne_top hSum
  have hMassFinite (k : ℕ) : mass k ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hReal (k : ℕ) : (mass k).toReal = term k := by
    simp only [mass, term, Measure.real_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hJump k)]
    exact mul_comm _ _
  have hCoe (k : ℕ) : (↑(mass k).toNNReal : ℝ≥0∞) = mass k :=
    ENNReal.coe_toNNReal (hMassFinite k)
  have hTerm : Summable term := by
    apply (ENNReal.tsum_coe_ne_top_iff_summable_coe.mp ?_).congr hReal
    simpa only [hCoe] using hFinite
  have hIntegralNonneg : 0 ≤ μ[f] := integral_nonneg fun k => h0.trans (hf (Nat.zero_le k))
  have h := congrArg ENNReal.toReal hSum
  rw [ENNReal.toReal_ofReal hIntegralNonneg, ENNReal.toReal_add ENNReal.ofReal_ne_top hFinite,
    ENNReal.toReal_ofReal h0, ENNReal.tsum_toReal_eq hMassFinite] at h
  simp_rw [hReal] at h
  exact ⟨hTerm, h⟩

-- 原稿: Entropy bound from tail-probability deficits（証明中の期待値の差分公式）
/-- 二つの分布での単調関数の期待値の差を、裾確率の差の級数で表す。 -/
theorem integral_sub_eq_tsum_nat_tail_sub
    (μ ν : Measure ℕ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : ℕ → ℝ) (hf : Monotone f) (h0 : 0 ≤ f 0)
    (hμ : Integrable f μ) (hν : Integrable f ν) :
    ν[f] - μ[f] =
      ∑' k : ℕ, (ν.real (Set.Ici (k + 1)) - μ.real (Set.Ici (k + 1))) *
        (f (k + 1) - f k) := by
  obtain ⟨hTermμ, hEqμ⟩ := integral_eq_add_tsum_nat_tail μ f hf h0 hμ
  obtain ⟨hTermν, hEqν⟩ := integral_eq_add_tsum_nat_tail ν f hf h0 hν
  simp only [sub_mul]
  rw [hTermν.tsum_sub hTermμ, hEqν, hEqμ]
  ring

-- 原稿: Entropy bound from tail-probability deficits（証明中の重みの比較）
/-- 裾確率が幾何分布以下なら、対数の増分の期待値は重み以上である。 -/
private theorem tailDeficitWeight_le_integral_logRatio_of_tail_le
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 0 < k)
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hTail : ∀ j : ℕ, ν (Set.Ici (j + 1)) ≤
      geometricMeasure hx.1 hx.2.le (Set.Ici (j + 1))) :
    tailDeficitWeight x k ≤
      ν[fun g : ℕ => Real.log (((g : ℝ) + k + 1) / ((g : ℝ) + k))] := by
  let γ := geometricMeasure hx.1 hx.2.le
  letI : IsProbabilityMeasure γ := isProbabilityMeasureGeometric hx.1 hx.2.le
  let ratio (g : ℕ) := ((g : ℝ) + k + 1) / ((g : ℝ) + k)
  let logRatio (g : ℕ) := Real.log (ratio g)
  let complement (g : ℕ) := Real.log 2 - logRatio g
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hDenom (g : ℕ) : 0 < (g : ℝ) + k := by positivity
  have hRewrite (g : ℕ) : ratio g = 1 + 1 / ((g : ℝ) + k) := by
    dsimp only [ratio]
    rw [add_div, div_self (hDenom g).ne']
  have hRatioGe (g : ℕ) : 1 ≤ ratio g := by
    rw [hRewrite]
    exact le_add_of_nonneg_right (by positivity)
  have hLogBounds (g : ℕ) : 0 ≤ logRatio g ∧ logRatio g ≤ Real.log 2 := by
    refine ⟨Real.log_nonneg (hRatioGe g), Real.log_le_log (zero_lt_one.trans_le (hRatioGe g)) ?_⟩
    rw [hRewrite]
    have hg : 0 ≤ (g : ℝ) := Nat.cast_nonneg g
    linarith [(div_le_one (hDenom g)).mpr (show 1 ≤ (g : ℝ) + k by linarith)]
  have hMono : Monotone complement := by
    intro a b hab
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    apply sub_le_sub_left
    apply Real.log_le_log (zero_lt_one.trans_le (hRatioGe b))
    rw [hRewrite, hRewrite]
    exact add_le_add_left (one_div_le_one_div_of_le (hDenom a) (by linarith)) _
  have hLogInt (ρ : Measure ℕ) [IsProbabilityMeasure ρ] : Integrable logRatio ρ := by
    have hMeas : Measurable logRatio := Measurable.of_discrete
    apply (integrable_const (Real.log 2)).mono' hMeas.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun g => by
      simpa only [Real.norm_of_nonneg (hLogBounds g).1] using (hLogBounds g).2
  have hCompInt (ρ : Measure ℕ) [IsProbabilityMeasure ρ] : Integrable complement ρ :=
    (integrable_const (Real.log 2)).sub (hLogInt ρ)
  have hCompEq (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
      ρ[complement] = Real.log 2 - ρ[logRatio] := by
    change (∫ g, Real.log 2 - logRatio g ∂ρ) = _
    rw [integral_sub (integrable_const _) (hLogInt ρ)]
    simp [Measure.real_def]
  have hDiff := integral_sub_eq_tsum_nat_tail_sub ν γ complement hMono
    (sub_nonneg.mpr (hLogBounds 0).2) (hCompInt ν) (hCompInt γ)
  have hNonneg : 0 ≤ γ[complement] - ν[complement] := by
    rw [hDiff]
    apply tsum_nonneg
    intro j
    apply mul_nonneg
    · exact sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top γ _) (hTail j))
    · exact sub_nonneg.mpr (hMono (Nat.le_succ j))
  rw [hCompEq γ, hCompEq ν] at hNonneg
  rw [tailDeficitWeight, dif_pos hx]
  change γ[logRatio] ≤ ν[logRatio]
  linarith

-- 原稿: Entropy bound from tail-probability deficits（証明中の級数の収束）
/-- 固定した優先度で、両方向の重み付きの不足分は可算和を持つ。 -/
theorem summable_weightedTailDeficits
    {n : ℕ} {smp : SMP n} (D : LowerSet (Rotation smp)) (m : smp.Man)
    (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ =>
      (tailProbabilityDeficit D .backward m x (k + 1) +
        tailProbabilityDeficit D .forward m x (k + 1)) * tailDeficitWeight x (k + 1)) := by
  have hy : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  have hy' : 1 - x < 1 := by linarith [hx.1]
  have hGeom := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hy hy')
  apply (hGeom.mul_left (2 * Real.log 2)).of_nonneg_of_le
  · intro k
    have hk := Nat.zero_lt_succ k
    exact mul_nonneg
      (add_nonneg (tailProbabilityDeficit_bounds D .backward m hx hk).1
        (tailProbabilityDeficit_bounds D .forward m hx hk).1)
      (tailDeficitWeight_bounds hx hk).1
  · intro k
    have hk := Nat.zero_lt_succ k
    calc
      _ ≤ ((1 - x) ^ (k + 1) + (1 - x) ^ (k + 1)) * Real.log 2 :=
        mul_le_mul
          (add_le_add (tailProbabilityDeficit_bounds D .backward m hx hk).2
            (tailProbabilityDeficit_bounds D .forward m hx hk).2)
          (tailDeficitWeight_bounds hx hk).2 (tailDeficitWeight_bounds hx hk).1
          (add_nonneg (pow_nonneg hy _) (pow_nonneg hy _))
      _ = _ := by ring

end StableMatchingBounds
