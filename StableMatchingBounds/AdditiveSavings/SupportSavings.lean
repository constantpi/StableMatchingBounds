import StableMatchingBounds.AdditiveSavings.Entropy
import StableMatchingBounds.AdditiveSavings.IntegratedSavings
import StableMatchingBounds.ConeCandidates.CandidateBound
import StableMatchingBounds.Reveal.RandomEntropy

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace StableMatchingBounds

-- 原稿: Savings from support sizes
/-- 一つの方向と深さについて、support のサイズから保証される節約量。 -/
noncomputable def supportSizeSaving {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (d : ℕ) : ℝ := by
  classical
  exact
    if ((d + 3 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m d then
      (1 + (d + 1 : ℝ) / (d + 4 : ℝ)) * savingDelta d
    else if ((d + 2 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m d then
      savingDelta d
    else
      0

/-- 各組の重み付き不足分は、対応する節約量を積分で保証する可積分な下界を持つ。 -/
private theorem exists_integrand_for_supportSizeSaving
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (d : ℕ) (hd : 0 < d) :
    ∃ f : ℝ → ℝ, IntegrableOn f (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,
        f x ≤ tailProbabilityDeficit D dir m x d * tailDeficitWeight x d) ∧
      supportSizeSaving D dir m d ≤ ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  classical
  let base (x : ℝ) := x * (1 - x) ^ d * tailDeficitWeight x d
  let extra (x : ℝ) := x * (1 - x) ^ (d + 1) * tailDeficitWeight x d
  have hBase : IntegrableOn base (Set.Icc 0 1) :=
    integrableOn_mul_pow_tailDeficitWeight d d hd
  have hExtra : IntegrableOn extra (Set.Icc 0 1) :=
    integrableOn_mul_pow_tailDeficitWeight d (d + 1) hd
  have hBaseIntegral : (∫ x in Set.Icc (0 : ℝ) 1, base x) = savingDelta d :=
    integral_mul_pow_tailDeficitWeight_eq_savingDelta d hd
  by_cases hThree : ((d + 3 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m d
  · refine ⟨fun x => base x + extra x, Integrable.add hBase hExtra, ?_, ?_⟩
    · intro x hx
      dsimp only [base, extra]
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right
        (tailProbabilityDeficit_ge_of_supportSize_ge_add_three D dir m hx hd hThree)
        (tailDeficitWeight_bounds hx hd).1
    · rw [supportSizeSaving, if_pos hThree, integral_add hBase hExtra, hBaseIntegral,
        add_mul, one_mul]
      exact add_le_add_right (mul_savingDelta_le_integral_mul_pow_succ_tailDeficitWeight d hd) _
  · by_cases hTwo : ((d + 2 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m d
    · refine ⟨base, hBase, ?_, ?_⟩
      · intro x hx
        exact mul_le_mul_of_nonneg_right
          (tailProbabilityDeficit_ge_of_supportSize_ge_add_two D dir m hx hd hTwo)
          (tailDeficitWeight_bounds hx hd).1
      · rw [supportSizeSaving, if_neg hThree, if_pos hTwo, hBaseIntegral]
    · refine ⟨fun _ => 0, integrable_zero _ _ _, ?_, ?_⟩
      · intro x hx
        exact mul_nonneg (tailProbabilityDeficit_bounds D dir m hx hd).1
          (tailDeficitWeight_bounds hx hd).1
      · rw [supportSizeSaving, if_neg hThree, if_neg hTwo, integral_zero]

/-- 指定した方向・深さの重み付き不足分の有限和を、全深さの級数で抑える。 -/
private theorem sum_weightedTailDeficits_le_tsum
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (m : smp.Man)
    (pairs : Finset (OutwardDirection × ℕ)) (hDepth : ∀ p ∈ pairs, 0 < p.2)
    (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ p ∈ pairs, tailProbabilityDeficit D p.1 m x p.2 * tailDeficitWeight x p.2) ≤
      ∑' k : ℕ, (tailProbabilityDeficit D .backward m x (k + 1) +
        tailProbabilityDeficit D .forward m x (k + 1)) * tailDeficitWeight x (k + 1) := by
  classical
  let dirs : Finset OutwardDirection := {.backward, .forward}
  let depthIndices := Finset.range (pairs.sup Prod.snd)
  let depths := depthIndices.map ⟨Nat.succ, Nat.succ_injective⟩
  let weight (dir : OutwardDirection) (d : ℕ) :=
    tailProbabilityDeficit D dir m x d * tailDeficitWeight x d
  have hWeightNonneg (dir : OutwardDirection) {d : ℕ} (hd : 0 < d) : 0 ≤ weight dir d :=
    mul_nonneg (tailProbabilityDeficit_bounds D dir m hx hd).1
      (tailDeficitWeight_bounds hx hd).1
  have hSubset : pairs ⊆ dirs.product depths := by
    rintro ⟨dir, d⟩ hp
    have hd : 0 < d := hDepth (dir, d) hp
    have hMax : d ≤ pairs.sup Prod.snd := Finset.le_sup (f := Prod.snd) hp
    apply Finset.mem_product.mpr
    refine ⟨by cases dir <;> simp [dirs], Finset.mem_map.mpr ?_⟩
    refine ⟨d - 1, Finset.mem_range.mpr ?_, ?_⟩
    · change d - 1 < pairs.sup Prod.snd
      omega
    · change d - 1 + 1 = d
      omega
  calc
    _ ≤ ∑ p ∈ dirs.product depths, weight p.1 p.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hSubset
      intro p hp _
      obtain ⟨k, _, hk⟩ := Finset.mem_map.mp (Finset.mem_product.mp hp).2
      have hd : k + 1 = p.2 := hk
      exact hWeightNonneg p.1 (hd ▸ Nat.zero_lt_succ k)
    _ = ∑ k ∈ depthIndices, (weight .backward (k + 1) + weight .forward (k + 1)) := by
      calc
        _ = ∑ dir ∈ dirs, ∑ d ∈ depths, weight dir d :=
          Finset.sum_product dirs depths (fun p => weight p.1 p.2)
        _ = _ := by simp [dirs, depths, Finset.sum_add_distrib, Nat.succ_eq_add_one]
    _ ≤ _ := by
      simp only [weight, ← add_mul]
      exact (summable_weightedTailDeficits D m x hx).sum_le_tsum depthIndices
        (fun k _ => by
          rw [add_mul]
          exact add_nonneg (hWeightNonneg .backward (Nat.zero_lt_succ k))
            (hWeightNonneg .forward (Nat.zero_lt_succ k)))

-- 原稿: Savings from support sizes（有限個の方向・深さについての加算）
/-- 選んだ方向・深さごとの節約を足し、候補数の対数の期待値の基準上界から引ける。 -/
theorem expected_log_candidateCount_le_C0_sub_sum_supportSizeSaving
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (m : smp.Man)
    (pairs : Finset (OutwardDirection × ℕ))
    (hDepth : ∀ p ∈ pairs, 0 < p.2) :
    (revealPriorityMeasure smp)[fun U =>
      Real.log (candidateCount D U m : ℝ)] ≤
      geometricBenchmarkC0 -
        ∑ p ∈ pairs, supportSizeSaving D p.1 m p.2 := by
  let μ := revealPriorityMeasure smp
  let unitInterval := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  let score (U : RevealPriority smp) := Cone.logOneAddDepths D U U m
  let f (p : OutwardDirection × ℕ) : ℝ → ℝ :=
    if hp : 0 < p.2 then
      Classical.choose (exists_integrand_for_supportSizeSaving D p.1 m p.2 hp)
    else fun _ => 0
  let savings (x : ℝ) := ∑ p ∈ pairs, f p x
  have hf (p : OutwardDirection × ℕ) (hp : p ∈ pairs) :
      Integrable (f p) unitInterval ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1,
          f p x ≤ tailProbabilityDeficit D p.1 m x p.2 * tailDeficitWeight x p.2) ∧
        supportSizeSaving D p.1 m p.2 ≤ ∫ x, f p x ∂unitInterval := by
    dsimp only [f]
    rw [dif_pos (hDepth p hp)]
    exact Classical.choose_spec (exists_integrand_for_supportSizeSaving D p.1 m p.2 (hDepth p hp))
  have hSavings : Integrable savings unitInterval :=
    integrable_finset_sum pairs (fun p hp => (hf p hp).1)
  have hSavingsIntegral :
      (∑ p ∈ pairs, supportSizeSaving D p.1 m p.2) ≤ ∫ x, savings x ∂unitInterval := by
    dsimp only [savings]
    rw [integral_finset_sum pairs (fun p hp => (hf p hp).1)]
    exact Finset.sum_le_sum (fun p hp => (hf p hp).2.2)
  have hScore : Integrable score μ :=
    integrable_logOneAddDepths μ D m measurable_id measurable_id
  have hInside : ∀ᵐ x ∂unitInterval, x ∈ Set.Ioo (0 : ℝ) 1 := by
    unfold unitInterval
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hFixed : (fun x => (revealPriorityMeasureWithFixed m x)[score])
      ≤ᶠ[ae unitInterval] fun x => geometricLogExpectation x - savings x := by
    change ∀ᵐ x ∂unitInterval,
      (revealPriorityMeasureWithFixed m x)[score] ≤ geometricLogExpectation x - savings x
    filter_upwards [hInside] with x hx
    have hSavingsBound :=
      (Finset.sum_le_sum fun p hp => (hf p hp).2.1 x hx).trans
        (sum_weightedTailDeficits_le_tsum D m pairs hDepth x hx)
    exact (expected_logOneAddDepths_le_geometricLogExpectation_sub_tailDeficits D m x hx).trans
      (sub_le_sub_left hSavingsBound _)
  have hCandidate :
      (fun U : RevealPriority smp => Real.log (candidateCount D U m : ℝ)) ≤ᶠ[ae μ] score := by
    change ∀ᵐ U ∂μ, Real.log (candidateCount D U m : ℝ) ≤ score U
    filter_upwards [ae_injective_revealPriority smp] with U hU
    apply Real.log_le_log (by exact_mod_cast candidateCount_pos D U m)
    change (candidateCount D U m : ℝ) ≤
      1 + (Cone.maxUnrevealedDepth D .backward U m : ℝ) +
        (Cone.maxUnrevealedDepth D .forward U m : ℝ)
    exact_mod_cast candidateCount_le_one_add_maxUnrevealedDepth D U m hU
  calc
    _ ≤ μ[score] :=
      integral_mono_ae (g := score) (integrable_log_candidateCount D m) hScore hCandidate
    _ = ∫ x, (revealPriorityMeasureWithFixed m x)[score] ∂unitInterval :=
      integral_revealPriorityMeasure_eq_integral_withFixed m hScore
    _ ≤ ∫ x, geometricLogExpectation x - savings x ∂unitInterval :=
      integral_mono_ae (g := fun x => geometricLogExpectation x - savings x)
        (integrable_expected_revealPriorityMeasureWithFixed m hScore)
        (integrable_geometricLogExpectation.sub hSavings) hFixed
    _ = geometricBenchmarkC0 - ∫ x, savings x ∂unitInterval := by
      rw [integral_sub integrable_geometricLogExpectation hSavings,
        average_geometricLogExpectation_eq_geometricBenchmarkC0]
    _ ≤ _ := sub_le_sub_left hSavingsIntegral _

-- 原稿: Savings from support sizes（第一の単独評価）
/-- support のサイズが深さより二つ以上大きければ、基準節約量を引ける。 -/
theorem expected_log_candidateCount_le_C0_sub_savingDelta_of_supportSize_ge_add_two
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (d : ℕ) (hd : 0 < d)
    (hSize : ((d + 2 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m d) :
    (revealPriorityMeasure smp)[fun U =>
      Real.log (candidateCount D U m : ℝ)] ≤
      geometricBenchmarkC0 - savingDelta d := by
  classical
  have hSingle := expected_log_candidateCount_le_C0_sub_sum_supportSizeSaving
    D m {(dir, d)} (by simpa using hd)
  rw [Finset.sum_singleton] at hSingle
  apply hSingle.trans
  apply sub_le_sub_left
  by_cases hThree : ((d + 3 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m d
  · rw [supportSizeSaving, if_pos hThree]
    have hDelta : 0 ≤ savingDelta d := by
      unfold savingDelta
      apply tsum_nonneg
      intro i
      have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
      have hj : 0 < (d : ℝ) + i := by positivity
      have hLog : 0 ≤ Real.log (((d : ℝ) + i + 1) / ((d : ℝ) + i)) :=
        Real.log_nonneg ((le_div_iff₀ hj).mpr (by linarith))
      exact div_nonneg (mul_nonneg (by norm_num) hLog) (by positivity)
    exact le_mul_of_one_le_left hDelta (le_add_of_nonneg_right (by positivity))
  · rw [supportSizeSaving, if_neg hThree, if_pos hSize]

-- 原稿: Savings from support sizes（第二の単独評価）
/-- support のサイズが深さより三つ以上大きければ、追加の節約量も引ける。 -/
theorem expected_log_candidateCount_le_C0_sub_savingDelta_of_supportSize_ge_add_three
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (d : ℕ) (hd : 0 < d)
    (hSize : ((d + 3 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m d) :
    (revealPriorityMeasure smp)[fun U =>
      Real.log (candidateCount D U m : ℝ)] ≤
      geometricBenchmarkC0 - (1 + (d + 1 : ℝ) / (d + 4 : ℝ)) * savingDelta d := by
  classical
  have hSingle := expected_log_candidateCount_le_C0_sub_sum_supportSizeSaving
    D m {(dir, d)} (by simpa using hd)
  rw [Finset.sum_singleton] at hSingle
  change _ ≤ geometricBenchmarkC0 - supportSizeSaving D dir m d at hSingle
  rw [supportSizeSaving, if_pos hSize] at hSingle
  exact hSingle

end StableMatchingBounds
