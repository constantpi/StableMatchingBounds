import Mathlib.MeasureTheory.Integral.Prod
import StableMatchingBounds.ConeCandidates.DepthProbability
import StableMatchingBounds.GeometricBenchmark.Independent
import StableMatchingBounds.GeometricBenchmark.WitnessSeparation

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace StableMatchingBounds

-- 原稿: lem:geometric-tail-benchmark（証明中の裾和公式）
/-- 自然数上の単調な関数の非負積分を、増分と裾確率の積の級数で表す。 -/
theorem lintegral_eq_tsum_nat_tail
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (f : ℕ → ℝ) (hf : Monotone f) (h0 : 0 ≤ f 0) :
    (∫⁻ n, ENNReal.ofReal (f n) ∂μ) =
      ENNReal.ofReal (f 0) +
        ∑' k : ℕ, ENNReal.ofReal (f (k + 1) - f k) * μ (Set.Ici (k + 1)) := by
  classical
  let jump (k : ℕ) := ENNReal.ofReal (f (k + 1) - f k)
  let term (k : ℕ) : ℕ → ℝ≥0∞ := (Set.Ici (k + 1)).indicator (fun _ => jump k)
  have hTelescoping (n : ℕ) :
      ENNReal.ofReal (f n) = ENNReal.ofReal (f 0) + ∑ k ∈ Finset.range n, jump k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      dsimp only [jump]
      rw [← ENNReal.ofReal_add (h0.trans (hf (Nat.zero_le n)))
        (sub_nonneg.mpr (hf (Nat.le_succ n)))]
      congr 1
      ring
  have hPointwise (n : ℕ) :
      ENNReal.ofReal (f n) = ENNReal.ofReal (f 0) + ∑' k, term k n := by
    have hSum : (∑' k, term k n) = ∑ k ∈ Finset.range n, jump k := by
      rw [tsum_eq_sum (s := Finset.range n)]
      · apply Finset.sum_congr rfl
        intro k hk
        exact Set.indicator_of_mem (Nat.succ_le_of_lt (Finset.mem_range.mp hk)) _
      · intro k hk
        exact Set.indicator_of_notMem (fun h => hk (Finset.mem_range.mpr h)) _
    rw [hSum]
    exact hTelescoping n
  rw [lintegral_congr_ae (Filter.Eventually.of_forall hPointwise),
    lintegral_add_left (f := fun _ : ℕ => ENNReal.ofReal (f 0)) measurable_const,
    lintegral_const, measure_univ, mul_one]
  have hMeas (k : ℕ) : Measurable (term k) := Measurable.of_discrete
  rw [lintegral_tsum (fun k => (hMeas k).aemeasurable)]
  congr 1
  apply tsum_congr
  intro k
  change (∫⁻ n, (Set.Ici (k + 1)).indicator (fun _ : ℕ => jump k) n ∂μ) = _
  rw [lintegral_indicator measurableSet_Ici, lintegral_const, Measure.restrict_apply_univ]

/-- 裾確率が大きい分布は、単調な非負関数の積分が大きい。 -/
private theorem lintegral_le_of_nat_tail_le
    (μ ν : Measure ℕ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hTail : ∀ k : ℕ, μ (Set.Ici (k + 1)) ≤ ν (Set.Ici (k + 1)))
    (f : ℕ → ℝ) (hf : Monotone f) (h0 : 0 ≤ f 0) :
    (∫⁻ n, ENNReal.ofReal (f n) ∂μ) ≤ ∫⁻ n, ENNReal.ofReal (f n) ∂ν := by
  rw [lintegral_eq_tsum_nat_tail μ f hf h0, lintegral_eq_tsum_nat_tail ν f hf h0]
  apply add_le_add_right
  exact ENNReal.tsum_le_tsum fun k => mul_le_mul_of_nonneg_left (hTail k) zero_le

-- 原稿: lem:geometric-tail-benchmark（証明中の独立な分布の比較）
/-- 独立な深度の積測度では、二つの周辺分布を裾確率の順に一方ずつ比較できる。 -/
private theorem lintegral_prod_logOneAdd_le_of_tails
    (μ₁ μ₂ γ : Measure ℕ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure γ]
    (hLeft : ∀ k : ℕ, μ₁ (Set.Ici (k + 1)) ≤ γ (Set.Ici (k + 1)))
    (hRight : ∀ k : ℕ, μ₂ (Set.Ici (k + 1)) ≤ γ (Set.Ici (k + 1))) :
    (∫⁻ z : ℕ × ℕ, ENNReal.ofReal (Real.log (1 + (z.1 : ℝ) + (z.2 : ℝ))) ∂(μ₁.prod μ₂)) ≤
      ∫⁻ z : ℕ × ℕ, ENNReal.ofReal (Real.log (1 + (z.1 : ℝ) + (z.2 : ℝ))) ∂(γ.prod γ) := by
  let f (z : ℕ × ℕ) := Real.log (1 + (z.1 : ℝ) + (z.2 : ℝ))
  let cost (z : ℕ × ℕ) := ENNReal.ofReal (f z)
  have hMeas : Measurable cost := Measurable.of_discrete
  have hNonneg (z : ℕ × ℕ) : 0 ≤ f z :=
    Real.log_nonneg ((le_add_of_nonneg_right (Nat.cast_nonneg z.1)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg z.2)))
  have hMono : Monotone f := by
    intro a b hab
    have h₁ : (a.1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast hab.1
    have h₂ : (a.2 : ℝ) ≤ (b.2 : ℝ) := by exact_mod_cast hab.2
    exact Real.log_le_log (by positivity) (by linarith)
  change (∫⁻ z, cost z ∂(μ₁.prod μ₂)) ≤ ∫⁻ z, cost z ∂(γ.prod γ)
  calc
    (∫⁻ z, cost z ∂(μ₁.prod μ₂)) = ∫⁻ b, ∫⁻ a, cost (a, b) ∂μ₁ ∂μ₂ :=
      lintegral_prod_symm cost hMeas.aemeasurable
    _ ≤ ∫⁻ b, ∫⁻ a, cost (a, b) ∂γ ∂μ₂ := by
      apply lintegral_mono
      intro b
      exact lintegral_le_of_nat_tail_le μ₁ γ hLeft (fun a => f (a, b))
        (fun _ _ h => hMono ⟨h, le_rfl⟩) (hNonneg (0, b))
    _ = ∫⁻ z, cost z ∂(γ.prod μ₂) :=
      (lintegral_prod_symm cost hMeas.aemeasurable).symm
    _ = ∫⁻ a, ∫⁻ b, cost (a, b) ∂μ₂ ∂γ :=
      lintegral_prod cost hMeas.aemeasurable
    _ ≤ ∫⁻ a, ∫⁻ b, cost (a, b) ∂γ ∂γ := by
      apply lintegral_mono
      intro a
      exact lintegral_le_of_nat_tail_le μ₂ γ hRight (fun b => f (a, b))
        (fun _ _ h => hMono ⟨le_rfl, h⟩) (hNonneg (a, 0))
    _ = ∫⁻ z, cost z ∂(γ.prod γ) :=
      (lintegral_prod cost hMeas.aemeasurable).symm

-- 原稿: lem:geometric-tail-benchmark（証明中）
/-- 独立な前進・後退の未公開深度を、独立な二つの幾何分布で上から比較する。 -/
theorem expected_logOneAddDepths_independent_le_geometricLogExpectation
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (m : smp.Man)
    (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let μ := revealPriorityMeasureWithFixed m x
    (μ.prod μ)[fun uv : RevealPriority smp × RevealPriority smp =>
      Cone.logOneAddDepths D uv.1 uv.2 m] ≤ geometricLogExpectation x := by
  let μ := revealPriorityMeasureWithFixed m x
  let γ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
  let depth (dir : OutwardDirection) (U : RevealPriority smp) :=
    Cone.maxUnrevealedDepth D dir U m
  let law (dir : OutwardDirection) := μ.map (depth dir)
  have hDepthMeas (dir : OutwardDirection) : Measurable (depth dir) :=
    measurable_maxUnrevealedDepth D dir m
  letI : IsProbabilityMeasure γ := inferInstance
  letI (dir : OutwardDirection) : IsProbabilityMeasure (law dir) := by
    constructor
    change (μ.map (depth dir)) Set.univ = 1
    rw [Measure.map_apply (hDepthMeas dir) MeasurableSet.univ]
    simp
  have hTail (dir : OutwardDirection) (k : ℕ) :
      (law dir) (Set.Ici (k + 1)) ≤ γ (Set.Ici (k + 1)) := by
    change (μ.map (depth dir)) (Set.Ici (k + 1)) ≤ geometricMeasure ⟨x, hx.1.le, hx.2.le⟩ (Set.Ici (k + 1))
    rw [Measure.map_apply (hDepthMeas dir) measurableSet_Ici, geometricMeasure_Ici hx,
      ENNReal.ofReal_pow (sub_nonneg.mpr hx.2.le)]
    exact (measure_maxUnrevealedDepth_ge_withFixed D dir m x hx (k + 1) (Nat.zero_lt_succ k)).2
  let sampleDepths := Prod.map (depth .backward) (depth .forward)
  have hSampleMeas : Measurable sampleDepths :=
    (hDepthMeas .backward).prodMap (hDepthMeas .forward)
  have hSampleLaw : (μ.prod μ).map sampleDepths = (law .backward).prod (law .forward) :=
    (Measure.map_prod_map μ μ (hDepthMeas .backward) (hDepthMeas .forward)).symm
  let logSum (z : ℕ × ℕ) := Real.log (1 + (z.1 : ℝ) + (z.2 : ℝ))
  have hLogMeas : Measurable logSum := Measurable.of_discrete
  have hLogNonneg (z : ℕ × ℕ) : 0 ≤ logSum z :=
    Real.log_nonneg ((le_add_of_nonneg_right (Nat.cast_nonneg z.1)).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg z.2)))
  have hCompare :
      (∫⁻ uv, ENNReal.ofReal (logSum (sampleDepths uv)) ∂(μ.prod μ)) ≤
        ∫⁻ z, ENNReal.ofReal (logSum z) ∂(γ.prod γ) := by
    rw [← lintegral_map hLogMeas.ennreal_ofReal hSampleMeas, hSampleLaw]
    exact lintegral_prod_logOneAdd_le_of_tails (law .backward) (law .forward) γ
      (hTail .backward) (hTail .forward)
  have hGeometricIntegral : Integrable logSum (γ.prod γ) := integrable_logOneAddGeometric hx
  have hFinite : (∫⁻ z, ENNReal.ofReal (logSum z) ∂(γ.prod γ)) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hLogNonneg)).mp
      hGeometricIntegral.hasFiniteIntegral).ne
  rw [geometricLogExpectation, dif_pos hx]
  change (∫ uv, logSum (sampleDepths uv) ∂(μ.prod μ)) ≤ ∫ z, logSum z ∂(γ.prod γ)
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun uv => hLogNonneg (sampleDepths uv))
      (hLogMeas.comp hSampleMeas).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hLogNonneg)
      hLogMeas.aestronglyMeasurable]
  exact ENNReal.toReal_mono hFinite hCompare

-- 原稿: lem:geometric-tail-benchmark
/-- 固定した優先度の下で、実際の深度の対数和の期待値は幾何分布の基準値以下である。 -/
theorem expected_logOneAddDepths_le_geometricLogExpectation
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (m : smp.Man)
    (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (revealPriorityMeasureWithFixed m x)[fun U =>
      Cone.logOneAddDepths D U U m] ≤ geometricLogExpectation x :=
  (expected_logOneAddDepths_le_independent D m x).trans
    (expected_logOneAddDepths_independent_le_geometricLogExpectation D m x hx)

end StableMatchingBounds
