import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Notation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace StableMatchingBounds

-- 原稿: lem:geometric-expectation（証明中の固定した優先度での期待値）
/-- 成功確率 `x` を固定したときの `log (1 + G₁ + G₂)` の期待値。 -/
noncomputable def geometricLogExpectation (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Ioo (0 : ℝ) 1 then
    let μ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
    (μ.prod μ)[fun g : ℕ × ℕ => Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ))]
  else 0

-- 原稿: lem:geometric-expectation（証明末尾の C₀ の定義）
/-- 原稿の幾何分布ベンチマーク `C₀`。 -/
noncomputable def geometricBenchmarkC0 : ℝ :=
  ∑' k : ℕ, 2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ))

-- 原稿: §3.4（独立な場合の幾何分布の確率質量）
/-- 幾何分布における失敗回数 `k` の確率質量。 -/
private theorem geometricMeasure_singleton {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    geometricMeasure ⟨x, hx.1.le, hx.2.le⟩ {k} = ENNReal.ofReal ((1 - x) ^ k * x) := by
  exact ProbabilityTheory.geometricMeasure_singleton
    (p := ⟨x, hx.1.le, hx.2.le⟩) (fun h => hx.1.ne' (congrArg Subtype.val h)) k

-- 原稿: §3.4（独立な場合の幾何分布の裾確率）
/-- 幾何分布で失敗回数が `k` 以上になる確率。 -/
theorem geometricMeasure_Ici {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    geometricMeasure ⟨x, hx.1.le, hx.2.le⟩ (Set.Ici k) =
      ENNReal.ofReal ((1 - x) ^ k) := by
  let μ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
  letI : IsProbabilityMeasure μ := inferInstance
  let shift : ℕ ≃ (Set.Ici k : Set ℕ) :=
    { toFun := fun j => ⟨k + j, Nat.le_add_right k j⟩
      invFun := fun j => j.val - k
      left_inv := fun j => Nat.add_sub_cancel_left k j
      right_inv := fun j => Subtype.ext (Nat.add_sub_of_le j.property) }
  have hMass (j : ℕ) : μ {j} = ENNReal.ofReal ((1 - x) ^ j * x) :=
    geometricMeasure_singleton hx j
  have hTotal : (∑' j : ℕ, μ {j}) = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  change μ (Set.Ici k) = _
  rw [← μ.tsum_indicator_apply_singleton _ measurableSet_Ici, ← tsum_subtype,
    ← shift.tsum_eq (fun j : Set.Ici k => μ {j.val})]
  have hShift (j : ℕ) : μ {(shift j).val} = ENNReal.ofReal ((1 - x) ^ k) * μ {j} := by
    rw [hMass, hMass]
    change ENNReal.ofReal ((1 - x) ^ (k + j) * x) =
      ENNReal.ofReal ((1 - x) ^ k) * ENNReal.ofReal ((1 - x) ^ j * x)
    rw [pow_add, mul_assoc, ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hx.2.le) _)]
  simp_rw [hShift]
  rw [ENNReal.tsum_mul_left, hTotal, mul_one]

-- 原稿: lem:geometric-expectation（証明中）
/-- 二つの独立な幾何分布について、1 と両方の失敗回数の和の確率質量。 -/
theorem geometricMeasure_prod_one_add_sum_eq {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) (hj : 0 < j) :
    let μ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
    (μ.prod μ) {g : ℕ × ℕ | 1 + g.1 + g.2 = j} =
      ENNReal.ofReal ((j : ℝ) * x ^ 2 * (1 - x) ^ (j - 1)) := by
  let μ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
  letI : IsProbabilityMeasure μ := inferInstance
  let cell (a : ℕ) : Set (ℕ × ℕ) := {(a, j - 1 - a)}
  have hEvent : {g : ℕ × ℕ | 1 + g.1 + g.2 = j} =
      ⋃ a ∈ Finset.range j, cell a := by
    ext g
    rcases g with ⟨a, b⟩
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, cell,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨a, by omega, rfl, by omega⟩
    · rintro ⟨c, hc, rfl, rfl⟩
      omega
  have hDisjoint : (↑(Finset.range j) : Set ℕ).PairwiseDisjoint cell := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr (fun g hga hgb =>
      hab ((congrArg Prod.fst (Set.mem_singleton_iff.mp hga)).symm.trans
        (congrArg Prod.fst (Set.mem_singleton_iff.mp hgb))))
  have hCell (a : ℕ) (ha : a ∈ Finset.range j) :
      (μ.prod μ) (cell a) = ENNReal.ofReal (x ^ 2 * (1 - x) ^ (j - 1)) := by
    have ha' := Finset.mem_range.mp ha
    change (μ.prod μ) ({(a, j - 1 - a)} : Set (ℕ × ℕ)) = _
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    change (geometricMeasure ⟨x, hx.1.le, hx.2.le⟩ {a}) *
      (geometricMeasure ⟨x, hx.1.le, hx.2.le⟩ {j - 1 - a}) = _
    rw [geometricMeasure_singleton hx, geometricMeasure_singleton hx,
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.2.le) _) hx.1.le)]
    congr 1
    calc
      (1 - x) ^ a * x * ((1 - x) ^ (j - 1 - a) * x) =
          x ^ 2 * ((1 - x) ^ a * (1 - x) ^ (j - 1 - a)) := by ring
      _ = x ^ 2 * (1 - x) ^ (j - 1) := by
        rw [← pow_add, show a + (j - 1 - a) = j - 1 by omega]
  change (μ.prod μ) {g : ℕ × ℕ | 1 + g.1 + g.2 = j} = _
  rw [hEvent, measure_biUnion_finset hDisjoint (fun a _ => measurableSet_singleton _)]
  calc
    (∑ a ∈ Finset.range j, (μ.prod μ) (cell a)) =
        ∑ _a ∈ Finset.range j, ENNReal.ofReal (x ^ 2 * (1 - x) ^ (j - 1)) :=
      Finset.sum_congr rfl hCell
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg j)]
      congr 1
      ring

/-- 固定した成功確率で現れる級数の各項は非負である。 -/
private theorem geometricLog_term_nonneg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    0 ≤ (k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ) :=
  mul_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg x))
      (pow_nonneg (sub_nonneg.mpr hx.2.le) _))
    (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg k)))

/-- 失敗回数の和から計算する対数は非負である。 -/
private theorem logOneAddGeometric_nonneg (g : ℕ × ℕ) :
    0 ≤ Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ)) :=
  Real.log_nonneg ((le_add_of_nonneg_right (Nat.cast_nonneg g.1)).trans
    (le_add_of_nonneg_right (Nat.cast_nonneg g.2)))

/-- 固定した成功確率での対数の非負積分を級数で表す。 -/
private theorem lintegral_logOneAddGeometric_eq_tsum {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let γ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
    (∫⁻ g : ℕ × ℕ, ENNReal.ofReal (Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ))) ∂(γ.prod γ)) =
      ∑' k : ℕ, ENNReal.ofReal ((k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ)) := by
  let μ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
  let total (g : ℕ × ℕ) := g.1 + g.2
  let ν := (μ.prod μ).map total
  let value (k : ℕ) := Real.log (k + 1 : ℝ)
  have hTotal : Measurable total := Measurable.of_discrete
  have hValue : Measurable value := Measurable.of_discrete
  have hNonneg (k : ℕ) : 0 ≤ value k := by
    dsimp [value]
    exact Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hMass (k : ℕ) :
      ν {k} = ENNReal.ofReal ((k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k) := by
    change (Measure.map total (μ.prod μ)) {k} = _
    rw [Measure.map_apply hTotal (measurableSet_singleton _)]
    have hEvent : total ⁻¹' ({k} : Set ℕ) = {g : ℕ × ℕ | 1 + g.1 + g.2 = k + 1} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, total]
      omega
    rw [hEvent]
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      geometricMeasure_prod_one_add_sum_eq hx (k + 1) (Nat.zero_lt_succ k)
  change (∫⁻ g : ℕ × ℕ, ENNReal.ofReal (Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ))) ∂(μ.prod μ)) = _
  have hCompose (g : ℕ × ℕ) : Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ)) = value (total g) := by
    simp only [value, total, Nat.cast_add]
    congr 1
    ring
  simp_rw [hCompose]
  rw [← lintegral_map hValue.ennreal_ofReal hTotal]
  change (∫⁻ k, ENNReal.ofReal (value k) ∂ν) = _
  rw [lintegral_countable']
  simp_rw [hMass]
  apply tsum_congr
  intro k
  rw [← ENNReal.ofReal_mul (hNonneg k)]
  congr 1
  dsimp [value]
  ring

-- 原稿: lem:geometric-expectation（証明中）
/-- 固定した成功確率の下での対数の期待値を、失敗回数の和で展開する。 -/
theorem geometricLogExpectation_eq_tsum {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    geometricLogExpectation x =
      ∑' k : ℕ, (k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ) := by
  rw [geometricLogExpectation, dif_pos hx]
  have hMeas : Measurable (fun g : ℕ × ℕ => Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ))) :=
    Measurable.of_discrete
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall logOneAddGeometric_nonneg)
    hMeas.aestronglyMeasurable, lintegral_logOneAddGeometric_eq_tsum hx,
    ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun k => ENNReal.toReal_ofReal (geometricLog_term_nonneg hx k)

-- 原稿: lem:geometric-expectation（証明中）
/-- 確率質量の各項を平均する際に現れる多項式の積分。 -/
theorem integral_geometric_weight (k : ℕ) :
    (∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 * (1 - x) ^ k) =
      2 / ((k + 1 : ℝ) * (k + 2 : ℝ) * (k + 3 : ℝ)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  calc
    (∫ x : ℝ in 0..1, x ^ 2 * (1 - x) ^ k) =
        ∫ x : ℝ in 0..1, (1 - x) ^ 2 * x ^ k := by
      simpa only [sub_self, sub_zero, sub_sub_cancel] using
        (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
          (fun x : ℝ => (1 - x) ^ 2 * x ^ k) 1)
    _ = ∫ x : ℝ in 0..1, x ^ k - 2 * x ^ (k + 1) + x ^ (k + 2) := by
      congr 1
      funext x
      rw [show x ^ (k + 2) = x ^ (k + 1) * x by exact pow_succ x (k + 1), pow_succ x k]
      ring
    _ = _ := by
      have hPow (j : ℕ) : IntervalIntegrable (fun x : ℝ => x ^ j) volume 0 1 :=
        (continuous_pow j).intervalIntegrable _ _
      have hMul : IntervalIntegrable (fun x : ℝ => 2 * x ^ (k + 1)) volume 0 1 :=
        (hPow (k + 1)).const_mul 2
      rw [intervalIntegral.integral_add ((hPow k).sub hMul) (hPow (k + 2)),
        intervalIntegral.integral_sub (hPow k) hMul, intervalIntegral.integral_const_mul]
      simp only [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have h2 : (k + 2 : ℝ) ≠ 0 := by positivity
      have h3 : (k + 3 : ℝ) ≠ 0 := by positivity
      rw [show (k : ℝ) + 1 + 1 = k + 2 by ring, show (k : ℝ) + 2 + 1 = k + 3 by ring]
      field_simp
      ring

/-- 幾何分布ベンチマークの級数の各項は非負である。 -/
private theorem geometricBenchmark_term_nonneg (k : ℕ) :
    0 ≤ 2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)) := by
  have hk : 1 ≤ (k + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg k)
  exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hk)) (by positivity)

/-- 幾何分布ベンチマークの級数は収束する。 -/
private theorem summable_geometricBenchmark_terms :
    Summable (fun k : ℕ =>
      2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ))) := by
  have hMajor : Summable (fun k : ℕ => 4 * ((k + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
    have hPower := Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 / 2 by norm_num)
    have hShift := (summable_nat_add_iff 1).mpr hPower
    simpa only [Nat.cast_add, Nat.cast_one] using hShift.mul_left (4 : ℝ)
  apply hMajor.of_nonneg_of_le geometricBenchmark_term_nonneg
  intro k
  let j : ℝ := k + 1
  have hj : 0 < j := by dsimp [j]; positivity
  have hj' : 1 ≤ j := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hLog := Real.log_le_rpow_div (x := j) hj.le (show (0 : ℝ) < 1 / 2 by norm_num)
  calc
    2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)) =
        2 * Real.log j / ((j + 1) * (j + 2)) := by
      dsimp [j]
      ring_nf
    _ ≤ 2 * Real.log j / (j * j) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Real.log_nonneg hj'))
        (mul_pos hj hj) (mul_le_mul (by linarith) (by linarith) hj.le (by linarith))
    _ ≤ 4 * j ^ (1 / 2 : ℝ) / (j * j) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg hj.le hj.le)
      linarith
    _ = 4 * (j ^ (3 / 2 : ℝ))⁻¹ := by
      rw [show j * j = j ^ (2 : ℝ) by rw [Real.rpow_two, pow_two], mul_div_assoc,
        ← Real.rpow_sub hj, show (1 / 2 : ℝ) - 2 = -(3 / 2) by norm_num, Real.rpow_neg hj.le]

/-- 成功確率を固定すると、期待値の級数は収束する。 -/
private theorem summable_geometricLog_terms {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun k : ℕ => (k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ)) := by
  let q := 1 - x
  have hq : 0 < q := sub_pos.mpr hx.2
  have hqNorm : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq.le]
    dsimp [q]
    linarith [hx.1]
  have hPolynomial := summable_pow_mul_geometric_of_norm_lt_one 2 hqNorm
  have hShift := (summable_nat_add_iff 1).mpr hPolynomial
  have hMajor : Summable (fun k : ℕ => (k + 1 : ℝ) ^ 2 * q ^ k) := by
    apply (hShift.mul_right q⁻¹).congr
    intro k
    simp only [Nat.cast_add, Nat.cast_one]
    rw [pow_succ q k, mul_assoc, mul_assoc, mul_inv_cancel₀ hq.ne', mul_one]
  apply hMajor.of_nonneg_of_le (geometricLog_term_nonneg hx)
  intro k
  let j : ℝ := k + 1
  have hj : 0 < j := by dsimp [j]; positivity
  have hxSquared : x ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) (add_nonneg hx.1.le zero_le_one)]
  have hLog : Real.log j ≤ j :=
    (Real.log_le_sub_one_of_pos hj).trans (sub_le_self _ zero_le_one)
  change j * x ^ 2 * q ^ k * Real.log j ≤ j ^ 2 * q ^ k
  calc
    j * x ^ 2 * q ^ k * Real.log j ≤ j * x ^ 2 * q ^ k * j :=
      mul_le_mul_of_nonneg_left hLog
        (mul_nonneg (mul_nonneg hj.le (sq_nonneg x)) (pow_nonneg hq.le _))
    _ ≤ j * 1 * q ^ k * j := by gcongr
    _ = j ^ 2 * q ^ k := by ring

-- 原稿: lem:geometric-tail-benchmark（証明末尾の期待値の有限性）
/-- 固定した成功確率で、独立な二つの幾何分布から得た対数は可積分である。 -/
theorem integrable_logOneAddGeometric {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let γ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
    Integrable (fun g : ℕ × ℕ => Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ)))
      (γ.prod γ) := by
  have hMeas : Measurable (fun g : ℕ × ℕ => Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ))) :=
    Measurable.of_discrete
  refine ⟨hMeas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall logOneAddGeometric_nonneg)).mpr ?_⟩
  rw [lintegral_logOneAddGeometric_eq_tsum hx]
  exact (summable_geometricLog_terms hx).tsum_ofReal_lt_top

-- 原稿: lem:geometric-expectation（証明中の平均化）
/-- 優先度についての平均は可積分で、原稿の収束級数に等しい。 -/
private theorem geometricLogExpectation_integrable_and_average :
    Integrable geometricLogExpectation ((volume : Measure ℝ).restrict (Set.Icc 0 1)) ∧
      ((volume : Measure ℝ).restrict (Set.Icc 0 1))[geometricLogExpectation] =
        geometricBenchmarkC0 := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  let term (k : ℕ) (x : ℝ) := (k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ)
  have hInside : ∀ᵐ x ∂μ, x ∈ Set.Ioo (0 : ℝ) 1 := by
    change ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1), x ∈ Set.Ioo (0 : ℝ) 1
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    exact ae_restrict_mem measurableSet_Ioo
  have hContinuous (k : ℕ) : Continuous (term k) := by
    unfold term
    fun_prop
  have hInt (k : ℕ) : Integrable (term k) μ := (hContinuous k).integrableOn_Icc
  have hOfReal :
      (fun x => ENNReal.ofReal (geometricLogExpectation x)) =ᵐ[μ]
        (fun x => ∑' k, ENNReal.ofReal (term k x)) := by
    filter_upwards [hInside] with x hx
    rw [geometricLogExpectation_eq_tsum hx]
    exact ENNReal.ofReal_tsum_of_nonneg (geometricLog_term_nonneg hx) (summable_geometricLog_terms hx)
  have hNonneg : 0 ≤ᵐ[μ] geometricLogExpectation := by
    filter_upwards [hInside] with x hx
    change 0 ≤ geometricLogExpectation x
    rw [geometricLogExpectation_eq_tsum hx]
    exact tsum_nonneg (geometricLog_term_nonneg hx)
  have hMeasTerm (k : ℕ) : Measurable (fun x => ENNReal.ofReal (term k x)) :=
    (hContinuous k).measurable.ennreal_ofReal
  have hMeasOfReal : AEMeasurable (fun x => ENNReal.ofReal (geometricLogExpectation x)) μ :=
    (Measurable.ennreal_tsum hMeasTerm).aemeasurable.congr hOfReal.symm
  have hMeas : AEStronglyMeasurable geometricLogExpectation μ :=
    hMeasOfReal.ennreal_toReal.aestronglyMeasurable.congr
      (hNonneg.mono fun x hx => ENNReal.toReal_ofReal hx)
  have hTermIntegral (k : ℕ) :
      (∫ x, term k x ∂μ) =
        2 * Real.log (k + 1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)) := by
    have hFactor : term k = fun x => ((k + 1 : ℝ) * Real.log (k + 1 : ℝ)) *
        (x ^ 2 * (1 - x) ^ k) := by
      funext x
      unfold term
      ring
    rw [hFactor, integral_const_mul]
    change ((k + 1 : ℝ) * Real.log (k + 1 : ℝ)) *
        (∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 * (1 - x) ^ k) = _
    rw [integral_geometric_weight]
    have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (k + 2 : ℝ) ≠ 0 := by positivity
    have h3 : (k + 3 : ℝ) ≠ 0 := by positivity
    field_simp
  have hLIntegral :
      (∫⁻ x, ENNReal.ofReal (geometricLogExpectation x) ∂μ) =
        ENNReal.ofReal geometricBenchmarkC0 := by
    rw [lintegral_congr_ae hOfReal, lintegral_tsum (fun k => (hMeasTerm k).aemeasurable)]
    have hCast (k : ℕ) : (∫⁻ x, ENNReal.ofReal (term k x) ∂μ) =
        ENNReal.ofReal (∫ x, term k x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hInt k)
        (hInside.mono fun _ hx => geometricLog_term_nonneg hx k)).symm
    simp_rw [hCast, hTermIntegral]
    unfold geometricBenchmarkC0
    exact (ENNReal.ofReal_tsum_of_nonneg geometricBenchmark_term_nonneg
      summable_geometricBenchmark_terms).symm
  refine ⟨⟨hMeas, (hasFiniteIntegral_iff_ofReal hNonneg).mpr ?_⟩, ?_⟩
  · rw [hLIntegral]
    exact ENNReal.ofReal_lt_top
  · change (∫ x, geometricLogExpectation x ∂μ) = geometricBenchmarkC0
    rw [integral_eq_lintegral_of_nonneg_ae hNonneg hMeas, hLIntegral]
    exact ENNReal.toReal_ofReal (tsum_nonneg geometricBenchmark_term_nonneg)

/-- 優先度について積分する対数期待値は可積分である。 -/
theorem integrable_geometricLogExpectation :
    Integrable geometricLogExpectation ((volume : Measure ℝ).restrict (Set.Icc 0 1)) :=
  geometricLogExpectation_integrable_and_average.1

-- 原稿: lem:geometric-expectation（証明中）
/-- 成功確率の一様平均は原稿の `C₀` に等しい。 -/
theorem average_geometricLogExpectation_eq_geometricBenchmarkC0 :
    ((volume : Measure ℝ).restrict (Set.Icc 0 1))[geometricLogExpectation] =
      geometricBenchmarkC0 :=
  geometricLogExpectation_integrable_and_average.2

end StableMatchingBounds
