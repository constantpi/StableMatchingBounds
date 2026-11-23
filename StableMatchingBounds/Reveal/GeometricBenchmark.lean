import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace StableMatchingBounds

/-- 幾何分布における失敗回数 `k` の確率質量。 -/
private theorem geometricMeasure_singleton {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    geometricMeasure hx.1 hx.2.le {k} = ENNReal.ofReal ((1 - x) ^ k * x) := by
  rw [geometricMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
  rfl

/-- 幾何分布で失敗回数が `k` 以上になる確率。 -/
theorem geometricMeasure_Ici {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    geometricMeasure hx.1 hx.2.le (Set.Ici k) =
      ENNReal.ofReal ((1 - x) ^ k) := by
  let pmf := geometricPMF hx.1 hx.2.le
  let shift : ℕ ≃ (Set.Ici k : Set ℕ) :=
    { toFun := fun j => ⟨k + j, Nat.le_add_right k j⟩
      invFun := fun j => j.val - k
      left_inv := fun j => Nat.add_sub_cancel_left k j
      right_inv := fun j => Subtype.ext (Nat.add_sub_of_le j.property) }
  change pmf.toMeasure (Set.Ici k) = _
  rw [PMF.toMeasure_apply _ measurableSet_Ici, ← tsum_subtype]
  rw [← shift.tsum_eq (fun j : Set.Ici k => pmf j.val)]
  have hShift (j : ℕ) : pmf (shift j).val =
      ENNReal.ofReal ((1 - x) ^ k) * pmf j := by
    change ENNReal.ofReal ((1 - x) ^ (k + j) * x) =
      ENNReal.ofReal ((1 - x) ^ k) * ENNReal.ofReal ((1 - x) ^ j * x)
    rw [pow_add, mul_assoc, ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hx.2.le) _)]
  simp_rw [hShift]
  rw [ENNReal.tsum_mul_left, pmf.hasSum_coe_one.tsum_eq, mul_one]

/-- 二つの独立な幾何分布について、1 と両方の失敗回数の和の確率質量。 -/
theorem geometricMeasure_prod_one_add_sum_eq {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) (hj : 0 < j) :
    let μ := geometricMeasure hx.1 hx.2.le
    (μ.prod μ) {g : ℕ × ℕ | 1 + g.1 + g.2 = j} =
      ENNReal.ofReal ((j : ℝ) * x ^ 2 * (1 - x) ^ (j - 1)) := by
  let μ := geometricMeasure hx.1 hx.2.le
  letI : IsProbabilityMeasure μ := isProbabilityMeasureGeometric hx.1 hx.2.le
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
    change (geometricMeasure hx.1 hx.2.le {a}) *
      (geometricMeasure hx.1 hx.2.le {j - 1 - a}) = _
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

end StableMatchingBounds
