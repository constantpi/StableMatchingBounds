import StableMatchingBounds.BasicSavings.BasicCredit
import StableMatchingBounds.BasicSavings.SimpleFrequency

open StableMatching StableMatching.SMP
open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n}

/-- Simple の指示値を足すと、クラス B と C の人数の和になる。 -/
private theorem sum_simpleIndicator
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    letI := Classical.propDecidable
    (∑ m : smp.Man, if IsSimple D dir m then (1 : ℝ) else 0) =
      ((classB D dir).ncard + (classC D dir).ncard : ℝ) := by
  classical
  let S := classB D dir ∪ classC D dir
  have hFilter :
      (Finset.univ.filter fun m : smp.Man => IsSimple D dir m) = (Set.toFinite S).toFinset := by
    ext m
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset, S,
      Set.mem_union] using isSimple_iff_mem_classB_or_classC D dir m
  rw [← Finset.sum_filter, hFilter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card S (Set.toFinite S)]
  exact_mod_cast Set.ncard_union_eq (disjoint_classB_classC D dir)

/-- 一方向のクレジットを平均すると、simple な男性の割合で表せる。 -/
private theorem expect_basicCredit_eq_sub
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (hn : 0 < n) :
    letI := Classical.propDecidable
    (𝔼 m : smp.Man, basicCredit D dir m) =
      savingDelta 1 - (savingDelta 1 - savingDelta 2) *
        (𝔼 m : smp.Man, (if IsSimple D dir m then (1 : ℝ) else 0)) := by
  classical
  simp only [Fintype.expect_eq_sum_div_card, SMP.card_man, sum_basicCredit, sum_simpleIndicator]
  have hnReal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  ring

-- 原稿: lem:basic-credits-average-bound（平均の恒等式）
/-- 平均基本クレジットを、simple な方向の平均個数で表す。 -/
theorem averageBasicCredit_eq_sub_expectedSimpleDirections
    (smp : SMP n) (hn : 0 < n) :
    averageBasicCredit smp =
      2 * savingDelta 1 -
        (savingDelta 1 - savingDelta 2) * expectedSimpleDirections smp := by
  classical
  let simple (dir : OutwardDirection) (D : LowerSet (Rotation smp)) (m : smp.Man) : ℝ :=
    if IsSimple D dir m then 1 else 0
  have hSimple : expectedSimpleDirections smp =
      𝔼 D : LowerSet (Rotation smp), 𝔼 m : smp.Man,
        (simple .forward D m + simple .backward D m) := by
    unfold expectedSimpleDirections
    rw [← Finset.univ_product_univ, Finset.expect_product]
  have hCredit (D : LowerSet (Rotation smp)) :
      (𝔼 m : smp.Man, (basicCredit D .forward m + basicCredit D .backward m)) =
        2 * savingDelta 1 - (savingDelta 1 - savingDelta 2) *
          (𝔼 m : smp.Man, (simple .forward D m + simple .backward D m)) := by
    simp only [simple, Finset.expect_add_distrib, expect_basicCredit_eq_sub D _ hn]
    ring
  calc
    averageBasicCredit smp = 𝔼 D : LowerSet (Rotation smp),
        (2 * savingDelta 1 - (savingDelta 1 - savingDelta 2) *
          (𝔼 m : smp.Man, (simple .forward D m + simple .backward D m))) :=
      Finset.expect_congr rfl (fun D _ => hCredit D)
    _ = _ := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect, ← hSimple]

-- 原稿: lem:basic-credits-average-bound（平均の下界）
/-- 基本クレジットの平均は、原稿の節約量の下界以上である。 -/
theorem two_thirds_basicSaving_le_averageBasicCredit
    (smp : SMP n) (hn : 0 < n) :
    (2 / 3 : ℝ) * (savingDelta 1 + 2 * savingDelta 2) ≤
      averageBasicCredit smp := by
  have hDelta : 0 ≤ savingDelta 1 - savingDelta 2 := by
    rw [savingDelta_one_sub_two]
    exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hSimple := (expectedSimpleDirections_bounds smp).2.2
  rw [averageBasicCredit_eq_sub_expectedSimpleDirections smp hn]
  calc
    _ = 2 * savingDelta 1 - (savingDelta 1 - savingDelta 2) * ((4 : ℝ) / 3) := by ring
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left hSimple hDelta) _

-- 原稿: prop:basic-credits-bound（対数上界）
/-- 基本クレジットの下界を用いた安定マッチング数の対数上界。 -/
theorem log_card_stableMatching_le_mul_C0_sub_basicSavings
    (smp : SMP n) :
    Real.log (Fintype.card smp.StableMatching : ℝ) ≤
      (n : ℝ) * (geometricBenchmarkC0 -
        (2 / 3 : ℝ) * (savingDelta 1 + 2 * savingDelta 2)) := by
  have hBound := log_card_stableMatching_le_mul_C0_sub_averageBasicCredit smp
  by_cases hn : 0 < n
  · exact hBound.trans
      (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (two_thirds_basicSaving_le_averageBasicCredit smp hn) _)
        (Nat.cast_nonneg n))
  · have hnReal : (n : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos hn
    simpa only [hnReal, zero_mul] using hBound

end StableMatchingBounds
