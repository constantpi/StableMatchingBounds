import StableMatchingBounds.AdditiveSavings.SupportSavings
import StableMatchingBounds.BasicSavings.Image

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n}

-- 原稿: subsec:basic-credits, tab:basic-credits
/-- 一方向について、深さ1と深さ2で計上する基本クレジット。 -/
noncomputable def basicCredit
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) : ℝ := by
  classical
  exact
    (if IsSimple D dir m then 0 else savingDelta 1) +
      (if m ∈ classB D dir ∪ classI D dir then savingDelta 2 else 0)

-- 原稿: subsec:basic-credits
/-- 両方向の基本クレジットの合計を、下方閉集合と男性について一様に平均する。 -/
noncomputable def averageBasicCredit (smp : SMP n) : ℝ :=
  𝔼 D : LowerSet (Rotation smp), 𝔼 m : smp.Man,
    (basicCredit D .forward m + basicCredit D .backward m)

/-- 正の深さでの基準節約量は非負である。 -/
private theorem savingDelta_nonneg_of_pos {d : ℕ} (hd : 0 < d) : 0 ≤ savingDelta d := by
  unfold savingDelta
  apply tsum_nonneg
  intro i
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hj : 0 < (d : ℝ) + i := by positivity
  have hLog : 0 ≤ Real.log (((d : ℝ) + i + 1) / ((d : ℝ) + i)) :=
    Real.log_nonneg ((le_div_iff₀ hj).mpr (by linarith))
  exact div_nonneg (mul_nonneg (by norm_num) hLog) (by positivity)

/-- 計上条件から support サイズの下界が従えば、その深さのクレジットを引ける。 -/
private theorem ite_savingDelta_le_supportSizeSaving
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (d : ℕ) (hd : 0 < d) (p : Prop) [Decidable p]
    (hSize : p → ((d + 2 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m d) :
    (if p then savingDelta d else 0) ≤ supportSizeSaving D dir m d := by
  have hDelta := savingDelta_nonneg_of_pos hd
  have hScale : savingDelta d ≤ (1 + (d + 1 : ℝ) / (d + 4 : ℝ)) * savingDelta d :=
    le_mul_of_one_le_left hDelta (le_add_of_nonneg_right (by positivity))
  by_cases hThree : ((d + 3 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m d
  · rw [supportSizeSaving, if_pos hThree]
    split_ifs
    · exact hScale
    · exact hDelta.trans hScale
  · rw [supportSizeSaving, if_neg hThree]
    by_cases hp : p
    · rw [if_pos hp, if_pos (hSize hp)]
    · rw [if_neg hp]
      split_ifs
      · exact hDelta
      · exact le_rfl

-- 原稿: lem:basic-credits
/-- 一方向の基本クレジットは、深さ1と深さ2で得られる節約量以下である。 -/
theorem basicCredit_le_supportSizeSaving_one_add_two
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    basicCredit D dir m ≤
      supportSizeSaving D dir m 1 + supportSizeSaving D dir m 2 := by
  classical
  have hOne : (if IsSimple D dir m then 0 else savingDelta 1) ≤
      supportSizeSaving D dir m 1 := by
    rw [← ite_not]
    apply ite_savingDelta_le_supportSizeSaving D dir m 1 (by decide)
    intro hm
    have hLower : 2 ≤ Cone.kthSupportSize D dir m 1 := Cone.succ_le_kthSupportSize D dir m 1
    have hLt : 2 < Cone.kthSupportSize D dir m 1 :=
      lt_of_le_of_ne hLower (fun h => hm h.symm)
    exact (ENat.add_one_le_iff (by simp)).mpr hLt
  have hTwo : (if m ∈ classB D dir ∪ classI D dir then savingDelta 2 else 0) ≤
      supportSizeSaving D dir m 2 := by
    apply ite_savingDelta_le_supportSizeSaving D dir m 2 (by decide)
    rintro (hB | ⟨a, rfl⟩)
    · exact hB.2
    · exact (kthSupportSize_imageOfC D dir a).2
  exact add_le_add hOne hTwo

-- 原稿: lem:basic-credits-stable-matching-bound（固定した D と m での評価）
/-- 両方向の基本クレジットを候補数の対数期待値の基準上界から引ける。 -/
theorem expected_log_candidateCount_le_C0_sub_basicCredits
    (D : LowerSet (Rotation smp)) (m : smp.Man) :
    (revealPriorityMeasure smp)[fun U =>
      Real.log (candidateCount D U m : ℝ)] ≤
      geometricBenchmarkC0 -
        (basicCredit D .forward m + basicCredit D .backward m) := by
  classical
  let pairs : Finset (OutwardDirection × ℕ) :=
    {(.forward, 1), (.forward, 2), (.backward, 1), (.backward, 2)}
  have hDepth : ∀ p ∈ pairs, 0 < p.2 := by
    intro p hp
    simp only [pairs, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hSum :
      (∑ p ∈ pairs, supportSizeSaving D p.1 m p.2) =
        (supportSizeSaving D .forward m 1 + supportSizeSaving D .forward m 2) +
          (supportSizeSaving D .backward m 1 + supportSizeSaving D .backward m 2) := by
    simp [pairs, add_assoc]
  apply (expected_log_candidateCount_le_C0_sub_sum_supportSizeSaving D m pairs hDepth).trans
  apply sub_le_sub_left
  rw [hSum]
  exact add_le_add (basicCredit_le_supportSizeSaving_one_add_two D .forward m)
    (basicCredit_le_supportSizeSaving_one_add_two D .backward m)

/-- 定数を集合の上でだけ足すと、集合の人数とその定数の積になる。 -/
private theorem sum_ite_mem_mul_ncard {α : Type*} [Fintype α] (S : Set α)
    [DecidablePred (· ∈ S)] (c : ℝ) :
    (∑ x : α, if x ∈ S then c else 0) = (S.ncard : ℝ) * c := by
  have hFilter : (Finset.univ.filter fun x => x ∈ S) = (Set.toFinite S).toFinset := by
    ext x
    simp
  rw [← Finset.sum_filter, hFilter, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card S (Set.toFinite S)]

-- 原稿: lem:basic-credits-sum
/-- 一方向の基本クレジットの総和は、simple な男性の人数で表せる。 -/
theorem sum_basicCredit
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    (∑ m : smp.Man, basicCredit D dir m) =
      (n : ℝ) * savingDelta 1 -
        (savingDelta 1 - savingDelta 2) *
          ((classB D dir).ncard + (classC D dir).ncard : ℝ) := by
  classical
  let S : Set smp.Man := {m | IsSimple D dir m}
  have hSimple : S = classB D dir ∪ classC D dir :=
    Set.ext fun m => isSimple_iff_mem_classB_or_classC D dir m
  have hBI : Disjoint (classB D dir) (classI D dir) := by
    apply (disjoint_classI_simple D dir).symm.mono_left
    intro m hm
    exact hm.1
  have hCardSimple : S.ncard = (classB D dir).ncard + (classC D dir).ncard := by
    rw [hSimple, Set.ncard_union_eq (disjoint_classB_classC D dir)]
  have hCardCreditTwo :
      (classB D dir ∪ classI D dir).ncard = (classB D dir).ncard + (classC D dir).ncard := by
    rw [Set.ncard_union_eq hBI, classI_ncard_eq_classC D dir]
  have hCompl : S.ncard + Sᶜ.ncard = n := by
    rw [Set.ncard_add_ncard_compl S, Nat.card_eq_fintype_card, SMP.card_man]
  have hComplReal : (S.ncard : ℝ) + (Sᶜ.ncard : ℝ) = n := by exact_mod_cast hCompl
  have hExpand (m : smp.Man) : basicCredit D dir m =
      (if m ∈ Sᶜ then savingDelta 1 else 0) +
        (if m ∈ classB D dir ∪ classI D dir then savingDelta 2 else 0) := by
    simp only [basicCredit, Set.mem_compl_iff, S, Set.mem_setOf_eq, ite_not]
  simp only [hExpand, Finset.sum_add_distrib, sum_ite_mem_mul_ncard, hCardCreditTwo, Nat.cast_add]
  rw [show (Sᶜ.ncard : ℝ) = n - (S.ncard : ℝ) by linarith, hCardSimple, Nat.cast_add]
  ring

-- 原稿: lem:basic-credits-stable-matching-bound
/-- 基本クレジットの平均を引いた基準値で安定マッチング数の対数を評価する。 -/
theorem log_card_stableMatching_le_mul_C0_sub_averageBasicCredit
    (smp : SMP n) :
    Real.log (Fintype.card smp.StableMatching : ℝ) ≤
      (n : ℝ) * (geometricBenchmarkC0 - averageBasicCredit smp) := by
  let μ := revealPriorityMeasure smp
  let score (D : LowerSet (Rotation smp)) (m : smp.Man) (U : RevealPriority smp) :=
    Real.log (candidateCount D U m : ℝ)
  let credits (D : LowerSet (Rotation smp)) (m : smp.Man) :=
    basicCredit D .forward m + basicCredit D .backward m
  have hAverage (m : smp.Man) :
      μ[fun U => 𝔼 D, score D m U] ≤ 𝔼 D, (geometricBenchmarkC0 - credits D m) := by
    simp only [Fintype.expect_eq_sum_div_card]
    rw [integral_div, integral_finset_sum _ (fun D _ => integrable_log_candidateCount D m)]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun D _ => expected_log_candidateCount_le_C0_sub_basicCredits D m)
      (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ m : smp.Man, μ[fun U => 𝔼 D, score D m U] :=
      log_card_stableMatching_le_sum_expected_log_candidateCount smp
    _ ≤ ∑ m : smp.Man, 𝔼 D, (geometricBenchmarkC0 - credits D m) :=
      Finset.sum_le_sum fun m _ => hAverage m
    _ = 𝔼 D, (∑ m : smp.Man, (geometricBenchmarkC0 - credits D m)) :=
      (Finset.expect_sum_comm _ _ (fun D m => geometricBenchmarkC0 - credits D m)).symm
    _ = 𝔼 D, ((n : ℝ) * geometricBenchmarkC0 - (n : ℝ) * (𝔼 m, credits D m)) := by
      apply Finset.expect_congr rfl
      intro D _
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Fintype.card_mul_expect, SMP.card_man]
    _ = _ := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect]
      unfold averageBasicCredit
      change (n : ℝ) * geometricBenchmarkC0 - (n : ℝ) * (𝔼 D, 𝔼 m, credits D m) =
        (n : ℝ) * (geometricBenchmarkC0 - (𝔼 D, 𝔼 m, credits D m))
      ring

end StableMatchingBounds
