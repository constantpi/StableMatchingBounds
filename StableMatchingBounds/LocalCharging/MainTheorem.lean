import StableMatchingBounds.LocalCharging.Bound
import StableMatchingBounds.Numerics.LocalCharging

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

-- 原稿: thm:main
/-- 男性が少なくとも一人いるとき、安定マッチング数は 2.999 の n 乗より小さい。 -/
theorem card_stableMatching_lt_pow_2999
    {n : ℕ} (smp : SMP n) (hn : 0 < n) :
    (Fintype.card smp.StableMatching : ℝ) < (2.999 : ℝ) ^ n := by
  have hCard : 0 < (Fintype.card smp.StableMatching : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card smp.StableMatching)
  apply (Real.log_lt_log_iff hCard (by positivity)).mp
  rw [Real.log_pow]
  exact (log_card_stableMatching_le_mul_C0_sub_basicAndAdditionalSavings smp).trans_lt
    (mul_lt_mul_of_pos_left geometricBenchmarkC0_sub_basicAndAdditionalSavings_lt_log_2999
      (Nat.cast_pos.mpr hn))

-- 原稿: thm:main（非狭義の上界）
/-- 安定マッチング数は、男性が零人の場合も含めて 2.999 の n 乗以下である。 -/
theorem card_stableMatching_le_pow_2999
    {n : ℕ} (smp : SMP n) :
    (Fintype.card smp.StableMatching : ℝ) ≤ (2.999 : ℝ) ^ n := by
  have hCard : 0 < (Fintype.card smp.StableMatching : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card smp.StableMatching)
  apply (Real.log_le_log_iff hCard (by positivity)).mp
  rw [Real.log_pow]
  exact (log_card_stableMatching_le_mul_C0_sub_basicAndAdditionalSavings smp).trans
    (mul_le_mul_of_nonneg_left geometricBenchmarkC0_sub_basicAndAdditionalSavings_lt_log_2999.le
      (Nat.cast_nonneg n))

end StableMatchingBounds
