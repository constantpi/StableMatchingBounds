import StableMatchingBounds.AdditiveSavings.IntegratedSavings
import StableMatchingBounds.BasicSavings.Image

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n}

-- 原稿: def:self-sufficient-strong
/-- 深さ3または4で追加の節約を得られる simple な男性。 -/
def IsSelfSufficientSimple
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) : Prop :=
  IsSimple D dir m ∧
    (5 ≤ Cone.kthSupportSize D dir m 3 ∨ 6 ≤ Cone.kthSupportSize D dir m 4)

-- 原稿: def:self-sufficient-strong
/-- 深さ2または3で追加の節約を得られる image。 -/
def IsSelfSufficientImage
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) : Prop :=
  m ∈ classI D dir ∧
    (5 ≤ Cone.kthSupportSize D dir m 2 ∨ 6 ≤ Cone.kthSupportSize D dir m 3)

-- 原稿: def:self-sufficient-strong
/-- 第1主コーンが存在し、その support が4人以上である男性。 -/
def IsStrong
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) : Prop :=
  4 ≤ Cone.kthSupportSize D dir m 1 ∧ Cone.kthSupportSize D dir m 1 < ⊤

-- 原稿: subsec:credit-budgets
/-- 原稿の追加クレジットの単位 t。 -/
noncomputable def creditUnit : ℝ := savingDelta 4

-- 原稿: tab:additional-credits
/-- 一方向で男性のクラスに応じて計上する追加クレジット。 -/
noncomputable def additionalCredit
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) : ℝ := by
  classical
  exact
    if IsSelfSufficientSimple D dir m then creditUnit
    else if IsSelfSufficientImage D dir m then 4 * creditUnit
    else if IsStrong D dir m then 10 * creditUnit
    else 0

end StableMatchingBounds
