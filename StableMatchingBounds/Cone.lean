import Mathlib.Order.UpperLower.Principal
import StableMatchingBounds.OutwardOrder

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

/-- `D` から指定した方向への cone。 -/
abbrev Cone {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :=
  LowerSet (OutwardRotation D dir)

/-- 回転 `ρ` 自身と、その方向で `ρ` より前に実行すべき回転からなる主コーン。 -/
noncomputable def Cone.principal {n : ℕ} {smp : SMP n}
    {D : LowerSet (Rotation smp)} {dir : OutwardDirection}
    (ρ : OutwardRotation D dir) : Cone D dir :=
  LowerSet.Iic ρ

/-- cone `K` に含まれる回転のいずれかに参加する男性全体。 -/
def Cone.support {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)}
    {dir : OutwardDirection} (K : Cone D dir) : Set smp.Man :=
  {m | ∃ ρ ∈ K, ρ.toRotation.ContainsMan m}

/-- cone の包含に沿って support も包含される。 -/
theorem Cone.support_mono {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)}
    {dir : OutwardDirection} {K L : Cone D dir} (h : K ≤ L) :
    K.support ⊆ L.support :=
  fun _ ⟨ρ, hρ, hm⟩ => ⟨ρ, h hρ, hm⟩

end StableMatchingBounds
