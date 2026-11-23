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

/-- cone `K` に含まれる回転を元の回転集合の部分集合として取り出す。 -/
def Cone.toRotationSet {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)}
    {dir : OutwardDirection} (K : Cone D dir) : Set (Rotation smp) :=
  OutwardRotation.toRotation '' (K : Set (OutwardRotation D dir))

/-- `K` を指定の方向に実行した後の下方閉集合。 -/
noncomputable def Cone.targetLowerSet {n : ℕ} {smp : SMP n}
    {D : LowerSet (Rotation smp)} {dir : OutwardDirection}
    (K : Cone D dir) : LowerSet (Rotation smp) := by
  cases dir with
  | forward =>
    refine ⟨(D : Set (Rotation smp)) ∪ K.toRotationSet, ?_⟩
    intro σ ρ hLe hσ
    rcases hσ with hσD | ⟨τ, hτ, rfl⟩
    · exact Or.inl (D.lower hLe hσD)
    · by_cases hρD : ρ ∈ D
      · exact Or.inl hρD
      · let ρ' : OutwardRotation D .forward := (⟨ρ, hρD⟩ : ForwardRotation D)
        have hρτ : ρ' ≤ τ := (OutwardRotation.forward_le_iff ρ' τ).mpr hLe
        exact Or.inr ⟨ρ', K.lower hρτ hτ, rfl⟩
  | backward =>
    refine ⟨(D : Set (Rotation smp)) \ K.toRotationSet, ?_⟩
    intro σ ρ hLe hσ
    refine ⟨D.lower hLe hσ.1, ?_⟩
    rintro ⟨τ, hτ, hEq⟩
    let σ' : OutwardRotation D .backward :=
      OrderDual.toDual (⟨σ, hσ.1⟩ : {x : Rotation smp // x ∈ D})
    have hστ : σ' ≤ τ := (OutwardRotation.backward_le_iff σ' τ).mpr (by
      change τ.toRotation ≤ σ
      simpa only [hEq] using hLe)
    exact hσ.2 ⟨σ', K.lower hστ hτ, rfl⟩

end StableMatchingBounds
