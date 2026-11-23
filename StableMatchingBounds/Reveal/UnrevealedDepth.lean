import StableMatchingBounds.Reveal
import StableMatchingBounds.Cone.Principal

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

/-- 深さ `k` の support が存在し、その証人の境界はすべて `m` より後に公開される。 -/
def Cone.IsUnrevealedAtDepth {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (U : RevealPriority smp) (m : smp.Man) (k : ℕ) : Prop :=
  ∃ S : Set smp.Man, Cone.kthSupport D dir m k = some S ∧
    ∀ v ∈ S \ {m}, U.RevealedBefore m v

/-- 指定方向で、証人がまだ公開されていない最大の深さ。 -/
noncomputable def Cone.maxUnrevealedDepth {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (U : RevealPriority smp) (m : smp.Man) : ℕ := by
  classical
  let depths := (Finset.range ((OutwardRotation.manChainList D dir m).length + 1)).filter
    (Cone.IsUnrevealedAtDepth D dir U m)
  exact depths.max' (by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩⟩
    exact ⟨{m}, rfl, fun _ h => (h.2 h.1).elim⟩)

end StableMatchingBounds
