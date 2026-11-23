import StableMatchingBounds.Reveal
import StableMatchingBounds.Cone.Principal

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

-- 原稿: Maximum unrevealed depth
/-- 深さ `k` の support が存在し、その証人の境界はすべて `m` より後に公開される。 -/
def Cone.IsUnrevealedAtDepth {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (U : RevealPriority smp) (m : smp.Man) (k : ℕ) : Prop :=
  ∃ S : Set smp.Man, Cone.kthSupport D dir m k = some S ∧
    ∀ v ∈ S \ {m}, U.RevealedBefore m v

-- 原稿: Maximum unrevealed depth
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

-- 原稿: lem:geometric-distribution（証明中）
/-- 未公開深度の条件を満たす添字は、最大未公開深度以下の添字に一致する。 -/
theorem Cone.isUnrevealedAtDepth_iff_le_maxUnrevealedDepth {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (U : RevealPriority smp) (m : smp.Man) (k : ℕ) :
    Cone.IsUnrevealedAtDepth D dir U m k ↔ k ≤ Cone.maxUnrevealedDepth D dir U m := by
  classical
  let depths := (Finset.range ((OutwardRotation.manChainList D dir m).length + 1)).filter
    (Cone.IsUnrevealedAtDepth D dir U m)
  have hNonempty : depths.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩⟩
    exact ⟨{m}, rfl, fun _ h => (h.2 h.1).elim⟩
  change _ ↔ k ≤ depths.max' hNonempty
  constructor
  · intro hUnrevealed
    have hRange : k < (OutwardRotation.manChainList D dir m).length + 1 := by
      cases k with
      | zero => exact Nat.zero_lt_succ _
      | succ j =>
        obtain ⟨S, hS, _⟩ := hUnrevealed
        change (Cone.kthPrincipal D dir m (j + 1)).map Cone.support = some S at hS
        obtain ⟨K, hK, _⟩ := Option.map_eq_some_iff.mp hS
        unfold Cone.kthPrincipal at hK
        obtain ⟨ρ, hρ, _⟩ := Option.map_eq_some_iff.mp hK
        change (OutwardRotation.manChainList D dir m)[j]? = some ρ at hρ
        obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hρ
        exact Nat.succ_lt_succ hj
    exact Finset.le_max' depths _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hRange, hUnrevealed⟩)
  · intro hk
    have hMax : Cone.IsUnrevealedAtDepth D dir U m (depths.max' hNonempty) :=
      (Finset.mem_filter.mp (Finset.max'_mem depths hNonempty)).2
    obtain ⟨T, hT, hUnrevealed⟩ := hMax
    have hSize : Cone.kthSupportSize D dir m (depths.max' hNonempty) < ⊤ := by
      rw [Cone.kthSupportSize, hT]
      exact Set.encard_lt_top_iff.mpr (Set.toFinite T)
    have hFinite := (Cone.kthSupportSize_mono D dir m hk).trans_lt hSize
    cases hS : Cone.kthSupport D dir m k with
    | none => simp [Cone.kthSupportSize, hS] at hFinite
    | some S =>
      have hST := Cone.kthSupport_subset_of_le D dir m hk hS hT
      exact ⟨S, hS, fun v hv => hUnrevealed v ⟨hST hv.1, hv.2⟩⟩

end StableMatchingBounds
