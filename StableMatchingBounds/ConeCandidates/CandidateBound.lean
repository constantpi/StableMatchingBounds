import StableMatchingBounds.ConeCandidates.UnrevealedDepth
import StableMatchingBounds.Cone.PartnerChanges

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

-- 原稿: Candidate bound via cones
/-- 前進と後退の最大未公開深度で、境界の候補数を抑える。 -/
theorem candidateCount_le_one_add_maxUnrevealedDepth
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp)
    (m : smp.Man) (hU : Function.Injective U) :
    candidateCount D U m ≤
      1 + Cone.maxUnrevealedDepth D .backward U m +
        Cone.maxUnrevealedDepth D .forward U m := by
  have gap_le_depth (E : LowerSet (Rotation smp))
      (hAgree : ∀ v : smp.Man, U.RevealedBefore v m → boundaryVector E v = boundaryVector D v)
      (dir : OutwardDirection) :
      dir.boundaryGap D E m ≤ Cone.maxUnrevealedDepth D dir U m := by
    cases hGap : dir.boundaryGap D E m with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hk : 0 < k + 1 := Nat.zero_lt_succ k
      have hLe : k + 1 ≤ dir.boundaryGap D E m := hGap.ge
      obtain ⟨ρ, hρ, _⟩ := OutwardRotation.exists_kthForMan_of_boundary_gap D E dir m hk hLe
      let S := (Cone.principal ρ.val).support
      have hS : Cone.kthSupport D dir m (k + 1) = some S := by
        simp [Cone.kthSupport, Cone.kthPrincipal, hρ, S]
      apply (Cone.isUnrevealedAtDepth_iff_le_maxUnrevealedDepth D dir U m (k + 1)).mp
      refine ⟨S, hS, ?_⟩
      intro v hv
      have hDistinct : U m ≠ U v :=
        fun hEq => hv.2 (Set.mem_singleton_iff.mpr (hU hEq.symm))
      apply lt_of_le_of_ne ?_ hDistinct
      apply le_of_not_gt
      intro hBefore
      have hPartnerEq := (boundary_eq_iff_partnerOfMan_eq E D v).mp (hAgree v hBefore)
      exact (Cone.partnerOfMan_ne_of_boundary_gap D E dir m hk hLe hS v hv.1) hPartnerEq
  let L := Cone.maxUnrevealedDepth D .backward U m
  let R := Cone.maxUnrevealedDepth D .forward U m
  have hSubset :
      candidateBoundaries D U m ⊆ (Finset.Icc (boundary D m - L) (boundary D m + R) : Set ℕ) := by
    rintro t ⟨E, hValue, hAgree⟩
    change boundary E m = t at hValue
    subst t
    have hBackward : boundary D m - boundary E m ≤ L := gap_le_depth E hAgree .backward
    have hForward : boundary E m - boundary D m ≤ R := gap_le_depth E hAgree .forward
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hCount := Set.ncard_le_ncard hSubset
  rw [Set.ncard_coe_finset, Nat.card_Icc] at hCount
  change (candidateBoundaries D U m).ncard ≤ 1 + L + R
  exact hCount.trans (by omega)

end StableMatchingBounds
