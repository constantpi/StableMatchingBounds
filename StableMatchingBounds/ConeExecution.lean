import StableMatching.Rotation.Execution
import StableMatchingBounds.Cone

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

/-- `rs` が指定した方向で `M` から `N` へ進む合法な実行列であること。 -/
def IsOutwardSequence {n : ℕ} {smp : SMP n} (dir : OutwardDirection)
    (M : smp.StableMatching) (rs : List (Rotation smp))
    (N : smp.StableMatching) : Prop :=
  match dir with
  | .forward => Rotation.IsEliminationSequence M rs N
  | .backward => Rotation.IsUndoSequence M rs N

/-- cone の線形拡張は、その方向で実行後の下方閉集合までの合法な列を与える。 -/
theorem Cone.isOutwardSequence_of_linearExtension
    {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)}
    {dir : OutwardDirection} (K : Cone D dir) (rs : List (OutwardRotation D dir))
    (hMem : ∀ ρ : OutwardRotation D dir, ρ ∈ rs ↔ ρ ∈ K)
    (hOrder : rs.Pairwise (fun ρ σ => ¬ σ ≤ ρ)) :
    IsOutwardSequence dir (StableMatching.ofRotationLowerSet D)
      (rs.map OutwardRotation.toRotation)
      (StableMatching.ofRotationLowerSet K.targetLowerSet) := by
  have hMappedMem (ρ : Rotation smp) :
      ρ ∈ rs.map OutwardRotation.toRotation ↔ ρ ∈ K.toRotationSet := by
    rw [List.mem_map]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ, (hMem τ).mp hτ, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ, (hMem τ).mpr hτ, rfl⟩
  cases dir with
  | forward =>
    have hOutside (ρ : Rotation smp) (hρ : ρ ∈ K.toRotationSet) : ρ ∉ D := by
      obtain ⟨τ, _, rfl⟩ := hρ
      exact (show ForwardRotation D from τ).property
    have hSubset : D ≤ K.targetLowerSet := fun _ hρ => Or.inl hρ
    have hDifference (ρ : Rotation smp) :
        ρ ∈ rs.map OutwardRotation.toRotation ↔ ρ ∈ K.targetLowerSet ∧ ρ ∉ D := by
      rw [hMappedMem]
      change ρ ∈ K.toRotationSet ↔ (ρ ∈ D ∨ ρ ∈ K.toRotationSet) ∧ ρ ∉ D
      exact ⟨fun hρ => ⟨Or.inr hρ, hOutside ρ hρ⟩, fun hρ => hρ.1.resolve_left hρ.2⟩
    have hMappedOrder :
        (rs.map OutwardRotation.toRotation).Pairwise (fun ρ σ => ¬ σ ≤ ρ) := by
      rw [List.pairwise_map]
      exact hOrder.imp (fun {ρ σ} h hLe => h ((OutwardRotation.forward_le_iff σ ρ).mpr hLe))
    exact Rotation.isEliminationSequence_of_linearExtension
      D K.targetLowerSet _ hSubset hDifference hMappedOrder
  | backward =>
    have hInside (ρ : Rotation smp) (hρ : ρ ∈ K.toRotationSet) : ρ ∈ D := by
      obtain ⟨τ, _, rfl⟩ := hρ
      exact (OrderDual.ofDual (show BackwardRotation D from τ)).property
    have hSubset : K.targetLowerSet ≤ D := fun _ hρ => hρ.1
    have hDifference (ρ : Rotation smp) :
        ρ ∈ (rs.map OutwardRotation.toRotation).reverse ↔
          ρ ∈ D ∧ ρ ∉ K.targetLowerSet := by
      rw [List.mem_reverse, hMappedMem]
      change ρ ∈ K.toRotationSet ↔ ρ ∈ D ∧ ¬ (ρ ∈ D ∧ ρ ∉ K.toRotationSet)
      constructor
      · intro hρ
        exact ⟨hInside ρ hρ, fun hTarget => hTarget.2 hρ⟩
      · rintro ⟨hρ, hNotTarget⟩
        by_contra hNotCone
        exact hNotTarget ⟨hρ, hNotCone⟩
    have hReverseOrder :
        (rs.map OutwardRotation.toRotation).reverse.Pairwise (fun ρ σ => ¬ σ ≤ ρ) := by
      rw [List.pairwise_reverse, List.pairwise_map]
      exact hOrder.imp (fun {ρ σ} h hLe => h ((OutwardRotation.backward_le_iff σ ρ).mpr hLe))
    have hElimination := Rotation.isEliminationSequence_of_linearExtension
      K.targetLowerSet D _ hSubset hDifference hReverseOrder
    simpa only [List.reverse_reverse] using hElimination.reverse_isUndoSequence

/-- 実行に参加する男性をすべて含む集合では、相手の集合が保存される。 -/
theorem IsOutwardSequence.image_partnerOfMan_eq {n : ℕ} {smp : SMP n}
    {dir : OutwardDirection} {M N : smp.StableMatching} {rs : List (Rotation smp)}
    (h : IsOutwardSequence dir M rs N) (S : Set smp.Man)
    (hS : ∀ ρ ∈ rs, ∀ m : smp.Man, ρ.ContainsMan m → m ∈ S) :
    M.matching.partnerOfMan '' S = N.matching.partnerOfMan '' S := by
  cases dir
  · exact Rotation.IsEliminationSequence.image_partnerOfMan_eq h S hS
  · exact Rotation.IsUndoSequence.image_partnerOfMan_eq h S hS

/-- 同じ方向の実行中に別れた相手とは、その後の実行で再び組まない。 -/
theorem IsOutwardSequence.partnerOfMan_ne_of_changed {n : ℕ} {smp : SMP n}
    {dir : OutwardDirection} {M N P : smp.StableMatching} {rs ts : List (Rotation smp)}
    (h₁ : IsOutwardSequence dir M rs N) (h₂ : IsOutwardSequence dir N ts P)
    (m : smp.Man) (hChanged : M.matching.partnerOfMan m ≠ N.matching.partnerOfMan m) :
    M.matching.partnerOfMan m ≠ P.matching.partnerOfMan m := by
  cases dir
  · exact Rotation.IsEliminationSequence.partnerOfMan_ne_of_changed h₁ h₂ m hChanged
  · exact Rotation.IsUndoSequence.partnerOfMan_ne_of_changed h₁ h₂ m hChanged

end StableMatchingBounds
