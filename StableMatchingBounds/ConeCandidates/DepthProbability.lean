import StableMatchingBounds.Reveal.PriorityMeasure
import StableMatchingBounds.ConeCandidates.UnrevealedDepth
import StableMatchingBounds.ConeCandidates.SupportSize

open StableMatching StableMatching.SMP MeasureTheory
open scoped ENNReal

namespace StableMatchingBounds

-- 原稿: lem:geometric-distribution
/-- 優先度を固定すると、深さの裾確率は全証人が後に公開される確率である。 -/
theorem measure_maxUnrevealedDepth_ge_withFixed
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) (hk : 0 < k) :
    let p := ENNReal.ofReal (1 - x)
    let q := revealPriorityMeasureWithFixed m x
      {U | k ≤ Cone.maxUnrevealedDepth D dir U m}
    q = (match Cone.kthSupport D dir m k with
      | none => 0
      | some S => p ^ (S \ {m}).ncard) ∧ q ≤ p ^ k := by
  classical
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let depth := j + 1
  let p := ENNReal.ofReal (1 - x)
  let tail : Set (RevealPriority smp) := {U | depth ≤ Cone.maxUnrevealedDepth D dir U m}
  change revealPriorityMeasureWithFixed m x tail =
    (match Cone.kthSupport D dir m depth with
    | none => 0
    | some S => p ^ (S \ {m}).ncard) ∧
    revealPriorityMeasureWithFixed m x tail ≤ p ^ depth
  cases hS : Cone.kthSupport D dir m depth with
  | none =>
    have hEmpty : tail = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro U hU
      obtain ⟨S, hS', _⟩ :=
        (Cone.isUnrevealedAtDepth_iff_le_maxUnrevealedDepth D dir U m depth).mpr hU
      rw [hS] at hS'
      cases hS'
    simp [hEmpty]
  | some S =>
    let witnesses := S \ {m}
    let unitInterval := (volume : Measure ℝ).restrict (Set.Icc 0 1)
    let coordinate (v : smp.Man) : Measure ℝ :=
      if v = m then Measure.dirac x else unitInterval
    have hUnitInterval : IsProbabilityMeasure unitInterval := by
      constructor
      change (volume.restrict (Set.Icc 0 1)) Set.univ = 1
      rw [← (measurePreserving_revealPriority_eval smp m).map_eq,
        Measure.map_apply (measurable_pi_apply m) MeasurableSet.univ]
      simp
    letI (v : smp.Man) : IsProbabilityMeasure (coordinate v) := by
      unfold coordinate
      split
      · infer_instance
      · exact hUnitInterval
    have hm : ∀ᵐ U ∂Measure.pi coordinate, U m = x := by
      have hEval := measurePreserving_eval coordinate m
      have hDirac : ∀ᵐ y ∂coordinate m, y = x := by
        rw [show coordinate m = Measure.dirac x by simp [coordinate], ae_dirac_eq]
        simp
      exact hEval.quasiMeasurePreserving.ae hDirac

    -- 唯一の条件は、各証人の座標が x を超えることである。
    let box (v : smp.Man) : Set ℝ := if v ∈ witnesses then Set.Ioi x else Set.univ
    have hTail : tail =ᶠ[ae (Measure.pi coordinate)] Set.univ.pi box := by
      filter_upwards [hm] with U hUm
      apply propext
      change depth ≤ Cone.maxUnrevealedDepth D dir U m ↔ U ∈ Set.univ.pi box
      rw [← Cone.isUnrevealedAtDepth_iff_le_maxUnrevealedDepth, Set.mem_univ_pi]
      constructor
      · rintro ⟨T, hT, hLater⟩ v
        rw [hS] at hT
        cases hT
        by_cases hv : v ∈ witnesses
        · have hBefore := hLater v hv
          change U m < U v at hBefore
          simpa [box, hv, hUm] using hBefore
        · simp [box, hv]
      · intro hBox
        refine ⟨S, hS, ?_⟩
        intro v hv
        have h := hBox v
        change U m < U v
        simpa [box, (show v ∈ witnesses from hv), hUm] using h

    have hSingle : unitInterval (Set.Ioi x) = p := by
      have hIntersect : Set.Ioi x ∩ Set.Icc 0 1 = Set.Ioc x 1 := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hx.1.le.trans h.1.le, h.2⟩⟩
      change (volume.restrict (Set.Icc 0 1)) (Set.Ioi x) = p
      rw [Measure.restrict_apply measurableSet_Ioi, hIntersect, Real.volume_Ioc]
    have hFactor (v : smp.Man) : coordinate v (box v) = if v ∈ witnesses then p else 1 := by
      by_cases hv : v ∈ witnesses
      · have hNe : v ≠ m := fun hEq => hv.2 (Set.mem_singleton_iff.mpr hEq)
        simp [coordinate, box, hv, hNe, hSingle]
      · simp [box, hv]
    have hMeasure : revealPriorityMeasureWithFixed m x tail = p ^ witnesses.ncard := by
      change Measure.pi coordinate tail = _
      rw [measure_congr hTail, Measure.pi_pi]
      simp_rw [hFactor]
      rw [← Finset.prod_filter, Finset.prod_const]
      have hFilter : (Finset.univ.filter fun v : smp.Man => v ∈ witnesses) =
          (Set.toFinite witnesses).toFinset := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
      rw [hFilter, ← Set.ncard_eq_toFinset_card]

    have hSize := Cone.succ_le_kthSupportSize D dir m depth
    rw [Cone.kthSupportSize, hS] at hSize
    change ((depth + 1 : ℕ) : ℕ∞) ≤ S.encard at hSize
    rw [← (Set.toFinite S).cast_ncard_eq] at hSize
    have hSizeNat : depth + 1 ≤ S.ncard := by exact_mod_cast hSize
    have hWitnessCount : depth ≤ witnesses.ncard :=
      (Nat.le_sub_of_add_le hSizeNat).trans (Set.pred_ncard_le_ncard_diff_singleton S m)
    have hp : p ≤ 1 := by
      change ENNReal.ofReal (1 - x) ≤ 1
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [hx.1])
    exact ⟨hMeasure, hMeasure.le.trans (pow_le_pow_right_of_le_one' hp hWitnessCount)⟩

end StableMatchingBounds
