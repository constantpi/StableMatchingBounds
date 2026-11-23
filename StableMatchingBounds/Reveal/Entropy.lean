import Mathlib.Data.Finset.Sort
import StableMatchingBounds.Reveal.Distribution

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

-- 原稿: Entropy bound（証明中）
/-- 固定した公開順における、境界値の条件付きエントロピーの連鎖律。 -/
theorem log_card_stableMatching_eq_sum_average_conditionalBoundaryEntropy
    {n : ℕ} {smp : SMP n} (U : RevealPriority smp) (hU : Function.Injective U) :
    Real.log (Fintype.card smp.StableMatching : ℝ) =
      ∑ m : smp.Man, averageOverDownsets (fun D => conditionalBoundaryEntropy D U m) := by
  classical
  letI : LinearOrder smp.Man := LinearOrder.lift' U hU
  letI : Nonempty (LowerSet (Rotation smp)) := ⟨⊥⟩
  let count := Fintype.card smp.Man
  let men : Fin count ≃o smp.Man := Fintype.orderIsoFinOfCardEq smp.Man rfl
  let prefixFiber (k : ℕ) (D : LowerSet (Rotation smp)) : Set (LowerSet (Rotation smp)) :=
    {E | ∀ v : smp.Man, (men.symm v : ℕ) < k → boundaryVector E v = boundaryVector D v}
  let avgLogSize (k : ℕ) : ℝ :=
    averageOverDownsets (fun D => Real.log ((prefixFiber k D).ncard : ℝ))

  have hEarlier (i : Fin count) (v : smp.Man) :
      U.RevealedBefore v (men i) ↔ (men.symm v : ℕ) < (i : ℕ) := by
    change v < men i ↔ men.symm v < i
    have h : men.symm v < men.symm (men i) ↔ v < men i := men.symm.lt_iff_lt
    simpa only [men.symm_apply_apply] using h.symm
  have hPrior (i : Fin count) (D : LowerSet (Rotation smp)) :
      ({E | revealHistory E U (men i) = revealHistory D U (men i)} : Set _) =
        prefixFiber (i : ℕ) D := by
    ext E
    change revealHistory E U (men i) = revealHistory D U (men i) ↔
      ∀ v : smp.Man, (men.symm v : ℕ) < (i : ℕ) → boundaryVector E v = boundaryVector D v
    constructor
    · intro h v hv
      exact congrFun h ⟨v, (hEarlier i v).mpr hv⟩
    · intro h
      funext v
      exact h v.1 ((hEarlier i v.1).mp v.2)
  have hSuccessor (i : Fin count) (D : LowerSet (Rotation smp)) :
      ({E | revealHistory E U (men i) = revealHistory D U (men i) ∧
        boundaryVector E (men i) = boundaryVector D (men i)} : Set _) =
          prefixFiber ((i : ℕ) + 1) D := by
    ext E
    have hBefore : revealHistory E U (men i) = revealHistory D U (men i) ↔
        E ∈ prefixFiber (i : ℕ) D := by
      change E ∈ ({A | revealHistory A U (men i) = revealHistory D U (men i)} : Set _) ↔ _
      rw [hPrior]
    change (revealHistory E U (men i) = revealHistory D U (men i) ∧
      boundaryVector E (men i) = boundaryVector D (men i)) ↔ E ∈ prefixFiber ((i : ℕ) + 1) D
    rw [hBefore]
    constructor
    · rintro ⟨hOld, hCurrent⟩ v hv
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hv) with hlt | heq
      · exact hOld v hlt
      · have hMan : v = men i := by
          have hIndex : men.symm v = i := Fin.ext heq
          simpa only [men.apply_symm_apply] using congrArg men hIndex
        simpa only [hMan] using hCurrent
    · intro h
      refine ⟨fun v hv => h v (Nat.lt_succ_of_lt hv), h (men i) ?_⟩
      simpa only [men.symm_apply_apply] using Nat.lt_succ_self (i : ℕ)

  have hStep (i : Fin count) :
      averageOverDownsets (fun D => conditionalBoundaryEntropy D U (men i)) =
        avgLogSize (i : ℕ) - avgLogSize ((i : ℕ) + 1) := by
    let f (D : LowerSet (Rotation smp)) := revealHistory D U (men i)
    let g (D : LowerSet (Rotation smp)) := boundaryVector D (men i)
    have hAverage := average_finiteEntropy_uniformOfFintype_filter_map f g (by
      intro D
      change (conditionalBoundaryDistribution D U (men i)).support.Finite
      rw [support_conditionalBoundaryDistribution]
      exact Set.finite_of_ncard_pos (candidateCount_pos D U (men i)))
    change averageOverDownsets (fun D => conditionalBoundaryEntropy D U (men i)) = _ at hAverage
    simpa only [f, g, hPrior i, hSuccessor i, avgLogSize, averageOverDownsets] using hAverage

  have hEmpty (D : LowerSet (Rotation smp)) : prefixFiber 0 D = Set.univ := by
    ext E
    simp [prefixFiber]
  have hFull (D : LowerSet (Rotation smp)) : prefixFiber count D = {D} := by
    ext E
    change (∀ v : smp.Man, (men.symm v : ℕ) < count → boundaryVector E v = boundaryVector D v) ↔ E = D
    constructor
    · intro h
      apply boundaryVector_injective
      funext v
      exact h v (men.symm v).isLt
    · rintro rfl v _
      rfl
  have hAvgZero : avgLogSize 0 = Real.log (Fintype.card (LowerSet (Rotation smp)) : ℝ) := by
    have hCardNonzero : (Fintype.card (LowerSet (Rotation smp)) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr Fintype.card_pos).ne'
    unfold avgLogSize averageOverDownsets
    simp_rw [hEmpty, Set.ncard_univ, Nat.card_eq_fintype_card]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hCardNonzero]
  have hAvgFull : avgLogSize count = 0 := by
    simp [avgLogSize, averageOverDownsets, hFull]
  have hCard : Fintype.card smp.StableMatching = Fintype.card (LowerSet (Rotation smp)) :=
    Fintype.card_congr (Rotation.stableMatchingOrderIsoLowerSet (smp := smp)).toEquiv

  symm
  calc
    (∑ m : smp.Man, averageOverDownsets (fun D => conditionalBoundaryEntropy D U m)) =
        ∑ i : Fin count, averageOverDownsets (fun D => conditionalBoundaryEntropy D U (men i)) :=
      Fintype.sum_equiv men.symm.toEquiv _ _ (fun m => by simp)
    _ = ∑ i : Fin count, (avgLogSize (i : ℕ) - avgLogSize ((i : ℕ) + 1)) :=
      Finset.sum_congr rfl fun i _ => hStep i
    _ = ∑ k ∈ Finset.range count, (avgLogSize k - avgLogSize (k + 1)) :=
      Fin.sum_univ_eq_sum_range (fun k => avgLogSize k - avgLogSize (k + 1)) count
    _ = -(∑ k ∈ Finset.range count, (avgLogSize (k + 1) - avgLogSize k)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => (neg_sub _ _).symm
    _ = avgLogSize 0 - avgLogSize count := by rw [Finset.sum_range_sub, neg_sub]
    _ = Real.log (Fintype.card smp.StableMatching : ℝ) := by rw [hAvgZero, hAvgFull, sub_zero, hCard]

-- 原稿: Entropy bound（証明中の固定した公開順での上界）
/-- 固定した公開順での候補数による、安定マッチング数の対数の上界。 -/
theorem log_card_stableMatching_le_sum_average_log_candidateCount
    {n : ℕ} {smp : SMP n} (U : RevealPriority smp) (hU : Function.Injective U) :
    Real.log (Fintype.card smp.StableMatching : ℝ) ≤
      ∑ m : smp.Man, averageOverDownsets (fun D => Real.log (candidateCount D U m : ℝ)) := by
  rw [log_card_stableMatching_eq_sum_average_conditionalBoundaryEntropy U hU]
  exact Finset.sum_le_sum fun m _ => average_conditionalBoundaryEntropy_le_average_log_candidateCount U m

end StableMatchingBounds
