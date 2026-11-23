import Mathlib.Data.Set.Card
import StableMatching

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

-- 原稿: Boundary of a downset
/-- 下方閉集合 `D` の男性 `m` における境界。 -/
noncomputable def boundary {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (m : smp.Man) : ℕ :=
  ((D : Set (Rotation smp)) ∩ Rotation.manChain m).ncard

-- 原稿: Boundary–partner correspondence
/-- 境界が小さいことと、男性が対応する相手を厳密に好むことは同値。 -/
theorem boundary_lt_iff_prefers {n : ℕ} {smp : SMP n}
    (D E : LowerSet (Rotation smp)) (m : smp.Man) :
    boundary D m < boundary E m ↔
      (StableMatching.ofRotationLowerSet D).matching.partnerOfMan m ≺[m]
        (StableMatching.ofRotationLowerSet E).matching.partnerOfMan m := by
  classical
  let cut (A : LowerSet (Rotation smp)) : Set (Rotation smp) :=
    (A : Set (Rotation smp)) ∩ Rotation.manChain m
  let partner (A : LowerSet (Rotation smp)) : smp.Woman :=
    (StableMatching.ofRotationLowerSet A).matching.partnerOfMan m

  have compareOfLe (A B : LowerSet (Rotation smp)) (hAB : A ≤ B) :
      (boundary A m < boundary B m ↔ partner A ≺[m] partner B) ∧
        (partner A ≼[m] partner B) := by
    obtain ⟨rs, hMem, hOrder⟩ := Rotation.exists_linearExtension A B
    have hSeq := Rotation.isEliminationSequence_of_linearExtension A B rs hAB hMem hOrder
    have hPartner : partner A ≼[m] partner B := hSeq.le m
    have hCut : cut A ⊆ cut B := fun _ hρ => ⟨hAB hρ.1, hρ.2⟩
    have hWitness : boundary A m < boundary B m ↔ ∃ ρ ∈ rs, ρ.ContainsMan m := by
      constructor
      · intro hlt
        have hNotSubset : ¬ cut B ⊆ cut A := fun hBA =>
          not_lt_of_ge (Set.ncard_le_ncard hBA) hlt
        obtain ⟨ρ, hρB, hρNotA⟩ := Set.not_subset.mp hNotSubset
        exact ⟨ρ, (hMem ρ).mpr ⟨hρB.1, fun hρA => hρNotA ⟨hρA, hρB.2⟩⟩, hρB.2⟩
      · rintro ⟨ρ, hρ, hMan⟩
        obtain ⟨hρB, hρNotA⟩ := (hMem ρ).mp hρ
        have hStrict : cut A ⊂ cut B :=
          lt_of_le_not_ge hCut (fun hBA => hρNotA (hBA ⟨hρB, hMan⟩).1)
        exact Set.ncard_lt_ncard hStrict
    have hNe := hWitness.trans (hSeq.partnerOfMan_ne_iff_exists_containsMan m).symm
    refine ⟨?_, hPartner⟩
    rw [m.prefers_iff_prefersOrEqual_and_ne]
    exact ⟨fun h => ⟨hPartner, hNe.mp h⟩, fun h => hNe.mpr h.2⟩

  -- 共通部分から比較すると、下方閉集合どうしが比較不能でもよい。
  have compareOfCutSubset (A B : LowerSet (Rotation smp)) (hAB : cut A ⊆ cut B) :
      (boundary A m < boundary B m ↔ partner A ≺[m] partner B) ∧
        (partner A ≼[m] partner B) := by
    have hCut : cut (A ⊓ B) = cut A := by
      ext ρ
      change ((ρ ∈ A ∧ ρ ∈ B) ∧ ρ ∈ Rotation.manChain m) ↔
        (ρ ∈ A ∧ ρ ∈ Rotation.manChain m)
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hAB h).1⟩, h.2⟩⟩
    have hBoundary : boundary (A ⊓ B) m = boundary A m := congrArg Set.ncard hCut
    have hLeft := compareOfLe (A ⊓ B) A inf_le_left
    have hSame : partner (A ⊓ B) = partner A := by
      by_contra hNe
      have hPref := (m.prefers_iff_prefersOrEqual_and_ne
        (partner (A ⊓ B)) (partner A)).mpr ⟨hLeft.2, hNe⟩
      exact (ne_of_lt (hLeft.1.mpr hPref)) hBoundary
    simpa only [hBoundary, hSame] using compareOfLe (A ⊓ B) B inf_le_right

  change boundary D m < boundary E m ↔ partner D ≺[m] partner E
  by_cases hDE : cut D ⊆ cut E
  · exact (compareOfCutSubset D E hDE).1
  · -- 同じ `m`-chain 上の初期区間は包含で比較できる。
    obtain ⟨ρ, hρD, hρNotE⟩ := Set.not_subset.mp hDE
    have hED : cut E ⊆ cut D := by
      intro σ hσE
      rcases Rotation.le_total_of_containsMan m hσE.2 hρD.2 with hσρ | hρσ
      · exact ⟨D.lower hσρ hρD.1, hσE.2⟩
      · exact (hρNotE ⟨E.lower hρσ hσE.1, hρD.2⟩).elim
    exact iff_of_false (not_lt_of_ge (Set.ncard_le_ncard hED))
      ((m.prefersOrEqual_iff_not_prefers (partner E) (partner D)).mp
        (compareOfCutSubset E D hED).2)

-- 原稿: Boundary–partner correspondence
/-- 境界が等しいことと、対応する相手が等しいことは同値。 -/
theorem boundary_eq_iff_partnerOfMan_eq {n : ℕ} {smp : SMP n}
    (D E : LowerSet (Rotation smp)) (m : smp.Man) :
    boundary D m = boundary E m ↔
      (StableMatching.ofRotationLowerSet D).matching.partnerOfMan m =
        (StableMatching.ofRotationLowerSet E).matching.partnerOfMan m := by
  constructor
  · intro hBoundary
    by_contra hPartner
    rcases m.prefers_total hPartner with hDE | hED
    · exact (ne_of_lt ((boundary_lt_iff_prefers D E m).mpr hDE)) hBoundary
    · exact (ne_of_lt ((boundary_lt_iff_prefers E D m).mpr hED)) hBoundary.symm
  · intro hPartner
    apply le_antisymm
    · apply le_of_not_gt
      intro hED
      have hPref := (boundary_lt_iff_prefers E D m).mp hED
      rw [hPartner] at hPref
      exact m.prefers_irrefl _ hPref
    · apply le_of_not_gt
      intro hDE
      have hPref := (boundary_lt_iff_prefers D E m).mp hDE
      rw [hPartner] at hPref
      exact m.prefers_irrefl _ hPref

-- 原稿: §3.1
/-- 下方閉集合 `D` の各男性における境界を並べたベクトル。 -/
noncomputable def boundaryVector {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) : smp.Man → ℕ :=
  fun m => boundary D m

-- 原稿: §3.1
/-- 境界ベクトルは回転の下方閉集合を一意に決める。 -/
theorem boundaryVector_injective {n : ℕ} {smp : SMP n} :
    Function.Injective (boundaryVector (smp := smp)) := by
  intro D E h
  have hMatching :
      StableMatching.ofRotationLowerSet D = StableMatching.ofRotationLowerSet E :=
    StableMatching.ext_partnerOfMan fun m =>
      (boundary_eq_iff_partnerOfMan_eq D E m).mp (congrFun h m)
  simpa only [StableMatching.toRotationLowerSet_ofRotationLowerSet] using
    congrArg StableMatching.toRotationLowerSet hMatching

end StableMatchingBounds
