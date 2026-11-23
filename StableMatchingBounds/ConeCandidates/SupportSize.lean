import StableMatchingBounds.Cone.Principal
import StableMatchingBounds.Cone.Execution

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

-- 原稿: Support size
/-- 第 `k` support のサイズは少なくとも `k + 1` である。 -/
theorem Cone.succ_le_kthSupportSize
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (k : ℕ) :
    ((k + 1 : ℕ) : ℕ∞) ≤ Cone.kthSupportSize D dir m k := by
  classical
  have partnerNeOfRotation (A B : Cone D dir) (hAB : A ≤ B) {ρ : OutwardRotation D dir}
      (hA : ρ ∉ A) (hB : ρ ∈ B) (hm : ρ.toRotation.ContainsMan m) :
      (StableMatching.ofRotationLowerSet A.targetLowerSet).matching.partnerOfMan m ≠
        (StableMatching.ofRotationLowerSet B.targetLowerSet).matching.partnerOfMan m := by
    have hInj : Function.Injective (OutwardRotation.toRotation (D := D) (dir := dir)) := by
      cases dir <;> intro σ τ hEq <;> exact Subtype.ext hEq
    have hImage : A.toRotationSet ⊆ B.toRotationSet := Set.image_mono hAB
    have hNotImage : ρ.toRotation ∉ A.toRotationSet := by
      rintro ⟨τ, hτ, hEq⟩
      exact hA (hInj hEq ▸ hτ)
    have hMemImage : ρ.toRotation ∈ B.toRotationSet := ⟨ρ, hB, rfl⟩
    have neOfWitness (E F : LowerSet (Rotation smp)) (hEF : E ≤ F)
        (hE : ρ.toRotation ∉ E) (hF : ρ.toRotation ∈ F) :
        (StableMatching.ofRotationLowerSet E).matching.partnerOfMan m ≠
          (StableMatching.ofRotationLowerSet F).matching.partnerOfMan m := by
      obtain ⟨rs, hMem, hOrder⟩ := Rotation.exists_linearExtension E F
      have hSeq := Rotation.isEliminationSequence_of_linearExtension E F rs hEF hMem hOrder
      exact (hSeq.partnerOfMan_ne_iff_exists_containsMan m).mpr
        ⟨ρ.toRotation, (hMem _).mpr ⟨hF, hE⟩, hm⟩
    cases dir with
    | forward =>
      apply neOfWitness A.targetLowerSet B.targetLowerSet
      · exact fun _ h => h.elim Or.inl (fun h => Or.inr (hImage h))
      · exact fun h => h.elim (show ForwardRotation D from ρ).property hNotImage
      · exact Or.inr hMemImage
    | backward =>
      apply Ne.symm
      apply neOfWitness B.targetLowerSet A.targetLowerSet
      · exact fun _ h => ⟨h.1, fun hρ => h.2 (hImage hρ)⟩
      · exact fun h => h.2 hMemImage
      · exact ⟨(OrderDual.ofDual (show BackwardRotation D from ρ)).property, hNotImage⟩
  cases k with
  | zero => simp [Cone.kthSupportSize, Cone.kthSupport]
  | succ k =>
    cases hK : Cone.kthPrincipal D dir m (k + 1) with
    | none => simp [Cone.kthSupportSize, Cone.kthSupport, hK]
    | some K =>
      obtain ⟨ρ, hρ, hGenerator⟩ := Option.map_eq_some_iff.mp hK
      let chain := OutwardRotation.manChainList D dir m
      change chain[k]? = some ρ at hρ
      obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp hρ
      have hm : m ∈ K.support := by
        rw [← hGenerator]
        exact ⟨ρ.val, le_rfl, ρ.property⟩
      -- 深さ 0 では空のコーンを実行する。
      let coneAt (i : ℕ) : Cone D dir := (Cone.kthPrincipal D dir m i).getD ⊥
      have hConeAtLast : coneAt (k + 1) = K := by simp [coneAt, hK]
      have hConeAtSome {i : ℕ} (hi : i ≤ k + 1) (hiPos : 0 < i) :
          Cone.kthPrincipal D dir m i = some (coneAt i) := by
        cases i with
        | zero => exact (Nat.lt_irrefl 0 hiPos).elim
        | succ i =>
          have hi' : i < chain.length := (Nat.le_of_succ_le_succ hi).trans_lt hk
          let τ := chain[i]'hi'
          have hτ : OutwardRotation.kthForMan D dir m (i + 1) = some τ :=
            List.getElem?_eq_some_iff.mpr ⟨hi', rfl⟩
          simp [coneAt, Cone.kthPrincipal, hτ]
      have hConeAtLe {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k + 1) : coneAt i ≤ coneAt j := by
        cases i with
        | zero => exact bot_le
        | succ i =>
          have hi : 0 < i + 1 := Nat.zero_lt_succ i
          exact Cone.kthPrincipal_le_of_le D dir m hij (hConeAtSome (hij.trans hj) hi)
            (hConeAtSome hj (hi.trans_le hij))
      have hCount {i : ℕ} (hi : i ≤ k + 1) :
          ({τ : OutwardRotation.ManChain D dir m | τ.val ∈ coneAt i} : Set _).ncard = i := by
        cases i with
        | zero =>
          have hEmpty : {τ : OutwardRotation.ManChain D dir m | τ.val ∈ coneAt 0} = ∅ := by
            ext τ
            exact Iff.rfl
          rw [hEmpty, Set.ncard_empty]
        | succ i =>
          exact Cone.ncard_manChain_kthPrincipal D dir m (hConeAtSome hi (Nat.zero_lt_succ i))
      let initial := StableMatching.ofRotationLowerSet D
      let women := initial.matching.partnerOfMan '' K.support
      -- 各時点の相手を、第 k support の実行開始時の相手集合に入れる。
      have partnerMem (i : Fin (k + 1 + 1)) :
          (StableMatching.ofRotationLowerSet (coneAt i.val).targetLowerSet).matching.partnerOfMan m
            ∈ women := by
        let A := coneAt i.val
        have hAK : A ≤ K := hConeAtLast ▸ hConeAtLe (Nat.le_of_lt_succ i.isLt) le_rfl
        obtain ⟨rs, hMem, hOrder⟩ := A.exists_linearExtension
        have hSeq := A.isOutwardSequence_of_linearExtension rs hMem hOrder
        have hKeep := hSeq.image_partnerOfMan_eq K.support (by
          intro τ hτ v hv
          obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
          exact ⟨σ, hAK ((hMem σ).mp hσ), hv⟩)
        change _ ∈ initial.matching.partnerOfMan '' K.support
        rw [hKeep]
        exact ⟨m, hm, rfl⟩
      let partnerAt (i : Fin (k + 1 + 1)) : women :=
        ⟨(StableMatching.ofRotationLowerSet (coneAt i.val).targetLowerSet).matching.partnerOfMan m,
          partnerMem i⟩
      have hPartnerNe {i j : Fin (k + 1 + 1)} (hij : i < j) : partnerAt i ≠ partnerAt j := by
        have hi := Nat.le_of_lt_succ i.isLt
        have hj := Nat.le_of_lt_succ j.isLt
        have hNotSubset :
            ¬ ({τ : OutwardRotation.ManChain D dir m | τ.val ∈ coneAt j.val} : Set _) ⊆
              {τ | τ.val ∈ coneAt i.val} := by
          intro hSubset
          have hLe := Set.ncard_le_ncard hSubset
          rw [hCount hj, hCount hi] at hLe
          exact (not_le_of_gt hij) hLe
        obtain ⟨τ, hτj, hτi⟩ := Set.not_subset.mp hNotSubset
        intro hEq
        exact partnerNeOfRotation (coneAt i.val) (coneAt j.val) (hConeAtLe hij.le hj)
          hτi hτj τ.property (congrArg Subtype.val hEq)
      have hInj : Function.Injective partnerAt := by
        intro i j hEq
        rcases lt_trichotomy i j with h | h | h
        · exact (hPartnerNe h hEq).elim
        · exact h
        · exact (hPartnerNe h hEq.symm).elim
      have hCard := Nat.card_le_card_of_injective partnerAt hInj
      rw [Nat.card_fin, Nat.card_coe_set_eq] at hCard
      have hWomen : women.ncard ≤ K.support.ncard := Set.ncard_image_le
      have hS : Cone.kthSupport D dir m (k + 1) = some K.support := by
        simp [Cone.kthSupport, hK]
      rw [Cone.kthSupportSize, hS]
      change _ ≤ K.support.encard
      rw [← (Set.toFinite K.support).cast_ncard_eq]
      exact_mod_cast hCard.trans hWomen

end StableMatchingBounds
