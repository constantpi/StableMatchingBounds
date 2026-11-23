import StableMatchingBounds.Preliminaries.Boundary
import StableMatchingBounds.Cone.Principal

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

-- 原稿: Partner Changes
/-- `D` から `E` への、指定方向での男性 `m` の境界差。 -/
noncomputable def OutwardDirection.boundaryGap {n : ℕ} {smp : SMP n}
    (dir : OutwardDirection) (D E : LowerSet (Rotation smp))
    (m : smp.Man) : ℕ :=
  match dir with
  | .forward => boundary E m - boundary D m
  | .backward => boundary D m - boundary E m

-- 原稿: Partner Changes（証明中）
/-- 境界差が `k` 以上なら、第 `k` 回転は前進で `E` に入り、後退で `E` から外れる。 -/
theorem OutwardRotation.exists_kthForMan_of_boundary_gap
    {n : ℕ} {smp : SMP n}
    (D E : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {k : ℕ} (hk : 0 < k) (hGap : k ≤ dir.boundaryGap D E m) :
    ∃ ρ : OutwardRotation.ManChain D dir m,
      OutwardRotation.kthForMan D dir m k = some ρ ∧
        (match dir with
        | .forward => ρ.val.toRotation ∈ E
        | .backward => ρ.val.toRotation ∉ E) := by
  classical
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k =>
    have existsKth (d : OutwardDirection) (A : Set (OutwardRotation.ManChain D d m))
        (hLower : ∀ {ρ σ}, ρ ≤ σ → σ ∈ A → ρ ∈ A)
        (hCount : k + 1 ≤ A.ncard) :
        ∃ ρ ∈ A, OutwardRotation.kthForMan D d m (k + 1) = some ρ := by
      let chain := OutwardRotation.manChainList D d m
      have hMem (ρ : OutwardRotation.ManChain D d m) : ρ ∈ chain := by
        letI : Fintype (OutwardRotation.ManChain D d m) := Fintype.ofFinite _
        simp [chain, OutwardRotation.manChainList]
      let position (ρ : OutwardRotation.ManChain D d m) : Fin chain.length :=
        Classical.choose (List.mem_iff_get.mp (hMem ρ))
      have hGet (ρ : OutwardRotation.ManChain D d m) : chain.get (position ρ) = ρ :=
        Classical.choose_spec (List.mem_iff_get.mp (hMem ρ))
      let index (ρ : OutwardRotation.ManChain D d m) : ℕ := (position ρ).val
      have hIndexInj : Function.Injective index := by
        intro ρ σ h
        have hPos : position ρ = position σ := Fin.ext h
        rw [← hGet ρ, ← hGet σ, hPos]
      have hNotAllBefore (hBefore : ∀ ρ ∈ A, index ρ < k) : False := by
        have hCard := Set.ncard_le_ncard_of_injOn (t := (Finset.range k : Set ℕ)) index
          (fun ρ hρ => Finset.mem_range.mpr (hBefore ρ hρ)) hIndexInj.injOn
          (Finset.range k).finite_toSet
        rw [Set.ncard_coe_finset, Finset.card_range] at hCard
        exact (Nat.not_succ_le_self k) (hCount.trans hCard)
      have hkLt : k < chain.length := by
        by_contra! h
        exact hNotAllBefore (fun ρ _ => (position ρ).isLt.trans_le h)
      let ρ := chain[k]'hkLt
      have hρ : ρ ∈ A := by
        by_contra hNotMem
        apply hNotAllBefore
        intro σ hσ
        by_contra! hle
        have hSorted : chain.Sorted (· ≤ ·) :=
          (OutwardRotation.manChainList_sorted_lt D d m).imp (fun h => h.le)
        have hOrder := hSorted.rel_get_of_le
          (a := ⟨k, hkLt⟩) (b := position σ) hle
        rw [hGet σ, List.get_eq_getElem] at hOrder
        exact hNotMem (hLower hOrder hσ)
      exact ⟨ρ, hρ, List.getElem?_eq_some_iff.mpr ⟨hkLt, rfl⟩⟩
    let cut (A : LowerSet (Rotation smp)) := (A : Set (Rotation smp)) ∩ Rotation.manChain m
    have countOfGap (d : OutwardDirection) (A : Set (OutwardRotation.ManChain D d m))
        (B C : LowerSet (Rotation smp)) (h : k + 1 ≤ boundary B m - boundary C m)
        (lift : (cut B \ cut C : Set (Rotation smp)) → A)
        (hLift : ∀ τ, (lift τ).val.val.toRotation = τ.val) :
        k + 1 ≤ A.ncard := by
      have hDiff := Set.le_ncard_diff (cut C) (cut B)
      have hInj : Function.Injective lift := by
        intro ρ σ hEq
        apply Subtype.ext
        rw [← hLift ρ, ← hLift σ, hEq]
      have hCard := Nat.card_le_card_of_injective lift hInj
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hCard
      exact h.trans (hDiff.trans hCard)
    cases dir with
    | forward =>
      let A : Set (OutwardRotation.ManChain D .forward m) := {ρ | ρ.val.toRotation ∈ E}
      have hLower {ρ σ : OutwardRotation.ManChain D .forward m} (h : ρ ≤ σ)
          (hσ : σ ∈ A) : ρ ∈ A :=
        E.lower ((OutwardRotation.forward_le_iff ρ.val σ.val).mp h) hσ
      let lift (τ : (cut E \ cut D : Set (Rotation smp))) : A := by
        have hm : τ.val.ContainsMan m := τ.property.1.2
        have hD : τ.val ∉ D := fun h => τ.property.2 ⟨h, hm⟩
        exact ⟨⟨(⟨τ.val, hD⟩ : ForwardRotation D), hm⟩, τ.property.1.1⟩
      obtain ⟨ρ, hρE, hρ⟩ := existsKth .forward A hLower
        (countOfGap .forward A E D hGap lift (fun _ => rfl))
      exact ⟨ρ, hρ, hρE⟩
    | backward =>
      let A : Set (OutwardRotation.ManChain D .backward m) := {ρ | ρ.val.toRotation ∉ E}
      have hLower {ρ σ : OutwardRotation.ManChain D .backward m} (h : ρ ≤ σ)
          (hσ : σ ∈ A) : ρ ∈ A :=
        fun hρ => hσ (E.lower ((OutwardRotation.backward_le_iff ρ.val σ.val).mp h) hρ)
      let lift (τ : (cut D \ cut E : Set (Rotation smp))) : A := by
        have hm : τ.val.ContainsMan m := τ.property.1.2
        have hE : τ.val ∉ E := fun h => τ.property.2 ⟨h, hm⟩
        exact ⟨⟨OrderDual.toDual (⟨τ.val, τ.property.1.1⟩ : {ρ : Rotation smp // ρ ∈ D}),
          hm⟩, hE⟩
      obtain ⟨ρ, hρE, hρ⟩ := existsKth .backward A hLower
        (countOfGap .backward A D E hGap lift (fun _ => rfl))
      exact ⟨ρ, hρ, hρE⟩

-- 原稿: Partner Changes
/-- 指定方向に `k` 以上境界が動くと、第 `k` support の各男性の相手が変わる。 -/
theorem Cone.partnerOfMan_ne_of_boundary_gap
    {n : ℕ} {smp : SMP n}
    (D E : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {k : ℕ} {S : Set smp.Man} (hk : 0 < k)
    (hGap : k ≤ dir.boundaryGap D E m)
    (hS : Cone.kthSupport D dir m k = some S)
    (v : smp.Man) (hv : v ∈ S) :
    (StableMatching.ofRotationLowerSet E).matching.partnerOfMan v ≠
      (StableMatching.ofRotationLowerSet D).matching.partnerOfMan v := by
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k =>
    obtain ⟨ρ, hρ, hρE⟩ := OutwardRotation.exists_kthForMan_of_boundary_gap D E dir m hk hGap
    have hSupport : Cone.kthSupport D dir m (k + 1) = some (Cone.principal ρ.val).support := by
      simp [Cone.kthSupport, Cone.kthPrincipal, hρ]
    rw [hSupport, Option.some.injEq] at hS
    subst S
    obtain ⟨σ, hσρ, hvσ⟩ := hv
    change σ ≤ ρ.val at hσρ
    have boundaryLtOfWitness (A B : LowerSet (Rotation smp)) {τ : Rotation smp}
        (hA : τ ∉ A) (hB : τ ∈ B) (hMan : τ.ContainsMan v) :
        boundary A v < boundary B v := by
      let cut (F : LowerSet (Rotation smp)) :=
        (F : Set (Rotation smp)) ∩ Rotation.manChain v
      have hSubset : cut A ⊆ cut B := by
        intro η hη
        rcases Rotation.le_total_of_containsMan v hη.2 hMan with hητ | hτη
        · exact ⟨B.lower hητ hB, hη.2⟩
        · exact (hA (A.lower hτη hη.1)).elim
      have hStrict : cut A ⊂ cut B :=
        lt_of_le_not_ge hSubset (fun h => hA (h ⟨hB, hMan⟩).1)
      exact Set.ncard_lt_ncard hStrict
    apply (boundary_eq_iff_partnerOfMan_eq E D v).not.mp
    cases dir with
    | forward =>
      have hσD : σ.toRotation ∉ D := (show ForwardRotation D from σ).property
      have hσE : σ.toRotation ∈ E :=
        E.lower ((OutwardRotation.forward_le_iff σ ρ.val).mp hσρ) hρE
      exact ne_of_gt (boundaryLtOfWitness D E hσD hσE hvσ)
    | backward =>
      have hσD : σ.toRotation ∈ D :=
        (OrderDual.ofDual (show BackwardRotation D from σ)).property
      have hσE : σ.toRotation ∉ E :=
        fun h => hρE (E.lower ((OutwardRotation.backward_le_iff σ ρ.val).mp hσρ) h)
      exact ne_of_lt (boundaryLtOfWitness E D hσE hσD hvσ)

end StableMatchingBounds
