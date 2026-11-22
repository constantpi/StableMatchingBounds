import StableMatchingBounds.Boundary

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

/-- 各男性に割り当てる reveal の優先度。値が小さい男性から公開する。 -/
abbrev RevealPriority {n : ℕ} (smp : SMP n) := smp.Man → ℝ

/-- 優先度 `U` に従って、男性 `v` の境界が男性 `m` の境界より先に公開される。 -/
def RevealPriority.RevealedBefore {n : ℕ} {smp : SMP n}
    (U : RevealPriority smp) (v m : smp.Man) : Prop :=
  U v < U m

/-- `m` より先に公開された境界と整合する、`m` の境界の候補値。 -/
def candidateBoundaries {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) : Set ℕ :=
  {t | ∃ E : LowerSet (Rotation smp),
    boundaryVector E m = t ∧
      ∀ v : smp.Man, U.RevealedBefore v m → boundaryVector E v = boundaryVector D v}

/-- 原稿の `N_m(D, U)`。 -/
noncomputable def candidateCount {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) : ℕ :=
  (candidateBoundaries D U m).ncard

/-- 真の境界は候補に含まれる。 -/
theorem boundary_mem_candidateBoundaries {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) :
    boundaryVector D m ∈ candidateBoundaries D U m :=
  ⟨D, rfl, fun _ _ => rfl⟩

/-- 候補数は正である。 -/
theorem candidateCount_pos {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) :
    0 < candidateCount D U m := by
  let equiv := (Rotation.stableMatchingOrderIsoLowerSet (smp := smp)).symm
  letI : Finite (LowerSet (Rotation smp)) := Finite.of_injective equiv equiv.injective
  have hFinite : (candidateBoundaries D U m).Finite := by
    apply (Set.finite_range (fun E : LowerSet (Rotation smp) => boundaryVector E m)).subset
    rintro t ⟨E, hBoundary, _⟩
    exact ⟨E, hBoundary⟩
  exact (Set.ncard_pos hFinite).mpr ⟨boundaryVector D m, boundary_mem_candidateBoundaries D U m⟩

/-- 男性 `m` の境界を公開する直前までに公開された境界。 -/
noncomputable def revealHistory {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) :
    {v : smp.Man // U.RevealedBefore v m} → ℕ :=
  fun v => boundaryVector D v.1

/-- 候補値は、同じ公開履歴を持つ下方閉集合での境界値全体である。 -/
theorem candidateBoundaries_eq_image_of_revealHistory {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) :
    candidateBoundaries D U m =
      (fun E : LowerSet (Rotation smp) => boundaryVector E m) ''
        {E | revealHistory E U m = revealHistory D U m} := by
  ext t
  constructor
  · rintro ⟨E, hValue, hAgrees⟩
    refine ⟨E, ?_, hValue⟩
    change revealHistory E U m = revealHistory D U m
    funext v
    exact hAgrees v.1 v.2
  · rintro ⟨E, hHistory, hValue⟩
    change revealHistory E U m = revealHistory D U m at hHistory
    exact ⟨E, hValue, fun v hv => congrFun hHistory ⟨v, hv⟩⟩

end StableMatchingBounds
