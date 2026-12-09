import Mathlib.Data.Finset.Sort
import Mathlib.Order.UpperLower.Principal
import StableMatchingBounds.Cone

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

-- 原稿: Cones
/-- 回転 `ρ` 自身と、その方向で `ρ` より前に実行すべき回転からなる主コーン。 -/
noncomputable def Cone.principal {n : ℕ} {smp : SMP n}
    {D : LowerSet (Rotation smp)} {dir : OutwardDirection}
    (ρ : OutwardRotation D dir) : Cone D dir :=
  LowerSet.Iic ρ

-- 原稿: Cones（指定方向の m-chain）
/-- 指定方向にある、男性 `m` を含む回転の型。 -/
abbrev OutwardRotation.ManChain {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :=
  {ρ : OutwardRotation D dir // ρ.toRotation.ContainsMan m}

-- 原稿: Uniqueness of rotations and m-chains (ii)（外向き順序への制限）
/-- 同じ男性を含む回転は外向き順序で比較可能である。 -/
instance OutwardRotation.manChainIsTotal {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    IsTotal (OutwardRotation.ManChain D dir m) (· ≤ ·) := by
  constructor
  intro ρ σ
  have h := Rotation.le_total_of_containsMan m ρ.property σ.property
  cases dir with
  | forward =>
    exact h.imp
      (OutwardRotation.forward_le_iff ρ.val σ.val).mpr
      (OutwardRotation.forward_le_iff σ.val ρ.val).mpr
  | backward =>
    exact (or_comm.mp h).imp
      (OutwardRotation.backward_le_iff ρ.val σ.val).mpr
      (OutwardRotation.backward_le_iff σ.val ρ.val).mpr

/-- 男性 `m` を含む回転を外向き順序の昇順に並べたリスト。 -/
noncomputable def OutwardRotation.manChainList {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    List (OutwardRotation.ManChain D dir m) := by
  classical
  letI : Fintype (OutwardRotation.ManChain D dir m) := Fintype.ofFinite _
  exact (Finset.univ : Finset (OutwardRotation.ManChain D dir m)).sort (· ≤ ·)

/-- 男性 `m` を含む回転のリストは外向き順序で狭義の昇順である。 -/
theorem OutwardRotation.manChainList_sorted_lt {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    (OutwardRotation.manChainList D dir m).Pairwise (· < ·) := by
  classical
  letI : Fintype (OutwardRotation.ManChain D dir m) := Fintype.ofFinite _
  exact (Finset.pairwise_sort Finset.univ (· ≤ ·)).imp₂
    (fun _ _ => lt_of_le_of_ne) (Finset.sort_nodup Finset.univ (· ≤ ·))

-- 原稿: Cones
/-- 外向き順序で男性 `m` を含む第 `k` 回転。添字は `1` 始まり。 -/
noncomputable def OutwardRotation.kthForMan {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    ℕ → Option (OutwardRotation.ManChain D dir m)
  | 0 => none
  | k + 1 => (OutwardRotation.manChainList D dir m)[k]?

/-- 添字の小さい回転は、指定方向の外向き順序で狭義に小さい。 -/
theorem OutwardRotation.kthForMan_lt_of_lt {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {i j : ℕ} {ρ σ : OutwardRotation.ManChain D dir m}
    (hij : i < j)
    (hρ : OutwardRotation.kthForMan D dir m i = some ρ)
    (hσ : OutwardRotation.kthForMan D dir m j = some σ) :
    ρ < σ := by
  cases i with
  | zero => simp [OutwardRotation.kthForMan] at hρ
  | succ i =>
    cases j with
    | zero => exact (Nat.not_lt_zero _ hij).elim
    | succ j =>
      change (OutwardRotation.manChainList D dir m)[i]? = some ρ at hρ
      change (OutwardRotation.manChainList D dir m)[j]? = some σ at hσ
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hρ
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hσ
      exact (OutwardRotation.manChainList_sorted_lt D dir m).sortedLT.strictMono_get
        (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) (Nat.lt_of_succ_lt_succ hij)

-- 原稿: Cones
/-- 男性 `m` の第 `k` 回転が生成する主コーン。 -/
noncomputable def Cone.kthPrincipal {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) (k : ℕ) :
    Option (Cone D dir) :=
  (OutwardRotation.kthForMan D dir m k).map (fun ρ => Cone.principal ρ.val)

-- 原稿: Nesting of Support
/-- 両方が定義されていれば、先の添字の主コーンは後の添字の主コーンに含まれる。 -/
theorem Cone.kthPrincipal_le_of_le {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {i j : ℕ} {K L : Cone D dir}
    (hij : i ≤ j)
    (hK : Cone.kthPrincipal D dir m i = some K)
    (hL : Cone.kthPrincipal D dir m j = some L) :
    K ≤ L := by
  unfold Cone.kthPrincipal at hK hL
  obtain ⟨ρ, hρ, rfl⟩ := Option.map_eq_some_iff.mp hK
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hL
  rcases lt_or_eq_of_le hij with hlt | rfl
  · have hρσ : ρ.val ≤ σ.val := (OutwardRotation.kthForMan_lt_of_lt D dir m hlt hρ hσ).le
    exact fun _ hτ => le_trans hτ hρσ
  · rw [hρ] at hσ
    cases hσ
    exact le_rfl

-- 原稿: Support size（証明中）
/-- 第 `k` 主コーンに含まれる `m` の回転は、ちょうど `k` 個である。 -/
theorem Cone.ncard_manChain_kthPrincipal
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {k : ℕ} {K : Cone D dir}
    (hK : Cone.kthPrincipal D dir m k = some K) :
    ({ρ : OutwardRotation.ManChain D dir m | ρ.val ∈ K} : Set _).ncard = k := by
  classical
  unfold Cone.kthPrincipal at hK
  obtain ⟨ρ, hρ, rfl⟩ := Option.map_eq_some_iff.mp hK
  cases k with
  | zero => simp [OutwardRotation.kthForMan] at hρ
  | succ k =>
    let chain := OutwardRotation.manChainList D dir m
    change chain[k]? = some ρ at hρ
    obtain ⟨hk, hρ⟩ := List.getElem?_eq_some_iff.mp hρ
    have hStrict : StrictMono chain.get := fun _ _ h =>
      (OutwardRotation.manChainList_sorted_lt D dir m).sortedLT.strictMono_get h
    let first (i : Fin (k + 1)) := chain.get ⟨i.val, i.isLt.trans_le (Nat.succ_le_of_lt hk)⟩
    have hFirst : StrictMono first := fun _ _ h => hStrict h
    have hRange : Set.range first =
        {τ : OutwardRotation.ManChain D dir m | τ.val ∈ Cone.principal ρ.val} := by
      ext τ
      constructor
      · rintro ⟨i, rfl⟩
        change first i ≤ ρ
        rw [← hρ]
        exact hStrict.monotone (Nat.le_of_lt_succ i.isLt)
      · intro hτ
        have hMem : τ ∈ chain := by
          letI : Fintype (OutwardRotation.ManChain D dir m) := Fintype.ofFinite _
          simp [chain, OutwardRotation.manChainList]
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hMem
        have hik : i.val ≤ k := by
          by_contra! h
          have hlt : ρ < τ := by
            rw [← hρ, ← hi]
            exact hStrict h
          exact (not_le_of_gt hlt) hτ
        exact ⟨⟨i.val, Nat.lt_succ_of_le hik⟩, hi⟩
    rw [← hRange]
    simpa only [Nat.card_coe_set_eq, Nat.card_fin] using
      Nat.card_congr (Equiv.ofInjective first hFirst.injective).symm

-- 原稿: Support
/-- 第 `k` 主コーンの support。`k = 0` では `{m}` とする。 -/
noncomputable def Cone.kthSupport {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    ℕ → Option (Set smp.Man)
  | 0 => some {m}
  | k + 1 => (Cone.kthPrincipal D dir m (k + 1)).map Cone.support

-- 原稿: Support
/-- 第 `k` support のサイズ。support が未定義なら無限大とする。 -/
noncomputable def Cone.kthSupportSize {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (k : ℕ) : ℕ∞ :=
  match Cone.kthSupport D dir m k with
  | some S => S.encard
  | none => ⊤

-- 原稿: Nesting of Support
/-- 両方が定義されていれば、先の添字の support は後の添字の support に含まれる。 -/
theorem Cone.kthSupport_subset_of_le {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {i j : ℕ} {S T : Set smp.Man}
    (hij : i ≤ j)
    (hS : Cone.kthSupport D dir m i = some S)
    (hT : Cone.kthSupport D dir m j = some T) :
    S ⊆ T := by
  cases i with
  | zero =>
    change some ({m} : Set smp.Man) = some S at hS
    cases hS
    cases j with
    | zero =>
      change some ({m} : Set smp.Man) = some T at hT
      cases hT
      exact Set.Subset.rfl
    | succ j =>
      change (Cone.kthPrincipal D dir m (j + 1)).map Cone.support = some T at hT
      obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hT
      unfold Cone.kthPrincipal at hL
      obtain ⟨ρ, _, rfl⟩ := Option.map_eq_some_iff.mp hL
      exact Set.singleton_subset_iff.mpr ⟨ρ.val, le_rfl, ρ.property⟩
  | succ i =>
    cases j with
    | zero => exact (Nat.not_succ_le_zero _ hij).elim
    | succ j =>
      change (Cone.kthPrincipal D dir m (i + 1)).map Cone.support = some S at hS
      change (Cone.kthPrincipal D dir m (j + 1)).map Cone.support = some T at hT
      obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.mp hS
      obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hT
      exact Cone.support_mono (Cone.kthPrincipal_le_of_le D dir m hij hK hL)

-- 原稿: Nesting of Support
/-- support のサイズは、未定義を無限大として、添字について単調である。 -/
theorem Cone.kthSupportSize_mono {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    Monotone (Cone.kthSupportSize D dir m) := by
  intro i j hij
  cases hT : Cone.kthSupport D dir m j with
  | none => simp [Cone.kthSupportSize, hT]
  | some T =>
    have hExists : ∃ S, Cone.kthSupport D dir m i = some S := by
      cases i with
      | zero => exact ⟨{m}, rfl⟩
      | succ i =>
        cases j with
        | zero => exact (Nat.not_succ_le_zero _ hij).elim
        | succ j =>
          change (Cone.kthPrincipal D dir m (j + 1)).map Cone.support = some T at hT
          obtain ⟨L, hL, _⟩ := Option.map_eq_some_iff.mp hT
          unfold Cone.kthPrincipal at hL
          obtain ⟨σ, hσ, _⟩ := Option.map_eq_some_iff.mp hL
          change (OutwardRotation.manChainList D dir m)[j]? = some σ at hσ
          obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hσ
          have hi : i < (OutwardRotation.manChainList D dir m).length :=
            lt_of_le_of_lt (Nat.le_of_succ_le_succ hij) hj
          let ρ := (OutwardRotation.manChainList D dir m)[i]'hi
          have hρ : OutwardRotation.kthForMan D dir m (i + 1) = some ρ :=
            List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
          exact ⟨(Cone.principal ρ.val).support, by
            simp [Cone.kthSupport, Cone.kthPrincipal, hρ]⟩
    obtain ⟨S, hS⟩ := hExists
    simpa [Cone.kthSupportSize, hS, hT] using
      Set.encard_mono (Cone.kthSupport_subset_of_le D dir m hij hS hT)

-- 原稿: lem:first-rotation-containment
/-- 第1回転の参加者の主コーンが本人を含まなければ、包含により support が少なくとも1人増える。 -/
theorem Cone.kthPrincipal_le_first_of_not_mem_support
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (h v : smp.Man) {k : ℕ}
    {τ : OutwardRotation.ManChain D dir h} {L : Cone D dir}
    (hk : 0 < k)
    (hτ : OutwardRotation.kthForMan D dir h 1 = some τ)
    (hv : τ.val.toRotation.ContainsMan v)
    (hL : Cone.kthPrincipal D dir v k = some L)
    (hh : h ∉ L.support) :
    L ≤ Cone.principal τ.val ∧
      Cone.kthSupportSize D dir v k + 1 ≤ Cone.kthSupportSize D dir h 1 := by
  obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hL
  have hLe : σ.val ≤ τ.val := by
    rcases (OutwardRotation.manChainIsTotal D dir v).total σ ⟨τ.val, hv⟩ with hLe | hLe
    · exact hLe
    · exact (hh ⟨τ.val, hLe, τ.property⟩).elim
  have hSub : Cone.principal σ.val ≤ Cone.principal τ.val :=
    fun _ hπ => le_trans hπ hLe
  have hInsert : insert h (Cone.principal σ.val).support ⊆ (Cone.principal τ.val).support :=
    Set.insert_subset ⟨τ.val, le_rfl, τ.property⟩ (Cone.support_mono hSub)
  have hSupportV : Cone.kthSupport D dir v k = some (Cone.principal σ.val).support := by
    cases k with
    | zero => omega
    | succ k => simp [Cone.kthSupport, Cone.kthPrincipal, hσ]
  have hSupportH : Cone.kthSupport D dir h 1 = some (Cone.principal τ.val).support := by
    simp [Cone.kthSupport, Cone.kthPrincipal, hτ]
  refine ⟨hSub, ?_⟩
  simp only [Cone.kthSupportSize, hSupportV, hSupportH]
  rw [← Set.encard_insert_of_notMem hh]
  exact Set.encard_mono hInsert

end StableMatchingBounds
