import Mathlib.Data.Finset.Sort
import Mathlib.Order.UpperLower.Principal
import StableMatchingBounds.Cone

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

/-- 回転 `ρ` 自身と、その方向で `ρ` より前に実行すべき回転からなる主コーン。 -/
noncomputable def Cone.principal {n : ℕ} {smp : SMP n}
    {D : LowerSet (Rotation smp)} {dir : OutwardDirection}
    (ρ : OutwardRotation D dir) : Cone D dir :=
  LowerSet.Iic ρ

/-- 指定方向にある、男性 `m` を含む回転の型。 -/
abbrev OutwardRotation.ManChain {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :=
  {ρ : OutwardRotation D dir // ρ.toRotation.ContainsMan m}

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
    (OutwardRotation.manChainList D dir m).Sorted (· < ·) := by
  classical
  letI : Fintype (OutwardRotation.ManChain D dir m) := Fintype.ofFinite _
  exact (Finset.sort_sorted (· ≤ ·) Finset.univ).lt_of_le
    (Finset.sort_nodup (· ≤ ·) Finset.univ)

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
      exact (OutwardRotation.manChainList_sorted_lt D dir m).rel_get_of_lt
        (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) (Nat.lt_of_succ_lt_succ hij)

/-- 男性 `m` の第 `k` 回転が生成する主コーン。 -/
noncomputable def Cone.kthPrincipal {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) (k : ℕ) :
    Option (Cone D dir) :=
  (OutwardRotation.kthForMan D dir m k).map (fun ρ => Cone.principal ρ.val)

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

/-- 第 `k` 主コーンの support。`k = 0` では `{m}` とする。 -/
noncomputable def Cone.kthSupport {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man) :
    ℕ → Option (Set smp.Man)
  | 0 => some {m}
  | k + 1 => (Cone.kthPrincipal D dir m (k + 1)).map Cone.support

/-- 第 `k` support のサイズ。support が未定義なら無限大とする。 -/
noncomputable def Cone.kthSupportSize {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    (k : ℕ) : ℕ∞ :=
  match Cone.kthSupport D dir m k with
  | some S => S.encard
  | none => ⊤

end StableMatchingBounds
