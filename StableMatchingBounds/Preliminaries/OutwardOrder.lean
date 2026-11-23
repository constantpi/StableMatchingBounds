import StableMatching.Rotation.Birkhoff

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

-- 原稿: Outward orders
/-- 回転を除去する前進方向と、除去を取り消す後退方向。 -/
inductive OutwardDirection where
  | forward
  | backward

-- 原稿: Outward orders
/-- `D` の外側の回転に、元の回転順序を入れた型。 -/
abbrev ForwardRotation {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) :=
  {ρ : Rotation smp // ρ ∉ D}

-- 原稿: Outward orders
/-- `D` の内側の回転に、元の回転順序の逆順を入れた型。 -/
abbrev BackwardRotation {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) :=
  OrderDual {ρ : Rotation smp // ρ ∈ D}

-- 原稿: Outward orders
/-- 下方閉集合 `D` から指定した方向に進むときの回転の型。 -/
def OutwardRotation {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) : OutwardDirection → Type
  | .forward => ForwardRotation D
  | .backward => BackwardRotation D

-- 原稿: Outward orders
/-- 指定した方向の外向き順序を引き継ぐ。 -/
noncomputable instance outwardRotationPartialOrder {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    PartialOrder (OutwardRotation D dir) := by
  cases dir
  · exact inferInstanceAs (PartialOrder (ForwardRotation D))
  · exact inferInstanceAs (PartialOrder (BackwardRotation D))

/-- 指定方向にある外向き回転は有限個である。 -/
instance OutwardRotation.finite {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    Finite (OutwardRotation D dir) := by
  cases dir
  · exact inferInstanceAs (Finite (ForwardRotation D))
  · exact inferInstanceAs (Finite (BackwardRotation D))

/-- 外向き順序の元から、元の回転を取り出す。 -/
def OutwardRotation.toRotation {n : ℕ} {smp : SMP n}
    {D : LowerSet (Rotation smp)} {dir : OutwardDirection}
    (ρ : OutwardRotation D dir) : Rotation smp := by
  cases dir
  · exact (show ForwardRotation D from ρ).val
  · exact (OrderDual.ofDual (show BackwardRotation D from ρ)).val

-- 原稿: Outward orders
/-- 前進順序での比較は、元の回転順序での比較と一致する。 -/
theorem OutwardRotation.forward_le_iff {n : ℕ} {smp : SMP n}
    {D : LowerSet (Rotation smp)} (ρ σ : OutwardRotation D .forward) :
    ρ ≤ σ ↔ ρ.toRotation ≤ σ.toRotation :=
  Iff.rfl

-- 原稿: Outward orders
/-- 後退順序での比較は、元の回転順序での逆向きの比較と一致する。 -/
theorem OutwardRotation.backward_le_iff {n : ℕ} {smp : SMP n}
    {D : LowerSet (Rotation smp)} (ρ σ : OutwardRotation D .backward) :
    ρ ≤ σ ↔ σ.toRotation ≤ ρ.toRotation :=
  Iff.rfl

-- 原稿: Outward orders
theorem OutwardRotation.le_iff {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)}
    {dir : OutwardDirection} (ρ σ : OutwardRotation D dir) :
    ρ ≤ σ ↔
      match dir with
      | .forward => ρ.toRotation ≤ σ.toRotation
      | .backward => σ.toRotation ≤ ρ.toRotation := by
  cases dir <;> simp [OutwardRotation.forward_le_iff, OutwardRotation.backward_le_iff]

end StableMatchingBounds
