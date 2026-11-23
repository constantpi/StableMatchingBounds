import StableMatchingBounds.BasicSavings.PointedMatching
import StableMatchingBounds.BasicSavings.Image
import Mathlib.Algebra.BigOperators.Expect

open StableMatching StableMatching.SMP
open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n}

-- 原稿: subsec:pointed-bijection（e_s の定義）
/-- 一様な印付きマッチングにおける、simple である方向の平均個数。 -/
noncomputable def expectedSimpleDirections (smp : SMP n) : ℝ := by
  classical
  exact 𝔼 p : PointedMatching smp,
    ((if IsSimple p.1 .forward p.2 then 1 else 0) +
      (if IsSimple p.1 .backward p.2 then 1 else 0))

-- 原稿: subsec:pointed-bijection（p_c の定義）
/-- 一様な印付きマッチングで、印の男性が後退方向のクラス C に属する確率。 -/
noncomputable def backwardCProbability (smp : SMP n) : ℝ := by
  classical
  exact 𝔼 p : PointedMatching smp,
    (if p.2 ∈ classC p.1 .backward then 1 else 0)

/-- 有限平均で事象の頻度を表すための実数値指示関数。 -/
private noncomputable def eventIndicator {α : Type*} (S : Set α) (x : α) : ℝ := by
  classical
  exact if x ∈ S then 1 else 0

/-- 指示関数の一様平均は、その事象を満たす元の割合である。 -/
private theorem expect_eventIndicator {α : Type*} [Fintype α] (S : Set α) :
    (𝔼 x : α, eventIndicator S x) = (Nat.card S : ℝ) / Fintype.card α := by
  classical
  have hFilter : (Finset.univ.filter fun x => x ∈ S) = (Set.toFinite S).toFinset := by
    ext x
    simp
    rfl
  simp only [Fintype.expect_eq_sum_div_card, eventIndicator, ← Finset.sum_filter]
  rw [hFilter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card S (Set.toFinite S)]

/-- 有限集合上の一様平均は点ごとの不等式を保つ。 -/
private theorem expect_le_of_pointwise {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : (𝔼 x, f x) ≤ 𝔼 x, g x := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

/-- 定数1の有限平均は1以下である。空の型では平均は0になる。 -/
private theorem expect_one_le_one (α : Type*) [Fintype α] : (𝔼 _ : α, (1 : ℝ)) ≤ 1 := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  exact div_self_le_one _

/-- クラスに属する印付きマッチングを、下方閉集合ごとのファイバーに分ける。 -/
private def pointedClassEquivSigma
    (F : LowerSet (Rotation smp) → Set smp.Man) :
    {p : PointedMatching smp // p.2 ∈ F p.1} ≃ (Σ D, F D) where
  toFun p := ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
  invFun p := ⟨(p.1, p.2.val), p.2.property⟩
  left_inv := by rintro ⟨⟨D, m⟩, h⟩; rfl
  right_inv := by rintro ⟨D, ⟨m, h⟩⟩; rfl

/-- どちらの方向でも、クラス C と両方向 simple の頻度は等しい。 -/
private theorem expect_classC_eq_expect_simpleBoth (smp : SMP n) (dir : OutwardDirection) :
    (𝔼 p : PointedMatching smp, eventIndicator {p | p.2 ∈ classC p.1 dir} p) =
      𝔼 p : PointedMatching smp, eventIndicator {p | p.IsSimpleBoth} p := by
  have hCount : Nat.card {p : PointedMatching smp // p.2 ∈ classC p.1 dir} =
      Nat.card {p : PointedMatching smp // p.IsSimpleBoth} :=
    Nat.card_congr (pointedSimpleBothEquivC smp dir).symm
  rw [expect_eventIndicator, expect_eventIndicator]
  exact congrArg (fun k : ℕ => (k : ℝ) / Fintype.card (PointedMatching smp)) hCount

/-- 各下方閉集合での人数の一致から、クラス I と C の頻度は等しい。 -/
private theorem expect_classI_eq_expect_classC (smp : SMP n) (dir : OutwardDirection) :
    (𝔼 p : PointedMatching smp, eventIndicator {p | p.2 ∈ classI p.1 dir} p) =
      𝔼 p : PointedMatching smp, eventIndicator {p | p.2 ∈ classC p.1 dir} p := by
  have hCount : Nat.card {p : PointedMatching smp // p.2 ∈ classI p.1 dir} =
      Nat.card {p : PointedMatching smp // p.2 ∈ classC p.1 dir} := by
    calc
      _ = Nat.card (Σ D : LowerSet (Rotation smp), classI D dir) :=
        Nat.card_congr (pointedClassEquivSigma fun D => classI D dir)
      _ = Nat.card (Σ D : LowerSet (Rotation smp), classC D dir) := by
        simp only [Nat.card_sigma, Nat.card_coe_set_eq, classI_ncard_eq_classC]
      _ = _ := Nat.card_congr (pointedClassEquivSigma fun D => classC D dir).symm
  rw [expect_eventIndicator, expect_eventIndicator]
  exact congrArg (fun k : ℕ => (k : ℝ) / Fintype.card (PointedMatching smp)) hCount

-- 原稿: lem:additional-credits-average（image の頻度）
/-- 各方向の image の頻度は、後退方向のクラス C の頻度に等しい。 -/
theorem expect_mem_classI_eq_backwardCProbability
    (smp : SMP n) (dir : OutwardDirection) :
    letI := Classical.propDecidable
    (𝔼 p : PointedMatching smp,
      (if p.2 ∈ classI p.1 dir then (1 : ℝ) else 0)) =
        backwardCProbability smp :=
  (expect_classI_eq_expect_classC smp dir).trans
    ((expect_classC_eq_expect_simpleBoth smp dir).trans
      (expect_classC_eq_expect_simpleBoth smp .backward).symm)

-- 原稿: lem:es-bound
/-- Simple な方向の平均個数は二つの頻度上界を満たし、4/3 以下である。 -/
theorem expectedSimpleDirections_bounds (smp : SMP n) :
    expectedSimpleDirections smp ≤ 1 + backwardCProbability smp ∧
      expectedSimpleDirections smp ≤ 2 * (1 - backwardCProbability smp) ∧
      expectedSimpleDirections smp ≤ (4 : ℝ) / 3 := by
  classical
  let simple (dir : OutwardDirection) (p : PointedMatching smp) : ℝ :=
    eventIndicator {p | IsSimple p.1 dir p.2} p
  let both (p : PointedMatching smp) : ℝ := eventIndicator {p | p.IsSimpleBoth} p
  let inI (dir : OutwardDirection) (p : PointedMatching smp) : ℝ :=
    eventIndicator {p | p.2 ∈ classI p.1 dir} p
  have hBoth : (𝔼 p, both p) = backwardCProbability smp :=
    (expect_classC_eq_expect_simpleBoth smp .backward).symm
  have hInI (dir : OutwardDirection) : (𝔼 p, inI dir p) = backwardCProbability smp :=
    (expect_classI_eq_expect_classC smp dir).trans
      ((expect_classC_eq_expect_simpleBoth smp dir).trans hBoth)
  have hOne := expect_one_le_one (PointedMatching smp)
  have hFirst : expectedSimpleDirections smp ≤ 1 + backwardCProbability smp := by
    have hComparison : expectedSimpleDirections smp ≤ 𝔼 p, ((1 : ℝ) + both p) := by
      change (𝔼 p, (simple .forward p + simple .backward p)) ≤ 𝔼 p, ((1 : ℝ) + both p)
      apply expect_le_of_pointwise
      intro p
      by_cases hForward : IsSimple p.1 .forward p.2 <;>
        by_cases hBackward : IsSimple p.1 .backward p.2 <;>
        norm_num [simple, both, eventIndicator, PointedMatching.IsSimpleBoth, hForward, hBackward]
    rw [Finset.expect_add_distrib, hBoth] at hComparison
    exact hComparison.trans (add_le_add_right hOne _)
  have hDirection (dir : OutwardDirection) :
      (𝔼 p, simple dir p) ≤ 1 - backwardCProbability smp := by
    have hComparison : (𝔼 p, (simple dir p + inI dir p)) ≤ 𝔼 _ : PointedMatching smp, (1 : ℝ) := by
      apply expect_le_of_pointwise
      intro p
      by_cases hI : p.2 ∈ classI p.1 dir
      · have hSimple : ¬ IsSimple p.1 dir p.2 :=
          Set.disjoint_left.mp (disjoint_classI_simple p.1 dir) hI
        simp [simple, inI, eventIndicator, hI, hSimple]
      · by_cases hSimple : IsSimple p.1 dir p.2 <;>
          norm_num [simple, inI, eventIndicator, hI, hSimple]
    rw [Finset.expect_add_distrib, hInI dir] at hComparison
    exact le_sub_iff_add_le.mpr (hComparison.trans hOne)
  have hSecond : expectedSimpleDirections smp ≤ 2 * (1 - backwardCProbability smp) := by
    change (𝔼 p, (simple .forward p + simple .backward p)) ≤ _
    rw [Finset.expect_add_distrib]
    linarith [hDirection .forward, hDirection .backward]
  exact ⟨hFirst, hSecond, by linarith⟩

end StableMatchingBounds
