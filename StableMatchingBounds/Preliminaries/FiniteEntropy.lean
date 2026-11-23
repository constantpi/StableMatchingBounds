import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Set.Card
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Basic

open scoped ENNReal

namespace StableMatchingBounds

-- 原稿: §2.5
/-- 有限な台を持つ確率質量関数の Shannon エントロピー。 -/
noncomputable def finiteEntropy {α : Type*} (p : PMF α)
    (hFinite : p.support.Finite) : ℝ :=
  ∑ a ∈ hFinite.toFinset, Real.negMulLog (p a).toReal

-- 原稿: §2.5（台の濃度による上界）
/-- エントロピーは台の濃度の自然対数以下である。 -/
theorem finiteEntropy_le_log_ncard_support {α : Type*} (p : PMF α)
    (hFinite : p.support.Finite) :
    finiteEntropy p hFinite ≤ Real.log (p.support.ncard : ℝ) := by
  classical
  let s := hFinite.toFinset
  let w (a : α) : ℝ := (p a).toReal
  have hPositive (a : α) (ha : a ∈ s) : 0 < w a :=
    ENNReal.toReal_pos ((p.mem_support_iff a).mp (hFinite.mem_toFinset.mp ha))
      (p.apply_ne_top a)
  have hSum : ∑ a ∈ s, w a = 1 := by
    have hMass : ∑ a ∈ s, p a = 1 := by
      calc
        ∑ a ∈ s, p a = ∑' a, p a := by
          symm
          apply tsum_eq_sum
          intro a ha
          exact (p.apply_eq_zero_iff a).mpr (fun h => ha (hFinite.mem_toFinset.mpr h))
        _ = 1 := p.tsum_coe
    change ∑ a ∈ s, (p a).toReal = 1
    rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), hMass, ENNReal.toReal_one]
  have hJensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := s) (w := w) (p := fun a => (w a)⁻¹)
    (fun a ha => (hPositive a ha).le) hSum (fun a ha => inv_pos.mpr (hPositive a ha))
  have hCard : ∑ a ∈ s, w a • (w a)⁻¹ = (p.support.ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ hFinite]
    calc
      ∑ a ∈ s, w a • (w a)⁻¹ = ∑ _a ∈ s, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [smul_eq_mul, mul_inv_cancel₀ (hPositive a ha).ne']
      _ = (hFinite.toFinset.card : ℝ) := by simp [s]
  calc
    finiteEntropy p hFinite = ∑ a ∈ s, w a • Real.log (w a)⁻¹ := by
      change (∑ a ∈ s, Real.negMulLog (w a)) = _
      apply Finset.sum_congr rfl
      intro a _
      simp [Real.negMulLog, Real.log_inv, smul_eq_mul]
    _ ≤ Real.log (∑ a ∈ s, w a • (w a)⁻¹) := hJensen
    _ = Real.log (p.support.ncard : ℝ) := congrArg Real.log hCard

/-- 一様な入力から観測値 `b` が生じる確率は、その逆像の割合である。 -/
theorem uniformOfFintype_map_apply_eq_ncard_div {α β : Type*}
    [Fintype α] [Nonempty α] (f : α → β) (b : β) :
    ((PMF.uniformOfFintype α).map f) b =
      (({a : α | f a = b} : Set α).ncard : ℝ≥0∞) /
        (Fintype.card α : ℝ≥0∞) := by
  classical
  have hCard : (Finset.univ.filter (fun a => b = f a)).card =
      ({a : α | f a = b} : Set α).ncard := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext a
    simp [eq_comm]
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hCard, div_eq_mul_inv]

/-- 一様な入力から得た観測値のエントロピーを、観測値ごとの逆像の濃度で表す。 -/
theorem finiteEntropy_uniformOfFintype_map {α β : Type*}
    [Fintype α] [Nonempty α] (f : α → β)
    (hFinite : ((PMF.uniformOfFintype α).map f).support.Finite) :
    finiteEntropy ((PMF.uniformOfFintype α).map f) hFinite =
      Real.log (Fintype.card α : ℝ) -
        (∑ a, Real.log (({a' : α | f a' = f a} : Set α).ncard : ℝ)) /
          (Fintype.card α : ℝ) := by
  classical
  let s := hFinite.toFinset
  let mass (b : β) : ℝ := (((PMF.uniformOfFintype α).map f) b).toReal
  let fiberCard (b : β) : ℕ := ({a : α | f a = b} : Set α).ncard
  have hMass (b : β) : mass b = (fiberCard b : ℝ) / (Fintype.card α : ℝ) := by
    simp only [mass, fiberCard, uniformOfFintype_map_apply_eq_ncard_div,
      ENNReal.toReal_div, ENNReal.toReal_natCast]
  have hMapsTo (a : α) (_ : a ∈ Finset.univ) : f a ∈ s := by
    apply hFinite.mem_toFinset.mpr
    simp only [PMF.support_map, PMF.support_uniformOfFintype, Set.top_eq_univ]
    exact ⟨a, Set.mem_univ _, rfl⟩
  have hCard (b : β) : (Finset.univ.filter (fun a => f a = b)).card = fiberCard b := by
    unfold fiberCard
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext a
    simp
  -- 観測値ごとの和を、その観測値を与える入力でまとめ直す。
  have hGrouping :
      (∑ a, -Real.log (mass (f a))) = ∑ b ∈ s, (fiberCard b : ℝ) * -Real.log (mass b) := by
    calc
      _ = ∑ b ∈ s, ∑ a ∈ Finset.univ with f a = b, -Real.log (mass b) :=
        (Finset.sum_fiberwise_of_maps_to' hMapsTo (fun b => -Real.log (mass b))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_const, nsmul_eq_mul, hCard b]
  have hEntropy :
      finiteEntropy ((PMF.uniformOfFintype α).map f) hFinite =
        (∑ a, -Real.log (mass (f a))) / (Fintype.card α : ℝ) := by
    change (∑ b ∈ s, Real.negMulLog (mass b)) = _
    rw [hGrouping, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    rw [← div_mul_eq_mul_div₀, ← hMass b]
    simp [Real.negMulLog]
  have hCardPos : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hLog (a : α) :
      -Real.log (mass (f a)) = Real.log (Fintype.card α : ℝ) - Real.log (fiberCard (f a) : ℝ) := by
    have hNonempty : ({a' : α | f a' = f a} : Set α).Nonempty := ⟨a, rfl⟩
    have hFiberPos : 0 < (fiberCard (f a) : ℝ) := Nat.cast_pos.mpr hNonempty.ncard_pos
    rw [hMass, Real.log_div hFiberPos.ne' hCardPos.ne', neg_sub]
  rw [hEntropy]
  simp_rw [hLog]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    sub_div, mul_div_cancel_left₀ _ hCardPos.ne']

/-- 一様分布を部分集合に条件づけると、その部分集合上の一様分布になる。 -/
private theorem uniform_filter_eq_subtype_map {α : Type*} [Fintype α] [Nonempty α]
    (s : Set α) [Fintype s] [Nonempty s]
    (h : ∃ a ∈ s, a ∈ (PMF.uniformOfFintype α).support) :
    (PMF.uniformOfFintype α).filter s h = (PMF.uniformOfFintype s).map Subtype.val := by
  classical
  have hTotal : (∑' a, s.indicator (PMF.uniformOfFintype α) a) =
      (Fintype.card s : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [← tsum_subtype, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply PMF.ext
  intro a
  rw [PMF.filter_apply, hTotal, uniformOfFintype_map_apply_eq_ncard_div]
  by_cases ha : a ∈ s
  · have hFiber : ({x : s | x.1 = a} : Set s) = {⟨a, ha⟩} := by
      ext x
      change x.1 = a ↔ x = (⟨a, ha⟩ : s)
      exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
    rw [Set.indicator_of_mem ha, PMF.uniformOfFintype_apply, hFiber, Set.ncard_singleton,
      Nat.cast_one, ← div_eq_mul_inv]
    have hNonzero : (Fintype.card α : ℝ≥0∞)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hFinite : (Fintype.card α : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (by exact_mod_cast Fintype.card_ne_zero)
    simpa only [one_mul] using
      ENNReal.mul_div_mul_right 1 (Fintype.card s : ℝ≥0∞) hNonzero hFinite
  · have hFiber : ({x : s | x.1 = a} : Set s) = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      exact ha (hx ▸ x.2)
    rw [Set.indicator_of_notMem ha, zero_mul, hFiber, Set.ncard_empty, Nat.cast_zero]
    simp

/-- エントロピーは分布だけで決まり、台の有限性の証明に依存しない。 -/
private theorem finiteEntropy_congr {α : Type*} {p q : PMF α}
    (h : p = q) (hp : p.support.Finite) (hq : q.support.Finite) :
    finiteEntropy p hp = finiteEntropy q hq := by
  subst q
  rfl

open scoped Classical in
/-- 各逆像での平均を全入力について足すと、元の有限和になる。 -/
private theorem sum_fiber_average {α β : Type*} [Fintype α] (f : α → β) (g : α → ℝ) :
    (∑ a, (∑ x ∈ Finset.univ with f x = f a, g x) /
      ((Finset.univ.filter (fun x => f x = f a)).card : ℝ)) = ∑ a, g a := by
  classical
  let values := (Finset.univ : Finset α).image f
  have hMapsTo (a : α) (ha : a ∈ Finset.univ) : f a ∈ values :=
    Finset.mem_image_of_mem f ha
  calc
    _ = ∑ b ∈ values, ∑ a ∈ Finset.univ with f a = b,
        (∑ x ∈ Finset.univ with f x = b, g x) /
          ((Finset.univ.filter (fun x => f x = b)).card : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to' hMapsTo _).symm
    _ = ∑ b ∈ values, ∑ a ∈ Finset.univ with f a = b, g a := by
      apply Finset.sum_congr rfl
      intro b hb
      have hNonempty : ((Finset.univ : Finset α).filter (fun a => f a = b)).Nonempty := by
        obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hb
        exact ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩⟩
      have hCard := Nat.cast_pos (α := ℝ) |>.mpr (Finset.card_pos.mpr hNonempty)
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ hCard.ne']
    _ = _ := Finset.sum_fiberwise_of_maps_to hMapsTo g

open scoped Classical in
/-- 履歴を固定した観測値のエントロピーを、履歴と新しい観測値の逆像の濃度で表す。 -/
private theorem finiteEntropy_uniform_filter_map {α β γ : Type*}
    [Fintype α] [Nonempty α] (f : α → β) (g : α → γ) (a : α)
    (hFinite : (((PMF.uniformOfFintype α).filter {x | f x = f a}
      ⟨a, rfl, PMF.mem_support_uniformOfFintype a⟩).map g).support.Finite) :
    finiteEntropy (((PMF.uniformOfFintype α).filter {x | f x = f a}
      ⟨a, rfl, PMF.mem_support_uniformOfFintype a⟩).map g) hFinite =
      Real.log (({x : α | f x = f a} : Set α).ncard : ℝ) -
        (∑ x ∈ Finset.univ with f x = f a,
          Real.log (({y : α | f y = f x ∧ g y = g x} : Set α).ncard : ℝ)) /
          ((Finset.univ.filter (fun x => f x = f a)).card : ℝ) := by
  classical
  let s : Set α := {x | f x = f a}
  letI : Fintype s := Fintype.ofFinite s
  letI : Nonempty s := ⟨⟨a, rfl⟩⟩
  let g' (x : s) := g x.1
  have hDistribution :
      ((PMF.uniformOfFintype α).filter s ⟨a, rfl, PMF.mem_support_uniformOfFintype a⟩).map g =
        (PMF.uniformOfFintype s).map g' := by
    rw [uniform_filter_eq_subtype_map, PMF.map_comp]
    rfl
  have hSupport : ((PMF.uniformOfFintype s).map g').support.Finite := hDistribution ▸ hFinite
  have hEntropy := (finiteEntropy_congr hDistribution hFinite hSupport).trans
    (finiteEntropy_uniformOfFintype_map g' hSupport)
  have hCard : Fintype.card s = s.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hFilterCard : ((Finset.univ : Finset α).filter (fun x => f x = f a)).card = s.ncard := by
    change (Finset.univ.filter (fun x => f x = f a)).card =
      ({x : α | f x = f a} : Set α).ncard
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simp
  have hJoint (x : s) :
      ({y : s | g' y = g' x} : Set s).ncard =
        ({y : α | f y = f x.1 ∧ g y = g x.1} : Set α).ncard := by
    let equiv : ({y : s | g' y = g' x} : Set s) ≃
        ({y : α | f y = f x.1 ∧ g y = g x.1} : Set α) :=
      { toFun := fun y => ⟨y.1.1, y.1.2.trans x.2.symm, y.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1.trans x.2⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [Nat.card_coe_set_eq] using Nat.card_congr equiv
  have hSum :
      (∑ x : s, Real.log (({y : s | g' y = g' x} : Set s).ncard : ℝ)) =
        ∑ x ∈ Finset.univ with f x = f a,
          Real.log (({y : α | f y = f x ∧ g y = g x} : Set α).ncard : ℝ) := by
    simp_rw [hJoint]
    exact (Finset.sum_subtype (p := fun x : α => x ∈ s)
      (Finset.univ.filter (fun x => f x = f a)) (by intro x; simp [s])
      (fun x => Real.log (({y : α | f y = f x ∧ g y = g x} : Set α).ncard : ℝ))).symm
  simpa only [hCard, hFilterCard, hSum] using hEntropy

-- 原稿: §2.5（連鎖律の一段）
/-- 連鎖律の一段を、一様な入力の逆像の対数濃度の差として表す。 -/
theorem average_finiteEntropy_uniformOfFintype_filter_map
    {α β γ : Type*} [Fintype α] [Nonempty α] (f : α → β) (g : α → γ)
    (hFinite : ∀ a : α, (((PMF.uniformOfFintype α).filter {x | f x = f a}
      ⟨a, rfl, PMF.mem_support_uniformOfFintype a⟩).map g).support.Finite) :
    (∑ a, finiteEntropy (((PMF.uniformOfFintype α).filter {x | f x = f a}
      ⟨a, rfl, PMF.mem_support_uniformOfFintype a⟩).map g) (hFinite a)) /
        (Fintype.card α : ℝ) =
      (∑ a, Real.log (({x : α | f x = f a} : Set α).ncard : ℝ)) / (Fintype.card α : ℝ) -
        (∑ a, Real.log (({x : α | f x = f a ∧ g x = g a} : Set α).ncard : ℝ)) /
          (Fintype.card α : ℝ) := by
  classical
  simp_rw [finiteEntropy_uniform_filter_map]
  rw [Finset.sum_sub_distrib, sum_fiber_average, sub_div]

end StableMatchingBounds
