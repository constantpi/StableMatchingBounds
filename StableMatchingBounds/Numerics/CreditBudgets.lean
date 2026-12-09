import StableMatchingBounds.LocalCharging.Credit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Filter Topology
open scoped BigOperators

namespace StableMatchingBounds

-- 原稿: app:credit-budgets（α_i の定義）
/-- 隣り合う深さの基準節約量の差。 -/
noncomputable def savingAlpha (i : ℕ) : ℝ :=
  savingDelta i - savingDelta (i + 1)

/-- 対数の下界から、節約量の差を有理式で下から抑える。 -/
private theorem savingAlpha_lower (d : ℕ) (hd : 0 < d) :
    4 / ((2 * (d : ℝ) + 1) * (d + 1 : ℝ) * (d + 2 : ℝ) * (d + 3 : ℝ)) ≤
      savingAlpha d := by
  let j : ℝ := d
  have hj : 0 < j := Nat.cast_pos.mpr hd
  rw [savingAlpha, savingDelta_sub_succ d hd]
  change 4 / ((2 * j + 1) * (j + 1) * (j + 2) * (j + 3)) ≤
    2 * Real.log ((j + 1) / j) / ((j + 1) * (j + 2) * (j + 3))
  have hRatio : (j + 1) / j = 1 + 1 / j := by
    rw [add_div, div_self hj.ne']
  have hLog := Real.le_log_one_add_of_nonneg (show 0 ≤ 1 / j by positivity)
  have hFraction : 2 * (1 / j) / (1 / j + 2) = 2 / (2 * j + 1) := by
    field_simp
    ring
  rw [hFraction, ← hRatio] at hLog
  calc
    _ = 2 * (2 / (2 * j + 1)) / ((j + 1) * (j + 2) * (j + 3)) := by
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLog (by norm_num)) (by positivity)

-- 原稿: lem:alpha-lower-bound
/-- 深さ1・2・3での節約量の差を、それぞれ原稿の有理数で下から抑える。 -/
theorem savingAlpha_lower_bounds :
    (1 / 18 : ℝ) ≤ savingAlpha 1 ∧
      (1 / 75 : ℝ) ≤ savingAlpha 2 ∧
      (1 / 210 : ℝ) ≤ savingAlpha 3 := by
  refine ⟨?_, ?_, ?_⟩
  · convert savingAlpha_lower 1 (by decide) using 1
    norm_num
  · convert savingAlpha_lower 2 (by decide) using 1
    norm_num
  · convert savingAlpha_lower 3 (by decide) using 1
    norm_num

/-- log (1 + x) の三次近似は、非負の x で上界となる。 -/
private theorem log_one_add_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let f (y : ℝ) := y - y ^ 2 / 2 + y ^ 3 / 3 - Real.log (1 + y)
  have hDeriv (y : ℝ) (hy : 0 ≤ y) : HasDerivAt f (y ^ 3 / (1 + y)) y := by
    have hLog := ((hasDerivAt_id y).const_add 1).log (show 1 + y ≠ 0 by positivity)
    have hPoly := ((hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 3 y).div_const 3)
    convert hPoly.sub hLog using 1 <;> try rfl
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp <;> ring
  have hMono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro y hy
      exact (hDeriv y hy).continuousAt.continuousWithinAt
    · intro y hy
      exact (hDeriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : 0 ≤ y := interior_subset hy
      rw [(hDeriv y hy').deriv]
      positivity
  have hZero : f 0 = 0 := by simp [f]
  have hLe := hMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  rw [hZero] at hLe
  exact sub_nonneg.mp hLe

/-- 差分が非負で、境界項が零に収束する場合の望遠和。 -/
private theorem hasSum_telescoping {f : ℕ → ℝ} (hLimit : Tendsto f atTop (𝓝 0))
    (hNonneg : ∀ i, 0 ≤ f i - f (i + 1)) :
    HasSum (fun i => f i - f (i + 1)) (f 0) := by
  have hPartial (N : ℕ) : (∑ i ∈ Finset.range N, (f i - f (i + 1))) = f 0 - f N := by
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  apply (hasSum_iff_tendsto_nat_of_nonneg hNonneg _).mpr
  simp_rw [hPartial]
  simpa only [sub_zero] using (tendsto_const_nhds.sub hLimit :
    Tendsto (fun N => f 0 - f N) atTop (𝓝 (f 0 - 0)))

/-- 望遠和の境界項に現れる逆数の極限。 -/
private theorem tendsto_inv_natCast_add (c : ℝ) :
    Tendsto (fun i : ℕ => ((i : ℝ) + c)⁻¹) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop).inv_tendsto_atTop

/-- 深さ4からの三次上界の第一項を足した値。 -/
private theorem hasSum_deltaFour_leading :
    HasSum (fun i : ℕ =>
      let j : ℝ := 4 + (i : ℝ)
      2 / (j * (j + 1) * (j + 2) * (j + 3))) (1 / 180 : ℝ) := by
  let remainder (i : ℕ) :=
    let j : ℝ := 4 + (i : ℝ)
    (2 / 3 : ℝ) * j⁻¹ * (j + 1)⁻¹ * (j + 2)⁻¹
  have hLimit : Tendsto remainder atTop (𝓝 0) := by
    have h := (((tendsto_inv_natCast_add 4).const_mul (2 / 3 : ℝ)).mul
      (tendsto_inv_natCast_add 5)).mul (tendsto_inv_natCast_add 6)
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards with i
    simp only [remainder]
    ring_nf
  have hDiff (i : ℕ) : remainder i - remainder (i + 1) =
      let j : ℝ := 4 + (i : ℝ)
      2 / (j * (j + 1) * (j + 2) * (j + 3)) := by
    simp only [remainder, Nat.cast_add, Nat.cast_one]
    field_simp
    ring_nf
  have hSum := hasSum_telescoping hLimit (fun i => by rw [hDiff]; positivity)
  simp_rw [hDiff] at hSum
  convert hSum using 1
  norm_num [remainder]

/-- 深さ5以降の補正項の下界を足した値。 -/
private theorem hasSum_deltaFour_correction_tail :
    HasSum (fun i : ℕ =>
      let j : ℝ := 5 + (i : ℝ)
      1 / (j * (j + 1) * (j + 2) * (j + 3) * (j + 4))) (1 / 6720 : ℝ) := by
  let remainder (i : ℕ) :=
    let j : ℝ := 5 + (i : ℝ)
    (1 / 4 : ℝ) * j⁻¹ * (j + 1)⁻¹ * (j + 2)⁻¹ * (j + 3)⁻¹
  have hLimit : Tendsto remainder atTop (𝓝 0) := by
    have h := ((((tendsto_inv_natCast_add 5).const_mul (1 / 4 : ℝ)).mul
      (tendsto_inv_natCast_add 6)).mul (tendsto_inv_natCast_add 7)).mul
        (tendsto_inv_natCast_add 8)
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards with i
    simp only [remainder]
    ring_nf
  have hDiff (i : ℕ) : remainder i - remainder (i + 1) =
      let j : ℝ := 5 + (i : ℝ)
      1 / (j * (j + 1) * (j + 2) * (j + 3) * (j + 4)) := by
    simp only [remainder, Nat.cast_add, Nat.cast_one]
    field_simp
    ring_nf
  have hSum := hasSum_telescoping hLimit (fun i => by rw [hDiff]; positivity)
  simp_rw [hDiff] at hSum
  convert hSum using 1
  norm_num [remainder]

-- 原稿: lem:delta4-upper-bound
/-- 三次の対数上界と二つの望遠和から、深さ4の節約量を上から抑える。 -/
theorem savingDelta_four_lt_one_div_192 :
    savingDelta 4 < (1 / 192 : ℝ) := by
  let leading (i : ℕ) :=
    let j : ℝ := 4 + (i : ℝ)
    2 / (j * (j + 1) * (j + 2) * (j + 3))
  let correction : ℕ → ℝ
    | 0 => 1 / 3360
    | i + 1 =>
        let j : ℝ := 5 + (i : ℝ)
        1 / (j * (j + 1) * (j + 2) * (j + 3) * (j + 4))
  let term (i : ℕ) :=
    let j : ℝ := 4 + (i : ℝ)
    2 * Real.log ((j + 1) / j) / ((j + 1) * (j + 2) * (j + 3))
  have hLeading : HasSum leading (1 / 180 : ℝ) := hasSum_deltaFour_leading
  have hTail : HasSum (fun i => correction (i + 1)) (1 / 6720 : ℝ) :=
    hasSum_deltaFour_correction_tail
  have hCorrection : Summable correction := (summable_nat_add_iff 1).mp hTail.summable
  have hCorrectionSum : (∑' i, correction i) = (1 / 3360 + 1 / 6720 : ℝ) := by
    rw [hCorrection.tsum_eq_zero_add, hTail.tsum_eq]
  have hCorrectionLe (i : ℕ) :
      correction i ≤
        let j : ℝ := 4 + (i : ℝ)
        1 / (j ^ 2 * (j + 1) * (j + 2) * (j + 3)) := by
    cases i with
    | zero => norm_num [correction]
    | succ i =>
        let j : ℝ := 5 + (i : ℝ)
        have hj : 0 < j := by dsimp [j]; positivity
        have hIndex : 4 + (i.succ : ℝ) = j := by
          simp only [j, Nat.cast_succ]
          ring
        dsimp only
        rw [hIndex]
        change 1 / (j * (j + 1) * (j + 2) * (j + 3) * (j + 4)) ≤
          1 / (j ^ 2 * (j + 1) * (j + 2) * (j + 3))
        apply one_div_le_one_div_of_le (by positivity)
        have hFactor : j * j ≤ j * (j + 4) :=
          mul_le_mul_of_nonneg_left (by linarith) hj.le
        calc
          _ = (j * j) * ((j + 1) * (j + 2) * (j + 3)) := by ring
          _ ≤ (j * (j + 4)) * ((j + 1) * (j + 2) * (j + 3)) :=
            mul_le_mul_of_nonneg_right hFactor (by positivity)
          _ = _ := by ring
  have hTerm (i : ℕ) : term i ≤ leading i - (5 / 6 : ℝ) * correction i := by
    let j : ℝ := 4 + (i : ℝ)
    have hj : 0 < j := by dsimp [j]; positivity
    have hFour : 4 ≤ j := le_add_of_nonneg_right (Nat.cast_nonneg i)
    have hInv : 1 / j ≤ (1 / 4 : ℝ) := one_div_le_one_div_of_le (by norm_num) hFour
    have hLog : Real.log (1 + 1 / j) ≤ 1 / j - (5 / 12 : ℝ) * (1 / j) ^ 2 := by
      apply (log_one_add_le_cubic (by positivity)).trans
      have hCube := mul_le_mul_of_nonneg_right hInv (sq_nonneg (1 / j))
      nlinarith only [hCube]
    have hRatio : (j + 1) / j = 1 + 1 / j := by rw [add_div, div_self hj.ne']
    change 2 * Real.log ((j + 1) / j) / ((j + 1) * (j + 2) * (j + 3)) ≤
      2 / (j * (j + 1) * (j + 2) * (j + 3)) - (5 / 6 : ℝ) * correction i
    rw [hRatio]
    calc
      _ ≤ 2 * (1 / j - (5 / 12 : ℝ) * (1 / j) ^ 2) / ((j + 1) * (j + 2) * (j + 3)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLog (by norm_num)) (by positivity)
      _ = 2 / (j * (j + 1) * (j + 2) * (j + 3)) -
          (5 / 6 : ℝ) * (1 / (j ^ 2 * (j + 1) * (j + 2) * (j + 3))) := by
        field_simp
        ring_nf
      _ ≤ _ := sub_le_sub_left
        (mul_le_mul_of_nonneg_left (hCorrectionLe i) (by norm_num)) _
  have hSummable : Summable term := summable_savingDelta_terms 4 (by decide)
  have hBound := hSummable.tsum_le_tsum hTerm
    (hLeading.summable.sub (hCorrection.mul_left (5 / 6 : ℝ)))
  rw [hLeading.summable.tsum_sub (hCorrection.mul_left (5 / 6 : ℝ)),
    hLeading.tsum_eq, tsum_mul_left, hCorrectionSum] at hBound
  change (∑' i, term i) < (1 / 192 : ℝ)
  exact hBound.trans_lt (by norm_num)

-- 原稿: lem:delta-inequalities
/-- 自己充足と strong の予算、および最終平均に使う係数の符号を確認する。 -/
theorem creditBudget_inequalities :
    4 * creditUnit < (1 / 2 : ℝ) * savingDelta 2 + savingDelta 3 ∧
      4 * creditUnit < (11 / 7 : ℝ) * savingDelta 3 + savingDelta 4 ∧
      10 * creditUnit < (2 / 5 : ℝ) * savingDelta 1 + savingDelta 2 ∧
      0 < savingDelta 1 - savingDelta 2 - 9 * creditUnit := by
  obtain ⟨h₁, h₂, h₃⟩ := savingAlpha_lower_bounds
  unfold savingAlpha at h₁ h₂ h₃
  norm_num at h₁ h₂ h₃
  unfold creditUnit
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h₁, h₂, h₃, savingDelta_four_lt_one_div_192]

end StableMatchingBounds
