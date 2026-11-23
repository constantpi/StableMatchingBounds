import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import StableMatchingBounds.Reveal

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace StableMatchingBounds

-- 原稿: §3.1
/-- 各男性の優先度を独立に `[0, 1]` 上で一様に選ぶ分布。 -/
noncomputable def revealPriorityMeasure {n : ℕ} (smp : SMP n) :
    Measure (RevealPriority smp) :=
  Measure.pi (fun _ : smp.Man => (volume : Measure ℝ).restrict (Set.Icc 0 1))

/-- 単位区間へのルベーグ測度の制限は総質量が 1 である。 -/
private theorem unitInterval_isProbabilityMeasure :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  simp

/-- 独立一様優先度の積測度は確率測度である。 -/
instance isProbabilityMeasure_revealPriorityMeasure {n : ℕ} (smp : SMP n) :
    IsProbabilityMeasure (revealPriorityMeasure smp) := by
  letI := unitInterval_isProbabilityMeasure
  unfold revealPriorityMeasure
  infer_instance

-- 原稿: §3.4（固定した優先度のもとでの分布）
/-- 男性 `m` の優先度を `x` に固定し、他の優先度を独立一様に選ぶ分布。 -/
noncomputable def revealPriorityMeasureWithFixed {n : ℕ} {smp : SMP n}
    (m : smp.Man) (x : ℝ) : Measure (RevealPriority smp) := by
  classical
  exact Measure.pi fun v : smp.Man =>
    if v = m then Measure.dirac x else (volume : Measure ℝ).restrict (Set.Icc 0 1)

/-- 1つの優先度を固定した積測度も確率測度である。 -/
instance isProbabilityMeasure_revealPriorityMeasureWithFixed
    {n : ℕ} {smp : SMP n} (m : smp.Man) (x : ℝ) :
    IsProbabilityMeasure (revealPriorityMeasureWithFixed m x) := by
  classical
  letI (v : smp.Man) :
      IsProbabilityMeasure (if v = m then Measure.dirac x
        else (volume : Measure ℝ).restrict (Set.Icc 0 1)) := by
    split
    · infer_instance
    · exact unitInterval_isProbabilityMeasure
  unfold revealPriorityMeasureWithFixed
  infer_instance

set_option maxHeartbeats 800000 in
/-- 1座標と残りの優先度に積測度を分け、固定した座標ごとに積分する。 -/
private theorem revealPriorityMeasureWithFixed_integrable_and_integral
    {n : ℕ} {smp : SMP n} (m : smp.Man) {f : RevealPriority smp → ℝ}
    (hf : Integrable f (revealPriorityMeasure smp)) :
    let unitInterval := (volume : Measure ℝ).restrict (Set.Icc 0 1)
    Integrable (fun x => (revealPriorityMeasureWithFixed m x)[f]) unitInterval ∧
      (revealPriorityMeasure smp)[f] =
        unitInterval[fun x => (revealPriorityMeasureWithFixed m x)[f]] := by
  classical
  let unitInterval := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  letI : IsProbabilityMeasure unitInterval := unitInterval_isProbabilityMeasure
  letI : Unique {v : smp.Man // v = m} :=
    { default := ⟨m, rfl⟩, uniq := fun v => Subtype.ext v.property }
  letI : Fintype {v : smp.Man // v = m} := Subtype.fintype (fun v => v = m)
  let rest := {v : smp.Man // v ≠ m} → ℝ
  let ν : Measure rest := Measure.pi fun _ : {v : smp.Man // v ≠ m} => unitInterval
  letI : IsProbabilityMeasure ν := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : {v : smp.Man // v ≠ m} => unitInterval))
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : smp.Man => ℝ) (fun v => v = m)
  let head := MeasurableEquiv.funUnique {v : smp.Man // v = m} ℝ
  let e : RevealPriority smp ≃ᵐ ℝ × rest :=
    split.trans (MeasurableEquiv.prodCongr head (MeasurableEquiv.refl rest))
  have hSplit (a : Measure ℝ) [IsProbabilityMeasure a] :
      MeasurePreserving e (Measure.pi fun v : smp.Man => if v = m then a else unitInterval)
        (a.prod ν) := by
    let coord (v : smp.Man) : Measure ℝ := if v = m then a else unitInterval
    letI (v : smp.Man) : IsProbabilityMeasure (coord v) := by
      unfold coord
      split <;> infer_instance
    have hPi : MeasurePreserving split (Measure.pi coord)
        ((Measure.pi fun v : {v : smp.Man // v = m} => coord v.val).prod
          (Measure.pi fun v : {v : smp.Man // v ≠ m} => coord v.val)) :=
      measurePreserving_piEquivPiSubtypeProd coord (fun v => v = m)
    have hFirst :
        (Measure.pi fun v : {v : smp.Man // v = m} => coord v.val) =
          (Measure.pi fun _ : {v : smp.Man // v = m} => a) := by
      congr 1
      funext v
      simp [coord, v.property]
    have hRest : (Measure.pi fun v : {v : smp.Man // v ≠ m} => coord v.val) = ν := by
      unfold ν
      congr 1
      funext v
      simp [coord, v.property]
    have hHead : MeasurePreserving head (Measure.pi fun _ : {v : smp.Man // v = m} => a) a :=
      measurePreserving_piUnique (fun _ : {v : smp.Man // v = m} => a)
    rw [hFirst, hRest] at hPi
    exact (hHead.prod (MeasurePreserving.id ν)).comp hPi
  have hFull : MeasurePreserving e (revealPriorityMeasure smp) (unitInterval.prod ν) := by
    simpa [revealPriorityMeasure, unitInterval] using hSplit unitInterval
  have hFixed (x : ℝ) :
      MeasurePreserving e (revealPriorityMeasureWithFixed m x) ((Measure.dirac x).prod ν) :=
    hSplit (Measure.dirac x)
  let F := f ∘ e.symm
  have hF : Integrable F (unitInterval.prod ν) :=
    ((MeasurePreserving.symm e hFull).integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  have hFiber (x : ℝ) : (revealPriorityMeasureWithFixed m x)[f] = ∫ y, F (x, y) ∂ν := by
    calc
      _ = ∫ z, F z ∂((Measure.dirac x).prod ν) :=
        ((MeasurePreserving.symm e (hFixed x)).integral_comp' f).symm
      _ = _ := by
        rw [Measure.dirac_prod]
        exact (MeasurableEmbedding.id.prodMk_left x).integral_map F
  change Integrable (fun x => (revealPriorityMeasureWithFixed m x)[f]) unitInterval ∧
    (revealPriorityMeasure smp)[f] =
      unitInterval[fun x => (revealPriorityMeasureWithFixed m x)[f]]
  simp_rw [hFiber]
  refine ⟨hF.integral_prod_left, ?_⟩
  calc
    _ = ∫ z, F z ∂(unitInterval.prod ν) :=
      ((MeasurePreserving.symm e hFull).integral_comp' f).symm
    _ = _ := integral_prod F hF

/-- 固定座標ごとの期待値は、その座標の一様分布について可積分である。 -/
theorem integrable_expected_revealPriorityMeasureWithFixed
    {n : ℕ} {smp : SMP n} (m : smp.Man)
    {f : RevealPriority smp → ℝ}
    (hf : Integrable f (revealPriorityMeasure smp)) :
    Integrable (fun x => (revealPriorityMeasureWithFixed m x)[f])
      ((volume : Measure ℝ).restrict (Set.Icc 0 1)) :=
  (revealPriorityMeasureWithFixed_integrable_and_integral m hf).1

-- 原稿: thm:geometric-benchmark（証明中の優先度についての平均化）
/-- 全優先度の期待値は、1座標を固定した期待値の一様平均に等しい。 -/
theorem integral_revealPriorityMeasure_eq_integral_withFixed
    {n : ℕ} {smp : SMP n} (m : smp.Man)
    {f : RevealPriority smp → ℝ}
    (hf : Integrable f (revealPriorityMeasure smp)) :
    (revealPriorityMeasure smp)[f] =
      ((volume : Measure ℝ).restrict (Set.Icc 0 1))[fun x =>
        (revealPriorityMeasureWithFixed m x)[f]] :=
  (revealPriorityMeasureWithFixed_integrable_and_integral m hf).2

-- 原稿: §3.1（各優先度の一様分布）
/-- 任意の男性の優先度は単位区間上の一様分布に従う。 -/
theorem measurePreserving_revealPriority_eval {n : ℕ} (smp : SMP n) (m : smp.Man) :
    MeasurePreserving (fun U : RevealPriority smp => U m)
      (revealPriorityMeasure smp) ((volume : Measure ℝ).restrict (Set.Icc 0 1)) := by
  letI := unitInterval_isProbabilityMeasure
  exact measurePreserving_eval (fun _ : smp.Man => (volume : Measure ℝ).restrict (Set.Icc 0 1)) m

-- 原稿: §3.1（優先度の独立性）
/-- 男性ごとの優先度は互いに独立である。 -/
theorem iIndepFun_revealPriority {n : ℕ} (smp : SMP n) :
    iIndepFun (fun (m : smp.Man) (U : RevealPriority smp) => U m)
      (revealPriorityMeasure smp) := by
  letI := unitInterval_isProbabilityMeasure
  exact iIndepFun_pi (μ := fun _ : smp.Man => (volume : Measure ℝ).restrict (Set.Icc 0 1))
    (X := fun _ => id) (fun _ => aemeasurable_id)

-- 原稿: §3.1（優先度が相異なる確率 1 の事象）
/-- 独立一様な優先度は確率 1 で単射である。 -/
theorem ae_injective_revealPriority {n : ℕ} (smp : SMP n) :
    ∀ᵐ U ∂(revealPriorityMeasure smp), Function.Injective U := by
  let pointMeasure : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  letI : IsProbabilityMeasure pointMeasure := unitInterval_isProbabilityMeasure
  -- 固定した実数との一致は確率 0 であり、積分して対角線の測度も 0 になる。
  have hOffDiagonal : ∀ᵐ z : ℝ × ℝ ∂(pointMeasure.prod pointMeasure), z.1 ≠ z.2 := by
    have hMeasurable : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    apply (Measure.ae_prod_iff_ae_ae hMeasurable).mpr
    refine Filter.Eventually.of_forall fun x => ?_
    rw [ae_iff]
    simp

  change ∀ᵐ U : RevealPriority smp ∂(revealPriorityMeasure smp),
    ∀ i j : smp.Man, U i = U j → i = j
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ => hij
  · have hi : Measurable (fun U : RevealPriority smp => U i) := measurable_pi_apply i
    have hj : Measurable (fun U : RevealPriority smp => U j) := measurable_pi_apply j
    have hPair := (indepFun_iff_map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable).mp
      ((iIndepFun_revealPriority smp).indepFun hij)
    rw [(measurePreserving_revealPriority_eval smp i).map_eq,
      (measurePreserving_revealPriority_eval smp j).map_eq] at hPair
    have hProjection : MeasurePreserving (fun U : RevealPriority smp => (U i, U j))
        (revealPriorityMeasure smp) (pointMeasure.prod pointMeasure) :=
      ⟨hi.prodMk hj, hPair⟩
    exact (hProjection.quasiMeasurePreserving.ae hOffDiagonal).mono fun _ hNe hEq =>
      (hNe hEq).elim

end StableMatchingBounds
