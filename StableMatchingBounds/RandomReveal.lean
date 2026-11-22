import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic
import StableMatchingBounds.RevealEntropy

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

namespace StableMatchingBounds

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

/-- 任意の男性の優先度は単位区間上の一様分布に従う。 -/
theorem measurePreserving_revealPriority_eval {n : ℕ} (smp : SMP n) (m : smp.Man) :
    MeasurePreserving (fun U : RevealPriority smp => U m)
      (revealPriorityMeasure smp) ((volume : Measure ℝ).restrict (Set.Icc 0 1)) := by
  letI := unitInterval_isProbabilityMeasure
  exact measurePreserving_eval (fun _ : smp.Man => (volume : Measure ℝ).restrict (Set.Icc 0 1)) m

/-- 男性ごとの優先度は互いに独立である。 -/
theorem iIndepFun_revealPriority {n : ℕ} (smp : SMP n) :
    iIndepFun (fun (m : smp.Man) (U : RevealPriority smp) => U m)
      (revealPriorityMeasure smp) := by
  letI := unitInterval_isProbabilityMeasure
  exact iIndepFun_pi (μ := fun _ : smp.Man => (volume : Measure ℝ).restrict (Set.Icc 0 1))
    (X := fun _ => id) (fun _ => aemeasurable_id)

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
