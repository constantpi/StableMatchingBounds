import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic
import StableMatchingBounds.Reveal.Entropy

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory
open scoped BigOperators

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

/-- 固定した下方閉集合と男性について、候補数の対数は優先度に関して可積分である。 -/
private theorem integrable_log_candidateCount {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (m : smp.Man) :
    Integrable (fun U : RevealPriority smp => Real.log (candidateCount D U m : ℝ))
      (revealPriorityMeasure smp) := by
  classical
  let earlier (U : RevealPriority smp) : Finset smp.Man :=
    Finset.univ.filter fun v => U.RevealedBefore v m
  let score (s : Finset smp.Man) : ℝ :=
    Real.log (({t | ∃ E : LowerSet (Rotation smp), boundaryVector E m = t ∧
      ∀ v ∈ s, boundaryVector E v = boundaryVector D v} : Set ℕ).ncard : ℝ)

  have hFactor (U : RevealPriority smp) : Real.log (candidateCount D U m : ℝ) = score (earlier U) := by
    have hCandidates : candidateBoundaries D U m =
        {t | ∃ E : LowerSet (Rotation smp), boundaryVector E m = t ∧
          ∀ v ∈ earlier U, boundaryVector E v = boundaryVector D v} := by
      ext t
      simp [candidateBoundaries, earlier]
    simp only [candidateCount, score, hCandidates]

  have hMeasurable (s : Finset smp.Man) : MeasurableSet {U | earlier U = s} := by
    have hSet : {U | earlier U = s} =
        ⋂ v : smp.Man, {U : RevealPriority smp | U.RevealedBefore v m ↔ v ∈ s} := by
      ext U
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      rw [Finset.ext_iff]
      simp [earlier]
    rw [hSet]
    apply MeasurableSet.iInter
    intro v
    have hLt : MeasurableSet {U : RevealPriority smp | U.RevealedBefore v m} :=
      measurableSet_lt (measurable_pi_apply v) (measurable_pi_apply m)
    by_cases hv : v ∈ s
    · simpa [hv] using hLt
    · simp only [hv, iff_false]
      exact hLt.compl

  -- 公開済みの男性集合ごとに定数となるので、可測集合の指示関数の有限和で表せる。
  have hExpand : (fun U : RevealPriority smp => Real.log (candidateCount D U m : ℝ)) =
      fun U => ∑ s : Finset smp.Man, {V | earlier V = s}.indicator (fun _ => score s) U := by
    funext U
    rw [hFactor]
    symm
    rw [Finset.sum_eq_single (earlier U)]
    · exact Set.indicator_of_mem (show U ∈ {V | earlier V = earlier U} from rfl) _
    · intro s _ hs
      apply Set.indicator_of_notMem
      exact fun h => hs (Eq.symm h)
    · simp
  rw [hExpand]
  exact integrable_finset_sum Finset.univ fun s _ => (integrable_const (score s)).indicator (hMeasurable s)

/-- 下方閉集合で平均した候補数の対数も優先度に関して可積分である。 -/
private theorem integrable_average_log_candidateCount {n : ℕ} {smp : SMP n} (m : smp.Man) :
    Integrable (fun U : RevealPriority smp =>
      averageOverDownsets (fun D => Real.log (candidateCount D U m : ℝ)))
      (revealPriorityMeasure smp) := by
  unfold averageOverDownsets
  exact (integrable_finset_sum Finset.univ (fun D _ => integrable_log_candidateCount D m)).div_const _

/-- 原稿第3.1節の候補数によるエントロピー上界。 -/
theorem log_card_stableMatching_le_sum_expected_log_candidateCount
    {n : ℕ} (smp : SMP n) :
    Real.log (Fintype.card smp.StableMatching : ℝ) ≤
      ∑ m : smp.Man, (revealPriorityMeasure smp)[fun U : RevealPriority smp =>
        𝔼 D, Real.log (candidateCount D U m : ℝ)] := by
  let contribution (m : smp.Man) (U : RevealPriority smp) : ℝ :=
    averageOverDownsets (fun D => Real.log (candidateCount D U m : ℝ))
  have hIntegrable (m : smp.Man) : Integrable (contribution m) (revealPriorityMeasure smp) :=
    integrable_average_log_candidateCount m
  have hBound : ∀ᵐ U : RevealPriority smp ∂(revealPriorityMeasure smp),
      Real.log (Fintype.card smp.StableMatching : ℝ) ≤ ∑ m : smp.Man, contribution m U := by
    filter_upwards [ae_injective_revealPriority smp] with U hU
    exact log_card_stableMatching_le_sum_average_log_candidateCount U hU
  calc
    Real.log (Fintype.card smp.StableMatching : ℝ) =
        ∫ _ : RevealPriority smp, Real.log (Fintype.card smp.StableMatching : ℝ)
          ∂(revealPriorityMeasure smp) := by simp [Measure.real_def]
    _ ≤ ∫ U : RevealPriority smp, (∑ m : smp.Man, contribution m U)
          ∂(revealPriorityMeasure smp) :=
      integral_mono_ae (integrable_const _)
        (integrable_finset_sum Finset.univ fun m _ => hIntegrable m) hBound
    _ = ∑ m : smp.Man, ∫ U : RevealPriority smp, contribution m U
          ∂(revealPriorityMeasure smp) :=
      integral_finset_sum Finset.univ fun m _ => hIntegrable m
    _ = ∑ m : smp.Man, (revealPriorityMeasure smp)[fun U : RevealPriority smp =>
          𝔼 D, Real.log (candidateCount D U m : ℝ)] := by
      simp only [contribution, averageOverDownsets, Fintype.expect_eq_sum_div_card]

end StableMatchingBounds
