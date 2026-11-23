import StableMatchingBounds.Reveal.Entropy
import StableMatchingBounds.Reveal.PriorityMeasure

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace StableMatchingBounds

/-- 固定した下方閉集合と男性について、候補数の対数は優先度に関して可積分である。 -/
theorem integrable_log_candidateCount {n : ℕ} {smp : SMP n}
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

-- 原稿: Entropy bound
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
