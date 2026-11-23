import Mathlib.MeasureTheory.Integral.Prod
import StableMatchingBounds.Reveal.PriorityMeasure
import StableMatchingBounds.ConeCandidates.UnrevealedDepth

open StableMatching StableMatching.SMP MeasureTheory ProbabilityTheory

namespace StableMatchingBounds

-- 原稿: Independence by separating shared witnesses（証明中）
/-- `S` に属する男性の優先度を `V` から取り、残りを `U` から取る。 -/
def RevealPriority.resampleOn {n : ℕ} {smp : SMP n}
    (U : RevealPriority smp) (S : Finset smp.Man) (V : RevealPriority smp) :
    RevealPriority smp :=
  fun v => if v ∈ S then V v else U v

-- 原稿: lem:geometric-tail-benchmark（比較する対数）
/-- 後退に `U`、前進に `V` を使ったときの `log (1 + L + R)`。 -/
noncomputable def Cone.logOneAddDepths {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U V : RevealPriority smp) (m : smp.Man) : ℝ :=
  Real.log (1 + (Cone.maxUnrevealedDepth D .backward U m : ℝ) +
    (Cone.maxUnrevealedDepth D .forward V m : ℝ))

-- 原稿: Separating a shared witness（証明中の深度の単調性）
/-- `m` より後に公開される男性が増えると、最大未公開深度は小さくならない。 -/
theorem Cone.maxUnrevealedDepth_le_of_revealedBefore
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (U V : RevealPriority smp) (m : smp.Man)
    (h : ∀ v : smp.Man, v ≠ m → U.RevealedBefore m v → V.RevealedBefore m v) :
    Cone.maxUnrevealedDepth D dir U m ≤ Cone.maxUnrevealedDepth D dir V m := by
  let k := Cone.maxUnrevealedDepth D dir U m
  obtain ⟨S, hS, hLater⟩ :=
    (Cone.isUnrevealedAtDepth_iff_le_maxUnrevealedDepth D dir U m k).mpr le_rfl
  exact (Cone.isUnrevealedAtDepth_iff_le_maxUnrevealedDepth D dir V m k).mp
    ⟨S, hS, fun v hv => h v (fun heq => hv.2 (Set.mem_singleton_iff.mpr heq)) (hLater v hv)⟩

/-- `m` の優先度が同じなら、各優先度を上げても最大未公開深度は小さくならない。 -/
private theorem maxUnrevealedDepth_le_of_priority_le
    {n : ℕ} {smp : SMP n} (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (m : smp.Man) {U V : RevealPriority smp} (hm : U m = V m)
    (h : ∀ w, U w ≤ V w) :
    Cone.maxUnrevealedDepth D dir U m ≤ Cone.maxUnrevealedDepth D dir V m := by
  apply Cone.maxUnrevealedDepth_le_of_revealedBefore D dir U V m
  intro w _ hw
  change V m < V w
  rw [← hm]
  exact hw.trans_le (h w)

/-- 最大未公開深度の裾は、優先度の可測な事象をなす。 -/
private theorem measurableSet_maxUnrevealedDepth_ge
    {n : ℕ} {smp : SMP n} (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (m : smp.Man) (k : ℕ) :
    MeasurableSet {U | k ≤ Cone.maxUnrevealedDepth D dir U m} := by
  cases hS : Cone.kthSupport D dir m k with
  | none =>
    have hEmpty : {U | k ≤ Cone.maxUnrevealedDepth D dir U m} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro U hU
      obtain ⟨S, h, _⟩ := (Cone.isUnrevealedAtDepth_iff_le_maxUnrevealedDepth D dir U m k).mpr hU
      rw [hS] at h
      cases h
    rw [hEmpty]
    exact MeasurableSet.empty
  | some S =>
    have hEvent : {U | k ≤ Cone.maxUnrevealedDepth D dir U m} =
        ⋂ v : (S \ {m} : Set smp.Man), {U : RevealPriority smp | U m < U v.val} := by
      ext U
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      rw [← Cone.isUnrevealedAtDepth_iff_le_maxUnrevealedDepth]
      constructor
      · rintro ⟨T, hT, hLater⟩ v
        rw [hS] at hT
        cases hT
        exact hLater v.val v.property
      · intro h
        exact ⟨S, hS, fun v hv => h ⟨v, hv⟩⟩
    rw [hEvent]
    exact MeasurableSet.iInter (fun v =>
      measurableSet_lt (measurable_pi_apply m) (measurable_pi_apply v.val))

/-- 最大未公開深度は優先度の可測関数である。 -/
theorem measurable_maxUnrevealedDepth
    {n : ℕ} {smp : SMP n} (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (m : smp.Man) : Measurable (fun U => Cone.maxUnrevealedDepth D dir U m) := by
  apply measurable_to_countable
  intro U
  let k := Cone.maxUnrevealedDepth D dir U m
  have hFiber :
      (fun V => Cone.maxUnrevealedDepth D dir V m) ⁻¹' ({k} : Set ℕ) =
        {V | k ≤ Cone.maxUnrevealedDepth D dir V m} \
          {V | k + 1 ≤ Cone.maxUnrevealedDepth D dir V m} := by
    ext V
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_diff, Set.mem_setOf_eq]
    omega
  change MeasurableSet ((fun V => Cone.maxUnrevealedDepth D dir V m) ⁻¹' ({k} : Set ℕ))
  rw [hFiber]
  exact (measurableSet_maxUnrevealedDepth_ge D dir m k).diff
    (measurableSet_maxUnrevealedDepth_ge D dir m (k + 1))

/-- 最大未公開深度は指定方向の鎖の長さ以下である。 -/
private theorem maxUnrevealedDepth_le_length
    {n : ℕ} {smp : SMP n} (D : LowerSet (Rotation smp)) (dir : OutwardDirection)
    (U : RevealPriority smp) (m : smp.Man) :
    Cone.maxUnrevealedDepth D dir U m ≤ (OutwardRotation.manChainList D dir m).length := by
  classical
  unfold Cone.maxUnrevealedDepth
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1)

/-- 2つの可測な優先度標本から得られる対数は、有限測度に関して可積分である。 -/
theorem integrable_logOneAddDepths
    {n : ℕ} {smp : SMP n} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (D : LowerSet (Rotation smp)) (m : smp.Man)
    {U V : α → RevealPriority smp} (hU : Measurable U) (hV : Measurable V) :
    Integrable (fun a => Cone.logOneAddDepths D (U a) (V a) m) μ := by
  have hCast : Measurable (fun k : ℕ => (k : ℝ)) := Measurable.of_discrete
  have hL := hCast.comp ((measurable_maxUnrevealedDepth D .backward m).comp hU)
  have hR := hCast.comp ((measurable_maxUnrevealedDepth D .forward m).comp hV)
  have hMeas : Measurable (fun a => Cone.logOneAddDepths D (U a) (V a) m) :=
    Real.measurable_log.comp ((measurable_const.add hL).add hR)
  let B : ℝ :=
    ((OutwardRotation.manChainList D .backward m).length : ℝ) +
      ((OutwardRotation.manChainList D .forward m).length : ℝ)
  apply (integrable_const B).mono' hMeas.aestronglyMeasurable
  filter_upwards with a
  let l := Cone.maxUnrevealedDepth D .backward (U a) m
  let r := Cone.maxUnrevealedDepth D .forward (V a) m
  change ‖Real.log (1 + (l : ℝ) + (r : ℝ))‖ ≤ B
  have hl : (l : ℝ) ≤ ((OutwardRotation.manChainList D .backward m).length : ℝ) := by
    exact_mod_cast maxUnrevealedDepth_le_length D .backward (U a) m
  have hr : (r : ℝ) ≤ ((OutwardRotation.manChainList D .forward m).length : ℝ) := by
    exact_mod_cast maxUnrevealedDepth_le_length D .forward (V a) m
  have hl0 : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
  have hLog := Real.log_le_sub_one_of_pos (show 0 < 1 + (l : ℝ) + (r : ℝ) by linarith)
  dsimp [B]
  linarith

/-- 固定した座標集合での優先度の置き換えは可測である。 -/
private theorem measurable_resampleOn {n : ℕ} {smp : SMP n} (S : Finset smp.Man) :
    Measurable (fun uv : RevealPriority smp × RevealPriority smp => uv.1.resampleOn S uv.2) := by
  apply measurable_pi_iff.mpr
  intro w
  by_cases hw : w ∈ S
  · simpa only [RevealPriority.resampleOn, if_pos hw] using
      (measurable_pi_apply w).comp (measurable_snd (α := RevealPriority smp))
  · simpa only [RevealPriority.resampleOn, if_neg hw] using
      (measurable_pi_apply w).comp (measurable_fst (β := RevealPriority smp))

-- 原稿: Separating a shared witness（証明中の対数不等式）
/-- 後退・前進の深度が同時に増える組より、増減が逆の組の対数和が大きい。 -/
private theorem logDepth_cross_le {l₀ l₁ r₀ r₁ : ℕ}
    (hl : l₀ ≤ l₁) (hr : r₀ ≤ r₁) :
    Real.log (1 + (l₀ : ℝ) + (r₀ : ℝ)) + Real.log (1 + (l₁ : ℝ) + (r₁ : ℝ)) ≤
      Real.log (1 + (l₀ : ℝ) + (r₁ : ℝ)) + Real.log (1 + (l₁ : ℝ) + (r₀ : ℝ)) := by
  rw [← Real.log_mul (by positivity) (by positivity),
    ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  have hl' : (l₀ : ℝ) ≤ (l₁ : ℝ) := by exact_mod_cast hl
  have hr' : (r₀ : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr
  nlinarith [mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hr')]

/-- 固定優先度の分布を構成する各座標は確率測度である。 -/
private theorem isProbabilityMeasure_fixedCoordinate
    {n : ℕ} {smp : SMP n} (m : smp.Man) (x : ℝ) (v : smp.Man) :
    IsProbabilityMeasure (if v = m then Measure.dirac x
      else (volume : Measure ℝ).restrict (Set.Icc 0 1)) := by
  split
  · infer_instance
  · constructor
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    simp

/-- 2つの独立標本の1座標を交換する可測同値は積測度を保存する。 -/
private theorem exists_measurePreserving_swapPriorityAt
    {n : ℕ} {smp : SMP n} (m : smp.Man) (x : ℝ) (v : smp.Man) :
    let μ := revealPriorityMeasureWithFixed m x
    ∃ e : (RevealPriority smp × RevealPriority smp) ≃ᵐ
        (RevealPriority smp × RevealPriority smp),
      MeasurePreserving e (μ.prod μ) (μ.prod μ) ∧
        ∀ uv w, (e uv).1 w = (if w = v then uv.2 w else uv.1 w) ∧
          (e uv).2 w = (if w = v then uv.1 w else uv.2 w) := by
  classical
  let ν (w : smp.Man) : Measure ℝ :=
    if w = m then Measure.dirac x else (volume : Measure ℝ).restrict (Set.Icc 0 1)
  letI (w : smp.Man) : IsProbabilityMeasure (ν w) := isProbabilityMeasure_fixedCoordinate m x w
  let unpair := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ smp.Man
  let exchange (w : smp.Man) : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    if w = v then MeasurableEquiv.prodComm else MeasurableEquiv.refl _
  let swapAt := MeasurableEquiv.piCongrRight exchange
  let e := unpair.symm.trans (swapAt.trans unpair)
  refine ⟨e, ?_, ?_⟩
  · have hPair := measurePreserving_arrowProdEquivProdArrow ℝ ℝ smp.Man ν ν
    have hExchange (w : smp.Man) :
        MeasurePreserving (exchange w) ((ν w).prod (ν w)) ((ν w).prod (ν w)) := by
      by_cases hw : w = v
      · simpa [exchange, hw] using
          (Measure.measurePreserving_swap (μ := ν w) (ν := ν w))
      · simpa [exchange, hw] using MeasurePreserving.id ((ν w).prod (ν w))
    have hSwapAt : MeasurePreserving swapAt
        (Measure.pi fun w => (ν w).prod (ν w))
        (Measure.pi fun w => (ν w).prod (ν w)) :=
      measurePreserving_pi _ _ hExchange
    exact hPair.comp (hSwapAt.comp (MeasurePreserving.symm unpair hPair))
  · intro uv w
    change (exchange w (uv.1 w, uv.2 w)).1 = _ ∧ (exchange w (uv.1 w, uv.2 w)).2 = _
    by_cases hw : w = v
    · simp only [exchange, if_pos hw]
      exact ⟨rfl, rfl⟩
    · simp [exchange, hw]

-- 原稿: Separating a shared witness
/-- 前進側で証人1人の優先度を独立な標本から取り直すと、対数の期待値は下がらない。 -/
theorem expected_logOneAddDepths_le_resampleWitness
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (m : smp.Man) (x : ℝ)
    (S : Finset smp.Man) (v : smp.Man) (hvS : v ∉ S) (hvm : v ≠ m) :
    let μ := revealPriorityMeasureWithFixed m x
    (μ.prod μ)[fun uv : RevealPriority smp × RevealPriority smp =>
      Cone.logOneAddDepths D uv.1 (uv.1.resampleOn S uv.2) m] ≤
    (μ.prod μ)[fun uv : RevealPriority smp × RevealPriority smp =>
      Cone.logOneAddDepths D uv.1 (uv.1.resampleOn (insert v S) uv.2) m] := by
  let μ := revealPriorityMeasureWithFixed m x
  let old (uv : RevealPriority smp × RevealPriority smp) := uv.1.resampleOn S uv.2
  let new (uv : RevealPriority smp × RevealPriority smp) := uv.1.resampleOn (insert v S) uv.2
  let f (uv : RevealPriority smp × RevealPriority smp) := Cone.logOneAddDepths D uv.1 (old uv) m
  let g (uv : RevealPriority smp × RevealPriority smp) := Cone.logOneAddDepths D uv.1 (new uv) m
  change (∫ uv, f uv ∂(μ.prod μ)) ≤ (∫ uv, g uv ∂(μ.prod μ))
  obtain ⟨e, hPreserve, hE⟩ := exists_measurePreserving_swapPriorityAt m x v
  have hInvolutive (uv : RevealPriority smp × RevealPriority smp) : e (e uv) = uv := by
    apply Prod.ext
    · funext w
      rw [(hE (e uv) w).1, (hE uv w).1, (hE uv w).2]
      by_cases hw : w = v <;> simp [hw]
    · funext w
      rw [(hE (e uv) w).2, (hE uv w).1, (hE uv w).2]
      by_cases hw : w = v <;> simp [hw]
  have hOldSwap (uv : RevealPriority smp × RevealPriority smp) (w : smp.Man) :
      old (e uv) w = (if w = v then uv.2 w else old uv w) := by
    by_cases hw : w = v
    · subst w
      simp [old, RevealPriority.resampleOn, hvS, (hE uv v).1]
    · simp [old, RevealPriority.resampleOn, hw, (hE uv w).1, (hE uv w).2]
  have hNew (uv : RevealPriority smp × RevealPriority smp) : new uv = old (e uv) := by
    funext w
    rw [hOldSwap]
    by_cases hw : w = v
    · subst w
      simp [new, RevealPriority.resampleOn]
    · simp [new, old, RevealPriority.resampleOn, hw]
  have hAscending (uv : RevealPriority smp × RevealPriority smp) (hv : uv.1 v ≤ uv.2 v) :
      f uv + f (e uv) ≤ g uv + g (e uv) := by
    have hLeft :
        Cone.maxUnrevealedDepth D .backward uv.1 m ≤
          Cone.maxUnrevealedDepth D .backward (e uv).1 m := by
      apply maxUnrevealedDepth_le_of_priority_le D .backward m
      · rw [(hE uv m).1, if_neg hvm.symm]
      · intro w
        rw [(hE uv w).1]
        by_cases hw : w = v
        · simpa [hw] using hv
        · simp [hw]
    have hRight :
        Cone.maxUnrevealedDepth D .forward (old uv) m ≤
          Cone.maxUnrevealedDepth D .forward (old (e uv)) m := by
      apply maxUnrevealedDepth_le_of_priority_le D .forward m
      · rw [hOldSwap, if_neg hvm.symm]
      · intro w
        rw [hOldSwap]
        by_cases hw : w = v
        · simpa [old, RevealPriority.resampleOn, hw, hvS] using hv
        · simp [hw]
    simpa only [f, g, hNew, hInvolutive, Cone.logOneAddDepths] using logDepth_cross_le hLeft hRight
  have hPointwise (uv : RevealPriority smp × RevealPriority smp) :
      f uv + f (e uv) ≤ g uv + g (e uv) := by
    rcases le_total (uv.1 v) (uv.2 v) with h | h
    · exact hAscending uv h
    · have hSwap : (e uv).1 v ≤ (e uv).2 v := by
        simpa only [(hE uv v).1, (hE uv v).2, if_pos rfl] using h
      have hReverse := hAscending (e uv) hSwap
      rw [hInvolutive, add_comm (f (e uv)), add_comm (g (e uv))] at hReverse
      exact hReverse
  have hf : Integrable f (μ.prod μ) :=
    integrable_logOneAddDepths (μ.prod μ) D m measurable_fst (measurable_resampleOn S)
  have hg : Integrable g (μ.prod μ) :=
    integrable_logOneAddDepths (μ.prod μ) D m measurable_fst (measurable_resampleOn (insert v S))
  have hfSwap : Integrable (fun uv => f (e uv)) (μ.prod μ) :=
    (hPreserve.integrable_comp_emb e.measurableEmbedding).mpr hf
  have hgSwap : Integrable (fun uv => g (e uv)) (μ.prod μ) :=
    (hPreserve.integrable_comp_emb e.measurableEmbedding).mpr hg
  have hIntegral := integral_mono_ae (hf.add hfSwap) (hg.add hgSwap)
    (Filter.Eventually.of_forall hPointwise)
  change (∫ uv, f uv + f (e uv) ∂(μ.prod μ)) ≤
    (∫ uv, g uv + g (e uv) ∂(μ.prod μ)) at hIntegral
  rw [integral_add hf hfSwap, integral_add hg hgSwap,
    hPreserve.integral_comp' f, hPreserve.integral_comp' g] at hIntegral
  linarith

/-- 固定優先度の分布では、指定した座標はほとんど確実に固定値を取る。 -/
private theorem ae_eq_revealPriorityWithFixed
    {n : ℕ} {smp : SMP n} (m : smp.Man) (x : ℝ) :
    ∀ᵐ U ∂revealPriorityMeasureWithFixed m x, U m = x := by
  classical
  let ν (w : smp.Man) : Measure ℝ :=
    if w = m then Measure.dirac x else (volume : Measure ℝ).restrict (Set.Icc 0 1)
  letI (w : smp.Man) : IsProbabilityMeasure (ν w) := isProbabilityMeasure_fixedCoordinate m x w
  change ∀ᵐ U ∂Measure.pi ν, U m = x
  have hDirac : ∀ᵐ y ∂ν m, y = x := by
    rw [show ν m = Measure.dirac x by simp [ν], ae_dirac_eq]
    simp
  exact (measurePreserving_eval ν m).quasiMeasurePreserving.ae hDirac

-- 原稿: Independence by separating shared witnesses
/-- 前進に独立な優先度標本を使うと、深度の対数和の期待値は下がらない。 -/
theorem expected_logOneAddDepths_le_independent
    {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (m : smp.Man) (x : ℝ) :
    let μ := revealPriorityMeasureWithFixed m x
    μ[fun U => Cone.logOneAddDepths D U U m] ≤
    (μ.prod μ)[fun uv : RevealPriority smp × RevealPriority smp =>
      Cone.logOneAddDepths D uv.1 uv.2 m] := by
  let μ := revealPriorityMeasureWithFixed m x
  let score (S : Finset smp.Man) (uv : RevealPriority smp × RevealPriority smp) :=
    Cone.logOneAddDepths D uv.1 (uv.1.resampleOn S uv.2) m
  have hComparison (S : Finset smp.Man) (hmS : m ∉ S) :
      (∫ uv, score ∅ uv ∂(μ.prod μ)) ≤ (∫ uv, score S uv ∂(μ.prod μ)) := by
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | insert v S hv ih =>
      have hmS' : m ∉ S := fun hm => hmS (Finset.mem_insert_of_mem hm)
      have hvm : v ≠ m := by
        intro h
        subst v
        exact hmS (Finset.mem_insert_self m S)
      exact (ih hmS').trans (expected_logOneAddDepths_le_resampleWitness D m x S v hv hvm)
  have hStart :
      (∫ uv, score ∅ uv ∂(μ.prod μ)) = ∫ U, Cone.logOneAddDepths D U U m ∂μ := by
    calc
      _ = ∫ uv : RevealPriority smp × RevealPriority smp,
          Cone.logOneAddDepths D uv.1 uv.1 m ∂(μ.prod μ) := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun uv => ?_
        have hEmpty : uv.1.resampleOn ∅ uv.2 = uv.1 := by
          funext v
          simp [RevealPriority.resampleOn]
        simp only [score, hEmpty]
      _ = _ := by
        rw [integral_fun_fst (fun U : RevealPriority smp => Cone.logOneAddDepths D U U m)]
        simp [Measure.real_def]
  let allOther := (Finset.univ : Finset smp.Man).erase m
  have hFinish :
      (∫ uv, score allOther uv ∂(μ.prod μ)) =
        ∫ uv : RevealPriority smp × RevealPriority smp, Cone.logOneAddDepths D uv.1 uv.2 m
          ∂(μ.prod μ) := by
    have hFirst : ∀ᵐ uv ∂μ.prod μ, uv.1 m = x :=
      Measure.quasiMeasurePreserving_fst.ae (ae_eq_revealPriorityWithFixed m x)
    have hSecond : ∀ᵐ uv ∂μ.prod μ, uv.2 m = x :=
      Measure.quasiMeasurePreserving_snd.ae (ae_eq_revealPriorityWithFixed m x)
    apply integral_congr_ae
    filter_upwards [hFirst, hSecond] with uv hU hV
    have hAll : uv.1.resampleOn allOther uv.2 = uv.2 := by
      funext w
      by_cases hw : w = m
      · subst w
        simp [RevealPriority.resampleOn, allOther, hU, hV]
      · simp [RevealPriority.resampleOn, allOther, hw]
    simp only [score, hAll]
  exact hStart.symm.le.trans ((hComparison allOther (Finset.notMem_erase m _)).trans hFinish.le)

end StableMatchingBounds
