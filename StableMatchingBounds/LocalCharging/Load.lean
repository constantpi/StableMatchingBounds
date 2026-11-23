import StableMatchingBounds.LocalCharging.Assignment

open StableMatching StableMatching.SMP MeasureTheory
open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)} {dir : OutwardDirection}

open FourPerson

-- 原稿: lem:even-simple
/-- コーンの support に属する simple な男性の人数は偶数である。 -/
theorem Cone.even_ncard_simple_support (K : Cone D dir) :
    Even (K.support ∩ {m | IsSimple D dir m}).ncard := by
  classical
  let Swaps := {ρ : OutwardRotation D dir // ρ ∈ K.minimalRotations ∧ ρ.participants.ncard = 2}
  let Men := K.support ∩ {m | IsSimple D dir m}
  let f (x : Σ ρ : Swaps, ρ.val.participants) : Men :=
    ⟨x.2.val, participants_subset_support (show Minimal (· ∈ K) x.1.val from x.1.property.1).prop
      x.2.property, isSimple_of_mem_minimal_swap x.1.property.1 x.1.property.2 x.2.property⟩
  have hInjective : Function.Injective f := by
    rintro ⟨ρ, m⟩ ⟨σ, v⟩ he
    have hMen : m.val = v.val := congrArg Subtype.val he
    have hmσ : m.val ∈ σ.val.participants := hMen.symm ▸ v.property
    have hRotations : ρ = σ := by
      apply Subtype.ext
      rcases le_total_of_mem_participants m.property hmσ with h | h
      · exact h.antisymm (isMin_of_mem_minimalRotations σ.property.1 h)
      · exact (isMin_of_mem_minimalRotations ρ.property.1 h).antisymm h
    subst σ
    exact congrArg (Sigma.mk ρ) (Subtype.ext hMen)
  have hSurjective : Function.Surjective f := by
    intro m
    obtain ⟨τ, hτ, hτK⟩ := exists_firstForMan_mem m.property.1
    let L := Cone.principal τ.val
    have hSize : L.support.ncard = 2 := by
      have hs : Cone.kthSupportSize D dir m.val 1 = 2 := m.property.2
      rw [kthSupportSize_eq (by decide) hτ, ← (Set.toFinite _).cast_ncard_eq] at hs
      exact_mod_cast hs
    have hSingleton : (L : Set (OutwardRotation D dir)) = {τ.val} := by
      symm
      apply Set.eq_of_subset_of_ncard_le
        (Set.singleton_subset_iff.mpr (show τ.val ∈ (L : Set _) from le_rfl))
      simpa only [Set.ncard_singleton] using L.ncard_le_one_of_support_ncard_eq_two hSize
    have hMin : τ.val ∈ K.minimalRotations := by
      change Minimal (· ∈ K) τ.val
      refine minimal_iff.mpr ⟨hτK, fun σ _ hLe => ?_⟩
      change σ ∈ (L : Set _) at hLe
      rw [hSingleton, Set.mem_singleton_iff] at hLe
      exact hLe.symm
    have hTwo : τ.val.participants.ncard = 2 :=
      congrArg Set.ncard (support_principal_minimal hMin).symm |>.trans hSize
    exact ⟨⟨⟨τ.val, hMin, hTwo⟩, ⟨m.val, τ.property⟩⟩, Subtype.ext rfl⟩
  let e := Equiv.ofBijective f ⟨hInjective, hSurjective⟩
  letI : Fintype Swaps := Fintype.ofFinite Swaps
  change Even Men.ncard
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_sigma]
  have hTwo (ρ : Swaps) : Nat.card (↥ρ.val.participants) = 2 := by
    rw [Nat.card_coe_set_eq, ρ.property.2]
  simp only [hTwo, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact ⟨Fintype.card Swaps, by omega⟩

/-- クレジット単位は、非負の節約量を積分した値である。 -/
private theorem creditUnit_nonneg : 0 ≤ creditUnit := by
  rw [creditUnit, ← integral_mul_pow_tailDeficitWeight_eq_savingDelta 4 (by decide)]
  apply setIntegral_nonneg measurableSet_Icc
  intro x hx
  have hWeight : 0 ≤ tailDeficitWeight x 4 := by
    by_cases h : x ∈ Set.Ioo (0 : ℝ) 1
    · exact (tailDeficitWeight_bounds h (by decide)).1
    · simp [tailDeficitWeight, h]
  exact mul_nonneg (mul_nonneg hx.1 (pow_nonneg (sub_nonneg.mpr hx.2) 4)) hWeight

/-- strong な男性の第1 support は2人より大きい。 -/
private theorem not_simple_of_strong {h : smp.Man} (hh : IsStrong D dir h) :
    ¬ IsSimple D dir h := by
  intro hs
  have hSize := hh.1
  change Cone.kthSupportSize D dir h 1 = 2 at hs
  rw [hs] at hSize
  norm_num at hSize

/-- strong な男性の第1 support は image の第1 support より大きい。 -/
private theorem not_mem_classI_of_strong {h : smp.Man} (hh : IsStrong D dir h) :
    h ∉ classI D dir := by
  rintro ⟨a, rfl⟩
  have hSize := hh.1
  rw [(kthSupportSize_imageOfC D dir a).1] at hSize
  norm_num at hSize

/-- simple からの依頼は、受取人の第1 support にいる simple な男性への単射で数えられる。 -/
private theorem simpleRequestCount_le_ncard
    (A : ChargeAssignment D dir) (h : smp.Man) {S : Set smp.Man}
    (hS : Cone.kthSupport D dir h 1 = some S) :
    A.simpleRequestCount h ≤ (S ∩ {m | IsSimple D dir m}).ncard := by
  unfold ChargeAssignment.simpleRequestCount
  apply Set.ncard_le_ncard_of_injOn (fun m : SimpleRequester D dir => m.val)
  · intro m hm
    change (A.simpleRecipient m).val = h at hm
    obtain ⟨T, _, hT, hmT⟩ := A.simpleRecipient_spec m
    change Cone.kthSupport D dir (A.simpleRecipient m).val 1 = some T at hT
    rw [hm, hS] at hT
    exact ⟨Option.some.inj hT ▸ hmT, m.property.1⟩
  · exact Subtype.val_injective.injOn

/-- Image からの依頼は、受取人の第1 support にいる逆像への単射で数えられる。 -/
private theorem imageRequestCount_le_ncard
    (A : ChargeAssignment D dir) (h : smp.Man) {S : Set smp.Man}
    (hS : Cone.kthSupport D dir h 1 = some S) :
    A.imageRequestCount h ≤ (S ∩ {m | IsSimple D dir m}).ncard := by
  unfold ChargeAssignment.imageRequestCount
  apply Set.ncard_le_ncard_of_injOn (fun a : ImageRequester D dir => (preimageOfI D dir a.val).val)
  · intro a ha
    change (A.imageRecipient a).val = h at ha
    obtain ⟨T, _, hT, haT, _⟩ := A.imageRecipient_spec a
    change Cone.kthSupport D dir (A.imageRecipient a).val 1 = some T at hT
    rw [ha, hS] at hT
    exact ⟨Option.some.inj hT ▸ haT, (preimageOfI D dir a.val).property.1⟩
  · exact (Subtype.val_injective.comp ((preimageOfI_injective D dir).comp
      Subtype.val_injective)).injOn

/-- 第1 support に本人が含まれ、その濃度はサイズ上界を満たす。 -/
private theorem first_support_self_mem_and_ncard_le_five {h : smp.Man} {S : Set smp.Man}
    (hS : Cone.kthSupport D dir h 1 = some S) (hSize : Cone.kthSupportSize D dir h 1 ≤ 5) :
    h ∈ S ∧ S.ncard ≤ 5 := by
  refine ⟨Cone.kthSupport_subset_of_le D dir h (by decide : 0 ≤ 1) rfl hS (by simp), ?_⟩
  simp only [Cone.kthSupportSize, hS] at hSize
  rw [← (Set.toFinite S).cast_ncard_eq] at hSize
  exact_mod_cast hSize

/-- 5人以下の第1 support には、strong な本人に加えて高々4人の simple な男性がいる。 -/
private theorem ncard_simple_first_support_le_four {h : smp.Man} {S : Set smp.Man}
    (hh : IsStrong D dir h) (hS : Cone.kthSupport D dir h 1 = some S)
    (hSize : Cone.kthSupportSize D dir h 1 ≤ 5) :
    (S ∩ {m | IsSimple D dir m}).ncard ≤ 4 := by
  obtain ⟨hhS, hCard⟩ := first_support_self_mem_and_ncard_le_five hS hSize
  let T := S ∩ {m | IsSimple D dir m}
  have hNot : h ∉ T := fun hm => not_simple_of_strong hh hm.2
  have hSub : insert h T ⊆ S := Set.insert_subset hhS Set.inter_subset_left
  have hLe := Set.ncard_le_ncard hSub
  rw [Set.ncard_insert_of_notMem hNot] at hLe
  change T.ncard ≤ 4
  omega

/-- Image を含む5人以下の第1 support では、simple な男性は高々2人である。 -/
private theorem ncard_simple_first_support_le_two {h : smp.Man} {S : Set smp.Man}
    (hh : IsStrong D dir h) (hS : Cone.kthSupport D dir h 1 = some S)
    (hSize : Cone.kthSupportSize D dir h 1 ≤ 5)
    (hImage : (classI D dir ∩ S).Nonempty) :
    (S ∩ {m | IsSimple D dir m}).ncard ≤ 2 := by
  obtain ⟨hhS, hCard⟩ := first_support_self_mem_and_ncard_le_five hS hSize
  obtain ⟨a, haI, haS⟩ := hImage
  let T := S ∩ {m | IsSimple D dir m}
  have hhNot : h ∉ T := fun hm => not_simple_of_strong hh hm.2
  have haNot : a ∉ insert h T := by
    intro ha
    rcases Set.mem_insert_iff.mp ha with he | ha
    · exact not_mem_classI_of_strong hh (he ▸ haI)
    · exact Set.disjoint_left.mp (disjoint_classI_simple D dir) haI ha.2
  have hSub : insert a (insert h T) ⊆ S :=
    Set.insert_subset haS (Set.insert_subset hhS Set.inter_subset_left)
  have hLe := Set.ncard_le_ncard hSub
  rw [Set.ncard_insert_of_notMem haNot, Set.ncard_insert_of_notMem hhNot] at hLe
  change (Cone.kthPrincipal D dir h 1).map Cone.support = some S at hS
  obtain ⟨K, _, rfl⟩ := Option.map_eq_some_iff.mp hS
  obtain ⟨j, hj⟩ := K.even_ncard_simple_support
  change T.ncard = j + j at hj
  change T.ncard ≤ 2
  omega

/-- Strong でない男性には依頼が割り当てられない。 -/
theorem ChargeAssignment.load_eq_zero_of_not_strong
    (A : ChargeAssignment D dir) (h : smp.Man) (hh : ¬ IsStrong D dir h) :
    A.load h = 0 := by
  have hs : {m : SimpleRequester D dir | (A.simpleRecipient m).val = h} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro m hm
    exact hh (hm ▸ (A.simpleRecipient m).property)
  have hi : {a : ImageRequester D dir | (A.imageRecipient a).val = h} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact hh (ha ▸ (A.imageRecipient a).property)
  simp [ChargeAssignment.load, ChargeAssignment.simpleRequestCount,
    ChargeAssignment.imageRequestCount, hs, hi]

-- 原稿: lem:load-bound
/-- Strong な男性が受け取るチャージの総額はクレジット単位の10倍以下である。 -/
theorem ChargeAssignment.load_le_ten_mul_creditUnit
    (A : ChargeAssignment D dir) (h : smp.Man) (hh : IsStrong D dir h) :
    A.load h ≤ 10 * creditUnit := by
  classical
  have ht := creditUnit_nonneg
  by_cases hImage : 0 < A.imageRequestCount h
  · obtain ⟨a, ha⟩ :=
      (Set.ncard_pos (Set.toFinite {a : ImageRequester D dir | (A.imageRecipient a).val = h})).mp hImage
    change (A.imageRecipient a).val = h at ha
    obtain ⟨S, hSize, hS, _, hImageS⟩ := A.imageRecipient_spec a
    change Cone.kthSupportSize D dir (A.imageRecipient a).val 1 ≤ 5 at hSize
    change Cone.kthSupport D dir (A.imageRecipient a).val 1 = some S at hS
    rw [ha] at hSize hS
    have hTwo := ncard_simple_first_support_le_two hh hS hSize hImageS
    have hs : (A.simpleRequestCount h : ℝ) ≤ 2 := by
      exact_mod_cast (simpleRequestCount_le_ncard A h hS).trans hTwo
    have hi : (A.imageRequestCount h : ℝ) ≤ 2 := by
      exact_mod_cast (imageRequestCount_le_ncard A h hS).trans hTwo
    calc
      A.load h ≤ creditUnit * 2 + 4 * creditUnit * 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hs ht)
          (mul_le_mul_of_nonneg_left hi (by positivity))
      _ = 10 * creditUnit := by ring
  · have hi : A.imageRequestCount h = 0 := Nat.eq_zero_of_not_pos hImage
    by_cases hSimple : 0 < A.simpleRequestCount h
    · obtain ⟨m, hm⟩ :=
        (Set.ncard_pos (Set.toFinite {m : SimpleRequester D dir | (A.simpleRecipient m).val = h})).mp hSimple
      change (A.simpleRecipient m).val = h at hm
      obtain ⟨S, hSize, hS, _⟩ := A.simpleRecipient_spec m
      change Cone.kthSupportSize D dir (A.simpleRecipient m).val 1 ≤ 5 at hSize
      change Cone.kthSupport D dir (A.simpleRecipient m).val 1 = some S at hS
      rw [hm] at hSize hS
      have hFour := ncard_simple_first_support_le_four hh hS hSize
      have hs : (A.simpleRequestCount h : ℝ) ≤ 4 := by
        exact_mod_cast (simpleRequestCount_le_ncard A h hS).trans hFour
      simp only [ChargeAssignment.load, hi, Nat.cast_zero, mul_zero, add_zero]
      exact (mul_le_mul_of_nonneg_left hs ht).trans (by linarith only [ht])
    · have hs : A.simpleRequestCount h = 0 := Nat.eq_zero_of_not_pos hSimple
      simp only [ChargeAssignment.load, hs, hi, Nat.cast_zero, mul_zero, add_zero]
      positivity

end StableMatchingBounds
