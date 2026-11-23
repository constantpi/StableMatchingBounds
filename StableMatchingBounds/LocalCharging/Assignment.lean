import StableMatchingBounds.LocalCharging.Recipients

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)} {dir : OutwardDirection}

/-- 自己充足でない simple の依頼者。 -/
abbrev SimpleRequester (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :=
  {m : smp.Man // IsSimple D dir m ∧ ¬ IsSelfSufficientSimple D dir m}

/-- 自己充足でない image の依頼者。 -/
abbrev ImageRequester (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :=
  {a : classI D dir // ¬ IsSelfSufficientImage D dir a.val}

-- 原稿: subsec:load-total-credit（チャージ先の割当）
/-- 自己充足でない各依頼者に、所定の support 条件を満たす strong な受取人を割り当てる。 -/
structure ChargeAssignment (D : LowerSet (Rotation smp)) (dir : OutwardDirection) where
  simpleRecipient : SimpleRequester D dir → {h : smp.Man // IsStrong D dir h}
  imageRecipient : ImageRequester D dir → {h : smp.Man // IsStrong D dir h}
  simpleRecipient_spec (m : SimpleRequester D dir) :
    let h := (simpleRecipient m).val
    ∃ S : Set smp.Man,
      Cone.kthSupportSize D dir h 1 ≤ 5 ∧
      Cone.kthSupport D dir h 1 = some S ∧ m.val ∈ S
  imageRecipient_spec (a : ImageRequester D dir) :
    let h := (imageRecipient a).val
    ∃ S : Set smp.Man,
      Cone.kthSupportSize D dir h 1 ≤ 5 ∧
      Cone.kthSupport D dir h 1 = some S ∧
      (preimageOfI D dir a.val).val ∈ S ∧ (classI D dir ∩ S).Nonempty

/-- チャージ先の存在定理を使って、各依頼者の受取人を一人ずつ選ぶ。 -/
noncomputable def chooseChargeAssignment
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    ChargeAssignment D dir := by
  classical
  choose hs Ss hStrongS hSizeS hSupportS hMemS using
    (fun m : SimpleRequester D dir =>
      exists_chargeRecipient_of_not_selfSufficientSimple
        D dir m.val m.property.1 m.property.2)
  choose hi Si hStrongI hSizeI hSupportI hMemI hImageI using
    (fun a : ImageRequester D dir =>
      exists_chargeRecipient_of_not_selfSufficientImage D dir a.val a.property)
  exact
    { simpleRecipient := fun m => ⟨hs m, hStrongS m⟩
      imageRecipient := fun a => ⟨hi a, hStrongI a⟩
      simpleRecipient_spec := fun m => ⟨Ss m, hSizeS m, hSupportS m, hMemS m⟩
      imageRecipient_spec := fun a => ⟨Si a, hSizeI a, hSupportI a, hMemI a, hImageI a⟩ }

-- 原稿: subsec:load-total-credit（n_s）
/-- 指定した受取人に割り当てられた simple の依頼者数。 -/
noncomputable def ChargeAssignment.simpleRequestCount
    (A : ChargeAssignment D dir) (h : smp.Man) : ℕ :=
  {m : SimpleRequester D dir | (A.simpleRecipient m).val = h}.ncard

-- 原稿: subsec:load-total-credit（n_i）
/-- 指定した受取人に割り当てられた image の依頼者数。 -/
noncomputable def ChargeAssignment.imageRequestCount
    (A : ChargeAssignment D dir) (h : smp.Man) : ℕ :=
  {a : ImageRequester D dir | (A.imageRecipient a).val = h}.ncard

-- 原稿: subsec:load-total-credit（ℓ）
/-- 指定した受取人への依頼額の合計。 -/
noncomputable def ChargeAssignment.load
    (A : ChargeAssignment D dir) (h : smp.Man) : ℝ :=
  creditUnit * (A.simpleRequestCount h : ℝ) +
    4 * creditUnit * (A.imageRequestCount h : ℝ)


end StableMatchingBounds
