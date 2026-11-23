import StableMatchingBounds.LocalCharging.Load

open StableMatching StableMatching.SMP
open scoped BigOperators

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)} {dir : OutwardDirection}

/-- 有限型の全要素を所属条件で絞って、集合の有限集合表示を得る。 -/
private theorem toFinset_eq_filter_univ {α : Type*} [Fintype α] (S : Set α)
    [DecidablePred (· ∈ S)] :
    (Set.toFinite S).toFinset = Finset.univ.filter (· ∈ S) := by
  classical
  ext x
  rw [Set.Finite.mem_toFinset, Finset.mem_filter]
  exact ⟨fun hx => ⟨Finset.mem_univ _, hx⟩, And.right⟩

/-- 有限写像の各ファイバーの濃度を足すと、定義域の濃度になる。 -/
private theorem sum_ncard_fibers {α β : Type*} [Finite α] [Fintype β] (f : α → β) :
    (∑ b : β, ({a : α | f a = b} : Set α).ncard) = Nat.card α := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  calc
    _ = ∑ b : β, ∑ a ∈ Finset.univ with f a = b, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _),
        toFinset_eq_filter_univ {a : α | f a = b}]
      simp
    _ = ∑ _ : α, (1 : ℕ) := Finset.sum_fiberwise Finset.univ f (fun _ => 1)
    _ = Nat.card α := by simp [Nat.card_eq_fintype_card]

/-- 各依頼は一人に割り当てられるため、全員の負荷の和は依頼額の和になる。 -/
theorem ChargeAssignment.sum_load (A : ChargeAssignment D dir) :
    (∑ h : smp.Man, A.load h) =
      creditUnit * (Nat.card (SimpleRequester D dir) : ℝ) +
        4 * creditUnit * (Nat.card (ImageRequester D dir) : ℝ) := by
  have hs : (∑ h : smp.Man, (A.simpleRequestCount h : ℝ)) =
      (Nat.card (SimpleRequester D dir) : ℝ) := by
    unfold ChargeAssignment.simpleRequestCount
    exact_mod_cast sum_ncard_fibers (fun m => (A.simpleRecipient m).val)
  have hi : (∑ h : smp.Man, (A.imageRequestCount h : ℝ)) =
      (Nat.card (ImageRequester D dir) : ℝ) := by
    unfold ChargeAssignment.imageRequestCount
    exact_mod_cast sum_ncard_fibers (fun a => (A.imageRecipient a).val)
  simp only [ChargeAssignment.load, Finset.sum_add_distrib, ← Finset.mul_sum, hs, hi]

/-- 集合上でのみ定数を足すと、その集合の濃度と定数の積になる。 -/
private theorem sum_ite_mem_ncard {α : Type*} [Fintype α] (S : Set α)
    [DecidablePred (· ∈ S)] (c : ℝ) :
    (∑ x : α, if x ∈ S then c else 0) = (S.ncard : ℝ) * c := by
  rw [← Finset.sum_filter, ← toFinset_eq_filter_univ S, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card S (Set.toFinite S)]

/-- 自分で賄う額と割り当てられた依頼額は、その男性の追加クレジットで賄える。 -/
private theorem allocatedCredit_le_additionalCredit (A : ChargeAssignment D dir) (m : smp.Man) :
    (by
      classical
      exact A.load m + (if IsSelfSufficientSimple D dir m then creditUnit else 0) +
        (if IsSelfSufficientImage D dir m then 4 * creditUnit else 0)) ≤
      additionalCredit D dir m := by
  classical
  by_cases hh : IsStrong D dir m
  · have hs : ¬ IsSelfSufficientSimple D dir m := by
      intro h
      have hSize := hh.1
      have hTwo : Cone.kthSupportSize D dir m 1 = 2 := h.1
      rw [hTwo] at hSize
      norm_num at hSize
    have hi : ¬ IsSelfSufficientImage D dir m := by
      intro h
      obtain ⟨a, ha⟩ := h.1
      have hSize := hh.1
      rw [← ha, (kthSupportSize_imageOfC D dir a).1] at hSize
      norm_num at hSize
    simpa [additionalCredit, hh, hs, hi] using A.load_le_ten_mul_creditUnit m hh
  · have hZero := A.load_eq_zero_of_not_strong m hh
    by_cases hs : IsSelfSufficientSimple D dir m
    · have hi : ¬ IsSelfSufficientImage D dir m :=
        fun hi => Set.disjoint_left.mp (disjoint_classI_simple D dir) hi.1 hs.1
      simp [additionalCredit, hZero, hs, hi]
    · by_cases hi : IsSelfSufficientImage D dir m <;> simp [additionalCredit, hZero, hh, hs, hi]

-- 原稿: lem:additional-credits-sum
/-- 固定した方向で、全員の追加クレジットは simple と image の全必要額を賄う。 -/
theorem sum_additionalCredit_ge_requiredCredits
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    creditUnit * ((classB D dir).ncard + (classC D dir).ncard : ℝ) +
      4 * creditUnit * ((classI D dir).ncard : ℝ) ≤
      ∑ m : smp.Man, additionalCredit D dir m := by
  classical
  let A := chooseChargeAssignment D dir
  let S : Set smp.Man := {m | IsSimple D dir m}
  let Sₛ : Set smp.Man := {m | IsSelfSufficientSimple D dir m}
  let Iₛ : Set smp.Man := {a | IsSelfSufficientImage D dir a}
  have hsSplit :
      Nat.card (SimpleRequester D dir) + Sₛ.ncard = (classB D dir).ncard + (classC D dir).ncard := by
    have hUnion : S = classB D dir ∪ classC D dir :=
      Set.ext fun m => isSimple_iff_mem_classB_or_classC D dir m
    change Nat.card (↥(S \ Sₛ)) + Sₛ.ncard = _
    rw [Nat.card_coe_set_eq, Set.ncard_diff_add_ncard_of_subset (show Sₛ ⊆ S from fun _ h => h.1),
      hUnion, Set.ncard_union_eq (disjoint_classB_classC D dir)]
  have hiSplit : Nat.card (ImageRequester D dir) + Iₛ.ncard = (classI D dir).ncard := by
    let e : ImageRequester D dir ≃ ↥(classI D dir \ Iₛ) :=
      { toFun := fun a => ⟨a.val.val, a.val.property, a.property⟩
        invFun := fun a => ⟨⟨a.val, a.property.1⟩, a.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_coe_set_eq,
      Set.ncard_diff_add_ncard_of_subset (show Iₛ ⊆ classI D dir from fun _ h => h.1)]
  have hTotal :
      (∑ m : smp.Man, (A.load m + (if m ∈ Sₛ then creditUnit else 0) +
        (if m ∈ Iₛ then 4 * creditUnit else 0))) ≤ ∑ m : smp.Man, additionalCredit D dir m :=
    Finset.sum_le_sum fun m _ => allocatedCredit_le_additionalCredit A m
  simp only [Finset.sum_add_distrib] at hTotal
  rw [A.sum_load, sum_ite_mem_ncard Sₛ creditUnit, sum_ite_mem_ncard Iₛ (4 * creditUnit)] at hTotal
  have hsSplitReal :
      (Nat.card (SimpleRequester D dir) : ℝ) + (Sₛ.ncard : ℝ) =
        ((classB D dir).ncard + (classC D dir).ncard : ℝ) := by exact_mod_cast hsSplit
  have hiSplitReal :
      (Nat.card (ImageRequester D dir) : ℝ) + (Iₛ.ncard : ℝ) =
        ((classI D dir).ncard : ℝ) := by exact_mod_cast hiSplit
  calc
    _ = creditUnit * ((Nat.card (SimpleRequester D dir) : ℝ) + (Sₛ.ncard : ℝ)) +
          4 * creditUnit * ((Nat.card (ImageRequester D dir) : ℝ) + (Iₛ.ncard : ℝ)) := by
      rw [hsSplitReal, hiSplitReal]
    _ = creditUnit * (Nat.card (SimpleRequester D dir) : ℝ) +
          4 * creditUnit * (Nat.card (ImageRequester D dir) : ℝ) +
          (Sₛ.ncard : ℝ) * creditUnit + (Iₛ.ncard : ℝ) * (4 * creditUnit) := by ring
    _ ≤ _ := hTotal

end StableMatchingBounds
