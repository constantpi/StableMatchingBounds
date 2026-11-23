import StableMatchingBounds.Cone.Execution

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

-- 原稿: Non-Revisiting Rotation Sequences on Three People（swap と 3-cycle の向き）
/-- 実行後の相手を、実行前に持っていた男性への順列。 -/
def partnerPermutation {n : ℕ} {smp : SMP n}
    (M N : smp.StableMatching) : Equiv.Perm smp.Man :=
  N.matching.equiv.trans M.matching.equiv.symm

/-- 順列で指定された男性の実行前の相手は、元の男性の実行後の相手である。 -/
@[simp]
theorem partnerOfMan_partnerPermutation {n : ℕ} {smp : SMP n}
    (M N : smp.StableMatching) (m : smp.Man) :
    M.matching.partnerOfMan (partnerPermutation M N m) =
      N.matching.partnerOfMan m := by
  simp [partnerPermutation, Matching.partnerOfMan]

/-- 中間のマッチングを経由して相手をたどると、両端の順列になる。 -/
theorem partnerPermutation_trans {n : ℕ} {smp : SMP n}
    (M N P : smp.StableMatching) :
    (partnerPermutation N P).trans (partnerPermutation M N) =
      partnerPermutation M P := by
  ext m
  simp [partnerPermutation]

/-- 回転に参加する男性は、その回転を一度実行したときに順列で動く男性と一致する。 -/
theorem IsOutwardSequence.containsMan_iff_partnerPermutation_ne
    {n : ℕ} {smp : SMP n}
    {dir : OutwardDirection} {M N : smp.StableMatching}
    {ρ : Rotation smp} (h : IsOutwardSequence dir M [ρ] N)
    (m : smp.Man) :
    ρ.ContainsMan m ↔ partnerPermutation M N m ≠ m := by
  have hChanged : ρ.ContainsMan m ↔ M.matching.partnerOfMan m ≠ N.matching.partnerOfMan m := by
    cases dir with
    | forward =>
        simpa using (Rotation.IsEliminationSequence.partnerOfMan_ne_iff_exists_containsMan h m).symm
    | backward =>
        have eq_of_nil {A B : smp.StableMatching} (hNil : Rotation.IsUndoSequence A [] B) :
            A = B := by
          cases hNil
          rfl
        cases h with
        | cons τ hTail =>
            obtain rfl := eq_of_nil hTail
            exact (τ.toSMEdge.toRotation_containsMan_iff m).trans ne_comm
  rw [hChanged, ne_comm, ← partnerOfMan_partnerPermutation M N m]
  exact M.matching.equiv.injective.ne_iff

/-- 1回転の実行による相手の置換は、参加する男性全体の上で単一サイクルをなす。 -/
theorem IsOutwardSequence.partnerPermutation_isCycleOn
    {n : ℕ} {smp : SMP n} {dir : OutwardDirection} {M N : smp.StableMatching}
    {ρ : Rotation smp} (h : IsOutwardSequence dir M [ρ] N) :
    (partnerPermutation M N).IsCycleOn {m | ρ.ContainsMan m} := by
  have sameParticipants (τ : Rotation.ExposedRotation smp) :
      {m | τ.toRotation.ContainsMan m} = {m | τ.ContainsMan m} := by
    ext m
    change (∃ w, τ.toSMEdge.IsChangedPair m w) ↔ τ.ContainsMan m
    simp only [τ.toSMEdge_isChangedPair_iff, Rotation.IsRotationPair,
      Rotation.ExposedRotation.ContainsMan]
    exact ⟨fun ⟨w, i, hi, _⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨τ.woman i, i, hi.symm, rfl⟩⟩
  have eq_of_nil {dir : OutwardDirection} {A B : smp.StableMatching}
      (h : IsOutwardSequence dir A [] B) : A = B := by
    cases dir <;> cases h <;> rfl
  cases dir with
  | forward =>
    cases h with
    | cons τ hNil =>
      obtain rfl := eq_of_nil (dir := .forward) hNil
      rw [sameParticipants τ]
      exact τ.eliminate_partnerPermutation_isCycleOn
  | backward =>
    cases h with
    | cons τ hNil =>
      obtain rfl := eq_of_nil (dir := .backward) hNil
      rw [sameParticipants τ]
      exact τ.eliminate_partnerPermutation_isCycleOn.inv

end StableMatchingBounds
