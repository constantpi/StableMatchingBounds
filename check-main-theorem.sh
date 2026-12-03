#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"

lake env lean --stdin <<'LEAN'
import StableMatchingBounds

-- Check the expected statements of the three strict and non-strict bounds.
#check (@StableMatchingBounds.card_stableMatching_lt_pow_3332 :
  ∀ {n : ℕ} (smp : StableMatching.SMP n), 0 < n →
    (Fintype.card smp.StableMatching : ℝ) < (3.332 : ℝ) ^ n)
#check (@StableMatchingBounds.card_stableMatching_le_pow_3332 :
  ∀ {n : ℕ} (smp : StableMatching.SMP n),
    (Fintype.card smp.StableMatching : ℝ) ≤ (3.332 : ℝ) ^ n)
#check (@StableMatchingBounds.card_stableMatching_lt_pow_3060 :
  ∀ {n : ℕ} (smp : StableMatching.SMP n), 0 < n →
    (Fintype.card smp.StableMatching : ℝ) < (3.060 : ℝ) ^ n)
#check (@StableMatchingBounds.card_stableMatching_le_pow_3060 :
  ∀ {n : ℕ} (smp : StableMatching.SMP n),
    (Fintype.card smp.StableMatching : ℝ) ≤ (3.060 : ℝ) ^ n)
#check (@StableMatchingBounds.card_stableMatching_lt_pow_2999 :
  ∀ {n : ℕ} (smp : StableMatching.SMP n), 0 < n →
    (Fintype.card smp.StableMatching : ℝ) < (2.999 : ℝ) ^ n)
#check (@StableMatchingBounds.card_stableMatching_le_pow_2999 :
  ∀ {n : ℕ} (smp : StableMatching.SMP n),
    (Fintype.card smp.StableMatching : ℝ) ≤ (2.999 : ℝ) ^ n)

-- Show the axioms used by the six bounds.
#print axioms StableMatchingBounds.card_stableMatching_lt_pow_3332
#print axioms StableMatchingBounds.card_stableMatching_le_pow_3332
#print axioms StableMatchingBounds.card_stableMatching_lt_pow_3060
#print axioms StableMatchingBounds.card_stableMatching_le_pow_3060
#print axioms StableMatchingBounds.card_stableMatching_lt_pow_2999
#print axioms StableMatchingBounds.card_stableMatching_le_pow_2999

-- Show the definitions that specify the objects being counted.
#print StableMatching.SMP
#print StableMatching.SMP.Man
#print StableMatching.SMP.Woman
#print StableMatching.SMP.manRank
#print StableMatching.SMP.womanRank
#print StableMatching.SMP.Man.Prefers
#print StableMatching.SMP.Woman.Prefers
#print StableMatching.SMP.Matching
#print StableMatching.SMP.Matching.partnerOfMan
#print StableMatching.SMP.Matching.partnerOfWoman
#print StableMatching.SMP.Matching.IsBlockingPair
#print StableMatching.SMP.Matching.IsStable
#print StableMatching.SMP.StableMatching

-- Show the statements and axioms of the numerical certificates.
#check @StableMatchingBounds.logApprox_bounds
#print axioms StableMatchingBounds.logApprox_bounds
#check @StableMatchingBounds.creditBudget_inequalities
#print axioms StableMatchingBounds.creditBudget_inequalities
#check @StableMatchingBounds.geometricBenchmarkC0_lt_log_3332
#print axioms StableMatchingBounds.geometricBenchmarkC0_lt_log_3332
#check @StableMatchingBounds.geometricBenchmarkC0_sub_basicSavings_lt_log_3060
#print axioms StableMatchingBounds.geometricBenchmarkC0_sub_basicSavings_lt_log_3060
#check @StableMatchingBounds.geometricBenchmarkC0_sub_basicAndAdditionalSavings_lt_log_2999
#print axioms StableMatchingBounds.geometricBenchmarkC0_sub_basicAndAdditionalSavings_lt_log_2999
LEAN
