#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"

lake env lean --stdin <<'LEAN'
import StableMatchingBounds

-- 定理の型（暗黙引数を含む引数・仮定・結論）
#check @StableMatchingBounds.card_stableMatching_lt_pow_2999
#check @StableMatchingBounds.card_stableMatching_le_pow_2999

-- 証明が依存する公理
#print axioms StableMatchingBounds.card_stableMatching_lt_pow_2999
#print axioms StableMatchingBounds.card_stableMatching_le_pow_2999

-- インスタンスの型に組み込まれた条件
#print StableMatching.SMP
LEAN
