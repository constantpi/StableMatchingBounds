# StableMatchingBounds

安定マッチング数の上界 $2.999^n$ の証明を Lean 4 で形式化するプロジェクトです。
古典的な安定マッチング理論は `StableMatching` ライブラリを利用します。

## 形式化の進捗

第6節の主定理まで形式化しています。$n > 0$ では安定マッチング数は $2.999^n$ 未満で、$n = 0$ を含むすべての $n$ では $2.999^n$ 以下です。
以下の定理は `import StableMatchingBounds` で利用できます。

| 上界 | 狭義（$n > 0$） | 非狭義（すべての $n$） |
| --- | --- | --- |
| $3.332^n$ | [`card_stableMatching_lt_pow_3332`](StableMatchingBounds/GeometricBenchmark/Bound.lean) | [`card_stableMatching_le_pow_3332`](StableMatchingBounds/GeometricBenchmark/Bound.lean) |
| $3.060^n$ | [`card_stableMatching_lt_pow_3060`](StableMatchingBounds/BasicSavings/Bound.lean) | [`card_stableMatching_le_pow_3060`](StableMatchingBounds/BasicSavings/Bound.lean) |
| $2.999^n$ | [`card_stableMatching_lt_pow_2999`](StableMatchingBounds/LocalCharging/MainTheorem.lean) | [`card_stableMatching_le_pow_2999`](StableMatchingBounds/LocalCharging/MainTheorem.lean) |

### 主定理の確認

ビルド後、リポジトリのルートで[確認スクリプト](check-main-theorem.sh)を実行します。

```bash
bash ./check-main-theorem.sh
```

狭義・非狭義の両定理について、暗黙引数を含む引数、仮定、結論と、証明が依存する公理を表示します。
問題の条件を表す `SMP n` の構造も表示します。

## 原稿との対応

| パス | 原稿の節 | 主な内容 |
| --- | --- | --- |
| [`Preliminaries/`](StableMatchingBounds/Preliminaries/) | §2 Preliminaries（§2.3–§2.5） | 下方閉集合の境界、外向き順序、有限分布のエントロピー |
| [`Reveal.lean`](StableMatchingBounds/Reveal.lean) | §3.1 The PP22 Approach and Its Limitation | 公開優先度、公開履歴、境界値の候補集合と候補数 |
| [`Reveal/`](StableMatchingBounds/Reveal/) | §3.1 The PP22 Approach and Its Limitation | 優先度の確率分布、条件付きエントロピー、候補数による上界 |
| [`Cone.lean`](StableMatchingBounds/Cone.lean) | §3.2 Cones and Supports | コーンと support の基本定義 |
| [`Cone/`](StableMatchingBounds/Cone/) | §3.2 Cones and Supports、§2.4 Outward Orders | 主コーンと support の入れ子性、コーンの実行、相手の変化 |
| [`ConeCandidates/`](StableMatchingBounds/ConeCandidates/) | §3.3 Bounding Number of Candidates Using Cones | 最大未公開深度、候補数の上界、support のサイズ下界、深度の裾確率 |
| [`GeometricBenchmark/`](StableMatchingBounds/GeometricBenchmark/) | §3.4 The Geometric Benchmark | 証人の分離、幾何分布との比較、基準値 $C_0$ と $3.332^n$ の上界 |
| [`AdditiveSavings/`](StableMatchingBounds/AdditiveSavings/) | §4 Frameworks for Further Improvements: Additive Savings | 裾確率の不足分、優先度で積分した節約量 $\delta_d$、方向・深さごとの節約の加算 |
| [`BasicSavings/`](StableMatchingBounds/BasicSavings/) | §5 The $3.060^n$ Bound | 3人のコーンの分類、simple な男性とその像、基本クレジット、印付きマッチングの全単射、$3.060^n$ の上界 |
| [`LocalCharging/`](StableMatchingBounds/LocalCharging/) | §6 The $2.999^n$ Bound | clean な4人コーンの分類、チャージ先と負荷上界、追加クレジットの平均、$2.999^n$ の上界 |
| [`Numerics/`](StableMatchingBounds/Numerics/) | 付録A Inequalities Certifying the Credit Budgets、付録B Numerical Certificates for the Three Upper Bounds | クレジット予算の不等式、対数の有理数近似、$3.332$・$3.060$・$2.999$ の閾値の数値証明 |

ビルドはリポジトリのルートで `bash ./build.sh` を実行します。
