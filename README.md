# StableMatchingBounds

安定マッチング数の上界 $2.999^n$ の証明を Lean 4 で形式化するプロジェクトです。
古典的な安定マッチング理論は `StableMatching` ライブラリを利用します。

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
| [`Numerics/`](StableMatchingBounds/Numerics/) | 付録B Numerical Certificates for the Three Upper Bounds | 対数の有理数近似と $C_0 < \log(3.332)$ の数値証明 |

ビルドはリポジトリのルートで `bash ./build.sh` を実行します。
