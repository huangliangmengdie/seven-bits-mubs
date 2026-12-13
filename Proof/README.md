# 四维测量的香农熵下界 · Lean 4

本项目形式化 Scacchetti [arXiv:2612.00039v1](https://arxiv.org/abs/2612.00039v1) 第 8 节的数个问题。所有实角度、复振幅和对数均作精确定义。先在归一化纯态上求下界与最小值，再对任意有限纯态系综推广下界。对完整五基与其中任意四基，还直接在所有半正定、迹为 1 的四阶复密度矩阵上证明带纯度修正的最小熵界与取等计数。

## 复核

安装 [elan](https://github.com/leanprover/elan) 和 Git，解压后在含 `lakefile.toml` 的目录执行以下命令。首次构建需要联网获取工具链、依赖与缓存，建议预留 15 GB 以上磁盘空间。

```bash
lake exe cache get
lake build
lake env lean Audit.lean
```

以 `lean-toolchain` 和 `lake-manifest.json` 中的版本为准。Lean 与 mathlib 均为 v4.36.0。无需更新依赖。`Audit.lean` 对主要结论执行 `#print axioms`。应仅出现 `propext`、`Classical.choice`、`Quot.sound`。发布包省略 `.lake`。可选的额外检查见 `replay.sh`。

## 任意四维互无偏基的入口

主结果以任意 5 组或 4 组矩阵为输入。每个矩阵按行给出测量振幅，即原文以列排列的基取共轭转置。Canonical.Family 的全部条件是同一组内两行的复内积为 Kronecker δ，异组两行的内积模方为 1/4。Density.Valid 的全部条件是半正定与迹为 1。

- Universal.lean 中的 Canonical.exact_seven 与 Canonical.exact_five 给出密度矩阵上的精确最小值，IsLeast 同时包含下界和可达性。Canonical.count 与 Canonical.count_four 直接给出 40 与 16 个互异的密度矩阵。Canonical.entropy_profile 给出五组熵的取值与计数。Canonical.purity_bound 和 Canonical.four_purity_bound 保留纯度修正。
- Coordinates.lean 定义行向量、坐标变换和相位等价。Dephase.lean 与 Hadamard.lean 将任意一对互无偏基化为 I 和只含一个相位的 F。
- Plane.lean 证明其他基的行在顶点坐标中至多有两个非零项。Thin.lean 由列支撑及柯西不等式证明两个模方各为 1/2。EdgeRays.lean 枚举 12 种可能。
- Classification.lean 中的 Canonical.classification 只从互无偏条件推导标准形。Covariance.lean 证明密度矩阵换坐标时状态集、纯度与熵的对应关系。已知分类结果也见 [Brierley 等，式 (32)](https://arxiv.org/abs/0907.4097)，Lean 证明不将该文结论作为公理。

## 从哪里读起

| 入口 | 在命名空间 `Physics` 下的结论 |
|---|---|
| `Mutual.lean` | Density.overlaps 验证五组基的 400 个模方重叠值，包括各自的正交归一。 |
| `Tomography.lean` | Density.entry 是基向量的矩阵元。Density.frame_identity 给出一般复矩阵的二次恒等式。 |
| `Spectrum.lean` | Density.Valid 表示合法的密度矩阵。使用谱定理构造概率权重及归一化本征向量，证明纯度公式与秩一判据。 |
| `Simplex.lean` | Simplex.concave 证明有限概率单纯形上以自然对数为底的香农熵加碰撞概率是凹函数。 |
| `Density.lean` | Density.purity_bound 与 Density.four_purity_bound 的纯度修正均为 (1−tr(ρ²))/ln 2 比特。 |
| `DensityCount.lean` | Density.exact_seven、Density.exact_five 是矩阵上的精确最小值。Density.count、Density.count_four 直接数不同的密度矩阵，分别得到 40 与 16。 |
| `Detuning.lean` | `Stability.angle_bound` 同时给出 H、J、K 方向稳定性的上界和下界。 |
| `Mixtures.lean` | `Ensemble.mub` 等结论对任意有限系综的混合概率给出下界。 |
| `GraphEquality.lean` | `grid_eq_iff` 给出所有配置的取等充要条件。全平衡取等态的支撑必须是最大度顶点组成的独立集。 |
| `Rays.lean` | `Rays.classify` 给出清单。`Rays.count` 证明完整五基恰有 40 条最小射线，按实际整体相位取轨道。 |
| `Subsets.lean` | `Rays.entropy_profile` 验证熵值为 1,1,1,2,2 的排列。`Rays.q_four` 与 `Rays.count_four` 证明任删一基的最小值为 5，恰有 16 条最小射线。 |
| `Profile.lean` | `Pauli.mub_eq_iff` 把完整点的取等刻画为精确代数条件。 |
| `Grid.lean` | `qFive_mub` 给出 7 比特的精确最小值。`qFive_grid` 是猜想 5.3 的全部 64 种情形。`grid_remainder` 是更强的逐态估计。`grid_quantized` 证明最小态的每个泡利期望值都在 0 与 ±1 中。 |
| `Matching.lean` | `Matching.four_cycle_regrouping` 在 16 个独立量上证明六点图的四环重组恒等式。`Matching.pure_constraints` 核验纯态的低阶约束。`Matching.matching_nonneg` 独立证明修正项之和非负。 |
| `Pauli.lean` | `Pauli.exact_certificate` 是五组修正项的多项式平方和恒等式。 |
| `Scalar.lean` | `Fourier.scalar` 适用于任意四项概率分布。 |
| `Quad.lean` | `IFJK_ge_four` 与 `qIFJK_ge_four` 证明猜想 4.3。 |
| `Triples.lean` | `qIFJ_ge_three` 与 `qIFK_ge_three` 证明三基下界。`Vertex.triple_remainder` 保留互信息。 |
| `Angles.lean` | `qJ_eq_four_iff` 与 `qK_eq_four_iff` 证明命题 4.1 三个备选条件之并的充要性。 |
| `Quantum.lean` | `quantum_remainder` 给出有限维等距映射的定量 Maassen–Uffink 型界。 |

## 约定

- `State` 为 `Fin 4 → ℂ`。`Normalized` 表示四个模方之和为 1。`H` 的单位为 nat，`info`、`five`、`qFive` 等使用比特。`Real.log 0 = 0` 使熵中零概率项为零。
- 原文的基向量按列排。这里 `Bases.lean` 的矩阵按行计算内积，等于原矩阵的共轭转置。`B` 是原文的 H 基。`F` 使用 `twist x`，`B` 使用 `-cisBar y` 和 `cisBar z`，J、K 使用相应的 `cisBar`。
- `Vertex.V` 是顶点基展开。`Vertex.represent` 对任意归一化复态构造四个系数。Pauli 编号为 `4*i+j`，单量子比特顺序为 I、X、Y、Z。
- `Grid a` 表示 a 属于 πℤ 或 π/2+πℤ。`Pauli.cost a = cos² a` 在这两个集合上分别为 1、0。`maxDegree` 使用四个顶点的闭边数。横坐标 x 取 π/2 模 π。
- 最小值写为归一化纯态上函数值集合的 `sInf`。五基情形用显式顶点达到下界。涉及命题 4.1 的严格不等式另由紧性和最小值可达性处理。

## 取等证明的结构

1. `Profile.lean` 将量子化的四项分布的熵写成精确多项式。结合已证明的余量，下界取等当且仅当 15 个期望值为 0 或 ±1，且同一测量行内没有两个期望值同时非零。
2. `Directions.lean` 与 `Representation.lean` 给出支撑与相对相位的限制，并证明表示的唯一性。在顶点坐标中固定第一个非零振幅，余下非零项只能是它的 ±1 或 ±i 倍。
3. `Catalogue.lean` 包含 4 个单顶点、24 个双顶点和 64 个满支撑标签。`Selection.lean` 经有理数运算逐一核验筛选。普通的 `decide +kernel` 用于小规模的有限计数，未调用原生编译器替代证明。
4. `Rays.lean` 证明从 40 个保留的标签到所有最小射线的一一对应。`Patterns.lean` 计算逐基熵。`Subsets.lean` 通过删除均匀基得到四基结果。`GraphEquality.lean` 将取等条件推广到任意闭边图。
