# 四维互无偏测量的熵不确定性

**主结论**　对同一四维量子态的独立副本，分别用五组两两互无偏的正交基作投影测量。五组结果的香农熵之和最小为 7 比特。忽略整体相位后，达到下界的纯态恰有 40 条射线。若直接从任意四组两两互无偏基出发，最小值为 5 比特，达到下界的纯态恰有 16 条射线。

两条下界还能同时加上 (1−tr(ρ²))/ln 2 比特。因此以上纯态已经穷尽所有达到 7 或 5 的密度矩阵。这个修正量的系数未作最优性断言。

这是研究工作稿，未经同行评审。数值 7 已见于 [Riccardi 等，2017，式 (51)](https://arxiv.org/abs/1701.04304)。[Scacchetti，arXiv:2612.00039v1，第 8 节](https://arxiv.org/pdf/2612.00039v1#page=28) 将解析证明列为开放问题。这里提供下界证明、取等分类与若干相关结果。文献检索无法排除其他独立或在先证明。

## 阅读顺序

1. [中文研读稿](QuantumEntropy-CN.pdf) 的第 1 至第 8 节是独立课题。第 2 A、2 B 节由任意四组或五组互无偏基推导标准形。第 4 至第 6 节给出四项概率估计、十五平方恒等式和主证明。第 6 A、6 B 节从六点完全图的完美匹配解释平方和。第 7 A 节介绍混合态的纯度修正。第 9 节以后研究连续角度下的三基、四基与五基问题。
2. [英文论文](SevenBits.pdf) 共十四页，正文讨论七比特、取等分类、纯度和猜想 5.3。附录讨论连续角度下的三基与四基界、命题 4.1 的逆命题和五基稳定性。
3. [Lean 项目](Proof/README.md) 提供已锁定工具链与依赖的证明源码。完整构建需要网络下载缓存。仓库省略工具链、依赖的源码和编译产物。
4. [独立复核](Verification/README.md) 包括平方和的重新发现、两条证明的精确复算、60 个投影和 64 个配置的枚举、浮点交叉检查及 Lean 日志。可直接查阅 [40 个态的坐标与概率](Verification/states40.csv) 和 [64 种配置的最小值与取等态编号](Verification/grid64.csv)。还可将自己的测量基输入 [recover_states.py](Verification/recover_states.py)，直接求出所有取等态。

想直接检查主定理，可打开 [Statements.lean](Verification/Statements.lean) 中的 Arbitrary 部分。最后三个例子从按列排列的任意互无偏基出发，使用半正定、迹为 1 的密度矩阵与 Born 概率，直接写出两个最小值、取等计数和五基纯度修正。也可直接查看 [Lean 输出的定义和定理类型](Verification/statements.log)。

## 一次复核

在仓库根目录和 Python 3.11 或更新版本的虚拟环境中运行下列命令。程序检查文件校验和，再在临时目录中运行八个脚本，重新生成两份数据表并逐项比对。

~~~bash
python -m pip install -r Verification/requirements.txt
python Verification/check_all.py
~~~

安装 elan、Git 后，可先在 Proof 目录运行 `lake exe cache get` 下载依赖缓存。再回到包根目录，用 `python Verification/check_all.py --lean` 一并构建 Lean 项目、审计公理并检查列向量形式的命题。若还想用 leanchecker 重放每个本地模块，可将 `--lean` 改为 `--replay`，需要 Bash。只检查 Lean 时见 [Proof 说明](Proof/README.md)。

## 验证边界

| 结论 | Lean 4 中的入口，均在 Physics 命名空间 |
|---|---|
| 从任意四组或五组互无偏基推导标准形 | Canonical.classification |
| 任意五基和四基的最小值、取等矩阵数量 | Canonical.exact_seven、Canonical.exact_five、Canonical.count、Canonical.count_four |
| 取等时为秩一、五基的熵分布 | Canonical.rank_one、Canonical.rank_one_four、Canonical.entropy_profile |
| 任意五基和四基的纯度修正 | Canonical.purity_bound、Canonical.four_purity_bound |
| 四项概率估计与两种平方和证明 | Fourier.scalar_strong、Pauli.exact_certificate、Matching.matching_nonneg |
| 20 个测量向量之间的所有重叠模方 | Density.overlaps |
| 标准形上密度矩阵的纯度修正 | Density.purity_bound、Density.four_purity_bound |
| 标准形上密度矩阵的最小值和取等计数 | Density.exact_seven、Density.exact_five、Density.count、Density.count_four |
| 64 种配置的最优值 7−Δ，包括完整五基 | qFive_grid、qFive_mub、grid_strong |
| 全部配置的纯态取等充要条件 | grid_eq_iff |
| 五基 40 条纯态射线，熵值为 1,1,1,2,2 的排列 | Rays.classify、Rays.count、Rays.entropy_profile |
| 任意删去一基后的精确最小值及 16 条最小射线 | Rays.q_four、Rays.count_four |
| 任意角度的三基与四基下界 | qIFJ_ge_three、qIFK_ge_three、qIFJK_ge_four |
| 命题 4.1 的必要性与充分性 | qJ_eq_four_iff、qK_eq_four_iff |
| 五基在三个方向的稳定性 | Stability.angle_bound |
| 一般等距映射的定量双基界 | quantum_remainder |
| 任意有限纯态系综的熵下界 | Ensemble.mub、Ensemble.grid、Ensemble.stability 等 |

任意四组或五组基的定理只要求组内正交归一、异组重叠模方为 1/4。所需分类结论已见 [Brierley、Weigert、Bengtsson，式 (32)](https://arxiv.org/abs/0907.4097)。项目在 Lean 中独立推导了这一结论，并核对了换坐标对密度矩阵、纯度与各组熵的作用。

涉及连续角度和离散配置的问题用 Scacchetti 的七角度矩阵族。对这些参数的下界还用有限纯态系综验证了混合版本。第 11 节的混合态互信息加强式与第 18 至 20 节的渐近和取等分析是纸面推导。

## 重建文稿

中文源文件在 Chinese 目录。安装 Typst 0.15.2、Noto Serif CJK SC、Noto Sans CJK SC 和 DejaVu Sans 字体后，可在包根目录运行以下命令。

~~~bash
typst compile Chinese/main.typ QuantumEntropy-CN.pdf
~~~

也可通过 Python 的 typst==0.15.2 编译器构建，仍需上述系统字体。

~~~bash
python -c "import typst; typst.compile('Chinese/main.typ', output='QuantumEntropy-CN.pdf')"
~~~

英文源文件在 Manuscript 目录。安装带有 mathpazo、microtype、booktabs、tikz 和 hyperref 的 TeX Live 后，在包根目录执行以下命令。

~~~bash
mkdir -p build
pdflatex -halt-on-error -output-directory=build Manuscript/seven.tex
pdflatex -halt-on-error -output-directory=build Manuscript/seven.tex
~~~

构建所得文件是 build/seven.pdf。各篇工作所用的外部文献和原始结果位置详见中文稿第 21 节。

## 完整性核验

下载后，可在本目录运行下列命令。

~~~bash
sha256sum -c SHA256SUMS
~~~

## 署名与许可

这是 AI 辅助完成的研究预印本。OpenAI Codex 参与文献检索、证明推导、文稿撰写、形式化和独立复算脚本的编写。未指定个人作者和机构。引用时请注明标题和仓库提交号。

代码适用 [MIT 许可](LICENSE)。文稿、文稿源码、图表、原创研究数据及说明文字在贡献者有权授权的范围内适用 [CC BY 4.0](LICENSES/CC-BY-4.0.txt)。第三方文献与依赖项保留原有权利。
