# 独立复核

## Python 检验

所有脚本合并运行时，按[包根目录的说明](../README.md)使用 check_all.py 即可。下列命令用于逐项复核。使用 Python 3.11 或更新版本，先创建虚拟环境。随附输出由 Python 3.12.14、NumPy 2.5.5 和 SymPy 1.14.0 生成。

~~~bash
python -m pip install -r requirements.txt
python find_squares.py
python exact_certificate.py
python matching_identity.py
python exact_grid.py
python historical_check.py
python density_check.py
python recover_states.py
python continuous_check.py
~~~

- **find_squares.py** 只输入五组三元组，先构造 80 个精确零点。将不同期望值的乘积按泡利标签分成 15 组，每组求一个 80 × 7 矩阵的零空间，选取双项式候选。接着在 8 个独立实振幅上逐项比较多项式，得到倍数 2 和恒等为零的余式。输出见 [discovery_results.txt](discovery_results.txt)。
- **exact_certificate.py** 用 SymPy 从 4 个单量子比特矩阵的两两张量积出发，构造一般复向量的 15 个期望值。对每个多项式使用精确有理系数并展开。预期输出见 [exact_results.txt](exact_results.txt)。
- **matching_identity.py** 从六点完全图的五组匹配出发，在 16 个独立实变量上核对四边形重排，另从态的振幅核对 15 个互补 Pfaffian 及 21 个行内积。输出见 [matching_results.txt](matching_results.txt)。一对相对顶点对应的两种平方根选择只差一个符号。
- **exact_grid.py** 生成 15 个对易三元组的 60 个秩一投影，独立核对 40 个候选的手写清单，并用原文的列矩阵核对 64 种配置。非零概率只取 1、1/2、1/4，因此香农熵也可用有理数精确计算。运行时会重写 [states40.csv](states40.csv) 和 [grid64.csv](grid64.csv)。输出见 [grid_results.txt](grid_results.txt)。
- **historical_check.py** 用精确数对照 [Riccardi 等的预印本第 4 页](https://arxiv.org/pdf/1701.04304v1#page=4)。式 (46) 中第五个矩阵按印刷值计算，第一、第二列的内积为 1/2。按 Scacchetti 第 2.1 节的 K 矩阵，第 3 行第 2 列应为 −i/2，两套矩阵只有此处不同。再对照第 5 页式 (50) 的 12 个取等例及式 (52) 的 24 个取等例，列出其余各态的编号。脚本以秩一投影作比较，去除了整体相位。输出见 [historical_results.txt](historical_results.txt)。
- **density_check.py** 精确计算 400 个重叠模方，在 16 个独立复变量上验证碰撞概率的矩阵恒等式，核对受退极化噪声影响的一个顶点态。再用秩为 1 至 4 的 16,384 个随机密度矩阵检查纯度修正。输出见 [density_results.txt](density_results.txt)。
- **recover_states.py** 自测时遍历从五组标准基中任选四组或五组的全部 240 种排列，每次取一个共同的随机酉变换，并随机重排各基的列、改变各列的相位。在新坐标中恢复取等态，逐组比较两个纯态集合。此外检查四类非法输入。输出见 [recovery_results.txt](recovery_results.txt)。
- **continuous_check.py** 按照原文第 2.1 节的矩阵计算 65,536 个随机纯态在 256 组实角度下的结果，并逐组与四面体表示比较。随后用 60 个候选态和 2,187 组角度交叉检查三基与四基的等号清单，再检查顶点附近的试探态。输出例见 [continuous_results.txt](continuous_results.txt)。浮点误差可随平台而异。抽样只用于查错。

核对所得四种最小熵和依次为 7、6、5、4，比特为单位，对应配置数分别是 1、9、31、23。证明覆盖所有归一化复向量。有限枚举的用途是独立核验清单、精确概率及计数。

### states40.csv

每一行代表一条取等射线。将 A、B、C、D 列的数除以 divide_by 得到顶点基中的归一化复坐标，再左乘中文稿第 2 节的矩阵 V 即为原始坐标。字母 i 表示虚数单位。其余列对应完整互无偏点。对每个基，p0 至 p3 按原文矩阵列的顺序记录精确概率，bits 为该组的香农熵，uniform_bases 列出结果均匀的两组基。例如 R01 在原始坐标下为 (1,−1,−1,−1)/2，五组熵依次为 2、2、1、1、1。

### grid64.csv

前六列 y,z,r,s,t,u 的值为 1 时表示闭边，0 时表示平衡边，分别对应 BC、AD、AB、CD、AC、BD。横角 x 固定为 π/2。degA 至 degD 是四个顶点的闭边度数，max_degree 是其中的最大值。minimum_bits 是五组熵和的最小值。minimizing_rays 是达到这个最小值的纯态射线数。ray_ids 以空格分隔这些射线在 states40.csv 中的编号。对应的测量概率会随配置变化。

## 如何求自己所用坐标中的全部取等态

[recover_states.py](recover_states.py) 只需要四组或五组四维互无偏基。输入为按列排列的复数 NumPy 数组 U，形状为 (4,4,4) 或 (5,4,4)。其中 U[b, :, j] 是第 b 组的第 j 个归一化基向量。下面的命令将标准五基的结果打印出来。

~~~python
from recover_states import REFERENCE, recover
ans = recover(REFERENCE)
print(ans["states"][0])          # (1, -1, -1, -1) / 2
print(ans["bits"][0])            # 2, 2, 1, 1, 1
print(ans["probabilities"][0])   # 第一个态在五组基中的概率
~~~

也可用 numpy.save('bases.npy', U) 保存自己的基，再执行以下命令。输出文件需要使用新文件名。

~~~bash
python recover_states.py bases.npy minima.npz
~~~

使用 ans = numpy.load('minima.npz', allow_pickle=False) 读取。states 的每一行对应一个归一化列向量的四个分量。若 v = ans["states"][m]，相应的密度矩阵为 numpy.outer(v, v.conj())。probabilities[m,b,j]、bits[m,b]、sum_bits[m] 分别给出概率、各组的熵和总熵。输入基及结果的顺序均保留。

程序把第一组基变为坐标基，再调整四个坐标的相位，使第二组基的第一列为 (1,1,1,1)/2。根据分类证明，此时其余基逐列与标准形的某组相差相位及置换。程序用所有重叠模方核对这个对应。transform 是输入坐标到标准坐标的酉变换，basis_labels 是相应的基名。ids 按这个标准坐标使用 states40.csv 的编号，改变基的顺序可能改变编号。四基时只保留在缺少的那组基上有均匀分布的 16 个态。最后取逆变换，直接在原基上核对概率与熵。

这里只用双精度浮点数，输入的正交归一和互无偏条件检验使用绝对容差 1e−9。建议使用 complex128 类型。该程序适用于理论上精确互无偏的基，不能由测量噪声下的近似互无偏推断出精确的最优值或取等态计数。

## Lean 4

项目的工具链、固定依赖、编译与检查步骤见 [Proof/README.md](../Proof/README.md)。前三个日志来自对发布版源码的复核。解压到空目录，仅复用已下载的依赖包和 mathlib 缓存，本项目的 57 个 Physics 子模块均从源码重新构建，89 条声明通过公理审计。随后用 leanchecker 逐个重放子模块。

| 文件 | 对应命令 |
|---|---|
| [clean_build.log](clean_build.log) | lean --version、lake --version、lake build |
| [clean_audit.log](clean_audit.log) | lake env lean Audit.lean |
| [clean_replay.log](clean_replay.log) | bash replay.sh |
| [statements.log](statements.log) | lake env lean ../Verification/Statements.lean |

请在 Proof 目录中运行上述命令。若担心简写掩盖物理前提，先读 [Statements.lean](Statements.lean) 末尾的三个例子。它们用任意列向量组的内积条件、实对数、Born 概率、半正定与迹为 1 直接写出结论。前面的打印命令列出原始矩阵、状态定义及多个定理的类型。脚本通过类型检查，证明本体位于 Proof。

主定理不依赖 Python、抽样算法、数值拟合或外部求解器的输出。公理审计核对 Lean 定理的证明依赖。要判断命题定义是否精确对应物理问题，还应把 Bases.lean、Angles.lean、Edges.lean 的测量定义与原论文逐列比较。
