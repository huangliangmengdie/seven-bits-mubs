#import "style.typ": *
#chapter[21　文献定位][哪些结论已有，哪些步骤在这里补上]

#theorem[研究边界][数值 7 及一批达到 7 的态在 2017 年已有文献记录。这里的主要工作是补上对所有态成立的下界证明，给出带余量的形式，并用它确定全部取等态。*工作稿未经同行评审，也没有经过完整的优先权调查。*]

== 可逐页核对的出处

#let paper(id) = link("https://arxiv.org/abs/" + id)[arXiv:#id]
#let ref(n,body) = block(above:7pt,below:7pt)[
  #set par(leading:.56em,justify:false)
  #grid(columns:(21pt,1fr),gutter:3pt,
    sansfont(wt:"bold",fill:sea)[#n],body)
]
#ref([1])[S. Scacchetti. _Entropic uncertainty for three, four and five bases of the Brierley–Weigert–Bengtsson family in dimension four._ #paper("2612.00039v1")，2026 年 11 月。#link("https://arxiv.org/pdf/2612.00039v1#page=28")[第 28 页第 8 节]列出开放问题。基矩阵见第 2.1 节，顶点基见式 (18)，64 点见表 3。上述编号和问题状态均以此版本为准。]

#ref([2])[A. Riccardi, C. Macchiavello, L. Maccone. _Tight entropic uncertainty relations for systems with dimension three to five._ Phys. Rev. A *95*, 032109 (2017). #paper("1701.04304")。第 III B 节式 (51) 是七比特关系，式 (52) 给出取等例子。数值方法见附录 A。]

#ref([3])[L. Serino 等. _Experimental entropic uncertainty relations in dimensions three to five._ #paper("2507.05025") (2025)。表 I 列出四维的数值，文中以光学测量检验熵关系。实验能检验选定的制备与读出，普遍下界还需要数学证明。]

#ref([4])[S. Brierley, S. Weigert, I. Bengtsson. _All mutually unbiased bases in dimensions two to five._ Quantum Inf. Comput. *10*, 803–820 (2010). #paper("0907.4097")。第 3 节式 (32) 给出四维分类。]

#ref([5])[H. Maassen, J. B. M. Uffink. _Generalized entropic uncertainty relations._ Phys. Rev. Lett. *60*, 1103–1106 (1988). #link("https://doi.org/10.1103/PhysRevLett.60.1103")[doi.org/10.1103/PhysRevLett.60.1103]。]

#ref([6])[K. Abdelkhalek 等. _Optimality of entropic uncertainty relations._ #paper("1509.00398") (2015)。定理 IV.1 给出两基等号的支撑、模长及相位条件。]

#ref([7])[W. K. Wootters. _Entanglement of formation of an arbitrary state of two qubits._ Phys. Rev. Lett. *80*, 2245–2248 (1998). #paper("quant-ph/9709029")。式 (8) 的函数与第 10 节的 $G$ 一致。]

#ref([8])[A. Muller, M. Saniga, A. Giorgetti, H. de Boutray, F. Holweck. _Multi-qubit doilies: Enumeration for all ranks and classification for ranks four and five._ #paper("2206.03599v2") (2022)。第 2 页图 1 对照六点配对及双量子比特泡利几何。第 6 B 节的熵修正项重排在本文推导。]

#ref([9])[J. Sánchez-Ruiz. _Improved bounds in the entropic uncertainty and certainty relations for complementary observables._ Phys. Lett. A *201*, 125–131 (1995). #link("https://doi.org/10.1016/0375-9601(95)00219-S")[doi.org/10.1016/0375-9601(95)00219-S]。四维旧下界的具体数值亦见文献 1 引言。]

== 对照 2017 年的取等例子

#link("https://arxiv.org/pdf/1701.04304v1#page=4")[文献 2 预印本 v1] 的式 (46) 有一处符号差异。照印刷值抄写，$M_5$ 前两列的内积为 $1/2$。文献 1 的 $K$ 将第 3 行第 2 列写作 $-i/2$，此时五组基确实两两互无偏。本文采用后者。

前四基在式 (50) 列出的 12 条射线之外，还有 $(1,i s,i t,s t)^"T"/2$，其中 $s,t in {1,-1}$。这四个态在五组基上的熵依次为 $2,1,1,1,2$。五基的式 (52) 列出 24 条射线，另有 16 条在第一组基上分布均匀。#raw("historical_check.py") 在原始坐标中逐一比较投影。

== 任意互无偏基与原文参数族

文献 4 已经给出四维分类。第 2 A、2 B 节单独证明本题所需的部分，先化简一对基，再用顶点坐标的支撑大小限制其余各组。Lean 对任意四组或五组基只假设同组正交归一、不同组重叠模方为 $1/4$。对连续角度的结果仍使用文献 1 中指定的七角度族。

#lean[#raw("Canonical.classification")、#raw("Canonical.exact_seven") 与 #raw("Canonical.exact_five") 不调用外部分类结论。文献 4 给出历史来源。Lean 能检查数学证明，首创性仍须依靠文献调查。]
#pagebreak()
#chapter[22　复核路线][怎样独立检查这份结果]

== 第一步　核对问题的定义

先对照文献 1 第 2.1 节与 #raw("Proof/Physics/Bases.lean")。论文将基向量排成列，Lean 将测量写成线性作用，故应读作原矩阵的共轭转置。原文 $H$ 基在代码里叫 #raw("B")。#raw("Angles.lean") 中的 #raw("twist x") 表示 $-i exp(-i x)$。#raw("Vertex.lean") 中 #raw("V") 定义了中间坐标。

#table(columns:(1.8fr,2.8fr),
 [要检查什么],[Lean 中的入口（命名空间 #raw("Physics")）],
 [标量熵界与平方和],[#raw("Fourier.scalar_strong")，#raw("Pauli.exact_certificate")],
 [六点图上的第二条证明],[#raw("Matching.matching_nonneg")],
 [五基强下界],[#raw("Pauli.complete_strong")，#raw("grid_strong")],
 [七比特和全部 64 点],[#raw("qFive_mub")，#raw("qFive_grid")],
 [任意五基最小值与计数],[#raw("Canonical.exact_seven")，#raw("Canonical.count")],
 [任意四基最小值与计数],[#raw("Canonical.exact_five")，#raw("Canonical.count_four")],
 [纯度修正与取等熵型],[#raw("Canonical.purity_bound")，#raw("Canonical.entropy_profile")],
 [闭边图的取等充要条件],[#raw("grid_eq_iff")],
 [三基和四基],[#raw("qIFJ_ge_three")，#raw("qIFK_ge_three")，#raw("qIFJK_ge_four")],
 [命题 4.1 的反向与正向],[#raw("qJ_eq_four_iff")，#raw("qK_eq_four_iff")],
 [五基角度稳定性],[#raw("Stability.angle_bound")],
 [有限系综],[#raw("Ensemble.mub")，#raw("Ensemble.grid") 等],
)

== 第二步　从源码构建

安装 elan 和 Git。进入含 #raw("lakefile.toml") 的 #raw("Proof") 目录，依次执行
#block(fill:pale,inset:9pt,width:100%)[
  #raw("lake exe cache get\nlake build\nlake env lean Audit.lean\nbash replay.sh",block:true)
]
第一行下载 mathlib 缓存。最后一行可选，使用 Lean 内核逐个重放本地模块。依赖由清单锁定，Lean 与 mathlib 使用 v4.36.0。审计输出中应仅出现 #raw("propext")、#raw("Classical.choice")、#raw("Quot.sound")。完整包的 #raw("Verification") 目录含构建和审计日志。

== 第三步　不用 Lean 复算关键恒等式

在 #raw("Verification") 中安装 #raw("requirements.txt") 里的 Python 依赖。#raw("find_squares.py") 从有理样本重新找出十五个平方。#raw("exact_certificate.py") 从张量积核对多项式。#raw("matching_identity.py") 用六点图重做推导。#raw("exact_grid.py") 核对取等态与配置表。#raw("recover_states.py") 将清单变换到任意给定的互无偏基。#raw("density_check.py") 验证纯度恒等式。#raw("continuous_check.py") 用浮点数交叉检查随机角度、各类取等例子与第 18 节的试探态。

#theorem[适合本科课题的范围][第 1 至第 8 节已经构成一个独立题目。建议着重解释为什么单组 $2-S$ 估计失败、怎样找到有符号修正，以及如何把五个修正合成平方和。后面的连续角度问题可以独立研读。]

#lean[正式使用前应自行复核证明与原始文献，并遵守所在院校对研究署名、生成式人工智能辅助和学术诚信的要求。这里提供推导与可复现材料，供进一步研究使用。]
