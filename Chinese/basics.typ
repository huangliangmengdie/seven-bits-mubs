#import "style.typ": *
#chapter[01　问题与约定][五次测量的熵为什么要相加]

一次投影测量由一组正交归一向量 $B=(b_0,..., b_3)$ 给出。态为 $psi in CC^4$，且 $sum_j abs(psi_j)^2=1$。得到第 $j$ 个结果的概率和测量熵为
$ p_j^B=abs(chevron.l b_j\, psi chevron.r)^2, quad H_B(psi)=-sum_(j=0)^3 p_j^B log_2 p_j^B. $
令 $0 log_2 0=0$。对每组基使用单独制备的副本，避免先前测量对后续结果的扰动。每一组内部的概率和为 1，熵用比特计，介于 0 和 2 之间。

#theorem[优化目标][给定基的集合 $T$，求 $q_T=min_(norm(psi)=1) sum_(B in T) H_B(psi)$。五组全取时简记为 $q$。紧性和熵的连续性保证最小值可达。]

== 纯态足以决定混合态下界

任意密度矩阵都可写成 $rho=sum_k lambda_k |psi_k chevron.r chevron.l psi_k |$，其中 $lambda_k>=0$ 且 $sum_k lambda_k=1$。Born 概率对 $rho$ 线性，而 $-p log_2 p$ 是凹函数。于是
$ sum_(B in T) H_B(rho) >= sum_k lambda_k sum_(B in T) H_B(psi_k) >= q_T. $
这一点也解释了为什么直接平均不同纯态的熵可能低估实验实际观测到的熵。

== 两种简单下界能走多远

若两组基满足 $abs(chevron.l b_i\, c_j chevron.r)^2=1/4$，就称它们互无偏。Maassen–Uffink 关系给出 $H_B+H_C>=2$。五组两两互无偏时，把十个成对不等式相加，只能得到五组熵和至少为 5。

利用更多信息可以改善它。记重复测量两个独立副本得到相同结果的概率为 $P_B=sum_j (p_j^B)^2$。完整五基满足 $sum_B P_B=2$，下文将从泡利展开直接证明。由 Jensen 不等式，
$ sum_B H_B >= sum_B (-log_2 P_B) >= 5 log_2 (5/2) approx 6.60964 . $
Sánchez-Ruiz 用熵关于碰撞概率的分段线性下界（文献 9），将结果改善为 $2+3 log_2 3 approx 6.75489$。这些估计只保留了各分布的二阶信息。

== 需要多保留什么

一个四项分布有三个独立的实参数。把四个结果标为两个比特，取两个比特及其奇偶性的期望值，就得到三个有符号的数。碰撞概率只看它们的平方和。接下来的证明还保留了三个数的乘积，这个乘积的符号很重要。

#lean[系综的组合概率见 #raw("Ensemble.outcome")，凹性见 #raw("Ensemble.jensen")，五基的混合态下界见 #raw("Ensemble.mub")。谱分解和矩阵上的纯度修正见第 7 A 节。]
#pagebreak()
#chapter[02　几何表示][把四维态放到四面体的顶点上]

取 Scacchetti 原文式 (18) 的实正交基 $V=(v_A,v_B,v_C,v_D)$。在这个基中，依次把四个顶点标成 $00,01,10,11$，于是四维空间也可以看作两个量子比特。
$ V=1/2 mat(1,1,1,1; -1,1,1,-1; -1,-1,1,1; -1,1,-1,1), quad
  psi=V mat(a;b;c;d), quad abs(a)^2+abs(b)^2+abs(c)^2+abs(d)^2=1. $

== 六条边正好分成三组匹配

#grid(columns:(116pt,1fr),gutter:12pt,align:horizon,
  align(center)[#graph(0,nodes:true)],
  [#table(columns:(.8fr,1.3fr,1.3fr),[测量基],[第一条边],[第二条边],
  [$H$],[$B C$　角 $y$],[$A D$　角 $z$],
  [$J$],[$A B$　角 $r$],[$C D$　角 $s$],
  [$K$],[$A C$　角 $t$],[$B D$　角 $u$])]
)
#caption[图 2　每条边表示一个二维子空间，每组匹配由两条没有公共端点的边组成。]

设一条边两端的顶点振幅为 $a,b$，角度为 $alpha$。忽略结果次序后，两个输出振幅为
$ 1/2 ((a+b) plus.minus e^(-i alpha)(a-b)). $
两者的概率和为 $mu=abs(a)^2+abs(b)^2$。当 $alpha in pi ZZ$，这次测量直接区分两个顶点，称为*闭边*。当 $alpha in pi/2+pi ZZ$，测量向量等价于 $(v_P plus.minus i v_Q)/sqrt(2)$，称为*平衡边*。一般角度在两者之间连续变化。

== 另两组基

将原计算基 $I$ 的列记为 $e_0,...,e_3$，将 $F$ 的列记为 $f_0,...,f_3$。在 $V$ 坐标里，$I$ 给出偶数个负号的符号向量除以 2，整体反号视为同一向量。在 $x=pi/2 mod pi$ 时，$F$ 对应奇数个负号。任意 $x$ 时，$F$ 的四个输出振幅可按两对书写为
$ 1/2 ((a+d) plus.minus i e^(-i x) (b-c)), quad
  1/2 (-(a-d) plus.minus (b+c)). $
这里允许将个别振幅整体乘以相位。四个概率不受影响。完整互无偏点取 $x,y,z,r,s,t,u$ 全部等于 $pi/2$。猜想 5.3 则固定 $x=pi/2$，让六条边各自选择闭合或平衡。

#theorem[可达性预告][取 $psi=v_A$，则 $I,F$ 两组各得 2 比特。在完整点，经过 $A$ 的三条边各给出两个等概率结果，共 3 比特。这已经给出 $q<=7$，剩下要证明所有态都不低于 7。]

#lean[原始矩阵在 #raw("Bases.lean") 中按共轭转置写成测量映射。#raw("Vertex.represent") 验证坐标覆盖，#raw("Pauli.five_as_edges") 将原矩阵的熵和化为逐边公式。]
