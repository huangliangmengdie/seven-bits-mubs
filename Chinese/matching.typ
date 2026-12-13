#import "style.typ": *
#let matchPic(pairs) = box(width:72pt,height:73pt)[
  #let ps=((36pt,8pt),(60pt,22pt),(60pt,50pt),(36pt,64pt),(12pt,50pt),(12pt,22pt))
  #for (i,j) in pairs {
    place(top+left,line(start:ps.at(i - 1),end:ps.at(j - 1),stroke:1.7pt+sea))
  }
  #for (i,p) in ps.enumerate(){
    place(top+left,dx:p.at(0)-6.4pt,dy:p.at(1)-6.4pt,
      circle(radius:6.4pt,fill:pale,stroke:.45pt+hair)[#align(center+horizon)[#sansfont(size:8pt,wt:"bold")[#(i+1)]]])
  }
]
#chapter[06 A　图论解释][把十五个泡利算符放在六个点之间]

前一页靠代数展开完成了证明。下面用一张六点完全图 $K_6$ 解释平方和的来源。这里的六个点只用于标记泡利算符，与第 2 节表示量子态坐标的四个顶点分开。两量子比特泡利算符与六点配对的几何背景见文献 8。

== 一组测量对应一组完美匹配

把偏置作为实反对称矩阵 $A$ 的元素。对角线下方的星号由 $A_(j i)=-A_(i j)$ 确定。
$ A=mat(0,-b_12,b_8,b_5,b_6,b_7;
  ∗,0,-b_4,b_9,b_10,b_11;
  ∗,∗,0,b_13,b_14,b_15;
  ∗,∗,∗,0,-b_3,b_2;
  ∗,∗,∗,∗,0,-b_1;
  ∗,∗,∗,∗,∗,0). $
把 $A_(i j)$ 放到边 $i j$ 上，方向反转时变号。第 3 节的五行各占三条不相交的边。每个点在一组里只出现一次，而每条边在五组里也只出现一次。

#let ms=(((5,6),(2,3),(1,4)), ((1,6),(2,5),(3,4)), ((1,5),(2,4),(3,6)), ((4,6),(1,2),(3,5)), ((4,5),(1,3),(2,6)))
#grid(columns:(1fr,)*5,gutter:4pt,..ms.enumerate().map(((i,pairs))=>align(center)[
  #matchPic(pairs)
  #v(2pt)
  #sansfont(wt:"bold")[#("IFHJK".at(i))]
]))
#caption[图 3　六点完全图的一因子分解。五张图的 15 条边恰好给出表 1 的全部泡利编号。]

== 纯态带来两个低阶等式

令 $(i,j,k,l,u,v)$ 为 $1,...,6$ 的任一排列，其符号为 $epsilon$。对单位纯态有
$ A A^top=I_6, quad
  epsilon A_(u v)= A_(i j) A_(k l)-A_(i k) A_(j l)+A_(i l) A_(j k). $
右边是一个四阶反对称矩阵的 Pfaffian。可直接用第 6 节的振幅公式核对，每个等式最多涉及实振幅的四次幂。另一个核对法只用到 Schmidt 分解。

把 $A$ 写成 $mat([r]_times,T; -T^top,[s]_times)$，其中 $r,s$ 是两个局域 Bloch 向量，$[r]_times v=r times v$，$T$ 为 $3 times 3$ 关联矩阵。局域酉变换给出两个三维旋转，$A$ 相应地受一个六维保向正交矩阵的合同变换。对 Schmidt 态 $cos theta |00 chevron.r + sin theta |11 chevron.r$，只有 $A_12=A_45=-cos 2theta$、$A_14=-A_25=sin 2theta$、$A_36=1$ 可能非零（只列上三角）。故 $A A^top=I_6$，且 $op("Pf")(A)=1$。

这两个性质在上述变换下保持。对 $op("Pf")(A)^2=det A$ 的独立上三角变量 $A_(u v)$ 求偏导，再代入 $A^(-1)=-A$ 与 $op("Pf")(A)=1$。左侧给出互补四阶 Pfaffian 的两倍并带排列符号，右侧给出 $2 A_(u v)$，于是得到第二个等式。

#lean[#raw("Matching.pure_constraints") 直接验证所需 15 个互补子式和 15 个不同行的正交关系。Schmidt 分解及 Pfaffian 的解释供阅读，形式化不需要这两个结果。]
#pagebreak()
#chapter[06 B　图论解释][沿四边形重排，平方自动出现]

一组匹配的三条边记为 $i j,k l,u v$。由前一页的带符号矩阵，各行三次乘积满足
$ P=epsilon A_(i j) A_(k l) A_(u v). $
这点可以逐行核对。例如 $J$ 的边为 $46,12,35$，排列符号为负，而 $A_12=-b_12$，故 $P=b_2 b_12 b_14$。公式对每条边的定向和三条边的排列均不敏感。

== 将每个三次项拆成两个四边形

在一组匹配里，将 $T=3P-Q$ 写成三个 $P-A_(i j)^2 A_(k l)^2$ 的和，每次轮换留下一条边 $u v$。用互补子式替换 $epsilon A_(u v)$ 得
$ P-A_(i j)^2 A_(k l)^2
  = A_(i j) A_(k l)(A_(i l) A_(j k)-A_(i k) A_(j l)). $
右边两个单项式都由四边形的四条边组成。对固定的两个点 $r,s$，记
$ t_w^(r s)=A_(r w)A_(s w). $
于是上式右边等于 $-t_j^(i k)t_l^(i k)-t_j^(i l)t_k^(i l)$。每个乘积可以从两对相对顶点看，例如 $t_j^(i k)t_l^(i k)=t_i^(j l)t_k^(j l)$。把两种看法各记一次，左边的总和就要乘 2。

== 固定一对相对顶点

现在固定 $u,v$，简称 $t_w=t_w^(u v)$。与 $u v$ 同属一组匹配的另两条边记为 $a b$ 和 $c d$。在另外四个点中，任选两个 $w,z$，余下两点之间的边唯一决定了包含它的匹配。考察这个匹配在 $u,v,w,z$ 上选了哪两条边。

- 若选的是 $u v$ 与 $w z$，上式中的两个四边形都把 $u,v$ 作为相邻点，故不计入本组。这恰好排除了 $w z=a b$ 或 $c d$。
- 若选了另两种配对之一，就有且只有一个四边形以 $u,v$ 为相对顶点，贡献 $-t_w t_z$。

余下的四种选择正好是从 $a,b$ 中选一点，再从 $c,d$ 中选一点。因此这组的总贡献为
$ -(t_a+t_b)(t_c+t_d)=(t_a+t_b)^2 . $
最后一步只用了 $A$ 的第 $u$ 行与第 $v$ 行正交，即 $t_a+t_b+t_c+t_d=0$。

#theorem[再得引理 2][遍历所有 $binom(6,2)=15$ 对相对顶点，恰得 $2 sum T=sum_(u<v)(t_a+t_b)^2$。例如对 $u v=56$，选 $a b=14$，就有 $t_1+t_4=b_6 b_7-b_2 b_3$。平方后正是第 6 节表中第一项。另选同组的 $23$ 只改变整体符号。]

#lean[#raw("Matching.four_cycle_regrouping") 对独立变量验证重组。#raw("Matching.matching_nonneg") 从低阶纯态等式重新得到非负性，不调用第 6 节的八次恒等式。#raw("matching_identity.py") 可单独运行。]
