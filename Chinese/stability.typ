#import "style.typ": *
#chapter[17　五基稳定性][三个方向的角度偏差都能被检测]

给定顶点 $nu$，写 $alpha_M(nu)$ 为匹配 $M in {H,J,K}$ 经过该点的边角。定义角度到最近闭边的距离 $delta(alpha)=arccos abs(cos alpha) in [0,pi/2]$，再令
$ d_star=min_nu max_(M in {H,J,K}) delta(alpha_M(nu)), quad
g(z)=h_2(sin^2(z/2))=h(cos z). $
$d_star$ 的几何意义是，至少要允许每条边各调整多大角度，才能让某个顶点的三条边同时闭合。

#theorem[定理][对全部七个实角度，五基最小熵满足
$ g(d_star /2)<=q-4<=3g(d_star). $
特别地，$q=4$ 恰当 $d_star=0$。这个估计同时覆盖原文第 5.1 节提出的 $H$ 方向。]

取实现 $d_star$ 的顶点态。$I,F$ 各有 2 比特，其余三组分别给出 $g(delta(alpha_M(nu)))$。由于 $g$ 在 $[0,pi/2]$ 上递增，得到上界。

== 小熵迫使三条边相交

令 $epsilon=sum_B H_B(psi)-4$。分别删去 $H,J,K$，第 12 至第 15 节的三个四基界说明 $H_H,H_J,H_K$ 都不超过 $epsilon$。若 $epsilon< g(d_star/2)$，令
$ C=cos(d_star/2)>=1/sqrt(2), quad r=(1+C)/2 . $
三组各有一个概率严格大于 $r$。因为若最大概率不超过 $1/2$，熵至少是 1。若介于 $1/2$ 和 $r$ 之间，合并其余各项，熵至少是 $h_2(r)=g(d_star/2)$。

选出这三个最大概率所在的边，每条边的总质量也都超过 $r$。三条边分别来自三个匹配，必构成一颗星或一个三角形。三角形的三条边质量相加最多为 2，而 $3r>2$，故三条边有公共顶点 $nu$。

== 单个大概率给出角度界

任取选中的一条边，记公共端点和另一端点的振幅为 $A,B$。其他两条边都不含第二个端点，所以 $abs(B)^2<1-r$。设该结果的振幅是 $u A+v B$，$abs(u)^2+abs(v)^2=1$。记 $U=abs(u)$。对 $(sqrt(U),sqrt(1-U))$ 和 $(sqrt(U)abs(A),sqrt(1+U)abs(B))$ 用柯西不等式，有
$ r<abs(u A+v B)^2<=U(abs(A)^2+abs(B)^2)+abs(B)^2<U+1-r. $
于是 $U>2r-1=C$。由第 2 节的振幅公式，$U<=cos(delta(alpha)/2)$。三条边均有 $delta(alpha)<d_star$，与定义矛盾。#h(1fr)$square$

#lean[大概率对应的三条边必有公共顶点，见 #raw("Stability.common_star")。两侧估计及半角换算见 #raw("qFive_stability") 与 #raw("Stability.angle_bound")。有限系综的下界见 #raw("Ensemble.stability")。]
#pagebreak()
#chapter[18　局部渐近式][为什么主项系数是三分之二]

可以进一步询问，当三个角度都接近闭合时，允许量子态也随之调整，能比固定在顶点好多少？记
$ D_nu=sum_(M in {H,J,K}) sin^2(delta(alpha_M(nu))/2), quad D=min_nu D_nu . $

#theorem[解析推论][当 $D$ 从正侧趋于零时，
$ q-4=2/3 D log_2(1/D)+O(D). $
余项常数可以取得与全部七个角度无关。此节只使用解析推导。]

== 三个正交方向的最小二乘问题

固定一个顶点，记其单位向量为 $v$。在每条入射边上选与 $v$ 最接近的测量列，调整整体相位后写成
$ u_j=sqrt(1-norm(s_j)^2) v+s_j, quad j=1,2,3 . $
每个 $s_j$ 都沿该边的另一个顶点，三者两两正交，且 $sum_j norm(s_j)^2=D_nu$。写 $psi=sqrt(1-norm(w)^2) v+w$，其中 $w perp v$。当 $norm(w)^2+D_nu=O(D)$ 时，展开内积得
$ lambda_j=1-abs(chevron.l u_j\, psi chevron.r)^2=norm(w-s_j)^2+O(D^2). $
令 $bar(s)=(s_1+s_2+s_3)/3$。配方后得到关键等式
$ sum_j lambda_j=3 norm(w-bar(s))^2+2/3 D_nu+O(D^2). $

== 上界

取 $D_nu=D$ 的顶点，并令 $w=bar(s)$。对一组四项分布，若指定结果的概率为 $1-lambda$，则其熵在 $h_2(lambda)$ 与 $h_2(lambda)+lambda log_2 3$ 之间。对 $0<=lambda<=C D$，两端都等于 $lambda log_2(1/D)+O(D)$，因为 $z log z$ 在 $[0,C]$ 上有界。三组相加，再用 $H_I+H_F<=4$，就得到所需上界。

== 下界

对任意最小态，第 17 节给出每个边测量的熵均为 $O(D log(1/D))$，因此各最大概率的损失 $lambda_j$ 都是 $O(D)$。具体地，$h_2(lambda_j)<=C D log_2(1/D)$，而对足够小的 $D$，$h_2(2 C D)>C D log_2(1/D)$。利用 $[0,1/2]$ 上的单调性即可。

三条大概率边必有公共顶点，且每个其他顶点的质量为 $O(D)$。故 $norm(w)^2=O(D)$。每列与最小态的距离调整相位后都是 $O(sqrt(D))$，所以与该顶点的距离也是 $O(sqrt(D))$，这说明所选列确为近列且 $D_nu=O(D)$。配方给出 $sum_j lambda_j>=2D/3-O(D^2)$。

最后，$I,F$ 在顶点上都均匀，当前各概率偏离 $1/4$ 至多 $O(sqrt(D))$。由 $ln z<=z-1$，其各自熵亏损 $2-H<=4 sum_i (p_i-1/4)^2/ln 2=O(D)$。合并即得下界。#h(1fr)$square$

#lean[本节在上一节三条四基不等式的基础上推导渐近系数。小量估计与余项尚未在 Lean 中验证。附带数值脚本检查试探态和主项的比例。]
