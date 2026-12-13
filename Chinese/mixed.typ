#import "style.typ": *
#chapter[07 A　混合态加强式][知道纯度，就能定量排除混合态取等]

若测量对象处在混合态，第 1 节的凹性已经给出七比特下界。现在保留凹性估计中的一部分差值。设 $rho$ 为半正定且迹为 1 的四阶密度矩阵，令 $cal(P)=op("tr")(rho^2)$。它是态的纯度，介于 $1/4$ 与 1 之间。

#theorem[纯度修正][对完整的五组互无偏基 $cal(B)$，以及任意 $C in cal(B)$，有
$ sum_(B in cal(B)) H_B(rho) &>= 7 + (1-cal(P))/(ln 2), \
  sum_(B in cal(B), B!=C) H_B(rho) &>= 5 + (1-cal(P))/(ln 2). $
因此达到 7 或 5 的密度矩阵都满足 $cal(P)=1$，即为秩一投影。]

== 经典部分　熵加碰撞概率仍是凹函数

暂时用自然对数。对任意有限概率向量 $p$，定义
$ f(p)=-sum_i p_i ln p_i + sum_i p_i^2. $
沿单纯形内一条线段取 $p(t)=p+t u$，其中 $sum_i u_i=0$。在线段内部，若某坐标为零，则它在整条线段上为零，求导时将它略去。其余坐标给出
$ (dif^2)/(dif t^2) f(p(t))=2 sum_i u_i^2-sum_i (u_i^2)/(p_i(t)) <=0. $
这里用了两个不等式。由 $sum u_i=0$，每个 $2 abs(u_i)<=sum_j abs(u_j)$。两边乘 $abs(u_i)$ 再求和得第一个。第二个是柯西不等式。
$ 2 sum_i u_i^2<=(sum_i abs(u_i))^2 <= sum_i (u_i^2)/(p_i(t)). $
连续性将凹性延伸到线段端点。

== 量子部分　五组碰撞概率之和等于一加纯度

第 3 节的泡利展开对混合态仍成立，只须把 $b_k$ 改成 $op("tr")(rho P_k)$，并把 $rho$ 写在顶点坐标中。此时 $sum_k b_k^2=4 cal(P)-1$，故
$ sum_B sum_j (p_j^B)^2=(5+4 cal(P)-1)/4=1+cal(P). $
对 $rho$ 作谱分解。各纯态分量的五个 $f$ 之和至少是 $7 ln 2+2$。凹性给出
$ (ln 2) sum_B H_B(rho) +1+cal(P)>=7 ln 2+2. $
移项即得第一式。删去任一组至多损失 2 比特，得到第二式。

#theorem[怎样使用][例如纯度为 $0.90$ 时，五组熵和至少为 $7.14426$ 比特。这个估计给出了一个可由纯度计算的修正量。这里没有断言系数 $1/ln 2$ 最优。]

#lean[#raw("Simplex.concave") 验证凹性。#raw("Canonical.purity_bound") 从半正定与归一化条件推出五基强界，#raw("Canonical.four_purity_bound") 处理四基。#raw("Canonical.count") 与 #raw("Canonical.count_four") 直接计数互异的密度矩阵。]
