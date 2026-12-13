# Graffiti.pc #384b · 顶点三角形计数与二重支配

**已证 $t\le16$ 及 $t\ge21$。若有反例，可以取一张 $n=t=17$ 或 $n=t=19$ 的反例。** 其中 $t$ 是顶点三角形计数的不同取值数。新证明对所有 $k\ge10$ 使用同一个局部预染表，证明了图中只要出现至少 $2k$ 种不同正计数，就能同时删去 $k+1$ 点。原题的 18、20 档仍通过归约处理，尚未逐档排除。[统一证明与核验范围](research/graph_bound/t21.md) · [局部表](research/graph_bound/anchor.md) · [二十一档](research/graph_bound/anchor21.md) · [先前的抽样证明](research/graph_bound/README.md)

**$t=17$ 时，最高计数 $M\ge29$ 就能同时删九点。** 最高计数恰为 29 且由原图的十度、十一度或十二度点取得时，各有一张图最多只能删九点。若 $t=17$ 有反例，可取 $n=17$ 且 $17\le M\le28$ 的一例。[29 档证明和取等例图](research/t17/m29.md) · [30 档](research/t17/m30.md) · [至少 31 的证明](research/t17/q12_exterior.md) · [剩余条件](research/t17/README.md)

**English abstract.** Let $t$ be the number of distinct vertex triangle counts, including zero when present. This research note proves the required bound for $t\le16$ and $t\ge21$. In particular, for every $k\ge10$, any finite simple graph with at least $2k$ distinct positive triangle counts admits $k+1$ simultaneous deletions, each deleted vertex retaining two neighbours. If the conjecture fails, there is a counterexample with $n=t\in\{17,19\}$. The full conjecture remains open. The proof combines graph arguments with finite calculations. Lean checks selected statements and numerical implications. [Uniform proof](research/graph_bound/t21.md) · [Local table](research/graph_bound/anchor.md) · [Maximum 29 at $t=17$](research/t17/m29.md)

原猜想属于 *Written on the Wall II*。若 $t$ 是各顶点所经过的三角形数的不同取值数，猜想要求在任意 $n>2$ 的有限连通简单图中至少能同时删去 $\lceil t/2\rceil$ 个顶点。等价地，二重支配数满足 $\gamma_2(G)\le n-\lceil t/2\rceil$。本仓库记录使用 Codex 开展的本地研究，包括推导、源码、输入图谱及逐项计算结果。[原题及公开证明主张的核查](research/graphs/README.md) · [维护者题录](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)

## 证明过程

1. 保留参与三角形的边，将潜在反例归约成一个正计数分量，至多附加一个零计数叶子。结合低度点与割点结构，若 $t=17$ 有反例，可以取一张恰好 17 个顶点的反例。[分量归约](research/graph_core/README.md) · [十七点归约](research/t17/README.md)
2. 在归约后的正计数图中，八度最大点的最高计数只能是 17 至 23。枚举锥内计数可行的八点邻域，七档合计有 1,683 种。最后三档共配对 1,586,880 次。Lean 核验了其中 1,383,280 对在连接两侧之前已有的九点删法，以及添加跨边后见证仍然有效。其余 203,600 对由两套 Python/C++ 搜索分别处理，逐邻域对账均为零个反例。[覆盖计数和 Lean 验证范围](research/t17/eight_degree_checks.md) · [逐行跨边搜索](research/t17/m17_18_masks.md) · [九点删集搜索](research/t17/m17_18_seven.md)
3. 在上界例图上枚举全部 131,072 个顶点子集，恰有 491 种九点删法，十点及以上一种也没有。Lean 另行核验了该图的计数、指定删法及九点上界。[邻接数据](research/t17/m17_18_examples.json) · [Lean 证明](research/t17/M17Example.lean)
4. 原图若有九度点取得最高计数 27、28、29 或 30，也能同时删九点。27 档核验了全部 53,352 个邻域与外图配对。35 种邻域的匹配外图还需用到锥内四点保留集，非匹配外图最后 20 种星形接触选择也由四点保留集处理。[27 档证明与复核](research/t17/q9_m27.md) · [28 档](research/t17/q9_m28.md) · [29 档](research/t17/q9_m29.md) · [30 档](research/t17/q9_m30.md)
5. 原图若有十度点取得最高计数 31 至 35，能同时删九点。31 至 34 档利用十点邻域留下的五个外点须有五种互异正计数；35 档已有单独证明。结合第 4 步，九度最大点在归约反例中的最高计数至多为 26。[十度 31–34 档](research/t17/q10_dense.md) · [十度 35 档](research/t17/neighbour_bounds.md)
6. 若十一度点取得最高计数 31 至 35，五档均能同时删九点。其中 31、32、33 各有一张十七点图最多恰能删九点。35 档在分量归约后有度数和的纸面证明。两套生成器对齐全部 12,098 种须检查四个外点的邻域，最后 65 种均在 31 档。[十一度证明与回执](research/t17/q11_dense.md) · [35 档手证](research/t17/q11_structure.md) · [五张实例](research/t17/q11_examples.json) · [SAT 证书与整数规划复核](research/t17/q11_verification.md)

7. 在 $t=17$ 的十六点正计数归约图中，任一十三度或十四度点都给出九点删法。因此可能反例中每个正计数点的归约度数至多十二。这把最高计数至少为 31 的情形缩至十二度。[十四度纸面证明](research/t17/q14_domination.md) · [十三度完整排除](research/t17/q13_ear_inside.md) · [八点引理与 SAT 复核](research/t17/q13_eight.md)

8. 排除十二度 31 至 35 档的最后 382 种邻域后，先得到 $17\le M\le30$。若取得最大值的点在正计数分量中为九度，则上界仍为 26。[十二度邻域图谱](research/t17/q12_cone.md) · [三个外点与完整论证](research/t17/q12_exterior.md)

9. 在最高计数 30 档，十度和十一度分别核验了 29,143 和 124,591 种补图，另用整图检查逐一寻找九点删法。十二度的 6,137 种邻域中，接回外点后只有 12 种接法使计数互异，最高值却都是 31。潜在反例的范围因而缩为 $17\le M\le29$。[十度与十一度、取等例图](research/t17/m30.md) · [十二度](research/t17/q12_m30.md)

10. 在两轮抽样中，把固定保留不同顶点时的期望上界分别加权。对 37 档，再按实际度数比最低度数带来的额外收益划分区间。结合之前的 40 档及以上结果，得到 $t\ge36$ 的结论。这一步曾将反例阶数上界降至 52。[全部抽样证明与核验范围](research/graph_bound/README.md) · [41 档](research/graph_bound/t41_sample.md) · [43 档](research/graph_bound/t43_struct.md)

11. 在最高计数 29 档，十度、十一度和十二度分别检查 78,014、709,771 和 45,872 类邻域。十二度独立重建了 61,111,972 种外点接法，最高值为 29 且十六个计数互异的 12 种全部有九点删法。Lean 核验了三张取等图的条件、九点删法和可删上界。[29 档](research/t17/m29.md) · [十二度复算](research/t17/q12_m29.md) · [Lean 实例](research/t17/M29Examples.lean)

12. 两个计数不同的点若邻域都足够稠密，能在最大割之前固定一部分颜色，额外删去这两个点。31 档再利用最短偶圈，排除一批低度而计数高的点。配合抽样的精确不等式，这给出 31 至 35 档的证明。[结构引理](research/graph_bound/t35_cut.md) · [31 档](research/graph_bound/t31_sample.md) · [33、35 档](research/graph_bound/t35_sample.md) · [Lean 算术核验](research/graph_bound/T35Sampling.lean)

13. 在奇数档反例中，二度点的两个邻点都须保留，才能删去该二度点。通过圈和路径安排若干条支撑边两端同色，可以把相应二度点加入另一侧的删集。这样限制二度点的个数，得到 $n\le t+1$。[完整证明](research/graph_bound/ear_order.md)

14. 对两枚普通耳，若两条支撑边互不相交，则取经过它们的最短圈，用圈的奇偶性和弦的排列同时安排两耳。对支撑边共享端点或只有一个悬挂三角形的情形，先锁定必须保留的端点，再用偶圈和最大割。由此在 $t=27,29$ 时只须检查恰有一枚普通耳、一枚零计数叶子且所有计数互异的图。[两条不交支撑边](research/graph_bound/disjoint_ears.md) · [锁定邻点与 29 点上界](research/graph_bound/locked_ears.md)

15. 对所有 $k\ge10$，先把支撑边以外的情形归到偶数个自由点，再分析唯一普通耳。若两端点没有共同高邻点，可通过圈、最大割和分开支配两个邻域完成。若有共同高邻点，则把耳和至多两个三度点的邻域一起预染。两套 Python 程序复核局部表，另用图论处理达到门槛的等号。[统一证明](research/graph_bound/t21.md) · [Lean 算术核验](research/graph_bound/Anchor.lean)

早期结果包括小图枚举、计数种数较大时的证明，以及到 $t=16$ 的各档归约。[小图计算](research/graph_small/README.md) · [至少 52 种计数](research/graph_bound/README.md) · [11 档](research/t11/README.md) · [13 档](research/t13/README.md) · [15 与 16 档](research/t15/README.md)

## 复核

新证明只需 Python 标准库和 Lean 4。下列命令分别核验主表、独立枚举以及表格比较和森林分量算术。

~~~sh
python -B research/graph_bound/anchor.py
python -B research/graph_bound/anchor_audit.py
lean research/graph_bound/Anchor.lean
~~~

在仓库根目录安装依赖后执行下列检查。前两项核对八度分支的两套已存结果，并从邻接关系重算例图的全部删集。其后可分别复算九度 27 至 30 档和十度 31 至 34 档。九度 27 档的两种匹配检查分别枚举指定内边和实际接触集，非匹配检查另行验证星形外图。十一度检查从已存图谱核验四个外点，再独立核对五张例图。随后的命令复算十四至十二度分支、十二度例图以及 31 至 39、41 和 43 档的抽样界。最高计数 29 档的完整重建见[十度与十一度](research/t17/m29.md#复算)和[十二度](research/t17/q12_m29.md#复算)。最高计数 30 档还须编译 C++20 检查器，见[十度与十一度复算](research/t17/m30.md#复算)和[十二度复算](research/t17/q12_m30.md#复算)。重建十二度全部邻域的命令见[双路线枚举](research/t17/q12_cone.md#复算)。完整重建十一度邻域的两套命令分别见[有根生成器](research/t17/q11_cover.md)与[nauty 图谱](research/t17/q11_census.md)。

```sh
python -m pip install -r requirements.txt
python -B research/t17/eight_degree_audit.py
python -B research/t17/m17_18_examples.py --check
python -B research/t17/q9_m30.py --check
python -B research/t17/q9_m29.py --check
python -B research/t17/q9_m29_audit.py
python -B research/t17/q9_m28.py --check --audit-rows
python -B research/t17/q9_m28_catalogue.py
python -B research/t17/q9_m28_matching.py
python -B research/t17/q9_m28_example.py --check
python -B research/t17/q9_m27_catalogue.py --check
python -B research/t17/q9_m27_matching.py
python -B research/t17/q9_m27_nonmatching.py
python -B research/t17/q9_m27_budget.py --check
python -B research/t17/q9_m27_example.py --check
python -B research/t17/q10_dense.py --check
python -B research/t17/q11_exterior.py --check
python -B research/t17/q11_examples.py --check
python -B research/t17/q14_domination.py --check
python -B research/t17/q13_ear_outside.py --check --audit-witnesses
python -B research/t17/q13_eight.py --check
python -B research/t17/q13_eight_audit.py
python -B research/t17/q12_exterior.py --check
python -B research/t17/q12_exterior_audit.py
python -B research/t17/q12_examples.py
python -B research/graph_bound/t31_sample.py
python -B research/graph_bound/t35_sample.py
python -B research/graph_bound/t36_sample.py
python -B research/graph_bound/t37_sample.py
python -B research/graph_bound/t38_struct.py
python -B research/graph_bound/t39_sample.py
python -B research/graph_bound/t41_sample.py
python -B research/graph_bound/t43_struct.py
python -B research/graph_bound/t43_sample.py
```

Lean 4 与 mathlib 固定在 v4.36.0，各依赖的 Git 修订记录在锁文件中。安装 elan 后可运行以下命令。[工具链](lean-toolchain) · [依赖锁文件](lake-manifest.json)

```sh
lake exe cache get
lake build
lake env lean research/Verify.lean
lake env lean research/t17/M19Base.lean
lake env lean research/t17/M17Example.lean
lake env lean research/t17/Q9M30Pair.lean
lake env lean research/t17/Q9Exterior.lean
lake env lean research/t17/Q9M29Budget.lean
lake env lean research/t17/Q9M28Exterior.lean
lake env lean research/t17/Q9M28Example.lean
lake env lean research/t17/Q9M27Matching.lean
lake env lean research/t17/Q9M27Example.lean
lake env lean research/t17/Q11Structure.lean
lake env lean research/t17/Q11Examples.lean
lake env lean research/t17/M29Examples.lean
lake env lean research/graph_bound/T35Sampling.lean
lake env lean research/graph_bound/T37Sampling.lean
lake env lean research/graph_bound/T38Sampling.lean
lake env lean research/graph_bound/T39Sampling.lean
lake env lean research/graph_bound/T41Sampling.lean
lake env lean research/graph_bound/T43Sampling.lean
```

完整重跑跨边枚举需要 C++20 编译器。先在仓库根目录创建构建输出目录（如 `mkdir -p .lake/t17`），再按相应档的编译与运行命令复算。两套算法各自记录搜索节点数，最终按邻域核对反例数。[17、18 档主搜索](research/t17/m17_18_masks.md) · [17、18 档独立搜索](research/t17/m17_18_seven.md) · [19 档主搜索](research/t17/m19_masks.md) · [19 档独立搜索](research/t17/m19_seven.md)
