# Graffiti.pc #384b · 顶点三角形计数与二重支配

**已覆盖 $t\le16$ 和 $t\ge36$。** 新增的 36、37、38、39 档分别保证同时删 18、19、19、20 点。若原猜想有反例，则可以找到一张至多 52 点的反例，其计数种数 $t$ 为 17 至 35 之间的奇数。这是对寻找反例的归约，中间各偶数档仍须另论。[36 档证明](research/graph_bound/t36_sample.md) · [37 档证明](research/graph_bound/t37_sample.md) · [38 档短证](research/graph_bound/t38_struct.md) · [39 档证明](research/graph_bound/t39_sample.md) · [反例阶数的推导](research/graph_bound/round2.md)

**17 种计数时，最高计数 $M\ge30$ 就能同时删九点。** $M=30$ 时，十度、十一度和十二度三种剩余可能均已排除。另有一张十七点图的最高计数恰为 30，最多只能同时删九点。一般 $t=17$ 仍待解决。[30 档证明和取等例图](research/t17/m30.md) · [至少 31 的证明](research/t17/q12_exterior.md) · [归约反例的剩余条件](research/t17/README.md) · [八度取等例图](research/t17/eight_degree_sharp.md)

**English abstract.** For a connected finite simple graph on more than two vertices, let $t$ count the distinct numbers of triangles through individual vertices, including zero when present. We prove that at least $\lceil t/2\rceil$ vertices can be deleted simultaneously, each retaining two neighbours, for $t\le16$ and $t\ge36$. If the conjecture fails, some counterexample has at most 52 vertices and odd $17\le t\le35$. For $t=17$ we prove the bound whenever the maximum count is at least 30. Nine deletions are best possible at maximum 30. The general case remains open. Lean checks numerical certificates and selected graph statements. The arguments also use mathematical proofs and finite computations in Python and C++. [Sampling proofs](research/graph_bound/README.md) · [Maximum 30](research/t17/m30.md) · [Remaining cases](research/t17/README.md)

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

10. 在两轮抽样中，把固定保留不同顶点时的期望上界分别加权。对 37 档，再按实际度数比最低度数带来的额外收益划分区间。结合之前的 40 档及以上结果，得到 $t\ge36$ 的结论。由 $n\le3(t-1)/2+1$，只须在至多 52 点的图中找反例。[全部抽样证明与核验范围](research/graph_bound/README.md) · [41 档](research/graph_bound/t41_sample.md) · [43 档](research/graph_bound/t43_struct.md)

早期结果包括小图枚举、计数种数较大时的证明，以及到 $t=16$ 的各档归约。[小图计算](research/graph_small/README.md) · [至少 52 种计数](research/graph_bound/README.md) · [11 档](research/t11/README.md) · [13 档](research/t13/README.md) · [15 与 16 档](research/t15/README.md)

## 复核

在仓库根目录安装依赖后执行下列检查。前两项核对八度分支的两套已存结果，并从邻接关系重算例图的全部删集。其后可分别复算九度 27 至 30 档和十度 31 至 34 档。九度 27 档的两种匹配检查分别枚举指定内边和实际接触集，非匹配检查另行验证星形外图。十一度检查从已存图谱核验四个外点，再独立核对五张例图。随后的命令复算十四至十二度分支、十二度例图以及 36 至 39、41 和 43 档的抽样界。最高计数 30 档还须编译 C++20 检查器，见[十度与十一度复算](research/t17/m30.md#复算)和[十二度复算](research/t17/q12_m30.md#复算)。重建十二度全部邻域的命令见[双路线枚举](research/t17/q12_cone.md#复算)。完整重建十一度邻域的两套命令分别见[有根生成器](research/t17/q11_cover.md)与[nauty 图谱](research/t17/q11_census.md)。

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
lake env lean research/graph_bound/T37Sampling.lean
lake env lean research/graph_bound/T38Sampling.lean
lake env lean research/graph_bound/T39Sampling.lean
lake env lean research/graph_bound/T41Sampling.lean
lake env lean research/graph_bound/T43Sampling.lean
```

完整重跑跨边枚举需要 C++20 编译器。先在仓库根目录创建构建输出目录（如 `mkdir -p .lake/t17`），再按相应档的编译与运行命令复算。两套算法各自记录搜索节点数，最终按邻域核对反例数。[17、18 档主搜索](research/t17/m17_18_masks.md) · [17、18 档独立搜索](research/t17/m17_18_seven.md) · [19 档主搜索](research/t17/m19_masks.md) · [19 档独立搜索](research/t17/m19_seven.md)
