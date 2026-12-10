# Graffiti.pc #384b · 顶点三角形计数与二重支配

**八度分支的精确界。** 设一个有限连通简单图的顶点三角形计数恰有 17 种，且有一个度至多为八的顶点取得最高计数。那么一定可以同时删去九个顶点，使每个被删顶点在保留部分仍有至少两个邻点。有一张 17 点、48 边的图恰好只能删九点。一般的 17 种计数情形仍待解决。[完整论证](research/t17/README.md) · [达到上界的图与手证](research/t17/eight_degree_sharp.md)

**English abstract.** Let a finite connected simple graph have 17 distinct vertex triangle counts. If a vertex of degree at most eight attains the largest count, nine vertices can be deleted simultaneously while each deleted vertex retains at least two neighbours. A 17-vertex example makes this bound sharp. The same nine-deletion conclusion holds if a vertex of degree nine attains the largest count and that count is 28, 29, or 30. The general case with 17 distinct counts remains open in this work. [Degree-eight proof and computations](research/t17/README.md) · [Maximum 28](research/t17/q9_m28.md) · [Maximum 29](research/t17/q9_m29.md) · [Maximum 30](research/t17/q9_m30.md)

原猜想属于 *Written on the Wall II*。若 $t$ 是各顶点所经过的三角形数的不同取值数，猜想要求在任意 $n>2$ 的有限连通简单图中至少能同时删去 $\lceil t/2\rceil$ 个顶点。等价地，二重支配数满足 $\gamma_2(G)\le n-\lceil t/2\rceil$。本仓库记录使用 Codex 开展的本地研究，包括推导、源码、输入图谱及逐项计算结果。[原题及公开证明主张的核查](research/graphs/README.md) · [维护者题录](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)

## 证明过程

1. 保留参与三角形的边，将潜在反例归约成一个正计数分量，至多附加一个零计数叶子。结合低度点与割点结构，若 $t=17$ 有反例，可以取一张恰好 17 个顶点的反例。[分量归约](research/graph_core/README.md) · [十七点归约](research/t17/README.md)
2. 在归约后的正计数图中，八度最大点的最高计数只能是 17 至 23。枚举锥内计数可行的八点邻域，七档合计有 1,683 种。最后三档共配对 1,586,880 次。Lean 核验了其中 1,383,280 对在连接两侧之前已有的九点删法，以及添加跨边后见证仍然有效。其余 203,600 对由两套 Python/C++ 搜索分别处理，逐邻域对账均为零个反例。[覆盖计数和 Lean 验证范围](research/t17/eight_degree_checks.md) · [逐行跨边搜索](research/t17/m17_18_masks.md) · [九点删集搜索](research/t17/m17_18_seven.md)
3. 在上界例图上枚举全部 131,072 个顶点子集，恰有 491 种九点删法，十点及以上一种也没有。Lean 另行核验了该图的计数、指定删法及九点上界。[邻接数据](research/t17/m17_18_examples.json) · [Lean 证明](research/t17/M17Example.lean)
4. 若最高计数为 28、29 或 30 且在九度点取得，也能同时删九点。28 档有 109 种邻域通过计数初筛，与六点外图形成的 17,004 个配对均已排除。29 档的纸面证明利用九点邻域补图至多含一个圈的结构。另有两套有限核验，其中一套逐类验证了全部 1,351,980 个符合边数及无孤点条件的标号补图均获覆盖。30 档也有纸面证明，独立脚本核对了初筛后的 936 个配对。因此在剩余的十七点归约反例中，去掉零叶后最大点的度只能在 9 至 14 之间，九度时最高计数至多为 27。[28 档证明与实例](research/t17/q9_m28.md) · [29 档证明](research/t17/q9_m29.md) · [29 档计算回执](research/t17/q9_m29.json) · [30 档证明](research/t17/q9_m30.md)

早期结果包括小图枚举、计数种数较大时的证明，以及到 $t=16$ 的各档归约。[小图计算](research/graph_small/README.md) · [至少 52 种计数](research/graph_bound/README.md) · [11 档](research/t11/README.md) · [13 档](research/t13/README.md) · [15 与 16 档](research/t15/README.md)

## 复核

在仓库根目录安装依赖后执行下列检查。前两项核对八度分支的两套已存结果，并从邻接关系重算例图的全部删集。其后的命令分别复算九度 30、29、28 三档。28 档另附图谱和固定删集的独立核验、匹配外图的独立搜索及一张十七点实例的全部删集。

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
```

完整重跑跨边枚举需要 C++20 编译器。先在仓库根目录创建构建输出目录（如 `mkdir -p .lake/t17`），再按相应档的编译与运行命令复算。两套算法各自记录搜索节点数，最终按邻域核对反例数。[17、18 档主搜索](research/t17/m17_18_masks.md) · [17、18 档独立搜索](research/t17/m17_18_seven.md) · [19 档主搜索](research/t17/m19_masks.md) · [19 档独立搜索](research/t17/m19_seven.md)
