# Graffiti.pc #384b · 顶点三角形计数与二重支配

**41 种计数总能同时删 21 点。** 把每条边的共同邻点数计入第二轮抽样，得到严格大于 20 的期望下界。结合此前各档，现已覆盖 $t\ge40$ 和 $t\le16$。若原猜想有反例，可取 $17\le t\le39$ 的奇数档，且有一个这样的反例至多 58 点。[41 档证明](research/graph_bound/t41_sample.md) · [Lean 算术核验](research/graph_bound/T41Sampling.lean) · [43 档的两种证明](research/graph_bound/t43_struct.md) · [反例阶数的推导](research/graph_bound/round2.md)

**17 种计数时，最高计数至少为 31 就能同时删九点。** 在归约图的十二度分支，31、32 档有 375、7 种邻域需要检查三个外点，33 至 35 档在锥内已经排除。对原图的十二度最大点，31、32、33 各有一张图最多恰能删九点。度至多八的最大点另有独立的九点精确界。一般 $t=17$ 仍待解决。[十二度分支与原图定理](research/t17/q12_exterior.md) · [归约反例的剩余条件](research/t17/README.md) · [八度取等例图](research/t17/eight_degree_sharp.md)

**English abstract.** A finite simple graph with forty distinct positive vertex triangle counts admits 21 simultaneous deletions, each deleted vertex retaining two neighbours. This settles $t=41$ and extends the proved range to all $t\ge40$. For connected graphs with $t=17$, nine deletions suffice whenever the maximum count is at least 31. Two independent neighbourhood enumerations and two exterior checks close the degree-twelve case. The bound is sharp at each maximum 31, 32 and 33 attained by a degree-twelve vertex of the original graph. Earlier results cover maxima attained at degree at most eight and maxima 27–30 at degree nine. The general $t=17$ case remains open. [Sampling proof](research/graph_bound/t41_sample.md) · [Twelve-vertex neighbourhoods and examples](research/t17/q12_exterior.md) · [Earlier degree branches](research/t17/README.md)

原猜想属于 *Written on the Wall II*。若 $t$ 是各顶点所经过的三角形数的不同取值数，猜想要求在任意 $n>2$ 的有限连通简单图中至少能同时删去 $\lceil t/2\rceil$ 个顶点。等价地，二重支配数满足 $\gamma_2(G)\le n-\lceil t/2\rceil$。本仓库记录使用 Codex 开展的本地研究，包括推导、源码、输入图谱及逐项计算结果。[原题及公开证明主张的核查](research/graphs/README.md) · [维护者题录](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)

## 证明过程

1. 保留参与三角形的边，将潜在反例归约成一个正计数分量，至多附加一个零计数叶子。结合低度点与割点结构，若 $t=17$ 有反例，可以取一张恰好 17 个顶点的反例。[分量归约](research/graph_core/README.md) · [十七点归约](research/t17/README.md)
2. 在归约后的正计数图中，八度最大点的最高计数只能是 17 至 23。枚举锥内计数可行的八点邻域，七档合计有 1,683 种。最后三档共配对 1,586,880 次。Lean 核验了其中 1,383,280 对在连接两侧之前已有的九点删法，以及添加跨边后见证仍然有效。其余 203,600 对由两套 Python/C++ 搜索分别处理，逐邻域对账均为零个反例。[覆盖计数和 Lean 验证范围](research/t17/eight_degree_checks.md) · [逐行跨边搜索](research/t17/m17_18_masks.md) · [九点删集搜索](research/t17/m17_18_seven.md)
3. 在上界例图上枚举全部 131,072 个顶点子集，恰有 491 种九点删法，十点及以上一种也没有。Lean 另行核验了该图的计数、指定删法及九点上界。[邻接数据](research/t17/m17_18_examples.json) · [Lean 证明](research/t17/M17Example.lean)
4. 原图若有九度点取得最高计数 27、28、29 或 30，也能同时删九点。27 档核验了全部 53,352 个邻域与外图配对。35 种邻域的匹配外图还需用到锥内四点保留集，非匹配外图最后 20 种星形接触选择也由四点保留集处理。[27 档证明与复核](research/t17/q9_m27.md) · [28 档](research/t17/q9_m28.md) · [29 档](research/t17/q9_m29.md) · [30 档](research/t17/q9_m30.md)
5. 原图若有十度点取得最高计数 31 至 35，能同时删九点。31 至 34 档利用十点邻域留下的五个外点须有五种互异正计数；35 档已有单独证明。若仍有十七种计数的反例，归约后取得最大计数的点若为九度，则最高计数至多 26；若为十度，则至多 30。[十度 31–34 档](research/t17/q10_dense.md) · [十度 35 档](research/t17/neighbour_bounds.md)
6. 若十一度点取得最高计数 31 至 35，五档均能同时删九点。其中 31、32、33 各有一张十七点图最多恰能删九点。35 档在分量归约后有度数和的纸面证明。两套生成器对齐全部 12,098 种须检查四个外点的邻域，最后 65 种均在 31 档。[十一度证明与回执](research/t17/q11_dense.md) · [35 档手证](research/t17/q11_structure.md) · [五张实例](research/t17/q11_examples.json) · [SAT 证书与整数规划复核](research/t17/q11_verification.md)

7. 在 $t=17$ 的十六点正计数归约图中，任一十三度或十四度点都给出九点删法。因此可能反例中每个正计数点的归约度数至多十二。这把最高计数至少为 31 的情形缩至十二度。[十四度纸面证明](research/t17/q14_domination.md) · [十三度完整排除](research/t17/q13_ear_inside.md) · [八点引理与 SAT 复核](research/t17/q13_eight.md)

8. 排除十二度的最后 382 种邻域后，十七种计数的潜在反例满足 $17\le M\le30$。若取得最大值的点在正计数分量中为九度，则上界仍为 26。[十二度邻域图谱](research/t17/q12_cone.md) · [三个外点与完整论证](research/t17/q12_exterior.md)

早期结果包括小图枚举、计数种数较大时的证明，以及到 $t=16$ 的各档归约。[小图计算](research/graph_small/README.md) · [至少 52 种计数](research/graph_bound/README.md) · [11 档](research/t11/README.md) · [13 档](research/t13/README.md) · [15 与 16 档](research/t15/README.md)

## 复核

在仓库根目录安装依赖后执行下列检查。前两项核对八度分支的两套已存结果，并从邻接关系重算例图的全部删集。其后可分别复算九度 27 至 30 档和十度 31 至 34 档。九度 27 档的两种匹配检查分别枚举指定内边和实际接触集，非匹配检查另行验证星形外图。十一度检查从已存图谱核验四个外点，再独立核对五张例图。随后的命令复算十四至十二度分支、十二度例图、43 档和 41 档的抽样界。重建十二度全部邻域的命令见[双路线枚举](research/t17/q12_cone.md#复算)。完整重建十一度邻域的两套命令分别见[有根生成器](research/t17/q11_cover.md)与[nauty 图谱](research/t17/q11_census.md)。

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
lake env lean research/graph_bound/T41Sampling.lean
lake env lean research/graph_bound/T43Sampling.lean
```

完整重跑跨边枚举需要 C++20 编译器。先在仓库根目录创建构建输出目录（如 `mkdir -p .lake/t17`），再按相应档的编译与运行命令复算。两套算法各自记录搜索节点数，最终按邻域核对反例数。[17、18 档主搜索](research/t17/m17_18_masks.md) · [17、18 档独立搜索](research/t17/m17_18_seven.md) · [19 档主搜索](research/t17/m19_masks.md) · [19 档独立搜索](research/t17/m19_seven.md)
