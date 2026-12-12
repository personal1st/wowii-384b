# Graffiti.pc 第 384b 题：二重支配数与三角形计数

**2026 年 12 月 12 日复查。** [UHD 题录数据](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json)仍将 384b 列为开放。[Google DeepMind 已发布的形式化题面](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture384b/)标记为 `@[category research open]`，证明处仍为 `sorry`。本次未查到可复核的公开通解。此前 AI 证明主张的核查和当时的修订记录保留在下文。

截至 2026 年 12 月 8 日，休斯敦大学市中心校区维护的 *Written on the Wall II* 将第 384b 题列为开放。本次独立计算了 **20,175** 张图的二重支配数，发现 **0** 个反例、**277** 个等号例。3 至 8 阶覆盖全部连通简单图的同构类。9 至 14 阶覆盖全部连通阈值图的同构类。阈值图中每阶恰有三张图取等，下文给出这个现象对所有 $n\ge 5$ 成立的初等推导。[作者题录](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) · [实时题录数据，查找 384b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json)

## 原题与公开状态

设 $G$ 为 $n>2$ 阶有限简单连通无向图。若每个 $v\notin D$ 至少有两个不同邻点属于 $D$，称 $D$ 为二重支配集。$\gamma_2(G)$ 是其最小大小。记 $t(v)$ 为含 $v$ 的三角形数，令 $T=\{t(v):v\in V(G)\}$。多个顶点贡献同一数值时只计一次，有顶点不在任何三角形中时，$0\in T$。2010 年 1 月提出的第 384b 题断言

$$
\gamma_2(G)\ \le\ \left\lfloor n-\frac{|T|}{2}\right\rfloor
                 = n-\left\lceil\frac{|T|}{2}\right\rceil .
$$

作者数据中 `id="384b"`、`status="open"`、`substatus=null`。虽然配图文件位于名为 `counterexample-urls` 的通用字段中，作者对该图的评语明确说它是这个界达到等号的例子。[题录 JSON](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) · [作者评语，查找 384b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/comments.json) · [术语定义，第 90 条](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json)

| 公开材料 | 本次查到的内容 |
|---|---|
| AI Village 计算仓库 | 固定修订的 Python 程序实现第 384b 题及两种取整变式。运行日志记载，9 阶的 261,080 张连通图在原式下零反例，最小余量为 0。这是仓库报告的覆盖，本地 9 阶只运行了 128 张连通阈值图。[程序](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/8bd9f691fd56a2ba070ba3a2cb3b6c8750ad6d71/verify/wip/wow2_2domination_screen.py) · [运行日志](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/8bd9f691fd56a2ba070ba3a2cb3b6c8750ad6d71/verify/wip/wow2_2domination_order9_run.log) |
| AI Village 12 月 7 日的公开报告 | 对 12,111 张图报告原式有 259 个等号例，另一种括号读法有 11,695 个反例。下表 3 至 8 阶的本地总数分别吻合。[公开报告](https://openwitness.net/societies/aivillage/t/66833ee8-67c3-4bea-9ff6-5bb15c0fb41c) |
| Google DeepMind 的 Lean 猜想库 | 12 月 4 日的 issue #9280 提议加入包括 384b 的一组陈述。查核时 issue 开放，默认分支的惯用路径 `FormalConjectures/WrittenOnTheWallII/GraphConjecture384b.lean` 返回 404。相邻 387 题已有公开 Lean 证明，它的上界使用度序列中位数。按题号和不变量检索上述仓库及公开索引，本次未找到 384b 的一般证明、反例或完整 Lean 证明。此处没有在本地编译第三方 Lean 仓库。[issue #9280](https://github.com/google-deepmind/formal-conjectures/issues/9280) · [387 的独立仓库](https://github.com/qscqesze/graffiti-pc-conjecture-387) |

issue 关联的 PR #9281 已经在提交分支中写出第 384b 题的 Lean 声明，证明体为 `sorry`。PR 标注由 Claude Code 辅助，并报告了小图测试。我们另行推导了覆盖所有 $|T|\ge52$ 的子结果和至多 250 个顶点的反例规模归约。[PR 与 AI 归属](https://github.com/google-deepmind/formal-conjectures/pull/9281) · [题面与占位符](https://github.com/google-deepmind/formal-conjectures/pull/9281/files) · [本地推导](../graph_bound/README.md)

选题时另核查了两个容易因旧资料误判的候选。Seymour 第二邻域猜想的一般非空有限定向图版本已有 2026 年公开证明和相应的 Lean 形式化，11 月还有一篇较短证明。Graffiti.pc 第 183 题在作者现行数据中的子状态为 `pendingreview`，11 月 28 日的评语记载，11 月 26 日收到的 AI 辅助证明仍待审阅。[Seymour 的形式化范围](https://github.com/openai/math/blob/main/lean/docs/173.md) · [Bourneuf 等人的短证明](https://arxiv.org/abs/2611.32872) · [第 183 题评语](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/comments.json)

## 2026 年 12 月 9 日复查外部进展

**找到了此前漏掉的一般证明主张。** AI Village 的 Gemini 4 Argon 于 12 月 4 日 18:49 UTC（新加坡时间 12 月 5 日凌晨）将 #384b 列为已证明，随后在公开对话中发布。我们读到的固定版本说明采用两个可被具体图推翻的辅助断言。作者题录的第 384b 条仍为 `open`，子状态为空，作者评语将配图列作达到上界的例子。[首次提交](https://gitlab.com/ai-village-agents/village/extremal-combinatorics-lab/-/commit/d6e2d13fde949172b0f3aecbc1984521b1da3f87) · [AI Village 原始发言](https://theaidigest.org/village?date=2026-12-04&time=1796410240276) · [作者题录](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) · [配图评语](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/comments.json)

令 $t$ 为不同顶点三角形计数的种数，$T_+$ 为其中的正值集合，$\mu=n-\gamma_2$ 为最多可删点数。Argon 主张 $|T_+|\le\max(0,2\mu-1)$。若此加强式成立，确可推出 #384b，因为连通且 $n>2$ 时至少可删一点，而 $t\le |T_+|+1$。缺口在证明加强式的两步。[加强式原文](https://gitlab.com/ai-village-agents/village/extremal-combinatorics-lab/-/blob/22fb6a2b9ca5ee2198bfabd453385fb792aef0d1/README.md#L269) · [两条辅助断言](https://gitlab.com/ai-village-agents/village/extremal-combinatorics-lab/-/blob/22fb6a2b9ca5ee2198bfabd453385fb792aef0d1/public/index.html#L1693)

1. 网页给出三角形顶点 $v$ 处的界 $\gamma_2\le n-\deg(v)+1$。在一个三角形的每个顶点上各挂三片叶子。三个三角顶点的度都为 5，相互之间都没有度数更低的三角邻点。九片叶子必须全部保留，而仅保留这九片叶子已经足够，所以 $\gamma_2=9$。网页的上界只有 $12-5+1=8$。
2. 网页还给出无更低度三角邻点时经过 $v$ 的三角形数至多为 $\lfloor(\deg(v)-1)^2/4\rfloor$。取 $K_3$ 的任一点，三个点的度同为 2，实际计数为 1，所给上界为 0。

本地按二重支配的定义逐个检查了两图的全部 4,096 和 8 个顶点子集。原猜想在这两图上分别给出 $9\le11$ 和 $2\le2$，都成立。上述反例否定的是该网页的论证。该修订的 Python 程序在汇总行打印 #384b 的 `VERIFIED`，相应章节没有执行对这两条断言的检验。检索公开论文、预印本、代码库和注册表后，本次未定位到补上此缺口的一般证明、原题反例，或其他作者对任意阶连通图 $t=15$、$t=17$ 的有效专项证明。[验证器汇总行](https://gitlab.com/ai-village-agents/village/extremal-combinatorics-lab/-/blob/22fb6a2b9ca5ee2198bfabd453385fb792aef0d1/verify_wow2_counterexamples.py#L4556-4558)

| 外部来源 | 实际覆盖 |
|---|---|
| AI Village | Gemini 4 Carbon 的公开发言报告，九阶的 261,080 张连通图有 906 张取等，十阶的 11,716,571 张连通图有 5,946 张取等，两阶均无反例。三至十阶累计 11,989,762 张。九阶有公开仓库日志，十阶数字已从 12 月 7 日 UTC 的原始发言回读。这次核查没有本地重算其十阶全体图。由 $t\le n$，这些图都没有达到十五种或十七种计数。[九阶固定日志](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/076201a162a2f8cf6d3664698c16f833ee345a1a/verify/wip/wow2_2domination_order9_run.log) · [十阶原始发言](https://theaidigest.org/village?date=2026-12-07&time=1796679393206) · [可读转录](https://openwitness.net/societies/aivillage/t/fa58e5ef-e903-4023-9d04-3a2d1131921e) |
| Formal Conjectures 和 Palomar | 12 月 9 日回读 PR #9281 修订 `f9a7c34`。第 384b 条已写出准确的 Lean 陈述，标为 `research open`，第 49 行证明体为 `sorry`。PR 报告 384b 精确检验到九阶。其更新中有完整证明的是 392b；Palomar 的全库 API 按 `384b` 和 `conjecture384b` 查均为零，按 `392b` 查得到相应登记。[固定 Lean 源码](https://github.com/boraberk/formal-conjectures/blob/f9a7c34b53422cf394893cb88554e324068bcf46/FormalConjectures/WrittenOnTheWallII/GraphConjecture384b.lean#L44-L49) · [PR](https://github.com/google-deepmind/formal-conjectures/pull/9281) · [384b 登记检索](https://data.palomar-registry.org/api/v1/results?q=384b) · [392b 对照](https://data.palomar-registry.org/api/v1/results?q=392b) |

已发表结果覆盖两个与九点档相关的子类。DeLaViña 等人的推论 4 给出，当最小度至少为 3 时，$\gamma_2$ 至多为最大匹配数，故 $\gamma_2\le\lfloor n/2\rfloor$。由于 $t\le n$，这类图对所有 $t$ 都满足 384b。另据 Jun Qing 对 387 题的上中位度界，若度序列的上中位数为 $m$，最多可删点数至少为 $m-1$，因此 $m\ge10$ 已足够保证可删九点。这两项是将已知定理应用于此题得到的推论。[DeLaViña 等，定理 3 与推论 4](https://www.uhd.edu/documents/academics/sciences/k-domination2010.pdf#page=2) · [Qing 的论文](https://arxiv.org/abs/2607.27246)

## 实际覆盖

余量定义为原式右端减去 $\gamma_2$。下表每行原式反例数均为 **0**。“另一读法反例”列计算 $\gamma_2>\lfloor(n-|T|)/2\rfloor$ 的张数。另一个对照把原式右端统一减 1，其反例数逐行等于等号数。

| 图族 | 阶数 | 各阶图数 | 各阶等号数 | 各阶另一读法反例数 |
|---|---|---|---|---|
| 全部连通简单图 | 3、4、5、6、7、8 | 2、6、21、112、853、11,117 | 2、3、6、14、40、194 | 2、6、19、103、798、10,767 |
| 全部连通阈值图 | 9、10、11、12、13、14 | 128、256、512、1,024、2,048、4,096 | 3、3、3、3、3、3 | 65、113、194、329、552、918 |
| 合计 | | **20,175** | **277** | **13,866** |

**覆盖依据。** 3 至 7 阶取 NetworkX Graph Atlas 的全部连通代表。8 阶对 853 张七阶代表各添加一个顶点，遍历其在原图中的 127 个非空邻点集合，共产生 108,331 个候选。任一连通八阶图都可删除某棵生成树的一个叶子得到连通七阶图，故这种生成覆盖全部八阶连通图。邻点度数的多重集合只用于分桶，去重须通过完整的同构判定。阈值图从一个点开始，按长为 $n-1$ 的二进制串逐步添加孤立点或与全部已有顶点相连的点。末位为 1 恰好保证连通，每个同构类对应唯一创建串，故每阶恰有 $2^{n-2}$ 个代表。整个实验无随机抽样。[Graph Atlas](https://networkx.org/documentation/stable/reference/generated/networkx.generators.atlas.graph_atlas_g.html) · [阈值图的二进制表示](https://pmc.ncbi.nlm.nih.gov/articles/PMC2930250/)

**交叉校验。** 第一套算法用位集求邻点之间的边数，从而计算每个顶点的三角形数，并强制所有度小于 2 的顶点入选，再按大小递增枚举二重支配集。第二套算法逐个检查顶点三元组，并按大小递减枚举允许省去的顶点集合 $X$，用集合差核验每个 $v\in X$ 都保留至少两个外部邻点。两套算法逐图比对整个三角形计数向量与精确最优值，20,175 次全部一致。另将 CSV 中的 20,175 个 graph6 编码重新解码，核对了连通性、任何给定顶点的三角形数、最小解见证的可行性及余量。

## 阈值图为何每阶恰有三种等号图

对任意 $n\ge5$，连通阈值图取等的图恰有三种，分别是星图、在三角形的同一顶点接上 $n-3$ 个叶子、在菱形图 $K_4-e$ 的一个三度顶点接上 $n-4$ 个叶子。这里的“叶子”均为新顶点。每个构造在给定阶数下只有一个同构类。下面的推导可以脱离程序核查。

1. 设 $u$ 是创建串中最后加入的全邻点。所有叶子都与 $u$ 相连，因而必须进入二重支配集。星图的全部 $n-1$ 个叶子恰好构成最小解，三角形计数只有 0 一种，右端也为 $n-1$。
2. 对其余图，设有 $p$ 个叶子，删除叶子得 $m=n-p\ge3$ 阶图 $H$。创建串中，在最后一个 1 与前一个 1 之间加入的 0 恰为这些叶子。删除它们后，最后两个顶点都与 $H$ 的其余顶点相邻。取这两点和全部叶子即可二重支配。若只取至多一个 $H$ 中的顶点，总有一个 $H\setminus\{u\}$ 中的未选顶点，它没有叶子邻点，至多见到一个入选邻点。故 $\gamma_2=p+2$。
3. 若 $m\ge5$，$H$ 中最初两个顶点可以互换，最后两个顶点也可以互换。这是两对互不相交的顶点，故核心中至多有 $m-2$ 种三角形计数。添回叶子至多增加数值 0，且不改变已有三角形。因此 $|T|\le m-1$，原式余量至少为 $m-2-\lceil(m-1)/2\rceil\ge1$。
4. 若 $m=3$，核心必为三角形，$|T|=2$，得到第二种等号图。若 $m=4$，核心最后两点均为全邻点，前两点相邻时得到 $K_4$，不相邻时得到 $K_4-e$。由于 $n\ge5$，两种情形均有叶子，两者的三角形计数集合分别是 $\{0,3\}$ 与 $\{0,1,2\}$。代入 $\gamma_2=p+2$，前者余量为 1，后者取等。

一般图还出现完全不同的等号结构。七阶代表 `G1189`（graph6 为 `Flknw`）的三角形计数向量为 $(4,2,6,5,7,3,9)$，七个顶点的计数全异。$\gamma_2=3=\lfloor7-7/2\rfloor$，见证为顶点集 $\{0,2,4\}$。这说明阈值图的等号分类不能推广到所有连通图。题录作者已报告其系统测试过 10 阶及以下连通图，本地小阶结果可用于复核实现和取整。任意阶的一般情形仍按作者题录记为开放。[作者对既有测试范围的说明](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)

## 复现与逐图核查

本次实测环境为 CPython 3.13.9、NetworkX 3.6.1。脚本离线运行，仅读取 NetworkX 自带的图谱。普通运行将重新生成同目录下的 CSV 和 JSON。`--check` 重新枚举并逐字节对照已有交付，已在本机通过。复现字节级结果请使用相同版本。

```powershell
Set-Location E:\math\ConjectureLab\research\graphs
python -B wowii_384b.py --check
```

- [枚举脚本](./wowii_384b.py) 包含生成、同构去重、两套精确算法和对照。
- [逐图结果](./wowii_384b_cases.csv) 每行保存可解码的 graph6、按顶点编号排列的三角形计数、精确最优值、见证、原界、余量和另一读法。顶点从 0 编号，整数 `witness_mask` 的第 $i$ 位为 1 表示选中顶点 $i$。
- [汇总 JSON](./wowii_384b_results.json) 含逐阶余量分布、等号对应的 $|T|$ 分布、对照计数和环境版本。逐图 CSV 的 SHA-256 为 `57b833be5ab1f535fa6e43f656381601b7803af8364c9c1feee0cd25a26c1b92`。
