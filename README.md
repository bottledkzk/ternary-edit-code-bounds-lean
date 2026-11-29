# 三元变长编辑码的容量

**E₃(10,8) = 6，E₃(11,9) = E₃(12,10) = 5。** 两个编辑码项目涉及的长度差为 1、2 的参数现已全部定值。E₃(n,d) 是三元字母表上词长至多为 n、最小编辑距离至少为 d 的最大码大小。允许空串，插入、删除和替换各计一次。

| n | 2 | 3 | 4 | 5 | 6 | ≥ 7 |
|---|---:|---:|---:|---:|---:|---:|
| E₃(n,n−1) | 13 | 10 | 8 | 6 | 5 | 4 |

| n | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | ≥ 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| E₃(n,n−2) | 40 | 31 | 17 | 14 | 9 | 8 | 7 | 6 | 5 | 5 | 4 |

小参数取自 Baker、Flack 与 Houghten 的精确表项。(8,6) 由配套项目证明。(9,7) 在本项目中同时有图搜索与逐列递推两种排除。两条参数线的四词区分别从 n = 7 和 n = 13 开始。[原始码表](https://www.cosc.brocku.ca/~shoughten/ternaryeditvar.html) · [配套的八码证明](https://github.com/bottledkzk/ternary-edit-code-lean) · [中文论文 PDF](output/pdf/ternary-edit-code-bounds.pdf) · [可编辑稿](paper/proof.md)

## 任意参数的判定

令 r = n − d，其中 1 ≤ d ≤ n。最优容量等于 1 加上可共存的长词数，长词的长度在 d 至 n 之间。要判断 m 个长词能否共存，从长度至多 r 的 m 个后缀开始，允许重复，向每个后缀分别补 d 个首字母。第 t 层的一对后缀 u、v 需要满足 δ(u,v) ≥ t，否则剩余的 d−t 列不足以将距离提高到 d。

若 m = 3a+b，0 ≤ b < 3，则每个三元列至少有 A(m) = 3a(a−1)/2 + ab 对相同字母。因此在尚有 d−t 列时，当前所有词对的 δ(u,v)−t 之和至少为 (d−t)A(m)。该条件也适用于任意行号子集。末层直接给出满足全部距离要求的码。Lean 证明了判定与实际存在性等价。[递推与上界证明](Bounds/Frontier.lean) · [充要性定理](Bounds/Characterization.lean)

第 0 层立即给出 dA(m) ≤ r·m(m−1)/2。取 m = 4，得到 **d > 6r 时 E₃(d+r,d) = 4**。所以对任意固定 r，只须处理 n ≤ 7r 的有限部分。将字母各连续写 k 次可使所有编辑距离恰好乘 k，由 (6,5) 的五词码又知 r ≥ 1、d ≤ 5r 时至少能放下五词。[完整推导](paper/proof.md)

论文附录还给出了任意 n、d 的非递归有限和。它对足以使编辑距离小于 d 的位置相等条件作容斥，一组条件的贡献只需数连通分量。该式可以直接统计有序合法码，适合小参数复核。[位置容斥的独立实现](positional_count.py)

## 分界值与构造

- **(10,8)** 的独立复算在第 0 层保留了 94 个六行代表，第 6 层剩 63 个，第 7 层归零。含 ε 的六词构造达到上界。[Python 复算](frontier.py) · [Lean 构造](Bounds/Witness.lean)
- **(11,9) 与 (12,10)** 共用一个下界。(12,10) 的五词为 ε、`2222002112`、`000000000000`、`001111111111`、`110011222222`。同时删首得到 (11,9) 的五词。该点排除了五个长词，故两点恰为 5。[有限排除](Bounds/BoundaryCases.lean) · [主定理](Bounds.lean)
- **(9,7)** 的原证明在 9,477 个后缀的弱图中枚举出 3,198 个七团，其中含强三角形的为 0。显式七词码给出下界。[独立 C++ 搜索](verify.cpp) · [规约证明](Bounds/Reduction.lean)

## 复现

从本项目根目录运行下列命令。Lean 固定为 4.19.0，共用的编辑距离定义及图搜索依赖已锁定提交。GitHub Actions 会在每次向 main 推送后运行同一组检查。[远程验证记录](https://github.com/bottledkzk/ternary-edit-code-bounds-lean/actions/workflows/verify.yml)

```sh
lake build
python frontier.py
c++ -O3 -std=c++20 -Wall -Wextra -pedantic verify.cpp -o verify
./verify
```

`python frontier.py n d` 返回容量。已定值的两条参数线直接查表，其他非平凡参数由递推求解。`python frontier.py n d m` 独立判定能否放下 m 个长度至少 d 的词，并在可行时输出构造。例如 `python frontier.py 10 8 6` 排除六个长词，`python frontier.py 10 8 5` 给出五个长词，加上 ε 即为最优码。`python positional_count.py 3 2 2` 用容斥得到 936 个有序长词对。有限搜索的规模随参数增长。

通用判定 `Frontier.possible_iff` 的证明不依赖原生判定。具体大搜索使用 `native_decide`，因此这些上界包含 Lean 原生编译器与 `Lean.ofReduceBool` 的信任假设。显式码由内核核验。论文中引用的早期小参数和字母重复引理在纸面证明中说明。构建日志列出主定理的实际公理依赖。[Lean 总入口](Bounds.lean)
