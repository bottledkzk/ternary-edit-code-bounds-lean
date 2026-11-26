# 三元变长编辑码的两个精确值

**E₃(9,7) = 7，E₃(10,9) = 4。** 在允许空串的三元字母表上，E₃(n,d) 表示最长词长为 n、两两编辑距离至少为 d 的码的最大容量。插入、删除和替换各计一次。两个码表中的既有下界均能达到，下面的工作给出匹配上界，并进一步缩小了 (10,8) 的范围。

| 最长词长 n | 最小距离 d | 公开码表 | 本文证明 |
| ---: | ---: | :---: | :---: |
| 9 | 7 | 7–13 | **7** |
| 10 | 9 | 4–13 | **4** |
| 10 | 8 | 6–13 | **6–7** |

所比较的公开资料为 Houghten 的原始表及 Yeung 于 2026 年 11 月 16 日更新的表。本文于 11 月 26 日核对这些表项。[原始码表](https://www.cosc.brocku.ca/~shoughten/ternaryeditvar.html) · [更新码表](https://abrahamyeung.com/edit-codes/)

[中文论文 PDF](output/pdf/ternary-edit-code-bounds.pdf) · [可编辑稿](paper/proof.md) · [Lean 主定理](Bounds.lean) · [GitHub 验证](https://github.com/bottledkzk/ternary-edit-code-bounds-lean/actions/workflows/verify.yml)

## (9,7) 的精确值

显式七词码为 ε、`10000000`、`000111111`、`002022222`、`111221120`、`221110022`、`222202101`。全部 21 对距离至少为 7。[内核验证的构造](Bounds/Witness.lean)

若有八个码字，至少七个长度在 7 至 9 之间。删去这七个词的首字母，所有后缀两两相距至少 6。至少三个被删去的首字母相同，这三个后缀之间的距离仍至少为 7。故在长度为 6 至 8 的后缀中，必须有七个顶点在距离阈值 6 下构成团，且其中三个在阈值 7 下也构成团。Lean 穷尽后一种三角形，并在其公共邻域中排除了补足所需的四顶点团。[规约证明](Bounds/Reduction.lean) · [搜索覆盖性](Bounds/Search.lean)

独立 C++20 程序先列出阈值 6 下全部 **3,198** 个不同的七顶点团，再检查每个团中的三角形。含阈值 7 三角形的团数为 **0**。程序独立实现编辑距离、建图及搜索。[复算源码](verify.cpp)

## 高距离区的通式

当 $6(n-d)<d\le n$ 时，$E_3(n,d)=4$。假设存在五个码字，其中至少四个词的长度不低于 d。对这四个词的前 d 列逐列计数，每列至少有一对相同字母。任何一对词最多在 n − d 个对齐位置相同，否则替换不同位置、增删尾部，就能用少于 d 次编辑完成转换。把六对的计数相加，得到矛盾。空串与三个长 n 的常值词达到四词下界。这个证明对 (10,9) 直接适用。[一般定理](Bounds/Column.lean)

对 (10,8)，删去各词首字母使距离至多下降 1，所得词仍不同。将 (9,7) 的上界用于这些词即得上界 7。仓库给出了六词构造，此处保留两个可能值。[删首引理](Bounds/Puncture.lean) · [下界构造](Bounds/Witness.lean)

## 复现

安装 Elan 及 Git 后，在仓库根目录运行以下命令。

```sh
lake build
c++ -O3 -std=c++20 -Wall -Wextra -pedantic verify.cpp -o verify
./verify
```

Lean 版本固定为 4.19.0，Lake 清单固定了共用的编辑距离与位图实现的 Git 提交。`optimal_9_7` 及据此推出的 `upper_10_8` 通过 `native_decide` 执行一次有限判定，依赖 Lean 原生编译器及 `Lean.ofReduceBool`。一般定理 `optimal_four`、特例 `optimal_10_9` 和显式下界均由内核核验。构建日志列出每个主定理的实际公理依赖。[有限计算](Bounds/Computation.lean) · [共用实现](https://github.com/bottledkzk/ternary-edit-code-lean/tree/c2905b744224a7b1689c2592052efdfc99dbc271)

本研究的推导、实现与文稿使用了 OpenAI Codex。稿件尚未经同行评审，公开码表比较不能单独确定学术优先权。
