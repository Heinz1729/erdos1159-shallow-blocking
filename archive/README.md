# 历史版本

从[研究时间线](../docs/research-timeline.md)可按轮次查找当时的问题、手稿和已证范围。两份汇总 ZIP 各含一套可复核的历史工程，其中的数学结论以该包的假设和入口定理为准。[当前证明状态](../papers/README.md) · [与已有工作的关系](../PRIORITY.md)

| 归档 | SHA-256 |
| --- | --- |
| [展开、交换与特殊平面](Erdos1159-Stage-Research.zip) | `806df2468c9b1b53ae58c662e0597b16600d222874fcc3c7f89f70fccd7b4be1` |
| [首层固定后的自适应配对](Erdos1159-TaskPair-Research.zip) | `53dd378ddd8733399ec1ef19a8b35ef15c92e4a174edc35add62bab5efede4ea` |

解压第一份可读 `Stage.html`，用 `Release-replay.txt` 核对当期 Lean 结果。第二份的入口是 `TaskPair.html` 和 `Kernel-replay.txt`。每个压缩包的 `README-zh.txt` 都给出了本包的构建命令。

## 早期版本的证据

- [首份完整主定理核验记录](evidence/Baseline-verification.txt)摘自 11 月 26 日的 `Erdos1159-verified.zip`，列有定理陈述、公理输出、内核重放结果和源文件 SHA-256。
- [19 份旧包的 SHA-256 清单](evidence/Previous-archives.txt)摘自 Stage 汇总包的 `Previous-archives.txt`。其中第一项对应上述已核验主定理包。这两份证据文件均保留了原件字节。
- [时间线中的早期手稿与 Lean 源文件](milestones/)按研究阶段保存。[来源清单](milestones/SOURCES.tsv)列出各文件所属的旧包和包内路径。每个选录的 Lean 文件按当时的依赖阅读，当前可整库运行的工程位于 [lean/](../lean/README.md)。

11 月 26 日已有公开证明覆盖线性 spread 平移平面上的部分静态常数界。阅读特殊平面章节时请同时参照对应的公开证明。[独立仓库的 PR 863](https://github.com/1337isnot1337/solved-conjectures/pull/863)
