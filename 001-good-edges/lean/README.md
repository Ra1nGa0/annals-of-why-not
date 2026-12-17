# Checking the proofs · 复查形式化证明

**Lean 4.19.0 · Mathlib v4.19.0**

[Statements](GoodEdges.lean) · [Definitions](Graph.lean) · [Audit log](verify.log) · [Proof notes](proof-notes.md)

## Run

From this directory in Linux or WSL, with Git, Elan, Bash and Python 3 installed, run

```bash
bash prepare.sh
lake env bash verify.sh
```

The first command resolves the pinned dependencies and requests the Mathlib modules imported by [Core.lean](Core.lean). The second builds all proof modules in a fresh temporary directory, checks the transitive axiom lists and replays the project declarations through Lean's kernel. A successful check ends in `PASS`. If Lean and the matching Mathlib files are already on your paths, `bash verify.sh` accepts that environment directly.

## What was checked?

[Graph.lean](Graph.lean) represents an undirected edge by a pair of distinct vertices, accepts either traversal direction and excludes both duplicate and reversed parallel edges. The path definition requires the departing vertex to be absent from all subsequent edges. The real-valued labels in `Good` may tie. [Exact.lean](Exact.lean) uses `IsGreatest` to require both attainability and a universal bound over all finite vertex types of the stated size.

| Module | Role |
| --- | --- |
| [Core](Core.lean), [Graph](Graph.lean) | The two-way connection between good graphs and switch networks with unique routes |
| [Cyclic](Cyclic.lean) | The cyclic lower bound for every admissible order |
| [Energy](Energy.lean), [Rectangle](Rectangle.lean), [Levels](Levels.lean), [Exact](Exact.lean) | The two-extra-vertices theorem, including the special case of 18 vertices |
| [Potential](Potential.lean), [Cover](Cover.lean), [Estimates](Estimates.lean), [Aggregate](Aggregate.lean) | Telescoping charges, fractional cover and quantitative estimate |
| [GoodEdges](GoodEdges.lean) | The general upper bound and its even-order corollary |
| [Audit](Audit.lean), [Replay](Replay.lean) | Definitions, axioms and kernel replay in a fresh external-dependency environment |

The axiom check requires precisely `propext`, `Classical.choice` and `Quot.sound` for all seven audited results. Replay excludes executable declarations marked unsafe or partial, following Lean's replay mechanism. The 400 logical declarations in the [local run](verify.log) were replayed without importing any project theorem in the base environment.

## 中文说明

进入本目录，按上面的两条命令即可重跑。先读 [Graph.lean](Graph.lean) 中的 `Simple`、`Path`、`Good`，再看 [Exact.lean](Exact.lean) 里的 `Possible` 和 `Exact`。它们把「存在达到这个边数的图」和「所有合规图都不能超过这个边数」放在一起。

第二条定理用自然数减法将负数截到 0，再平方消去根号。纸稿使用最大匹配，形式化使用显式的分数顶点覆盖，详见[证明说明](proof-notes.md)。Lean 验证的是所列定义下的定理。文献优先权、同行评审和引用的外部定理不在检查范围内。
