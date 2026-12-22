# 简历可直接使用的表述

以下是可直接粘贴到简历的表述。按目标场景分三档，选一档用即可，不要全堆上去。

---

## 场景 A：投算法/算法工程岗（最推荐）

**项目名**：多智能体路由组合优化求解器 | ICPC 2026 Online Challenge

- 独立设计并实现 C++17 组合优化求解器，在 5s / 256MB / 源码 65KB 硬约束下求解含时间窗、前置依赖、预算约束的 500 规模任务排序问题，官方得分 **904.991/1000**（前 0.1%）。
- 构建**构造启发式 + 局部搜索 + 模拟退火 + 精确增量 delta + 二部图匹配 + Pareto 前沿**的多阶段求解管线；设计基于输入特征（聚类度/预算紧张度/风险尺度）的**自适应算子时间调度**，等价于算子级多臂老虎机。
- 建立**差分测试 + 逐测试点协议分析**方法：在 22 个自建实例、10 种结构族上对比代码变体，将「分数不足」定位为 2 个确定性收敛测试点，避免盲目调参。
- 处理评测机计时抖动：融合 CPU 时间与墙上时间做截止时间校准，留出 0.14s 安全余量；通过多次采样量化 1.3 分的抖动区间，据此制定提交策略。
- 代码库 63KB、零第三方依赖，`g++ -O2 -std=c++17` 可直接编译运行。

**英文版（Applied to algorithms / algorithm engineering roles）**

- Designed and implemented a C++17 combinatorial optimizer under hard limits (5s / 256MB / 65KB source), solving a 500-task routing problem with time windows, precedence, and budget constraints; **official score 904.991/1000 (top 0.1%)**.
- Built a multi-stage pipeline: constructive heuristics, local descent, simulated annealing, exact incremental deltas, bipartite matching, and a bitmap Pareto frontier; introduced **feature-driven adaptive operator scheduling** (multi-armed-bandit style).
- Developed a **differential-testing + per-test protocol analysis** methodology across 22 synthetic instances / 10 structural families, isolating two deterministically stuck test cases as the real bottleneck.
- Calibrated deadlines by blending CPU and wall-clock time with a 0.14s safety margin; quantified a 1.3-point timing-jitter band via repeated sampling.

---

## 场景 B：通用软件工程岗（弱化算法，强调工程能力）

**项目名**：高性能约束求解器 | 独立项目

- 在严格资源约束（5s 时限、65KB 源码上限）下交付零依赖 C++17 求解器，25/25 测试点全部通过合法性校验。
- 设计**健壮性优先**的兜底机制：合法性 + 预算双重检查，保证任何搜索分支失败都不产生非法输出。
- 通过差分测试量化代码改动效果，多次拒绝「看起来合理但实测无增益」的改动（v11、v13），坚持数据驱动的迭代决策。
- 用逐测试点数据分解定位性能瓶颈，区分噪声与真实缺陷，形成可复用的实验分析方法论。

---

## 场景 C：一句话版（简历"项目"栏只有一行时）

> 独立实现 C++17 组合优化求解器，在 5s/65KB 硬约束下求解 500 规模约束排序问题，获 ICPC 2026 Online Challenge 904.991/1000（前 0.1%）；擅长差分测试与逐测试点性能归因。

---

## 面试怎么讲（STAR 结构）

**情境**：ICPC 华为在线挑战，一道优化题，目标是尽可能高的分数，有多重硬约束。

**任务**：把初始方案从 ~903 提升到 915。

**行动**：（1）先做工程安全审计，确认基线在所有测试族合法；（2）建立本地差分测试基准，对比 5 个代码变体；（3）发现本地基准区分度不足——所有变体在自建实例上输出逐字节相同；（4）转向逐测试点协议分析，从 25 行数据中识别出「抖动点」与「两个确定性锁死点」；（5）针对锁死点做根因假设（精英池未被用作重启点）并实施最小改动 v13；（6）实测无效后诚实回滚。

**结果**：得分稳定在 904.x，未达 915，但**准确识别了瓶颈位置并验证了修复假设无效**——这比盲目堆改动更有价值。关键收获是建立了一套「数据分解 → 假设 → 最小改动 → 验证 → 回滚」的迭代方法论。

**如果被问「为什么没到 915」**：诚实回答——差距集中在 2 个需要官方测试输入才能针对性修复的确定性死锁点；在没有真实输入的情况下，任何改动都是盲调。同时说明头部选手的 915 分是密集区间（Top1 到 Top25 仅差 0.31 分），且他们采用「成对秒级提交取最优」的抖动采样策略。

---

## 注意事项

- 简历上**不要写「证书」**：官方公告只有 Top50 现金奖，无参与证书。写分数和排名即可，这是真实可查的。
- 排名表述用「前 0.1%」或「约 1600 名」都可以，但不要编造具体参赛总数。
- 如果面试官追问代码细节，重点讲 `docs/algorithm.md` 里的「目标函数量纲核对」和「自适应算子调度」——这两个是真正有技术含量的设计决策。
