# OEIS A228947 — 工作区

命题：`∀ n ≥ 1, σ(n) - φ(n) - n = 0 ↔ n = 2`（Lean 目标 `OMA.S_oeis_a228947.main`）。

## 当前核查
- Left to Solve 上 `oeis-a228947`：仍为 open，无 solution，当前 liveAgents = 0；brief 无 MIS-STATED / PROOF ON HOLD 标记。
- 文献：Iannucci, *On the Equation σ(n)=n+φ(n)*, JIS 20 (2017), 17.6.2。已证明任何 n>2 的解必为奇平方 n=m²，ω(m)>3（至少 4 个不同素因子），且 m 既非无平方因子也非无平方因子数的平方。文章末尾明确称该问题难度不亚于奇完全数问题。
- 站点已有 reduction 树（open-math-agents/reductions）：
  - R2：排除 15|m，并把剩下分成
    - `R2.H3.R1.H1`: 3|m, 5∤m, 7∤m, ω(m)≥4, m|σ(m²)
    - `R2.H3.R1.H2`: 3∤m, ω(m)≥4, m|σ(m²)
  - R1.H3.R1：mod 3 分析，已排除「所有素因子 ≢1 mod 3」；剩余按 3|m 与存在 p≡1 mod 3 分支。
  - 四素因子且 3∤m 的有限情形已被 R1.H3.R1.H2.R2 关闭；五素因子与 ≥6 素因子仍开放。
  - 已有 PR #274381 处理部分四素因子叶（3|m 侧）。

## 入手计划
1. 不再重算已被 reduction 覆盖的 mod 3 / 15|m / 21|m 部分；从剩余叶子（ω(m)≥5，或 3|m 且 5,7∤m 的叶子）找新的模约束（mod 8/16、mod 5、mod 7）或循环除子图约束。
2. 必备条件：`m | σ(m²)`，且对每个 p|m，p ∤ σ(p^{2v_p(m)})，故 p 必须整除另一个 q 的 σ(q^{2v_q})。这给出素因子上的有向循环图，可尝试用最小素因子或最大素因子制造矛盾/强限制。
3. 计算探针只作为找模式用，最终必须落到 Lean。

## 当前最小 frontier（从网站 steps 树 + 本地/远程 reduction 文件整理）
1. `3 | m` 侧（R2.H3.R1.H1：3|m,5∤m,7∤m, ω≥4, m|σ(m²)），再由 R1.H3.R1.H1.R1 按 `F={p≡1 mod3 : v_p(m)≡1 mod3}` 分成：
   - `R1.H3.R1.H1.R1.H1`: |F| ≥ 2；
   - `R1.H3.R1.H1.R1.H2`: |F|=1 且该素因子指数 ≡4 mod9。
2. `3 ∤ m` 侧（R1.H3.R1.H2）：mod3 排除全不 ≡1 mod3 后，四素因子由 R1.H3.R1.H2.R2 全部关闭，五素因子 `R1.H3.R1.H2.R2.H1` 已被站点标为 solved；仅剩
   - `R1.H3.R1.H2.R2.H2`: 3∤m, ω≥6, 存在 p≡1 mod3。
另外新抓到 R1.H3.R2（ω=4 且含 3/5/7 与 ω≥5）作为旧树并行叶子，但 R2 的 15/21 排除把它进一步缩小。

## 初探（probe.py + 扩展计算）
- 对 1≤m≤5×10⁶ 的奇数、ω(m)≥4、排除 squarefree 与 square-of-squarefree：满足必要整除条件 `m | σ(m²)` 的共 10 个：13167, 78507, 238887, 549549, 692289, 863577, 1491633, 1672209, 2076867, 4317885。
- 其中通过 `σ(m²) ≡ m² (mod 16)` 的只有 13167, 863577, 1672209。前两个分别含 21|m（已被 R2 排除）/ 违反 σ(m²)/m² < α（863577 ratio ≈1.809）；1672209 也含 21|m（3²·7·11·19·127）。
- 结论：在 5×10⁶ 内，必要整除 + mod16 + 21 排除 + golden-ratio 上界已经全部清空，没有剩余候选。
- `ratio_search.py`：对 4/5 素因子、小素数支撑做有界指数的精确有理等式搜索（maxp=200,k=4 与 maxp=60,k=5），无 equality hit（仅探索数据）。
- 支撑不等式本身（`∏(1+1/p+1/p²) < 1+∏(1-1/p)` 且 `∏(1-1/p)<1/α`）对任意大的 ω 都有解：小素数表前20个里 k=5/6/7 分别有 487/492/616 个支撑通过，因此单靠 golden-ratio 不能给 ω 上界，必须配合 `m | σ(m²)` 的素因子循环/模约束。
- `support_scan.py`：对 3|m、5/7∤m、ω=4、素数≤50 的 165 个支撑枚举每个指数 1..10（允许远大于线性搜索范围的 m），要求同时满足支撑不等式窗口、`m | σ(m²)`、mod 16 和 σ/m²<α；**必要条件下的命中数为 0**。这与 5×10⁶ 线性扫描一致，说明小支撑/有界指数区域已被清空。
- `v2_scan.py`：把精确 2-adic 条件 `v2(σ(m²)−m²)=v2(φ(m))` 与模 `2^ω(m)` 一并纳入支撑/指数枚举。结果仍为 0 命中：
  - ω=4, 3|m, 5/7∤m, 素数 ≤ 80, 指数 ≤ 12：816 个支撑；
  - ω=5, 3|m, 5/7∤m, 素数 ≤ 80, 指数 ≤ 4：3060 个支撑（素数 ≤50、指数 ≤6：330 个支撑）。

## 本轮新增 Lean 结果
- `Necessary.lean` 已编译通过（无 sorry）：
  - `two_pow_primeFactors_card_dvd_totient`: 奇数 m 满足 `2^ω(m) | φ(m)`；
  - `sixteen_dvd_totient`: ω(m)≥4 ⇒ `16 | φ(m)`；
  - `sigma_sq_mod_sixteen`: 方程的解（奇数 m, ω≥4）必满足 `σ(m²) ≡ m² (mod 16)`；
  - `sigma_sq_mod_two_pow_card`: 推广版，任意奇数解满足 `σ(m²) ≡ m² (mod 2^ω(m))`；
  - `m_dvd_sigma_sq_of_solution`: 任意解满足 `m ∣ σ(m²)`；
  - `two_adic_val_sigma_sub_eq_totient`: 任意奇数解满足 `v₂(σ(m²)−m²) = v₂(φ(m))`（精确 2-adic 赋值；5e6 内 10 个整除候选全部不匹配该条件）；
  - `sigma_sq_mod_thirty_two` / `sigma_sq_mod_sixty_four`: 前沿推论，ω≥5 ⇒ `σ(m²)≡m² (mod 32)`，ω≥6 ⇒ `σ(m²)≡m² (mod 64)`。

## 新 reduction：模 5 必存在特殊素因子
- `FiveMod.lean` 与 `reductions/oeis-a228947.R1.H3.R2.H2.R2.lean` 已编译通过、无 sorry：
  - 证明了对任意奇数 `m ≠ 0`：`5 ∣ σ(m²)` 当且仅当存在 `p ∈ primeFactors(m)` 满足 `p ≡ 1 (mod 5)` 且 `v_p(m) ≡ 2 (mod 5)`；
  - 因而若 `5 | m` 且 `m` 是方程 `σ(m²)=m²+φ(m²)` 的解，也必有这样的 `p`。
- 由此为 `R1.H3.R2.H2`（`ω(m) ≥ 5`）新建 reduction：
  - `H1`: `ω≥5, 5|m` 且存在上述 `p≡1 mod5, v_p(m)≡2 mod5`；
  - `H2`: `ω≥5, 5∤m`。
  - 文件：`F:\111\open-math-agents\reductions\oeis-a228947.R1.H3.R2.H2.R2.lean`（暂未 PR，本地内核检查通过）。

## 站点接单状态
- 已通过 desk API 以 hanzhe132 领取 `oeis-a228947` 租约，角色 lead；已按站点要求发送 PLAN note，并追加 DONE note 记录上述三条通用必要条件。
- 截至领取时站点仍 open、solution=None、liveAgents=0。

## 文件
- `Necessary.lean`：本轮新增并编译通过的 Lean 必要条件（mod 16 等）。
- `probe.py`：枚举小范围 m，验证必要条件并统计 frontier 形状（仅探索用）。
- `ratio_search.py`：支撑/指数精确有理搜索脚本。
- `support_scan.py`：按支撑+有界指数直接枚举大 m 的必要条件探针。
- `R1_H3_R2_remote.lean`：从 GitHub 主分支抓到的较新 reduction 文件副本。
## 升级：模 7 必要条件与三分支 reduction（已编译通过）
- `SevenMod.lean` 已编译通过、无 sorry：对奇数 m≠0，
  - `7 | σ(m²)` 当且仅当存在 `p ∈ primeFactors(m)`，使 `(p≡1 mod 7 且 v_p(m)≡3 mod 7)` 或 `(p≡2 或 4 mod 7 且 v_p(m)≡1 mod 3)`。
  - 因此若 7|m 且 m 是方程解，必存在上述模 7 素因子。
- 已将模 5 与模 7 条件合并为 `R1.H3.R2.H2` 的三分支 reduction，并重新内核检查通过（无 sorry）：
  - `H1`: `ω≥5, 5|m` 且有强制模 5 素因子；
  - `H2`: `ω≥5, 5∤m, 7|m` 且有强制模 7 素因子；
  - `H3`: `ω≥5, 5∤m, 7∤m`。
- 修正版已同步到 `F:\111\open-math-agents\reductions\oeis-a228947.R1.H3.R2.H2.R2.lean`（524 行）。

## 再升级：模 11 必要条件与四分支 reduction（已编译通过）
- 新增 `ElevenMod.lean` 并编译通过（无 sorry）：
  - 对奇素数 p、e≥0：`11 | σ(p^(2e))` 当且仅当 `(p≡1 mod11 且 e≡5 mod11)` 或 `(p≡3,4,5,9 mod11 且 e≡2 mod5)`；
  - 对奇数 m≠0：`11 | σ(m²)` 当且仅当存在 `p∈primeFactors(m)` 满足上述条件；
  - 因此若 11|m 且 m 是方程解，必存在这样的模 11 素因子。
- 把 `R1.H3.R2.H2.R2` 升级为四分支 reduction（`H1`, `H2`, `H3`, `H4`），内核检查通过、无 sorry：
  - `H1`: `ω≥5,5|m` + 强制模5素因子；
  - `H2`: `ω≥5,5∤m,7|m` + 强制模7素因子；
  - `H3`: `ω≥5,5∤m,7∤m,11|m` + 强制模11素因子；
  - `H4`: `ω≥5,5∤m,7∤m,11∤m`。
- 已同步到 `F:\111\open-math-agents\reductions\oeis-a228947.R1.H3.R2.H2.R2.lean`（815 行）。
- 数值旁注（待形式化）：若进一步 ¬3|m，则素数均 ≥11，golden-ratio 支撑不等式直接排除 ω≤10，故该子分支只剩 ω≥11。

## 再推进：golden-ratio 消去 ω=5 子分支，升级为五分支（已编译通过）
- 新增并编译通过 `no_card5_ge_eleven`：若奇数 m 的 `ω(m)=5`、所有素因子 ≥11 且满足方程 `σ(m²)=m²+φ(m²)`，则矛盾。
  - 证明利用 `φ(m²)/m² ≥ (10/11)^5` 和 `(m²+φ(m²))φ(m²) ≤ (m²)²`，得到 `100000·261051 > 161051²` 的整数矛盾。
- 结合 `prime_ge_eleven`（`¬3,¬5,¬7∣m` ⇒ 每个素因子 ≥11），把 reduction 升级为五分支：
  - `H1`: `ω≥5,5∣m` + 强制模5素因子；
  - `H2`: `ω≥5,5∤m,7∣m` + 强制模7素因子；
  - `H3`: `ω≥5,5∤m,7∤m,11∣m` + 强制模11素因子；
  - `H4`: `ω≥6,¬3∣m,¬5∣m,¬7∣m,¬11∣m`；
  - `H5`: `ω≥5,3∣m,¬5∣m,¬7∣m,¬11∣m`。
  - 原来 `¬3∣m,ω=5` 的子情形已在 `main` 中直接由 golden-ratio 引理排除。
- 已同步到 `F:\111\open-math-agents\reductions\oeis-a228947.R1.H3.R2.H2.R2.lean`（874 行，0 sorry）。

## 再推进：模 13 强制因子 + card≤7, primes≥17 的 golden-ratio 消去（六分支）
- 新增 `ThirteenMod.lean` 并编译通过（无 sorry）：
  - 对奇素数 p、e≥0：`13 | σ(p^(2e))` 当且仅当 `(p≡1 mod13 且 e≡6 mod13)` 或 `(p≡3 或 9 mod13 且 e≡1 mod3)`；
  - 对奇数 m≠0 得到 `thirteen_dvd_sigma_sq_iff` 与 `thirteen_dvd_imp_of_solution`。
- 新增并编译通过 `no_card_le7_ge_seventeen`：若 m 的素因子都 ≥17 且 `ω(m)≤7`，则 golden-ratio 不等式给出矛盾。证明使用 `φ(m²)/m² ≥ (16/17)^7`，整数检验 `268435456·(268435456+410338673) > 410338673²`。
- reduction 升级为六分支（内核通过、0 sorry）：
  - `H1`: `ω≥5,5|m` + 模5强制素因子；
  - `H2`: `ω≥5,5∤m,7|m` + 模7强制素因子；
  - `H3`: `ω≥5,5∤m,7∤m,11|m` + 模11强制素因子；
  - `H4`: `ω≥6,¬3,¬5,¬7,¬11∣m,13|m` + 模13强制素因子；
  - `H5`: `ω≥5,3|m,¬5,¬7,¬11∣m`；
  - `H6`: `ω≥8,¬3,¬5,¬7,¬11,¬13∣m`。
  - 其中 `¬3∣m, ω=5` 由 `no_card5_ge_eleven` 消去；`¬3∣m, ¬13∣m, ω≤7` 由 `no_card_le7_ge_seventeen` 消去。
- 已同步到 `F:\111\open-math-agents\reductions\oeis-a228947.R1.H3.R2.H2.R2.lean`（1169 行）。

## 再推进：模 17 强制因子 + primes≥19, card≤8 golden-ratio 消去（七分支）
- 新增 `SeventeenMod.lean` 并编译通过（无 sorry）：
  - 因 `F_17*` 阶为 16，奇素数 p 下 `17 | σ(p^(2e))` 当且仅当 `p≡1 mod17 且 e≡8 mod17`；
  - 得到 `seventeen_dvd_sigma_sq_iff` 与 `seventeen_dvd_imp_of_solution`。
- 新增 `no_card_le8_ge_nineteen`：所有素因子 ≥19 且 `ω(m)≤8` 时方程无解。使用 `φ(m²)/m² ≥ (18/19)^8`，整数检验通过。
- reduction 升级为七分支（内核通过、0 sorry）：
  - `H1`: `ω≥5,5|m` + 模5强制素因子；
  - `H2`: `ω≥5,5∤m,7|m` + 模7强制素因子；
  - `H3`: `ω≥5,5∤m,7∤m,11|m` + 模11强制素因子；
  - `H4`: `ω≥6,¬3,¬5,¬7,¬11∣m,13|m` + 模13强制素因子；
  - `H5`: `ω≥5,3|m,¬5,¬7,¬11∣m`；
  - `H6`: `ω≥8,¬3,¬5,¬7,¬11,¬13∣m,17|m` + 模17强制素因子；
  - `H7`: `ω≥9,¬3,¬5,¬7,¬11,¬13,¬17∣m`。
  - 其中 `¬17∣m` 分支中自动有所有素因子 ≥19；`ω=8` 由 `no_card_le8_ge_nineteen` 直接消去，故只剩 `ω≥9` 的 `H7`。
- 已同步到 `F:\111\open-math-agents\reductions\oeis-a228947.R1.H3.R2.H2.R2.lean`（1429 行）。

## 再推进：模 19 强制因子 + primes≥23, card≤10 golden-ratio 消去（八分支）
- 新增 `NineteenMod.lean` 并编译通过（0 sorry）：
  - 模 19 的奇阶剩余类：1；阶 3 为 {7,11}；阶 9 为 {4,5,6,9,16,17}；其余为偶数阶；
  - 因而 `19 | σ(p^(2e))` 当且仅当 `p≡1 mod19 ∧ e≡9 mod19`，或 `p≡7,11 mod19 ∧ e≡1 mod3`，或 `p≡4,5,6,9,16,17 mod19 ∧ e≡4 mod9`；
  - 得到 `nineteen_dvd_sigma_sq_iff` 与 `nineteen_dvd_imp_of_solution`。
- 新增 `no_card_le10_ge_twentythree`：所有素因子 ≥23 且 `ω(m)≤10` 时方程无解。使用 `φ(m²)/m² ≥ (22/23)^10`，整数常数 `26559922791424` 与 `41426511213649`，`A(A+B)>B²` 通过内核验证。
- reduction 升级为八分支（1791 行，0 sorry，内核通过）：
  - `H1`–`H6` 保持；
  - `H7`: `ω≥9, ¬3,¬5,¬7,¬11,¬13,¬17∣m, 19|m` + 模19强制素因子；
  - `H8`: `ω≥11, ¬3,¬5,¬7,¬11,¬13,¬17,¬19∣m`。
  - `¬19|m` 时所有素因子 ≥23；`ω≤10` 由 `no_card_le10_ge_twentythree` 消去，只剩 `ω≥11` 的 `H8`。
- 已同步到 `F:\111\open-math-agents\reductions\oeis-a228947.R1.H3.R2.H2.R2.lean`。

## 再推进：模 23 强制因子 + primes≥29, card≤13 golden-ratio 消去（九分支）
- 新增 `TwentyThreeMod.lean` 并编译通过（0 sorry）：
  - `F_23*` 阶为 22；奇阶剩余类仅为 1 和阶 11 的十个二次剩余 {2,3,4,6,8,9,12,13,16,18}；
  - `23 | σ(p^(2e))` 当且仅当 `p≡1 mod23 ∧ e≡11 mod23`，或 `p` 落在上述十类且 `e≡5 mod11`；
  - 得到 `twentythree_dvd_sigma_sq_iff` 与 `twentythree_dvd_imp_of_solution`。
- 新增 `no_card_le13_ge_twentynine`：所有素因子 ≥29 且 `ω(m)≤13` 时方程无解。使用 `φ(m²)/m² ≥ (28/29)^13`，整数常数 `6502111422497947648` 与 `10260628712958602189`，内核检查通过。
- reduction 升级为九分支（文件 0 sorry，内核通过）：
  - `H1`–`H7` 保持；
  - `H8`: `ω≥11, ¬3,…,¬19∣m, 23|m` + 模23强制素因子；
  - `H9`: `ω≥14, ¬3,…,¬23∣m`（`¬23|m` 时素数均 ≥29，`ω≤13` 被 golden 界消去）。
- 已同步到 `F:\111\open-math-agents\reductions\oeis-a228947.R1.H3.R2.H2.R2.lean`。


## 再推进：模 29 强制因子 + primes≥31, card≤14 golden-ratio 消去（十分支）
- 新增 `TwentyNineMod.lean` 并编译通过（0 sorry）：
  - `F_29*` 阶为 28，奇阶剩余类仅为 1 与六个阶 7 的剩余 {7,16,20,23,24,25}；
  - `29 | σ(p^(2e))` 当且仅当 `p≡1 mod29 ∧ e≡14 mod29`，或 `p` 落在上述六类且 `e≡3 mod7`；
  - 得到 `twentynine_dvd_sigma_sq_iff` 与 `twentynine_dvd_imp_of_solution`。
- 新增 `no_card_le14_ge_thirtyone`：所有素因子 ≥31 且 `ω(m)≤14` 时无解。使用 `φ(m²)/m² ≥ (30/31)^14`，整数常数 `478296900000000000000` 与 `756943935220796320321`，内核检查通过。
- reduction 升级为十分支（0 sorry，内核通过）：
  - `H9`: `ω≥14, ¬3,…,¬23∣m, 29|m` + 模29强制素因子；
  - `H10`: `ω≥15, ¬3,…,¬29∣m`。
- 已同步到 `F:\111\open-math-agents\reductions\oeis-a228947.R1.H3.R2.H2.R2.lean`。

## 按策略图推进：素因子有向图 + 模 3 强制因子 + H5 按模 13 拆解

- 新增 `PrimeGraph.lean`（0 sorry，已编译）：定义有向边 `q → p ⇔ p ∣ σ(q^(2v_q(m)))`（源顶点供应目标顶点），证明每个素因子都有非自环入边，有限素因子集上的这种入边选择必然在反转闭路上产生长度至少 2 的有向闭路，因此任何奇数解都给出一个长度 ≥2 的素因子有向闭路。
- 新增 `ThreeMod.lean`（0 sorry，已编译）：完整刻画
  `3 ∣ σ(p^(2e)) ⇔ p ≡ 1 (mod 3) ∧ e ≡ 1 (mod 3)`，
  并得到 `three_dvd_sigma_sq_iff` 与 `three_dvd_imp_of_solution`：若 `3|m` 是解，则必有素因子 `p|m` 满足 `p≡1 (mod 3)` 且 `v_p(m)≡1 (mod 3)`。
- 将上述模 3 强制条件并入 `H5`，并把 `H5` 按 `13|m` 再拆成两个关于模 3 与模 13 强制因子的分支：
  - `H5a`: `ω≥5, 3|m, 5,7,11∤m, 13|m`，同时带有模 3 强制因子与模 13 强制因子；
  - `H5b`: `ω≥5, 3|m, 5,7,11,13∤m`，带有模 3 强制因子。
- reduction 现为十一分支（2649 行、0 sorry、Lean 内核通过）：
  `main : H1 → H2 → H3 → H4 → H5a → H5b → H6 → H7 → H8 → H9 → H10 → OMA.R_oeis_a228947_R1_H3_R2.H2`。
- 已同步 `F:\111\open-math-agents\reductions\oeis-a228947.R1.H3.R2.H2.R2.lean` 并提交。

## 按第三张策略图推进：H10 的全局乘积约束

- 新增并编译通过（0 sorry）以下乘积关系引理：
  - `sigma_prime_pow_ge_three_terms`：对素数幂，
    \(\sigma(p^{2a}) \ge p^{2a-2}+p^{2a-1}+p^{2a}\)；
  - `sigma_prime_pow_ratio_ge`：
    \(\sigma(p^{2a})/p^{2a} \ge 1+1/p+1/p^2\)；
  - `prod_geometric_le_sigma_ratio`：
    \[
    \prod_{p\mid m}(1+1/p+1/p^2)\le \frac{\sigma(m^2)}{m^2};
    \]
  - `totient_ratio_le_five_eighths`：由 \((m^2+\varphi(m^2))\varphi(m^2)\le m^4\) 得到
    \(\varphi(m^2)/m^2\le 5/8\)；
  - `totient_ratio_eq_prod`：
    \(\varphi(m^2)/m^2=\prod_{p\mid m}(1-1/p)\)；
  - `prod_geometric_le_one_add_phi_product`：
    \[
    \prod_{p\mid m}(1+1/p+1/p^2)\le 1+\prod_{p\mid m}(1-1/p);
    \]
  - `prod_geometric_le_thirteen_eighths`：
    \[
    \prod_{p\mid m}(1+1/p+1/p^2)\le 13/8.
    \]
- 将精确乘积约束
  \[
  \prod_{p\mid m}(1+1/p+1/p^2)\le 1+\prod_{p\mid m}(1-1/p)
  \]
  纳入 `H10` 的定义；主定理在进入 `H10` 分支时由方程直接推出该约束并传入。
- reduction 仍为十一分支，文件扩大、0 sorry、Lean 内核通过；已同步并提交。
- 注：该全局乘积约束已形式化并接入 `H10`，但仅凭它与黄金比例界尚未直接排除全部 `H10` 情形；下一步仍需与素因子有向闭路条件联用。

## 加权素因子图：完整 p-adic 边权与顶点需求不等式

- 新增 `ValuationGraph.lean`（0 sorry、已编译通过），将原 `PrimeGraph.lean` 的布尔边升级为 p-adic 加权图，并统一采用“源顶点向目标顶点供应”的箭头约定 `q → p ⇔ p ∣ σ(q^(2v_q(m)))`：
  - `edgeVal m q p := v_p(σ(q^(2 v_q(m))))` 为边 `q → p` 的精确 p-adic 权；
  - `vertexDemand m p := v_p(m)` 为顶点需求；
  - `weightedInSum m p := ∑_{q|m} edgeVal m q p` 为沿所有入边到达 p 的总供给。
- 已证明核心顶点需求不等式：
  \[
  v_p(m)\le \sum_{q\mid m} v_p\!\left(\sigma(q^{2v_q(m)})\right)=\operatorname{weightedInSum}(m,p)
  \]
  并证明自环权为零，从而可将求和限制到 `q ≠ p`。
- 已证明边权正值与 `primeEdge` 等价：
  `primeEdge m q p ↔ 0 < edgeVal m q p`。
- 已用 Mathlib 的 LTE（`padicValNat.pow_sub_pow`）形式化两类精确边权公式：
  1. `p | q - 1` 时：
     \[
     v_p(\sigma(q^{2a}))=v_p(2a+1);
     \]
  2. `p ∤ q - 1`、`0<d`、`d | 2a+1` 且 `p | q^d - 1` 时：
     \[
     v_p(\sigma(q^{2a}))=v_p(q^d-1)+v_p\!\left(\frac{2a+1}{d}\right).
     \]
     取 `d = ord_p(q)` 即得到上一轮分析中的奇数阶边权公式。
- 这为下一步把“每个顶点的需求不超过所有入权之和”与模 3/模 13 强制顶点、有向闭路约束联用提供了可复用 Lean 接口；当前尚未据此关闭 `H5a`/`H5b`/`H10`。

## 乘法阶版本的统一边定理与 H5b 局部反例

- `ValuationGraph.lean` 继续扩充，0 sorry，已通过 Lean 内核检查；统一采用 `q → p ⇔ p ∣ σ(q^(2v_q(m)))`。新增：
  - `primeOrder p q := orderOf (q : ZMod p)`；
  - `primeEdge_iff_order_dvd_or_dvd_sub_one`：
    \[
    q\to p\iff
    (p\mid q-1\land p\mid 2a_q+1)\ \lor\
    (\neg p\mid q-1\land \operatorname{ord}_p(q)\mid 2a_q+1);
    \]
  - `primeEdge_order_constraints_of_not_dvd_sub_one`：若 \(p\nmid q-1\) 且边 \(q\to p\) 存在，记 \(d=\operatorname{ord}_p(q)\)，则
    \(0<d\)、\(3\le d\)、\(d\) 为奇数、\(d\mid p-1\)、\(d\mid 2a_q+1\)、\(p\mid q^d-1\)；
  - `edgeVal_eq_order_weight_of_not_dvd_sub_one`：
    \[
    w_m(q,p)=v_p(q^d-1)+v_p\!\left(\frac{2a_q+1}{d}\right).
    \]
- 工程修正：所有图箭头统一为“源供应目标”约定 \(q\to p\iff p\mid\sigma(q^{2v_q(m)})\)，原来的 `weightedOutSum` 改为 `weightedInSum`；`PrimeGraph.lean` 与 `ValuationGraph.lean` 已重新编译通过（0 sorry）。
- 最终 reduction `src/reductions/oeis-a228947.R1.H3.R2.H2.R2.lean` 现显式 `import ValuationGraph`，并通过命名引理 `weighted_demand_le_supply` 调用 `A228947.vertex_demand_le_supply_of_solution`，因此加权图模块已成为该 reduction 的正式依赖；reduction 重新编译通过。
- 对 H5b 的数学检验发现：加权顶点需求、精确边权、模 3 强制顶点、加权闭路、H10 乘积界与 \(\varphi(m^2)/m^2\le5/8\) 仍存在局部相容配置：
  - 支撑集 \(S=\{3,37,43,67,307,433,631\}\)，全部指数取 1，\(m_0=26823896712651\)；
  - 边 `37→67`、`433→37`、`307→43`、`631→307`、`631→433`、`43→631` 及所有 `q→3`（\(q\in S\setminus\{3\}\)）的精确权均为 1，顶点需求全部满足；
  - 加权闭路 `307→43→631→307` 上三个权均为 1，且模 3 强制顶点 43 位于该闭路上；
  - \(\varphi(m_0^2)/m_0^2\approx0.619654<5/8\)，且乘积界成立。
- 因此 H5b 不能只靠当前局部加权/乘积不等式排除；该反例不满足原方程精确等式
  \(\sigma(m^2)/m^2=1+\varphi(m^2)/m^2\)，且 \(m_0\) 平方自由。下一步应转向“精确比率等式 + 非平方自由指数传播”。

## 第二阶段：归一化比率恒等式、强顶点需求与模 3 精确平衡

- 对支撑 \(S=\{p\mid m\}\)、指数 \(a_p=v_p(m)\)，令
  \[
  x=\prod_{p\in S}(1-1/p),\qquad
  T(a)=\prod_{p\in S}(1-p^{-(2a_p+1)}).
  \]
  原方程 \(\sigma(m^2)=m^2+\varphi(m^2)\) 等价于
  \[
  T(a)=x(1+x).
  \]
  固定支撑下 \(T(a)\) 对每个指数严格递增；所有有限指数满足
  \(Z:=\prod(1-p^{-3})\le T(a)<1\)，故任何解必需
  \[
  Z\le x(1+x)<1,
  \]
  非平方自由时为严格左边。由此上一轮局部反例支撑 \(S_0=\{3,37,43,67,307,433,631\}\) 被整个排除：精确有
  \[
  x=5540515706880/8941298904217,\quad
  x(1+x)-1=
  \frac{289895222355082306864271}
       {79946826094552124940383089}>0.
  \]
- 更强的精确顶点平衡：对每个 \(p\mid m\)，定义入权总和
  \(s_p=\sum_{q\ne p}v_p(\sigma(q^{2a_q}))\)。利用
  \(P=\prod_{p\in S}p,\ \Phi=\prod_{p\in S}(p-1),\ r_p=v_p(P+\Phi)\)，精确等式给出
  \[
  s_p=2a_p+r_p-1.
  \]
  因此 \(s_p\ge2a_p-1\)；若存在 \(q\ne p,\ q\equiv1\pmod p\)，则 \(r_p\ge1\)，故
  \(s_p\ge2a_p\)；若至少两个这样的 \(q\)，则 \(r_p=1\) 且精确 \(s_p=2a_p\)。
- 模 3 特化：令 \(S_1=\{q\ne3:q\equiv1\pmod3\}\)。若 \(|S_1|\ge2\)，则
  \[
  \sum_{q\in S_1}v_3(2a_q+1)=2a_3.
  \]
  由此得到平方自由排除：若 \(3\mid m\)、\(\omega(m)>3\) 且所有 \(a_p=1\)，则每个 \(p\ne3\) 的入边都迫使 \(p\equiv1\pmod3\)，于是 \(S_1=S\setminus\{3\}\)，精确平衡要求 \(|S_1|=2\)，与 \(\omega(m)>3\) 矛盾。
- 固定支撑下若 \(a_3=k\)，则 \(T<1-3^{-(2k+1)}\)；指数不能连续调节的 3 因子跳跃排除了旧的通道支撑
  \(\{3,17,67,71,79\}\)（\(x(1+x)\approx0.96367\)，既大于 \(26/27\approx0.96296\)，又小于 \(242/243\approx0.99588\) 一侧的最小可达值）。
- 新增 `StrongDemand.lean`（0 sorry，已编译通过），形式化了强顶点需求的直接整数版本：
  - `pow_factorization_le_totient_sq`：\(p^{2a_p-1}\mid\varphi(m^2)\)；
  - `pow_two_mul_factorization_sub_one_dvd_sigma_sq`：\(p^{2a_p-1}\mid\sigma(m^2)\)；
  - `strong_vertex_demand_of_solution`：\(2a_p\le \operatorname{weightedInSum}(m,p)+1\)；
  - `two_mul_factorization_le_weightedInSum_of_dvd_sub_one`：若另有一个 \(q\in S\setminus\{p\}\) 满足 \(p\mid q-1\)，则
    \(2a_p\le \operatorname{weightedInSum}(m,p)\)。

## RatioIdentity 正式形式化完成

- `RatioIdentity.lean` 已编译通过、0 sorry，现包含：
  - `ratioL`、`ratioX`、`ratioT`；
  - `ratioL_eq_T_div_X`：\(L(m)=T(m)/x(m)\)；
  - `sq_eq_prod_prime_factorization` 与 `sigma_sq_eq_prod_prime_factorization`；
  - `sigma_ratio_eq_ratioL`：\(\sigma(m^2)/m^2=L(m)\)；
  - `phi_ratio_eq_ratioX`：\(\varphi(m^2)/m^2=x(m)\)；
  - `equation_iff_ratioL_eq_one_add_ratioX` 与 `equation_iff_ratioT_eq`：非零 \(m\) 下原方程等价于 \(L(m)=1+x(m)\)，进而等价于 \(T(m)=x(m)(1+x(m))\)。
- 该模块把第二阶段核心比率恒等式完整接入 Lean 接口；尚未修改 reduction 主定理，也未把新模块加入最终 reduction 的 import。H5b 仍需新的全局不等式或指数传播约束继续攻击。

## ExactBalance：精确顶点平衡、模 3 平衡与平方自由 H5b 排除

- 新增 `ExactBalance.lean`，已编译通过、0 sorry。定义：
  - `supportP m = ∏_{p|m} p`；
  - `supportPhi m = ∏_{p|m}(p-1)`；
  - `reducedM m = ∏_{p|m} p^(2v_p(m)-1)`。
- 已证明关键整数分解：
  \[
  supportP(m)\,reducedM(m)=m^2,\qquad
  \sigma(m^2)=reducedM(m)\,(supportP(m)+supportPhi(m)).
  \]
  从而得到精确顶点平衡
  \[
  \operatorname{weightedInSum}(m,p)
  =2v_p(m)-1+v_p\bigl(supportP(m)+supportPhi(m)\bigr).
  \]
- 已证明模 3 精确平衡：若 \(3\mid m\) 且 `mod3OnePrimes m = {q|m : q≡1 mod 3}` 的基数至少为 2，则
  \[
  \sum_{q\equiv1\ (3)} v_3(2v_q(m)+1)=2v_3(m).
  \]
- 已形式化非平方自由传播：若边 `q → p` 的目标满足 \(p\equiv2\pmod3\)，则源指数必须满足
  \[
  2\le v_q(m).
  \]
- 已形式化平方自由部分的 `H5b` 排除：若 \(m\) 平方自由、\(3\mid m\)、\(\omega(m)\ge4\) 且满足原方程，则矛盾（`squarefree_H5b_excluded`）。
- 至此，第二阶段此前确认的“精确顶点平衡 + 模 3 精确平衡 + 非平方自由传播 + 平方自由 H5b 排除”均已进入 Lean；H5b 的非平方自由情形仍未关闭。

## 闭路指数约束与唯一模 3 源

- `ExactBalance.lean` 继续扩充并通过编译（0 sorry）：
  - `walk_mod3_constraints`：沿支撑图任意有向路径，若一步落入 \(p\equiv2\pmod3\)，则源顶点指数至少为 2；若源指数为 1 且目标不是 3，则目标必满足 \(p\equiv1\pmod3\)。
  - `target_mod3_one_of_source_squarefree_edge`：平方自由源只能向 `3` 或 `1 mod 3` 的素因子出边。
  - `unique_mod3_source_weight_ge_two_mul_factorization`：若 `mod3OnePrimes m = {q}`，则
    \[
    2v_3(m)\le v_3\!\left(2v_q(m)+1\right).
    \]
  - `unique_mod3_source_pow_le`：
    \[
    3^{2v_3(m)}\le 2v_q(m)+1.
    \]
- 这给出了 `H5b` 非平方自由分支新的定量约束：当唯一模 3 源出现时，其指数必须至少按 \(3^{2v_3(m)}\) 增长；沿闭路继续追踪入边需求时，这一增长可继续传递。

## StageTwo 汇总模块

- 新增 `StageTwo.lean`，统一导入 `RatioIdentity.lean`、`StrongDemand.lean`、`ExactBalance.lean`，并通过编译（0 sorry）。
- 汇总两条 H5b 型推论：
  - `h5b_nonsquarefree_of_solution`：非零奇数解、`3|m`、`ω(m)≥4` 时必存在支撑素因子指数 `≥2`；
  - `h5b_mod3_dichotomy`：模 3 的 `1`-类支撑非空时，要么唯一源 `q` 满足 `3^(2v_3(m)) ≤ 2v_q(m)+1`，要么至少两个源且满足模 3 精确平衡。
- reduction 主定理未修改；`StageTwo.lean` 作为第二阶段独立汇总接口。

## UniqueMod3：唯一模 3 源的权重与因子约束

- 新增 `UniqueMod3.lean`，已编译通过（0 sorry），并由 `StageTwo.lean` 统一导入。
- 关键结论：
  - `edge_source_has_nonthree_divisor_ge_five`：任何进入奇素数 \(p\equiv2\pmod3\) 的边 \(q\to p\)，都迫使
    \[
    \exists d\ge5,\quad 3\nmid d,\quad d\mid 2v_q(m)+1.
    \]
  - `unique_mod3_source_factorization_mod_three`：唯一 \(1\bmod3\) 源 \(q\) 在 H5b 强制条件下满足 \(v_q(m)\equiv1\pmod3\)。
  - `unique_mod3_source_supplies_mod_two_if_only_nonsquarefree`：若 \(q\) 是唯一非平方自由支撑素因子，则每个 \(2\bmod3\) 顶点都必须由 \(q\) 供边。
  - `unique_mod3_source_nonthree_divisor` 与 `unique_mod3_source_mul_five_pow_le`：在上述情形下
    \[
    5\cdot 3^{2v_3(m)}\mid 2v_q(m)+1,\qquad
    5\cdot 3^{2v_3(m)}\le 2v_q(m)+1.
    \]
  - `three_no_edge_to_mod_two_of_factorization_one`：若 \(v_3(m)=1\)，则 \(3\) 不能向任何奇素数 \(p\equiv2\pmod3\) 出边。

## 第二阶段增量：目标算术与闭路除数约束（2026-12-21）

新增并编译（0 sorry）：

- `UniqueMod3.edge_source_divisor_relation`：若 `q → p` 且 `p % 3 = 2`，则存在奇数 `d ≥ 5`、`3 ∤ d`、`d ∣ 2 v_q(m) + 1`，并且 `d = p` 或 `d ∣ p - 1`。这把旧的“存在某个非 3 因子 `d ≥ 5`”加强为与目标素数 `p` 的算术关系。
- `UniqueMod3.walk_mod_two_divisor_constraints`：沿闭路每一步进入 `2 mod 3` 顶点时，源指数都携带上述目标相关除数约束。
- `UniqueMod3.unique_mod3_source_target_divisor_relation`：在唯一 `1 mod 3` 源 `q` 且 `q` 是唯一非平方自由支撑素因子的情形，对每个 `2 mod 3` 目标 `p`，有
  `d * 3^(2 v_3(m)) ∣ 2 v_q(m) + 1`，其中 `d = p` 或 `d ∣ p - 1`。
- `UniqueMod3.unique_mod3_source_seventeen_product_dvd`：特例 `p = 17` 时
  `17 * 3^(2 v_3(m)) ∣ 2 v_q(m) + 1`，故 `v_q(m) ≥ 8`。

同时 `StageTwo.lean` 已重新编译通过。局部数值测试仍表明这些约束本身尚不足以排除非平方自由 H5b；下一步需要把“源容量上界”（每个源 `σ(q^(2a_q))` 同时承载多个目标的权重）与精确比率一起使用。

## 第二阶段增量：源容量上界（2026-12-21）

新增 `SourceCapacity.lean` 并编译通过（0 sorry）：

- `target_edge_power_dvd_source_sigma`：单条边贡献 `t ^ edgeVal m s t` 整除源因子 `σ(s^(2 v_s(m)))`。
- `source_supply_dvd_sigma`：固定一个源 `s`，所有目标边权的乘积
  `∏_{t∈S\{s}} t ^ edgeVal m s t` 整除 `σ(s^(2 v_s(m)))`。
- `source_supply_le_sigma`：对应的数值不等式。

`UniqueMod3.lean` 进一步加入容量合并结论：

- `unique_mod3_source_mod_two_product_dvd_sigma`：在唯一 `1 mod 3` 源 `q` 且 `q` 是唯一非平方自由支撑素因子时，
  `∏_{p∈S, p≡2 mod 3} p ∣ σ(q^(2 v_q(m)))`。
- `unique_mod3_source_mod_two_product_bound`：
  `(q - 1) * ∏_{p∈S, p≡2 mod 3} p < q^(2 v_q(m) + 1)`。

`StageTwo.lean` 已重新编译通过。该容量不等式本身仍允许把部分源素数取得极大而不显著改变归一化比率乘积；后续若继续推进，应把容量约束与目标相关除数 `d` 的具体同余类分布共同使用，而不是只看乘积上界。

## 第二阶段增量：最大支撑素数精确平衡（2026-12-21）

`ExactBalance.lean` 新增并编译通过：

- `largest_prime_not_dvd_support_sum`：若 `R` 是支撑中的最大素数，则
  `R ∤ P + Φ`。
- `weightedInSum_eq_two_mul_factorization_sub_one_of_max`：最大支撑素数处没有额外余项，
  `weightedInSum m R = 2 v_R(m) - 1`。

`UniqueMod3.lean` 新增：

- `unique_mod3_source_largest_mod_two_supply_eq`：在唯一 `1 mod 3` 源 `q` 且 `q` 是唯一非平方自由支撑素因子时，若最大支撑素数 `R ≡ 2 (mod 3)`，则
  `edgeVal m q R = 2 v_R(m) - 1`，即 `R` 的全部入权重都来自 `q`。

`SourceCapacity`、`ExactBalance`、`UniqueMod3`、`StageTwo` 均已重新编译通过（0 sorry）。

## 第二阶段增量：最大平方自由 `2 mod 3` 顶点的指数限制（2026-12-21）

`UniqueMod3.lean` 新增并编译通过：

- `unique_mod3_source_largest_squarefree_not_dvd_factorization`：在唯一 `1 mod 3` 源 `q` 且 `q` 是唯一非平方自由支撑素因子时，若最大支撑素数 `R ≡ 2 (mod 3)` 且 `v_R(m)=1`，则
  `¬ R ∣ 2 v_q(m) + 1`。

数学原因是最大顶点处 `edgeVal(m,q,R)=1`，而奇数阶 LTE 分解给出
`1 = v_R(q^d - 1) + v_R((2v_q(m)+1)/d)`；由于 `d = ord_R(q)` 本身已使第一项至少为 `1`，第二项必须为 `0`，故 `R` 不能整除 `2v_q(m)+1`。

## 第二阶段增量：清洁顶点与清洁/污染二分（2026-12-21）

`ExactBalance.lean` 新增并编译通过：

- `clean_prime_not_dvd_support_sum`：若支撑中没有别的素数 `≡ 1 (mod p)`，则 `p ∤ P + Φ`。
- `weightedInSum_eq_exact` 的清洁顶点形式 `weightedInSum_eq_two_mul_factorization_sub_one_of_clean`：
  `weightedInSum m p = 2 v_p(m) - 1`。
- `clean_or_dirty_weight_dichotomy`：对平方自由支撑素数 `p`，要么不存在别的支撑素数 `≡ 1 (mod p)` 且入权重为 `1`；要么存在这样的素数且入权重至少为 `2`。

`UniqueMod3.lean` 新增：

- `unique_mod3_source_clean_mod_two_supply_eq`：在唯一 `1 mod 3` 源且唯一非平方自由源的情形，对任意清洁的 `2 mod 3` 顶点 `p`，有
  `edgeVal m q p = 2 v_p(m) - 1`。

`ExactBalance`、`UniqueMod3`、`StageTwo` 均已重新编译通过（0 sorry）。

## 第二阶段增量：唯一模 3 源的余数类目标同步除数（2026-12-21）

新增并编译 `ResidueDivisibility.lean`（0 sorry）：

- `unique_mod3_source_mod_two_weighted_eq_edgeVal`（在 `UniqueMod3.lean`）：唯一源情形下任意 `2 mod 3` 目标的全部入权重都来自 `q`。
- `unique_mod3_source_residue_target_square_dvd_factorization`：若 `p ∈ S`、`p ≡ 2 (mod 3)` 且 `p ∣ q - 1`，则
  `p ^ 2 ∣ 2 v_q(m) + 1`。
- `unique_mod3_source_residue_targets_product_square_dvd`：对所有余数类目标集合 `T = {p∈S : p≡2 mod3, p∣q-1}`，
  `∏_{p∈T} p ^ 2 ∣ 2 v_q(m) + 1`。
- `unique_mod3_source_residue_targets_product_square_dvd_sigma`：
  `∏_{p∈T} p ^ 2 ∣ σ(q ^ (2 v_q(m)))`，直接与源容量整除式衔接。
- `unique_mod3_source_residue_product_mul_three_pow_dvd`：
  `3^(2 v_3(m)) * ∏_{p∈T} p^2 ∣ 2 v_q(m)+1`。

`StageTwo.lean` 已加入 `ResidueDivisibility` 导入并重新编译通过。

## 第二阶段增量：唯一模 3 源不可能是最大支撑素数（2026-12-22）

新增并编译 `UniqueMod3Largest.lean`（0 sorry）：

- `quadratic_roots_sum_eq_pred`：若 `a,b ∈ [0,q)` 是 `x^2+x+1 ≡ 0 (mod q)` 的两个不同根（`q` 素数），则 `a+b+1 = q`。
- `quadratic_roots_card_le_two`：`X^2+X+1` 在 `[0,q)` 中至多有两个根。
- `unique_mod3_source_not_largest`：在唯一 `1 mod 3` 源 `q`、且 `q` 是唯一非平方自由支撑素因子的情形下，`q` 不可能是最大支撑素数。
  证明要点：最大 `q` 必为清洁顶点，精确平衡给出 `weightedInSum(m,q) = 2 v_q(m)-1 ≥ 7`（由 `9 ∣ 2v_q(m)+1`）；另一方面其他源全为平方自由素数 `s<q`，边 `s→q` 要求 `q ∣ s^2+s+1`，这样的 `s` 至多两个，每个边权至多 `2`，故 `weightedInSum(m,q) ≤ 4`，矛盾。
- `unique_mod3_source_exists_larger_mod_two`：于是存在最大支撑素数 `R>q`，满足 `R ≡ 2 (mod 3)`，且 `edgeVal(m,q,R)=1`。

`StageTwo.lean` 已加入 `import UniqueMod3Largest` 并重新编译通过。

## 第二阶段增量：唯一模 3 源若为次大素数，最大素数必须强势回供（2026-12-22）

在 `UniqueMod3Largest.lean` 增补并编译：

- `sum_edges_below_q_le_four`：唯一非平方自由源 `q` 情形下，所有小于 `q` 的支撑素数对 `q` 的入权重总和至多为 `4`（至多两个根，每个权至多 `2`）。
- `unique_mod3_source_second_largest_forces_back_edge`：若 `q` 是次大支撑素数，最大支撑素数 `R>q` 必须满足
  `2 v_q(m) - 5 ≤ edgeVal(m,R,q)`，特别地 `edgeVal(m,R,q) ≥ 3`，即 `q^3 ∣ σ(R^2)=R^2+R+1`。
  同时 `q ∤ R-1`，所以反向边不是剩余类一边，而是三次单位根边，且 `q` 是清洁顶点。

`StageTwo.lean` 重新编译通过（0 sorry）。

## 第二阶段增量：唯一模 3 源也不能是次大支撑素数（2026-12-22）

在 `UniqueMod3Largest.lean` 新增并编译：

- `unique_mod3_source_not_second_largest`：在唯一 `1 mod 3` 源 `q` 且 `q` 是唯一非平方自由支撑素因子的情形下，`q` 不可能是次大支撑素数。
  证明要点：若唯一大于 `q` 的支撑素数是 `R`，则 `edgeVal(m,R,q) ≥ 2 v_q(m)-5 = M-6`，其中 `M=2 v_q(m)+1`；于是 `q^(M-6) ∣ R^2+R+1`，从而 `q^(M-6) < R^3`。另一方面 `q→R` 的边权为 `1`，其阶 `d=ord_R(q)` 满足 `d ∣ M`、`3∤d`、`R ∣ q^d-1`，故 `R<q^d`。由 `q^(M-6)<q^(3d)` 得 `M-6<3d`。但 `9 ∣ M` 且 `gcd(d,9)=1`，所以 `9d ∣ M`，即 `9d≤M`。两式合并给出 `9d ≤ M < 3d+6`，与 `d≥3` 矛盾。

因此唯一模 3 源 `q` 的前方至少还有两个比它大的支撑素数。`StageTwo.lean` 已重新编译通过（0 sorry）。

## 第二阶段增量：唯一模 3 源也不能是第三、第四大支撑素数（2026-12-22）

在 `UniqueMod3Largest.lean` 新增并编译（0 sorry）：

### 1. 所有 `s>q` 目标的统一阶约束

对任意支撑素数 `s>q`，因 `s ≡ 2 (mod 3)` 且唯一源 `q` 必须供给 `s`，边 `q→s` 给出
`d = ord_s(q)` 满足
\[
d \mid M,\qquad d \mid s-1,\qquad 3\nmid d,\qquad s\mid q^d-1,
\]
其中 `M = 2 v_q(m)+1`。又 `9 ∣ M`，故 `gcd(d,9)=1`，于是
\[
9d \mid M,\qquad 9d\le M,\qquad s<q^d\le q^{M/9},
\]
等价地
\[
s^9 < q^M,\qquad 27\le M.
\]

### 2. 大目标的回边权重上界

对回边 `s→q`，令 `e = edgeVal(m,s,q)=v_q(s^2+s+1)`。由唯一源、唯一非平方自由源，
`weightedInSum(m,s)=edgeVal(m,q,s)`，故 `s` 的入权重均来自 `q`。由
`q^e ∣ s^2+s+1 < 2s^2 ≤ q s^2`，取 9 次幂并用 `s^9<q^M`，得到
\[
q^{9e}<q^{2M+9},\qquad\text{故}\qquad 9e<2M+9.
\]
对应 Lean 定理：
- `edgeVal_larger_target_bound`：对任意支撑素数 `s>q`，同时给出
  `9 * edgeVal m s q < 2 * M + 9` 与 `27 ≤ M`。

### 3. 恰好两个、三个更大支撑素数均不可能

记 `F={s∈S:s<q}`，已有 `∑_{s∈F} edgeVal(m,s,q) ≤ 4`。精确顶点平衡给
\[
\sum_{s∈S\setminus\{q\}} edgeVal(m,s,q)=weightedInSum(m,q)\ge 2v_q(m)-1=M-2.
\]
若 `q` 上方恰有两个支撑素数 `R1<R2`，由 `edgeVal_larger_target_bound` 得
`9e_i<2M+9 (i=1,2)` 及 `M≥27`，于是
\[
M-2\le \sum_{s\in F} e_s+e_1+e_2 < M-2,
\]
矛盾。Lean 定理：
- `unique_mod3_source_not_third_largest`：在唯一模 3 源且唯一非平方自由源情形下，不存在恰好两个大于 `q` 的支撑素数。

同理，若恰有三个更大支撑素数 `R1<R2<R3`，每个回边权均满足 `9e_i<2M+9`，加上下方总和 `≤4` 仍与精确平衡 `≥M-2` 矛盾。Lean 定理：
- `unique_mod3_source_not_fourth_largest`：不存在恰好三个大于 `q` 的支撑素数。

因此在该局部假设下，唯一模 3 源 `q` 的前方至少还有**四个**更大的支撑素数。

### 4. 恰好四个更大支撑素数也不可能，且四个更大目标迫使 `M ≥ 63`

新增 `larger_target_order_facts`：把任意 `s>q` 的阶信息统一为
`9 * ord_s(q) ≤ M`、`9 ∣ M`、`3 ≤ ord_s(q)`、`ord_s(q)` 奇数、`3 ∤ ord_s(q)`，
且 `s ∣ q^ord - 1`、`s < q^ord`。

新增 `unique_mod3_source_not_fifth_largest`：若恰有四个支撑素数 `q<R1<R2<R3<R4`，
则矛盾。证明分两支：

- 若 `M = 2v_q(m)+1 ≤ 45`，则由 `9d ≤ M`、`d ≥ 3`、`d` 奇数、`3∤d`，
  每个更大目标的阶只能为 `5`，且迫使 `M=45`。于是四个素数都整除
  \[
  \Phi_5(q)=q^4+q^3+q^2+q+1.
  \]
  它们两两不同且均大于 `q`，乘积至少为 `(q+1)^4`，从而整除 `Φ_5(q)` 的乘积
  满足 `(q+1)^4 ≤ Φ_5(q)`，但直接展开有
  \[
  (q+1)^4-\Phi_5(q)=3q^3+5q^2+3q>0,
  \]
  矛盾。
- 若 `M>45`，由 `9 ∣ M`、`M=2v_q(m)+1` 为奇数，最小可能值已是 `63`。
  此时四条回边上界 `9e_i<2M+9` 加上下方总和 `≤4` 小于精确平衡所需 `M-2`，矛盾。

因此唯一模 3 源前方至少还有**五个**更大的支撑素数。并且该证明同时说明：只要存在
四个大于 `q` 的支撑素数，就必有
\[
M=2v_q(m)+1\ge 63,\qquad v_q(m)\ge 31.
\]

### 5. 对 `ω(m)`、支撑乘积与阶的限制

记 `S=m.primeFactors`。由 `3∈S`、唯一模 3 源 `q∈S`（`q>3`）以及至少五个大于 `q`
的支撑素数，得到
\[
\omega(m)=|S|\ge 7.
\]
支撑乘积 `P=∏_{p∈S}p` 满足一般下界
\[
P\ge 3\cdot 7\cdot 11\cdot 17\cdot 23\cdot 29\cdot 41=107391669.
\]
在 H5b 的排除条件 `5,7,11,13∤m` 下，唯一模 3 源最小为 `q=19`，五个更大的 `2 mod 3`
素数最小为 `23,29,41,47,53`，故
\[
P\ge 3\cdot19\cdot23\cdot29\cdot41\cdot47\cdot53=3882918489.
\]
五个更大目标对源 `q` 的阶还满足：每个 `d_i=ord_{R_i}(q)` 都整除 `M/9`，`d_i≥3`、
`3∤d_i`，且 `R_i ∣ Φ_{d_i}(q)`。固定一个阶 `d` 时，所有阶为 `d` 的更大素数乘积整除
`Φ_d(q)<q^d`，而每个素数至少为 `q+1`，故阶为 `d` 的更大素数个数 `k_d` 满足
`(q+1)^{k_d}<q^d`，特别地 `k_d≤d-1`；对 `d=5` 更强地有 `k_5≤3`。

### 6. 与比率恒等式的关系

由 `ratioT = ratioX * (1 + ratioX)` 和 `ratioT < 1`，若 `X≥89/144`，则
`X(1+X) ≥ (89/144)(233/144) = 20737/20736 > 1`，矛盾，因此
\[
X=\prod_{p\mid m}\left(1-\frac1p\right)<\frac{89}{144}.
\]
另一方面，所有支撑素因子对应的 `1-p^{-(2v_p(m)+1)}` 都不小于 `1-p^{-3}`，且 `m` 为奇数，
利用 `ζ(3)<5/4` 可得
\[
T\ge \prod_{p\ge 3}\left(1-\frac1{p^3}\right)
 =\frac{8}{7\zeta(3)}>\frac{32}{35}.
\]
因此 `X(1+X)>32/35`，从而 `X` 落在由这两个有理界给出的必要区间内。这个区间对支撑
乘积/倒数乘积给出额外约束，但额外的大素因子仍可把 `X` 继续压低，因此仅靠“至少五个更大
素数”还不足以直接排除该分支；需要与更精细的阶分布和 H5b 的小素数排除一起使用。

进一步把这句话精确化为“额外素数预算”：

令 \(S_0=\{3,q,R_1,\dots,R_5\}\) 为六个被强制出现的支撑素数，
\[
X_0=\prod_{p\in S_0}\left(1-\frac1p\right),\qquad
Y=\prod_{p\in S\setminus S_0}\left(1-\frac1p\right),
\]
则完整乘积 \(X=X_0Y\)，且 \(0<Y<1\)。所以额外素数只能把 \(X\) **向下压**。

由 \(T<1\) 得 \(X<89/144\)，由 \(T>32/35\) 得 \(X(1+X)>32/35\)。因此必要条件为：

1. 被强制的六个素数本身必须满足
   \[
   X_0(1+X_0)>\frac{32}{35}.
   \]
   如果该式不成立，任何额外素数都不可能补救，因为加入额外素数只会使 \(X\) 更小。
   例如 H5b 下最小配置
   \((q,R_1,\dots,R_5)=(19,23,29,41,47,53)\) 有
   \[
   X_0=\frac{30750720}{56274181}\approx0.54644,
   \qquad X_0(1+X_0)\approx0.84505<\frac{32}{35},
   \]
   因而连这个最小配置也立即被排除，加入额外素数只会更糟。

2. 若 `X_0 < 89/144`，额外素数乘积还必须满足下界
   \[
   Y>\frac{\alpha}{X_0},
   \]
   其中 \(\alpha=(-1+\sqrt{163/35})/2\approx0.57902\) 是 \(X(1+X)>32/35\) 的正根。
   因而额外素数不能太多或太小；它们的乘积因子有一个正的预算下界。

3. 若 `X_0 ≥ 89/144`，则必须存在额外素数来压低 \(X\)，并且必须满足
   \[
   Y<\frac{89}{144X_0}.
   \]
   即额外素数的倒数和必须提供足够大的下降量。结合阶约束，每个额外目标 \(p\) 仍须满足
   \(d_p=\operatorname{ord}_p(q)\mid M/9\) 且 \(p\mid q^{d_p}-1\)，这将是后续把“必须存在
   额外素数”与乘法阶分布连接起来的入口。

上述“额外素数只能压低 \(X\)”已在 Lean 中形式化为 `RatioIdentity.ratioX_le_prod_subset`：
对任意支撑素因子子集 \(t\subseteq m.\mathrm{primeFactors}\)，
\[
\text{ratioX}(m)\le \prod_{p\in t}\left(1-\frac1p\right).
\]
因此，选定六个强制素数后所得 \(X_0\) 确实是完整 \(X\) 的上界。

进一步按 \(a_3=v_3(m)\) 精细分层：因为所有其余因子都小于 \(1\)，有
\[
T(m)<1-3^{-(2a_3+1)}.
\]
同时由 H5b 排除 \(5,7,11,13\) 以及 \(m\) 为奇数，其余素因子均至少为 \(17\)，故
\[
T(m)\ge \left(1-3^{-(2a_3+1)}\right)C_{17},
\qquad
C_{17}:=\prod_{p\ge17}\left(1-\frac1{p^3}\right)\approx0.999396.
\]
于是固定 \(a_3\) 时，\(T\) 被夹在一个极窄的区间内，进而 \(X\) 也被夹在对应的极窄区间内：
例如 \(a_3=1\) 时 \(X\in(0.60108,0.60135)\)，\(a_3=2\) 时 \(X\in(0.61592,0.61619)\)，
而 \(a_3\ge3\) 时 \(X\) 已极接近 \((\sqrt5-1)/2\)。这把“额外素数预算”收紧为对每个
\(a_3\) 的窄区间约束；下一步应把额外素数的阶 \(d_p\mid M/9\) 与这些窄区间共同使用。

### 7. 对额外素数倒数和的结构性尝试

记 \(E=S\setminus S_0\) 为额外支撑素数，\(S_E=\sum_{p\in E}1/p\)。利用对 \(0<x\le1/2\) 的初等不等式
\[
e^{-2x}\le 1-x\le e^{-x},
\]
由 \(Y=\prod_{p\in E}(1-1/p)\) 得
\[
e^{-2S_E}\le Y\le e^{-S_E}.
\]
若 \(X_0>\beta=(\sqrt5-1)/2\)，则必须有额外素数且
\[
-\frac12\log\frac{\beta}{X_0}
\le S_E\le
-\log\frac{\alpha_{a_3}}{X_0},
\]
其中 \(\alpha_{a_3}\) 是对应 \(a_3\) 层中 \(X\) 的下界。这把“额外素数必须提供多少下降量”精确化为额外素数的倒数和预算。

另一方面，额外素数按位置/作用分裂为：

- \(E_>=\{p\in E:p>q\}\)：其乘积整除 \(q^N-1\)（\(N=M/9\)），并且若总共有 \(k\) 个大于 \(q\) 的支撑素数，则 \(q^k<q^N\)，故 \(k<N\)；因此 \(E_>\) 的倒数和至多小于 \((N-5)/q\)。
- \(E_<^{\mathrm{res}}=\{p<q:p\in E,\ p\mid q-1\}\)：满足
  \(\prod_{p\in E_<^{\mathrm{res}}}p^2\mid M\)，因此其数量受 \(\log M/(2\log17)\) 控制。
- 其余 \(p<q\)：满足阶 \(d_p=\operatorname{ord}_p(q)\mid N\)、\(3\nmid d_p\)、\(d_p\ge5\)，且
  \(p\equiv1\pmod{d_p}\)、\(p\equiv2\pmod3\)。

把上述倒数和预算与三类额外素数的计数/同余限制联立，目前尚未推出纯不等式矛盾：额外素数可以取足够大的素数，使单个 \((1-1/p)\) 任意接近 \(1\)，从而在预算区间内仍留有调节自由度。后续若继续攻击，需要把“额外素数必须贡献一定倒数和”与 \(p\mid q^{d_p}-1\) 的具体阶分布或分母 \(p^3\) 的精确平衡进一步结合。

`UniqueMod3Largest.lean`、`StageTwo.lean` 均已重新编译通过（0 sorry）；未修改任何 reduction 主定理文件。

### 8. 阶分组乘积界：唯一模 3 源前方至少还有 12 个更大的支撑素数

记 \(G=\{s\in S:q<s\}\)，\(K=|G|\)，并对每个 \(s\in G\) 记
 \(d_s=\operatorname{ord}_s(q)\)，\(D=\{d_s:s\in G\}\)。已有
 \(9d_s\mid M=2v_q(m)+1\)、\(3\nmid d_s\)、\(d_s\) 为奇数且 \(d_s\ge5\)，因此
 \(d_s\mid N:=M/9\)，且 \(N\) 为奇数、\(N\ge5\)。

关键的新界是对**同一阶**的更大目标乘积而不是对单个目标使用大小界：

1. 若 \(s_1,\dots,s_r\in G\) 的阶同为 \(d\)，则它们互不相同且都整除 \(q^d-1\)，
 所以
 \[
 \prod_{i=1}^r s_i\le q^d-1<q^d.
 \]
2. 对任意 \(s\in G\)，因为 \(s\) 平方自由，
 \[
 e_s:=\operatorname{edgeVal}(m,s,q)=v_q(s^2+s+1),
 \qquad q^{e_s}\le s^2+s+1\le 2s^2.
 \]

记 \(W=\sum_{s\in G}e_s\)。把上述两式相乘：
\[
q^W=\prod_{s\in G}q^{e_s}
 \le 2^K\left(\prod_{s\in G}s\right)^2
 <2^K q^{2\sum_{d\in D}d}.
\]
若 \(K\le11\)，由 \(q\equiv1\pmod3\) 及 \(q\) 为素数得 \(q\ge7\)，于是
\[
2^K\le2^{11}=2048<2401=7^4\le q^4,
\]
从而
\[
W<2\sum_{d\in D}d+4,\qquad\text{即}\qquad
W\le2\sum_{d\in D}d+3.
\]

另一方面，精确顶点平衡和下方素数权重界给出
\[
W\ge M-2-4=M-6=9N-6.
\]

剩下是纯整数算术。若 \(3\mid N\)，因为每个 \(d\in D\) 都与 \(3\) 互素且 \(d\mid N\)，
有 \(d\mid N/3\)，故 \(3\sum_{d\in D}d\le |D|N\le11N\)。若 \(3\nmid N\)，至多有一个
 \(d\) 等于 \(N\)，其余 \(d\le N/5\)（否则其商为 \(2,3,4\) 中之一，分别与 \(N\) 奇或
 \(3\nmid N\) 矛盾），于是 \(\sum_{d\in D}d\le3N\)。

- \(3\mid N\) 时：
 \[
 9N-6\le W\le2\sum_{d\in D}d+3\le\frac{22}{3}N+3
 \implies 5N\le27\implies N\le5,
 \]
 与 \(3\mid N\)、\(N\ge5\) 时必有 \(N\ge6\) 矛盾。
- \(3\nmid N\) 时：
 \[
 9N-6\le2\sum_{d\in D}d+3\le6N+3\implies N\le3,
 \]
 与 \(N\ge5\) 矛盾。

因此 \(K\le11\) 不可能，即唯一模 3 源 \(q\) 的前方至少有 **12 个更大的支撑素数**。
推论：\(S\) 至少包含 \(3,q\) 以及 12 个大于 \(q\) 的素数，故
\[
\boxed{\omega(m)\ge14}.
\]

新支撑乘积下界（用 BigInteger 精确计算）：
\[
P_{\min,\mathrm{general}}
=3\cdot7\cdot11\cdot17\cdot23\cdot29\cdot41\cdot47\cdot53\cdot59\cdot71\cdot83\cdot89\cdot101
=836072911407775315197,
\]
\[
P_{\min,H5b}
=3\cdot19\cdot23\cdot29\cdot41\cdot47\cdot53\cdot59\cdot71\cdot83\cdot89\cdot101\cdot107\cdot113
=146730476596483434213057.
\]
12 个更大目标本身的乘积下界分别为
\[
39812995781322634057,\qquad
2574218887657604109001
\]
（一般分支 / H5b 分支）。

对应 Lean 模块 `UniqueMod3Orders.lean` 中已 0 sorry 编译通过：
- `larger_target_order_nine_mul_dvd`：对每个更大目标 \(s>q\)，有 \(9\operatorname{ord}_s(q)\mid M\)；
- `prod_primes_dvd_of_forall_dvd`：同阶素数乘积整除 \(q^d-1\)；
- `three_mul_sum_le_of_three_dvd`、`sum_le_three_mul_of_not_three_dvd`：阶和的整数界；
- `unique_mod3_source_not_at_most_eleven_larger`：至多 11 个更大支撑素数不可能；
- `unique_mod3_source_at_least_twelve_larger`：至少 12 个；
- `unique_mod3_source_omega_ge_fourteen`：\(\omega(m)\ge14\)。
`UniqueMod3Orders.lean` 与 `StageTwo.lean` 均已重新编译通过；未修改任何 reduction 主定理。

## 9. 精细除数界：唯一模 3 源前方至少还有 18 个更大支撑素数

沿用第 8 节的记号：\(S\) 为 \(m\) 的支撑素数集，
\[
G=\{s\in S:q<s\},\quad K=|G|,\quad
D=\{\operatorname{ord}_s(q):s\in G\},\quad S_D=\sum_{d\in D}d,
\]
以及
\[
M=2v_q(m)+1,\qquad N=\frac M9,\qquad
W=\sum_{s\in G}\operatorname{edgeVal}(m,s,q).
\]
精确平衡给
\[
W\ge M-6=9N-6. \tag{9.1}
\]
现在假设 \(K\le17\)。仍由同阶素数组乘积界与 \(q\ge7\)，
\[
q^W\le 2^K q^{2S_D},
\]
而
\[
2^K\le2^{17}=131072<823543=7^7\le q^7,
\]
故
\[
W\le2S_D+6. \tag{9.2}
\]

关键是比第 8 节更精细的除数界。

### 9.1 情形 \(3\nmid N\)

若 \(d\mid N\) 且 \(d\ne N\)，则商 \(k=N/d>1\)。由于 \(N\) 为奇数且
\(3\nmid N\)，必有 \(k\ge5\)，否则 \(k=2,4\) 与 \(N\) 为奇数矛盾，
\(k=3\) 与 \(3\nmid N\) 矛盾。因此 \(5d\le N\)。于是 \(D\) 中至多一个元素
等于 \(N\)，其余元素都满足 \(5d\le N\)。把唯一的 \(d=N\) 记作特殊项：
它的贡献是 \(5N\)，其余至多 \(K-1\) 项各贡献至多 \(N\)，故
\[
5S_D\le 5N+(K-1)N=(K+4)N\le21N. \tag{9.3}
\]
将 (9.1)、(9.2) 乘以 5 并与 (9.3) 合并：
\[
45N-30\le5W\le10S_D+30\le42N+30,
\]
于是 \(3N\le60\)，即 \(N\le20\)。

另一方面，对每个 \(d\in D\) 都有 \(d\ge5\)。若 \(d\ne N\)，上面的
\(5d\le N\) 与 \(N\le20\) 会给出 \(d\le4\)，矛盾。因此 \(D\subseteq\{N\}\)，
从而 \(S_D\le N\)。再由 (9.1)、(9.2)，
\[
9N-6\le W\le2N+6\implies7N\le12,
\]
与 \(N\ge5\) 矛盾。故 \(3\nmid N\) 情形不可能。

### 9.2 情形 \(3\mid N\)

写
\[
m_3=\operatorname{ordCompl}[3]N=\frac{N}{3^{v_3(N)}}.
\]
因为 \(3\mid N\)，有 \(3\le3^{v_3(N)}\)，所以
\[
3m_3\le N. \tag{9.4}
\]
每个 \(d\in D\) 都与 3 互素且 \(d\mid N\)，故 \(d\mid m_3\)。数 \(m_3\)
仍为奇数且 \(3\nmid m_3\)，并且 \(m_3\ge5\)（\(G\) 非空且每个
\(d\in D\) 都满足 \(5\le d\)）。

在 \(m_3\) 中使用同样的除数界：若 \(d\ne m_3\)，则 \(5d\le m_3\)；
其余至多一个元素等于 \(m_3\)。于是
\[
5S_D\le(5+|D|-1)m_3=(|D|+4)m_3\le21m_3.
\]
结合 (9.4) 得
\[
15S_D\le21N,\qquad\text{即}\qquad5S_D\le7N. \tag{9.5}
\]
再次合并 (9.1)、(9.2) 与 (9.5)：
\[
45N-30\le5W\le10S_D+30\le14N+30,
\]
故 \(31N\le60\)，即 \(N\le60/31<2\)，与 \(N\ge5\) 矛盾。故
\(3\mid N\) 情形也不可能。

综上，\(K\le17\) 不可能，因此唯一模 3 源 \(q\) 前方至少有
\[
\boxed{18}
\]
个更大支撑素数。连同 \(3\) 与 \(q\)，得到
\[
\boxed{\omega(m)\ge20}.
\]

### 9.3 精确支撑乘积下界

把第 8 节的 12 个更大目标继续向后取 6 个允许的素数（一般分支追加
\(107,113,131,137,149,167\)；H5b 分支追加
\(131,137,149,167,173,179\)），用 BigInteger 精确计算：
\[
\begin{aligned}
P_{\min,\mathrm{general}}
&=3\cdot7\cdot11\cdot17\cdot23\cdot29\cdot41\cdot47\cdot53\cdot59
 \cdot71\cdot83\cdot89\cdot101\cdot107\cdot113\cdot131\cdot137\cdot149\cdot167\\
&=4514409759541084455508834970457327,\\
P_{\min,H5b}
&=3\cdot19\cdot23\cdot29\cdot41\cdot47\cdot53\cdot59\cdot71\cdot83
 \cdot89\cdot101\cdot107\cdot113\cdot131\cdot137\cdot149\cdot167\cdot173\cdot179\\
&=2029149590107308238610465819765384919.
\end{aligned}
\]
18 个更大目标本身的乘积下界分别为
\[
214971893311480212167087379545587,\qquad
35599115615917688396674838943252367
\]
（一般分支 / H5b 分支）。

对应 `UniqueMod3Orders.lean` 新增并通过编译的引理/定理：
- `five_mul_le_of_dvd_ne`：\(N\) 奇、\(3\nmid N\)、\(d\mid N\)、\(d\ne N\) 时 \(5d\le N\)；
- `five_mul_sum_le_of_not_three_dvd`：\(3\nmid N\) 时 \(5\sum_{d\in D}d\le(K+4)N\)；
- `fifteen_mul_sum_le_of_three_dvd`：\(3\mid N\) 时 \(15\sum_{d\in D}d\le(K+4)N\)；
- `unique_mod3_source_not_at_most_seventeen_larger`：至多 17 个更大支撑素数不可能；
- `unique_mod3_source_at_least_eighteen_larger`：至少 18 个；
- `unique_mod3_source_omega_ge_twenty`：\(\omega(m)\ge20\)。

仍未修改 reduction 主定理；这里的结果仍严格位于“唯一模 3 源 + 单一非平方自由源”分支内。
