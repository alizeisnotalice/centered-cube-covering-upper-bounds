# 复现

## 编译

使用 TeX Live 或 MacTeX 的 XeLaTeX，含 CTeX、Fandol、AMS 和 hyperref。

```sh
(cd paper/source && latexmk -xelatex -interaction=nonstopmode -halt-on-error main.tex)
(cd paper/source && latexmk -xelatex -interaction=nonstopmode -halt-on-error main-en.tex)
```

## 有限维复算

从仓库根目录运行。全表脚本读取[各维数附表](../paper/dimension-table.md)的有理参数与上界，用对数正项级数及有理余项上界核验 R77 覆盖费用严格低于各行数值。它将 $\log t$ 拆为整数倍的 $\log 2$ 与归约到 $[1,2)$ 后的对数。

```sh
python3 verification/verify_constant.py --table
```

### 七维证书与命令

[原有理数证书](constant_certificate.json) · [v1 复算输出](release-check.json)

默认命令保留原证书的参数和算法，核验 $C_7<24.554960525965$。

```sh
python3 verification/verify_constant.py
```

## Lean

```sh
(cd lean && lake exe cache get && lake build)
```

需要 Lean 4.36.0 与 Mathlib v4.36.0（`lean-toolchain` 与 `lakefile.lean` 已固定版本）。

已形式化并通过编译的内容：

| 文件 | 内容 |
|---|---|
| `Definitions.lean` | 与下界项目完全一致的弱型常数定义（闭方体、边长半径、`Space n = Fin n → ℝ`、`absMass`、`cubeAverage`、`maximal`、`weakRatio`、`weakConstant`），以及开方体体积与有限子覆盖所需的基本引理。 |
| `TopLevel.lean` | 顶层桥接：`FiniteCoverBound n A K`（有限见证方体族的覆盖不等式）加上水平集可测性，推出 `weakConstant n ≤ K`。证明处理一般 $L^1$ 输入、全部正阈值、紧子集有限子覆盖与 Lebesgue 内正则性。 |
| `Covering.lean` | 费用 $(1+A/\tau)(\tau+B)$ 的展开、赤字平移、平衡点恒等式，以及有理数和实数上的判别式引理。 |
| `Certificates.lean` | 七维有理数证书的逐项验证（`atanh` 级数上界、`\beta>0`、`B_{\rm up}>0`、`D^2>4A B_{\rm up}$），并证明这些不等式在实数中推出 $(\sqrt A+\sqrt B)^2<U$；另含 Cantelli 终端恒等式与 $H_+(256/231)<257/2500$ 门槛。 |
| `Global.lean` | R77 参数 $A_n(t),B_n(t),\mathcal F$ 的 Lean 定义，$B_n(t)>0$ 的证明；全局标量定理：若对每个 $\tau>0$ 都有费用上界，则对一切 $n,t$ 有 `weakConstant n ≤ ofReal (F(A,B))`；七维推论在附加 $B_7(t)\le B_{\rm up}$ 时给出 `weakConstant 7 ≤ ofReal U7`。另含有限尺度角点基 `ellA`、恒等式 `ellA = α·ell`、线性分式极限与 `ellA` 的逐点收敛。 |
| `Energy.lean` | 抽象双边能量缺额引理：用显式亏损测度 $\sigma$（$\lambda_0=\mu+\sigma$）避免测度差 API，证明 $E_{\lambda_0\lambda_0}\le \tau\lambda_0(A)+M\sigma(\mathbb R^n)$。使用 Tonelli 与测度可加性，内核证明由 Lean 核验。 |
| `FiniteCovering.lean` | 覆盖引理的测度论核心：若有限权重函数 $W=\sum_i w_i 1_{E_i}$ 在 $t\setminus s$ 上逐点大于阈值 $\tau$ 且总积分有界，则 $\mu(t\setminus s)\le C/\tau$。 |
| `Greedy.lean` | 有限贪心选择算法 `greedySelect`：开方体 $Q$、膨胀 $dQ$、增量 $I_j$、权重 $w_j$、资格条件与半径最大选择；证明单步最大半径性质、增量可测、两两不交、增量并集等于选择方体并集（最小指标论证），并由此得到 $\sum_j |I_j|=|\bigcup_j Q_j|$。 |
| `Limit.lean` | 有限尺度角点积分 $J_a(n,t)$ 与极限积分 $I_n(t)$；用控制收敛定理证明 $J_a(n,t)\to I_n(t)$，并给出 $\ell_a$ 在 $[1,t]$ 上的 $0\le\ell_a\le1$ 一致界。 |
| `FiniteLimit.lean` | 完整有限参数代价 `finiteCost` 与极限定理 `J_a(t)→B_n(t)`、`finiteCost→(1+A/τ)(τ+B)`；证明 `global_R77_from_finiteCosts`：对每个 τ 有有限代价不等式即可推出无条件的 $\mathcal F$ 上界。 |

[公理报告](lean-axioms.txt)列出依赖。大整数有理比较使用 `native_decide` 原生计算，因此多出计算反射公理；没有 `sorryAx`。

### 尚未形式化（按当前验收标准不能算完成）

1. 有限贪心选择、载荷估计、角点积分（$H(u;c,t)$ 的坐标单调性与 $H(\alpha\mathbf1)=J_a(t)$）尚未写成 Lean 证明；`FiniteCoverBound` 与 `Global.lean` 中的费用上界 `hcost` 目前仍是顶层定理的输入假设。
2. 抽象双边能量缺额已完成（`Energy.lean`），但要把实际捕获核接进去还需要载荷估计与角点积分的具体测度构造。
3. 角点积分与有限代价的 $a\to\infty$ 极限均已完成（`Limit.lean`、`FiniteLimit.lean`）；还需把实际捕获核接入能量引理，从贪心选择与载荷估计推出有限代价不等式。
4. 因此 `global_R77` 与 `seven_dim_global` 是**条件形式化**：假设费用不等式成立，其余从一般输入、全尺度、参数平衡到根式上界、七维证书的全部推理已由 Lean 核验。无条件 R77 主定理仍需补上第 1、2 项。
5. R90、R91 的结果另列，未并入本工程。Python 输出没有被当作证明使用。
