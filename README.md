# 中心立方体极大算子的覆盖估计与一般高维弱型上界

设 $C_n$ 为 $\mathbb R^n$ 上关于 Lebesgue 测度的中心、轴平行立方体极大算子的最优弱型 $(1,1)$ 常数。

## 一般高维上界

记 $L=\log n$、$T_n=nL-n\log L$，对数均为自然对数。经典比较界包括 Stein–Strömberg 对一般对称凸体的 $O(n\log n)$，以及 Aldaz 对范数球的 $(2+3\varepsilon)n\log n$（固定 $\varepsilon>0$，充分大维数）。[Stein–Strömberg](https://doi.org/10.1007/BF02384314) · [Aldaz，定理 5.2](https://arxiv.org/abs/1605.05596v2)

| 轮次 | 结论 | 适用门槛 | v1.0.0 PDF |
|---|---|---|---|
| R77 | $C_n<T_n-\frac{47}{250}n$、$C_n<T_n-\frac{23}{100}n$、$C_n<T_n-\frac{1}{40}n$。 | 依次为 $L\ge8192$、$L\ge2^{30}$、$L\ge2^{20}$。 | 收录，见 [PDF](https://github.com/alizeisnotalice/centered-cube-covering-upper-bounds/blob/v1.0.0/paper/manuscript-zh.pdf)。 |
| [R90](https://github.com/alizeisnotalice/Math-Research/blob/615aafe8e60af429430ff460e35999ab56a98716/cube-dim-7-bounds/upper/round090/PRIMARY_ACCEPTANCE.md) | $\limsup_{n\to\infty}(C_n-T_n)/n\le\log(1-\log 2)=-c_\infty$，其中 $c_\infty\approx1.181387$。 | 每个固定 $\varepsilon>0$，充分大 $n$ 有 $C_n<T_n-(c_\infty-\varepsilon)n$。维数门槛依赖 $\varepsilon$。 | 仅见后续研究记录。 |
| [R91](https://github.com/alizeisnotalice/Math-Research/blob/615aafe8e60af429430ff460e35999ab56a98716/cube-dim-7-bounds/upper/round091/PRIMARY_ACCEPTANCE.md) | $C_n<T_n-\frac{11}{10}n$。 | 每个满足 $L\ge2^{33}$ 的整数 $n$。 | 仅见后续研究记录。 |

R90 给出渐近修正，R91 给出显式门槛下的逐维保证。

## 有限维上界

下表列 R77 覆盖公式给出的上界。旧比较界是 [Aldaz 推论 3.5](https://arxiv.org/html/1811.10478v2) 的 $2^n$，两者可取较小值，因此二维用 $4$、三维用 $8$。[各维参数与全表复算](verification/README.md#有限维复算)

| 维数 $n$ | R77 上界 | 维数 $n$ | R77 上界 | 维数 $n$ | R77 上界 |
|---:|---:|---:|---:|---:|---:|
| 2 | 4.0055223599 | 3 | 10.1606142881 | 4 | 13.6947031585 |
| 5 | 17.244239655 | 6 | 20.8636057626 | 7 | 24.554960525965 [证书与命令](verification/README.md#七维证书与命令) |
| 8 | 28.3136303196 | 9 | 32.134075444 | 10 | 36.0111579946 |
| 11 | 39.9403799723 | 12 | 43.917858421 | 13 | 47.9402399949 |
| 14 | 52.0046124277 | 15 | 56.1084279254 | 16 | 60.249440557 |
| 17 | 64.4256560308 | 18 | 68.6352915288 | 19 | 72.8767434566 |
| 20 | 77.1485613646 | 32 | 130.3902029721 | 64 | 284.3700455693 |

## 从这里读／如何引用

引用 R77 论文时使用固定版本的 BibTeX。引用 R90 或 R91 时使用上表所链的对应轮次记录。[v1.0.0 发布页（R77）](https://github.com/alizeisnotalice/centered-cube-covering-upper-bounds/releases/tag/v1.0.0) · [中文 PDF](https://github.com/alizeisnotalice/centered-cube-covering-upper-bounds/blob/v1.0.0/paper/manuscript-zh.pdf) · [BibTeX](https://github.com/alizeisnotalice/centered-cube-covering-upper-bounds/blob/v1.0.0/paper/citation.bib)

## 作者

1. 郑之浩，北京师范大学物理与天文学院 2026 级本科生
2. 唐浩天，北京师范大学数学科学学院 2024 级本科生
3. 彭奕博，北京师范大学数学科学学院 2025 级本科生

## 复现与证明材料

有限维数值可用有理算术复算。Lean 核验覆盖费用的平衡步骤，任意输入及全尺度的覆盖证明见论文。[复现说明](verification/README.md) · [各维数参数](paper/dimension-table.md) · [LaTeX 源码](paper/source/)
