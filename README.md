# 中心立方体极大算子的覆盖估计与一般高维弱型上界

Covering estimates and high-dimensional weak-type upper bounds for the centered cubic maximal operator.

设 $C_n$ 是 Lebesgue 测度下中心、轴平行立方体极大算子的最优弱型 $(1,1)$ 常数。覆盖法稿件给出 $\log n\ge8192$ 时的显式估计

$$
C_n < n\log n - n\log\log n - \tfrac{47}{250}n.
$$

$n\log n$ 的前导系数为 $1$。稿件还给出另一组门槛与常数，并附各维数表及七维上界的有理数证书。

[中文 PDF](paper/manuscript-zh.pdf) · [LaTeX 源码](paper/source/) · [各维数附表](paper/dimension-table.md) · [BibTeX](paper/citation.bib)

## 作者

1. 郑之浩，北京师范大学物理与天文学院 2026 级本科生
2. 唐浩天，北京师范大学数学科学学院 2024 级本科生
3. 彭奕博，北京师范大学数学科学学院 2025 级本科生

## 复现与版本

[复现说明与结果](verification/README.md)给出编译命令、七维证书和 Lean 公理报告。Lean 验证论文把覆盖费用化成平方差所用的有理数恒等式及平衡下界。任意输入与全尺度的覆盖证明见论文。

[v1.0.0 发布页](https://github.com/alizeisnotalice/centered-cube-covering-upper-bounds/releases/tag/v1.0.0)对应[第 77 轮论文](https://github.com/alizeisnotalice/Math-Research/tree/b5fcd9480a8ddd08968c1f4f60cd7cd50c47ca10/cube-dim-7-bounds/paper)。在其后的[第 90 轮](https://github.com/alizeisnotalice/Math-Research/blob/615aafe8e60af429430ff460e35999ab56a98716/cube-dim-7-bounds/upper/round090/PRIMARY_ACCEPTANCE.md)和[第 91 轮](https://github.com/alizeisnotalice/Math-Research/blob/615aafe8e60af429430ff460e35999ab56a98716/cube-dim-7-bounds/upper/round091/PRIMARY_ACCEPTANCE.md)，研究进一步优化了线性修正项。
