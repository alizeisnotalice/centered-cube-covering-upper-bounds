# Covering Estimates and High-Dimensional Upper Bounds for the Centered Cubic Maximal Operator

[Paper (English)](paper/manuscript-en.pdf) · [Chinese](paper/manuscript-zh.pdf) · [English LaTeX](paper/source/main-en.tex) · [Chinese LaTeX](paper/source/main.tex) · [Bounds by dimension](paper/dimension-table.md) · [Reproduction guide](verification/README.md) · [Citation](#citation)

Zhihao Zheng<sup>1</sup>, Haotian Tang<sup>2</sup>, and Yibo Peng<sup>2</sup>

<sup>1</sup> School of Physics and Astronomy, Beijing Normal University<br>
<sup>2</sup> School of Mathematical Sciences, Beijing Normal University

This paper uses a covering argument to bound the optimal weak-type $(1,1)$ constant $C_n$ of the centered Hardy–Littlewood maximal operator over axis-parallel cubes in $\mathbb R^n$ with Lebesgue measure.

## Main result

For every integer $n$ with $\log n\ge8192$, the paper proves

$$
C_n<n\log n-n\log\log n-\frac{47}{250}n.
$$

Let $T_n=n\log n-n\log\log n$. The paper gives two additional explicit estimates.

| Range | Bound |
|---|---|
| $\log n\ge 2^{20}$ | $C_n<T_n-n/40$ |
| $\log n\ge 2^{30}$ | $C_n<T_n-23n/100$ |

## Finite-dimensional bounds

The covering formula can be evaluated at a fixed dimension. For example, it gives $C_7<24.554960525965$. The table records 21 evaluations. In any given dimension one can take the smaller of the tabulated value and [Aldaz's bound](https://arxiv.org/html/1811.10478v2) $2^n$. [Full table](paper/dimension-table.md) · [Seven-dimensional certificate and command](verification/README.md#七维证书与命令)

## Subsequent estimates

Subsequent work gives the asymptotic bound $\limsup_{n\to\infty}(C_n-T_n)/n\le \log(1-\log 2)$. A separate estimate gives $C_n<T_n-11n/10$ for every integer $n$ satisfying the explicit threshold $\log n\ge 2^{33}$. These estimates are documented in the linked notes. [Asymptotic proof](https://github.com/alizeisnotalice/Math-Research/blob/615aafe8e60af429430ff460e35999ab56a98716/cube-dim-7-bounds/upper/round090/general_s/PROOF.md) · [Explicit estimate](https://github.com/alizeisnotalice/Math-Research/blob/615aafe8e60af429430ff460e35999ab56a98716/cube-dim-7-bounds/upper/round091/REPORT.md)

## Reproduction

From the repository root, run the following command to verify the full table using exact rational arithmetic. The reproduction guide covers manuscript builds and describes the scope of the Lean verification. [Reproduction guide](verification/README.md)

```sh
python3 verification/verify_constant.py --table
```

## Citation

Use the [BibTeX entry](https://github.com/alizeisnotalice/centered-cube-covering-upper-bounds/blob/v1.0.0/paper/citation.bib) for the archived paper in [v1.0.0](https://github.com/alizeisnotalice/centered-cube-covering-upper-bounds/releases/tag/v1.0.0). Cite the individual notes for the subsequent estimates.


## Verified Lean proof / 已验收的 Lean 证明

[Original all-dimensional covering theorem / 原文全维度覆盖上界](lean/verified/covering-exact/README.md).
For every integer dimension `n ≥ 1` and every real `t > 1`, Lean checks the
original `B_n(t) > 0` and `C_n ≤ (√A_n(t) + √B_n(t))²`. This is the exact
parameterized manuscript bound, not a claim that `C_n ≤ n log n` in every
dimension. Entrypoint: [ExactMain.lean](lean/verified/covering-exact/ExactMain.lean).

The separately verified strict `Cₙ < n log n` bound is available in
[the eventual-bound proof](lean/verified/covering-eventual/README.md). Its
quantifier is **all sufficiently large** positive integer dimensions.
