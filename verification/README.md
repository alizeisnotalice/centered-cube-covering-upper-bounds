# 复现

## 编译与计算

使用 TeX Live 或 MacTeX 的 XeLaTeX，含 CTeX、Fandol、AMS 和 hyperref。

```sh
(cd paper/source && latexmk -xelatex -interaction=nonstopmode -halt-on-error main.tex)
python3 verification/verify_constant.py
```

[七维证书](constant_certificate.json)与[本次复算](release-check.json)使用 Python 标准库有理数算术。脚本通过对数的正项级数和有理余项上界，验证附表中 $n=7$ 的覆盖费用严格低于 $24.554960525965$。高维的分析步骤见论文。

## Lean

```sh
(cd lean && lean -DwarningAsError=true Covering.lean)
```

[代码](../lean/Covering.lean)对照论文通用覆盖上界中 $(1+A/\tau)(\tau+B)$ 的平衡步骤，核验有理数上的费用差恒等式与下界。平衡点 $s$ 以等式 $s^2=AB$ 给定。[公理报告](lean-axioms.txt)列出依赖。
