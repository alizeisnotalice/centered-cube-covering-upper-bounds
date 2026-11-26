# 复现

## 编译

使用 TeX Live 或 MacTeX 的 XeLaTeX，含 CTeX、Fandol、AMS 和 hyperref。

```sh
(cd paper/source && latexmk -xelatex -interaction=nonstopmode -halt-on-error main.tex)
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
(cd lean && lean -DwarningAsError=true Covering.lean)
```

[代码](../lean/Covering.lean)对照论文通用覆盖上界中 $(1+A/\tau)(\tau+B)$ 的平衡步骤，核验有理数上的费用差恒等式与下界。平衡点 $s$ 以等式 $s^2=AB$ 给定。[公理报告](lean-axioms.txt)列出依赖。
