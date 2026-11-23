# Manickam–Miklós–Singhi 定理的 Lean 证明

[English](README.md) · [论文章节与 Lean 定理对照](docs/proof-map.md)

设 $k\ge1$、$n\ge4k$。给定总和非负的 $n$ 个实数，至少有 $\binom{n-1}{k-1}$ 个 $k$ 元指标子集的和非负。坐标值允许重复，和为零的子集也计入。两个入口给出同一个计数下界。

| 入口 | Lean 导入 | 总定理 |
|---|---|---|
| 文献版（默认） | `import MMSFormal` | `MMSFormal.manickam_miklos_singhi` |
| 完整版 | `import MMSFormal.Complete` | `MMSFormal.Complete.manickam_miklos_singhi` |

两版共用对总体大小的强归纳。文献版在 $1\le k\le7$ 且 $4k<n<5k$ 时使用一个单独声明的公理。三阶结果见 Marino 与 Chiaselotti，四至七阶见 Hartke 与 Stolee。完整版用 Lean 证明同一前提，总定理只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。[小秩公理](MMSFormal/Literature/SmallRank.lean) · [完整入口](MMSFormal/Complete.lean) · [Marino–Chiaselotti](https://doi.org/10.1006/eujc.2002.0587) · [Hartke–Stolee](https://doi.org/10.1016/j.ejc.2013.06.047)

[MMSFormal/Edition24](MMSFormal/Edition24) 汇集主归纳及附录 A、B 的解析推导，[MMSFormal/Certificates](MMSFormal/Certificates) 存放数值见证以及如何从见证推出概率界的证明。[MMS37](MMS37) 沿用了早期 $(37,8)$ 算例的名字，其中的有限总体引理适用于一般尺寸。

## 构建与核验

在仓库根目录使用 Lean 4.24.0 和 Python 3.10 或更高版本。安装 elan 后，工具链按仓库中的版本文件选择。[版本文件](lean-toolchain) · [依赖锁文件](lake-manifest.json)

```sh
./lakew exe cache get    # 获取 mathlib 编译缓存
./check                  # 构建并审计文献版
./check complete         # 构建并审计完整版
```

两个审计都核对总定理的类型、所依赖的公理和实际使用的证书编号。文献版用到附录 C 的 61 条记录。完整版另用 204 条小秩固定尺寸记录和 55 个小秩双标记矩形。设置 `MMS_CHECK_JOBS=1` 可降低证书构建的并行度；只构建入口可用 `lake build` 或 `lake build +MMSFormal.Complete`。[文献版审计](Audit.lean) · [完整版审计](AuditComplete.lean)

## 核对附录 C

仓库附有 24 页版的原始验证程序与数据。在仓库根目录可以单独执行以下两项检查。[附录 C 验证资料](paper/verification)

```sh
python3 scripts/check_edition24_sources.py   # 用标准库逐条对照论文参数与 Lean 声明
python3 paper/verification/verify.py         # 用 NumPy 和 SymPy 运行论文的四组验证
```

核对另一份论文源档时，可将目录传给比对脚本，或在运行 `./check` 时设置 `MMS_EDITION24_SOURCES`。论文验证器需要启用 Python 断言。原稿给出的运行环境为 Python 3.12.14、NumPy 2.3.5 和 SymPy 1.14.0。按论文章节查阅主归纳、双标记、平均矩和证书的调用位置，见[证明对照表](docs/proof-map.md)。
