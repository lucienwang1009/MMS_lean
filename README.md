# Manickam–Miklós–Singhi 定理的 Lean 证明

对任意正整数 $k$、整数 $n\ge 4k$ 及总和非负的 $n$ 个实数，和非负的 $k$ 元指标子集至少有 $\binom{n-1}{k-1}$ 个。两个入口证明同一计数命题，包括重复坐标和零和子集。

| 用途 | 导入 | 定理 |
|---|---|---|
| 文献版（默认） | `import MMSFormal` | `MMSFormal.manickam_miklos_singhi` |
| 完整 Lean 证明 | `import MMSFormal.Complete` | `MMSFormal.Complete.manickam_miklos_singhi` |

## 小秩前提

两个入口共用对总体大小的强归纳。归纳只需在 $1\le k\le7$、$4k<n<5k$ 的起始区间提供小秩结果。文献版在单独模块中声明公理 `MMSFormal.Literature.small_rank`。三阶结果见 Marino 与 Chiaselotti，四至七阶见 Hartke 与 Stolee。完整版由 `MMSFormal.Complete.small_rank` 提供同一前提，其证明经 Lean 内核检查。[小秩公理](MMSFormal/Literature/SmallRank.lean) · [完整入口](MMSFormal/Complete.lean) · [公共归纳](MMSFormal/Edition24/Routing.lean) · [Marino–Chiaselotti](https://doi.org/10.1006/eujc.2002.0587) · [Hartke–Stolee](https://doi.org/10.1016/j.ejc.2013.06.047)

文献版使用 61 条归档概率记录，含 25 条固定尺寸记录、21 条连续矩界和 15 条连续八次记录。完整版另使用 204 条小秩固定矩记录和 55 个小秩双标记矩形，共 320 条。各解析引理内部的有理数比较、Bernstein 符号验证和区域覆盖另计。

## 构建和验证

使用 Lean 4.24.0 与 mathlib v4.24.0，依赖版本锁定在仓库中。首次在安装了 elan 的机器上运行 `lake exe cache get` 可获取 mathlib 的构建缓存。[工具链版本](lean-toolchain) · [依赖锁文件](lake-manifest.json)

```bash
lake build                          # 默认文献版
lake build +MMSFormal.Complete       # 完整版

./check                             # 构建并审计文献版
./check complete                    # 构建并审计完整版
```

`./check` 使用 Python 3.10 或以上版本，按所选入口分批构建重型证书，默认每批两个模块。`MMS_CHECK_JOBS=1 ./check complete` 可进一步降低并行度。学校服务器上的脚本使用已安装的固定版本工具链；在本机也可使用 `./lakew` 调用已安装的工具链，或通过 `MMS_LEAN_TOOLCHAIN` 指定安装目录。[构建脚本](check)

两个审计各自导入对应入口，检查公开定理的类型、传递公理依赖和每条概率记录的编号。完整版只允许 `propext`、`Classical.choice`、`Quot.sound`；文献版额外允许并要求 `MMSFormal.Literature.small_rank`。[文献版审计](Audit.lean) · [完整版审计](AuditComplete.lean) · [记录清单](MMSAudit.lean)

所有证明所需的数值输入都在 Lean 源文件中。另有 24 页版稿件源档时，可用以下命令逐条比对 61 条记录的系数、尺度和区间。`./check` 在设置 `MMS_EDITION24_SOURCES` 或存在默认稿件目录时也会执行这一步。

```bash
python3 scripts/check_edition24_sources.py /path/to/MMS_24_page_edition_sources
```
