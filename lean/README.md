# ICML 主稿三个主定理的 Lean 工程

工程入口为 `PaperThreeTheorems.lean`。文件按论文顺序列出可直接查询的声明。定理原文及对应主稿的 SHA-256 存于 `manuscript.json`。

## 从源码复验

安装可使用项目指定版本的 Lean 工具链管理器和 Python 3.9+，解压并进入 `main-theorems`，执行以下命令。首次运行需要网络下载锁定版本的依赖及 mathlib 对象。

```sh
python3 verify.py --fetch
```

依赖已备好时可执行 `python3 verify.py`。脚本核对源码散列，从空的项目对象目录逐个编译模块，并执行 `QuadraticAudit.lean`。审计遍历所有本地定理的传递依赖，允许 Lean 的 `propext`、`Classical.choice`、`Quot.sound`，遇到本地新增公理或其他公理即退出。成功日志含 `AUDIT PASS` 和最后的 `PASS`。项目使用 Lean 4.24.0 和 mathlib 提交 `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`。

## 主定理入口

| 主稿结论 | Lean 文件及声明 |
|---|---|
| 每个预算的 SDP 与各类算法和报告模型的共同值 | `FreeRandomEqualMain.lean` 的 `finite_horizon_all_curvatures` |
| 任意满足主稿次数要求的实多项式基、SDP 的坐标不变性 | `GradedPrimal.lean` 和 `PrimalBasisChange.lean` |
| 同一组预选系数在不同维数和条件均方噪声下逼近 SDP | `FreeRandomClosedController.lean` 的 `uniform_controller_above_primal_closed` |
| 任意可测随机探测在有限维固定对手上的下界 | `PaperCurve.lean` 的 `manuscript_finite_witness`，`FreeRandomEqualMain.lean` 的 `finite_fixed_randomized_witness_closed` |
| 包络中的半径确实来自归一化外部共形映射 | `PaperGreenRate.lean` 的 `paper_rate_is_exterior`，零噪声的显式构造在 `GreenSegmentChart.lean` |
| 全部预算的双边包络、14 倍实际算法、渐近根因子 | `PaperCurve.lean` 的 `manuscript_envelope` 与 `manuscript_root`，`PaperThreeTheorems.lean` 的 `manuscript_upper_controller` |
| 尖锐的 Faber 余项与有限维算子界 | `FaberExactFourteen.lean` 的 `faber_remainder_bound_sharp` 和 `physicalClassicalFaber`，`FaberOperatorPolynomial.lean` 的 `faber_operator_bound` |
| 达到准确度的最少预算与固定成功概率版本 | `FaberVerifiedLeastBudget.lean` 的 `uniform_span_and_minimax_times`，`FaberVerifiedSuccessBudget.lean` 的 `uniform_success_times` |
| 首次严格改进与减半的阶、精确停滞、固定实例 | `CurvatureScaling.lean` 的 `physical_escape_halving_theta_all_scales`，`FaberVerifiedEscapeWitness.lean` 的 `pre_escape_fixed_oracle`，`PaperThreeTheorems.lean` 的 `pre_escape_finite_randomized_witness` |
| 边界参数 | `FreeRandomEqualMain.lean` 的 `equal_curvature_games`，`NoiselessExact.lean` 的 `noiseless_exact_distance` |

SDP 和游戏以平方相对距离记账，论文主包络使用其平方根。精确的下确界允许每个预算选择不同策略，并对所有有限维数取最坏情况。随机硬实例定理采用截断平方损失，因而也覆盖原始平方损失无穷的策略。

## 第三方源码

黎曼映射定理使用 Vincent Beffara 等人的 RMT4，源版本为 `a659d8810c397fda87f51aaf449af2f6f4b1a33b`。外部共形坐标的部分代码移植自 OpenAI 的 math 仓库，源版本为 `3344da59991ed94f9ba711217b29c1d760badfa6`。相关本地 Lean 文件随工程从源码编译，源文件开头保留标注。授权文本见 `licenses/`。[RMT4](https://github.com/vbeffara/RMT4/tree/a659d8810c397fda87f51aaf449af2f6f4b1a33b) · [openai/math](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6)
