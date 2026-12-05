# 主稿三个主定理的 Lean 核验

**三条主定理全部通过 Lean 4.24.0。** 本次对照的是冻结的《ICML匿名主稿.pdf》。工程中的 `manuscript.json` 保存了三段定理原文、来源文件和 SHA-256。交付包解压后从空项目对象目录重编，共检查 **204 个 Lean 文件**。内核公理审计覆盖 203 个证明模块中的 **2419 个定理声明**，其中包括导入的第三方证明和编译器生成的辅助定理。冷编译用时 14.4 分钟。

## 1. 每个查询预算的精确极小极大值

对每个整数 $T\ge0$、$0<\mu\le L$、$0\le\delta\le1$，三矩 SDP 的最大值 $h_T$ 可达。固定仿射报告、逐次变化的报告和条件相对二阶矩报告的最优平方相对距离均为 $h_T$。Lean 同时给出了确定性跨度、确定性自由查询、带私有种子的跨度策略、任意可测随机查询等九种游戏定义的值。对任意 $\eta>h_T$，在第一次查询前选定的同一组实数系数恰好使用 $T$ 次报告，在所有有限维度得到该保证。这里的极小极大距离是 $\sqrt{h_T}$。等曲率端点的距离比是 $\delta^T$。

- 主稿 `exact_sdp.tex` 中的 `thm:fixed-dynamic`。完整公共入口是 `FreeRandomEqualMain.lean` 的 `finite_horizon_all_curvatures`，预定算法见 `FreeRandomClosedController.lean` 的 `uniform_controller_above_primal_closed`。
- 对任意可测随机策略，硬实例的选择可以依赖策略与种子分布。给定 $T$ 和正松弛，先确定有限的空间维度，再对该维度的每个策略选一个固定仿射实例，最后在这个实例上对私有种子积分。定理甚至下界了截断损失 $\min(1,\|x_T-x^*\|^2)$，因此覆盖原始平方损失的期望无穷的情形。对应入口是 `finite_fixed_randomized_witness_closed`。

主证明采用单项式坐标。另行核验了主稿允许的任意逐次升阶实多项式基，合同变换保持全部可行目标值。换基入口见 `GradedPrimal.lean`。

## 2. 正噪声的匹配上界与任意随机探测的下界

取 $\kappa\ge2$、$0\le\delta<1$。从主稿所给两闭圆盘的凸包构造归一化外部共形映射 $\Phi$，设置 $r_*=1/|\Phi(0)|$。对每个 $T\ge0$，Lean 证明了

$$r_*^T\le R_{\mathcal Q}(T)\le 14r_*^T.$$

上界使用同一组确定性跨度方法的系数，在所有维度同时对逐路径误差与条件均方根误差成立。正噪声时从两个物理圆盘构造 Faber 多项式，证明算子范数界以及外部余项的尖锐系数 $1$。实际策略在常数 $14$ 下可达。下界适用于任意可测的自适应查询与自由输出，使用固定仿射报告。给定任意距离松弛 $\xi>0$，存在有限维的实例令截断损失的 RMS 严格大于 $r_*^T-\xi$。上下界还给出精确根因子 $\lim_{T\to\infty}R_{\mathcal Q}(T)^{1/T}=r_*$。

- 主稿 `main.tex` 中的 `thm:main`。共形半径见 `paper_rate_is_exterior`，有限时域包络见 `manuscript_envelope`，算法见 `manuscript_upper_controller`，有限维随机下界见 `manuscript_finite_witness`。
- 在 $0<\epsilon\le1/2$，最少查询预算满足 $D_{\mathcal Q}=\Theta(K^p\log(1/\epsilon))$，其中 $K=\kappa(1+\delta)/(1-\delta)$，$p=(1+2\arccos(\delta)/\pi)^{-1}$。可取统一的下界系数 $1/16$ 和上界系数 $1345/\log 2$。同阶结论也覆盖逐点误差下任意固定成功概率 $0<q<1$。这两项分别由 `uniform_span_and_minimax_times` 和 `uniform_success_times` 给出。
- 零噪声时另外验证了精确有限步值 $2r_*^T/(1+r_*^{2T})$，其中 $r_*=(\sqrt L-\sqrt\mu)/(\sqrt L+\sqrt\mu)$。线段的归一化共形映射和有限对角谱的匹配下界见 `GreenSegmentChart.lean`、`NoiselessExact.lean`。

## 3. 首次严格改进和初始停滞

固定 $0<\delta<1$。令 $T_{\rm esc}$ 表示首次能保证最坏欧氏距离比严格小于 $1$ 的预算，$T_{1/2}$ 表示最坏距离比首次降到 $1/2$ 或以下的极小极大预算。Lean 对所有充分大的 $\kappa=L/\mu$ 证明存在仅依赖 $\delta$ 的常数 $c,C>0$ 满足

$$c\,\kappa^p<T_{\rm esc}\le T_{1/2}\le C\,\kappa^p.$$

每一个 $T<T_{\rm esc}$ 的极小极大距离比恰为 $1$。给定这样的 $T$，一个固定实仿射实例可以同时阻止所有自适应跨度方法得到严格改进。对自由随机查询，有限维固定实例可逼近同一下界至任意正松弛。到了 $T_{\rm esc}$，确有算法能保证严格改进。

- 主稿 `escape_short.tex` 中的 `th:escape`。各曲率尺度的首次预算见 `physical_escape_halving_theta_all_scales`。停滞见 `pre_escape_randomized_value`、`pre_escape_fixed_oracle` 和 `pre_escape_finite_randomized_witness`。

## 如何复验

解压同目录源码包，进入 `main-theorems`，使用 Python 3.9+ 和能获取锁定工具链的 Lake 运行以下命令。首次运行会获取 mathlib 的官方编译缓存。

```sh
python3 verify.py --fetch
```

依赖齐备时执行 `python3 verify.py`。脚本先校验源文件散列，随后使用新临时目录编译所有本地证明。完整日志记录了逐个文件的编译、关键入口的公理和最终的 `AUDIT PASS`、`PASS`。工程只使用 `propext`、`Classical.choice`、`Quot.sound` 三项标准公理。两个隔离的反向测试分别引入了未完成的证明和新增公理，审计均按预期失败。原始日志中的 linter 提示涉及证明写法，例如未使用的简化规则。

本次结论对应上述三段 theorem 原文及列出的端点和推论。第三方黎曼映射定理和外部坐标代码的源版本、授权及本地移植文件列在包内 README。mathlib 固定在提交 `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`。主稿 PDF、完整源码包和源清单的 SHA-256 如下。

| 文件 | SHA-256 |
|---|---|
| 对应主稿 PDF | `aec0c0fdb8c6005f003a117a58ca6de85229d704497f8be98d3d373a5b8caf4a` |
| 本次 Lean 源码包 | `a3f2ace315471d557936f5c9e9093502f58d15df9b074166134b010ddc32138f` |
| 包内源清单 | `f8368bac92ba3f4bc4fa79a2cfdaebec7c321f4e9e3f1e2d3c52afbaede6fa73` |
