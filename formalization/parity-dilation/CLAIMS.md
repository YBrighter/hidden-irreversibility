# CLAIMS · 原科学陈述与机器验证对应

**总体裁定：§5 Theorem 5 完整覆盖（离散时间）。** §2.3 Theorem 2 精确广义平衡的两条资源推论也已完成；不声称形式化其非平衡一般熵率不等式或 CTMC Theorem 6。

## 1. 精确模型和主声明

`LF03.positive_parity_dilation`：对任意有限状态类型 S、有限观测字母类型 A、实数核 P:S→S→ℝ、π:S→ℝ、E:S→A→ℝ，假设 P 的每一项严格为正、行和为 1、π 严格正且归一并平稳、E 非负且每行和为 1、对每个 List A 的词概率与 reverse 词概率相等，则存在实数 α，满足 `0 < α < 1`、`∀ i j, α * π j < P i j`；在 **S ⊕ S** 上显式构造 `dilationKernel α P π`：

- `residual α P π i j = (P i j - α*π j)/(1-α)`；
- `adj π L i j = π j*L j i/π i`；
- `block L (adj π L)` 为两个不通信拷贝，其余项为零；
- `liftπ π (inl i) = liftπ π (inr i) = π i/2`；`liftE E` 两拷贝原行相同；
- `P' = mix (1-α) α (block L L*) (liftπ π)`；`mix β α K ρ i j = β*K i j + α*ρ j`。

结论在同一个定理中量化：P' 行和 1、每个条目严格正、π' 平稳且归一正、E' 合法，π 均分、E 原行重复、状态数精确为 2×原数、copySwap 交换 inl/inr、逐态二次作用为恒等且无固定点、π' 与 E' 偶、广义平衡、两种排秩定义保持、`∀ w : List A, prob P' E' π' w = prob P E π w`。`GeneralBalance` 的精确公式为 `π i * P i j = π (θ j) * P (θ j) (θ i)`。对保持 π 的 involution，它与 `P = R P* R` 等价；`Bridge.adj_conj` 进一步直接证明 adjoint=conjugate。

`LF03.even_balance_reversible`：对任意有限状态的行随机 P、保 π 的 permutation θ、偶 E 和上述加权平衡，完整词律可逆。该声明实际上无需 θ²=id 或 P 严格正，因此蕴涵原文 converse。两条声明合在一起证明在具有正有限被动呈现的观测律类中，观测可逆 iff 存在某个正广义平衡呈现；并非确定原装置物理反演。

`prob` 是 π·D_{a1}P···D_{as}P·1，行和 1 使末尾 P·1=1，故精确等于原文 s 次读取/ s−1 次边界转移的被动 HMM 词律；空词为 π 总质量。`prob_cons` 验证左推进有限和公式。全部变量是真实数，非有理数离散验证。`stationary_positive_of_positive` 从非负归一平稳 π、严格正 P 推出逐态 π>0，故正 π 假设不排除合法正转移 HMM。

## 2. §5 证明依赖与覆盖表

| 原文部分 | 已编译声明 | 对应内容 |
|---|---|---|
| 选 α；残差随机/平稳/非负 | `exists_reset`, `residual_rows`, `residual_stationary`, `residual_pos`, `mix_residual` | 真实有限 min(Pij/πj)，α 为 min(1,ratio)/2；残差甚至严格正 |
| 独立 reset 分段组合 | `first_cut`, `cuts_congr_short` | 按首次切点对所有组合递归求和；无切点 β^(s−1) 乘完整词律，每个首切位置权重 αβ^k，后缀全 reset 律，递归展开恰为原组合公式 |
| reset 反映/保持可逆 | `reset_preserves_reflects`, `reset_reversible_iff`, `reverse_word` | 对字长强归纳，用同一 α 的两核（可不同状态空间）词律比较；非零无切点系数消去。与平稳 adjoint 比较得到可逆 iff；无需假设 L 可逆 |
| L* 合法、K 两拷贝与权重 | `adj_weighted`, `adj_rows`, `adj_nonneg`, `weighted_stationary`, `block_rows`, `block_stationary`, `block_nonneg`, `liftπ_normalized`, `liftπ_pos` | 全有限和验证；混合 reset 保行和、平稳和严格正 |
| 加权反演与反演结构 | `block_balance`, `mix_balance`, `copy_swap_involution`, `copy_swap_no_fixed`, `double_card`, `liftπ_even`, `liftE_even` | 逐两态四种拷贝组合，copy swap 逐态对应 n 对 |
| 全词律 | `block_word`, `reset_preserves_reflects`, `positive_parity_dilation` | 两半平均 L/L*，用抽取后的可逆性等同 L；再加 reset 等同 P |
| 逆向 | `even_balance_reversible` | 加权转置的 reverse_word 与等变重标号 |
| 发射秩 | `liftE_range`, `liftE_rank`, `liftE_image_rank` | 行集合精确相等；同时证明列图像空间同维，后者为固定 Mathlib `Matrix.rank` 的定义 (`finrank ℝ (LinearMap.range E.mulVecLin)`)。不用未缓存的 Matrix.Rank 模块（其依赖闭包约49个未缓存模块） |
| 同钟任意选时圆柱 | `marginal_correct`, `selected_cylinder_equality` | 任意 List (Option A)，none 是不读取的同一离散钟步；逐词边缘化，证明全词律相等推出所有选时律相等 |
| Hankel rank | `word_hankel_equality` | 证明整个无限索引词 Hankel 函数相等（不另构造无限秩定义），因此任何基于该矩阵的秩保持 |
| Dobrushin 附带性质 | `mix_row_tv_bound`, `dilation_tv_bound` | 每对行之 TV≤1−α，蕴涵 Dobrushin 最大值界；不另定义 max |
| 普通平衡 iff 原模型 | `mix_ordinary_iff`, `block_ordinary_iff`, `dilation_ordinary_iff` | P' ordinary DB iff P ordinary DB |

表示选择：用首切点递归与不同模型词律等价的更强引理，代替显式列举分段后再作反转重标号。它严格保留原 proof 的独立 reset、无切点系数和短词强归纳，没有把关键结论设为假设。

## 3. §2.3 Theorem 2 · exact equilibrium 资源结论

**不是** Theorem 2 的一般 KL/熵率不等式 (6)。本模块证明原文最后精确广义平衡分支。

`Resources.refl π θ u v = Σ_x π_x u_x v_{θx}`；`crossGram` 是 F^* R G；`C = crossGram F F`；`pencilJ = crossGram F (center d F)`，其中 center 是逐态乘 d，等于 F^* R D F。`gram_eval`、`pencil_eval` 机器证明矩阵乘向量等式，`probe_injective` 从 J 的乘向量映射单射（有限方阵非奇异等价表示）推出 F 单射；`probe_isotropic` 从 **C=0** 推出任意系数向量反射双线性 Gram 为零。

为任意有限状态选择线性序（只为选 orbit 代表；任何有限状态可枚举为 Fin m）。`NegRep={x:θx<x}` 每个非固定 involution 两周期恰一个；`pair_representative` 验证此性质。`PosRep={x:x≤θx}` 每两周期一个并包含固定点；`sign_card` 机器证明其基数 m−pθ。差/和坐标是实线性投影；差坐标零 ⇒ 偶向量，和坐标零 ⇒ 奇向量。反射自二次型分别为 ±Σπx vx²，π>0 保证能量零仅为零向量。无需谱定理/PosDef 模块。

- `Resources.parity_lower_bound`: C=0、J 单射 ⇒ 探针的负坐标映射单射，有限维线性映射维数界给 `Fintype.card I ≤ pairCount θ`，即 pθ≥r。
- `Resources.positive_index_lower_bound`: 附加 G 的反射 Gram 正定且 crossGram F G=0，组合探针到正坐标单射。证明核向量是奇向量，其反射能量≤0；F 的 isotropic 性、交叉正交及 G 的正定性迫使 G 系数零，余下 F 系数零。因此 `r+q0≤m−pθ`。
- `Resources.state_lower_bound`: 合并两界得 `2*r+q0≤m`。

`Bridge.lean` 还从同一全词概率出发，而非假设反射表示：`prefix_weighted`, `midpoint_joint` 证明在 X₀ 分解过去（普通平稳 adjoint）、中点、未来；`observedCross_factor` 展开全部长度 2k+1 的观测词（过去按向外次序逆排），有限和严格等于条件均值矩阵；`adj_conj`, `past_probe_eq`, `mid_even`, `equilibrium_raw_cross` 从广义平衡、偶传感器、保 π 反演推导 F^*RF 与 F^*RDF；`equilibrium_C_symmetric`, `equilibrium_J_symmetric` 证明原文 sym 在精确平衡已无作用。最终 `observed_parity_lower_bound`、`observed_state_lower_bound` 直接从 **完整观测词期望矩阵** C=0、J 非奇异及附加正定和正交的条件出发得到上述两界。没有把 F 单射、isotropic、维数界设为前提。有限字母共同半窗口以 Fin k→A 枚举，子采样可视为探针忽略未读位置；任意实探针已涵盖有界探针。未将其推广到连续时间采样矩阵的半群形式。

## 4. 未覆盖/边界

- 按任务不做 CTMC Theorem 6、一般熵率/热力学解释或 (6) 的非平衡定量界。
- Theorem 5 不涉及稀疏 P、奇传感器、非平稳或边发射；未证明倍增一般最优，也未推出原装置物理反演。
- 无独立概率测度扩张定理：全词和任意选时有限圆柱律已直接证明；Hankel 矩阵函数相等，无需另造无限矩阵秩；Dobrushin 逐行界而非单独 max 定义。
- `Bridge` 的资源推论使用离散有限共同半窗；探针定义直接由词律给出，非平衡反射熵率不在本任务范围。
- 原始编译复用了固定版本的 Mathlib 定向缓存。公开复建入口改为标准 Lake 工程。
