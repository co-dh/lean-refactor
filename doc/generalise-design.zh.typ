// palette: one colour per layer, as rel's doc/rel-architecture.zh.typ
#let c-syn = rgb("#2f5d9e")   // statements
#let c-sem = rgb("#7a3e9d")   // concepts
#let c-run = rgb("#2e7d4f")   // the tool
#let c-rs  = rgb("#b5541c")   // measurements, warnings
#let ink   = rgb("#222831")

#set document(title: "找出若干引理共同的一般定理")
#set page(width: 25.2cm, height: 29.7cm, margin: (x: 1.8cm, y: 1.6cm), fill: rgb("#fcfbf8"),
  header: context if counter(page).get().first() > 1 [
    #set text(8pt, fill: gray.darken(20%)); 一般定理的发现 #h(1fr) lean-refactor ee51c5c · rel 868d698 · 2026-12-05 ],
  footer: context align(center, text(8pt, fill: gray)[#counter(page).display()]))
#set text(font: ("Libertinus Serif", "Noto Serif CJK SC", "Noto Sans CJK SC"), size: 10pt, fill: ink, lang: "zh", region: "cn")
#set par(justify: false, leading: 0.75em)
#show raw: set text(font: ("JuliaMono", "Noto Sans CJK SC"), size: 8.6pt)
#show raw.where(block: false): it => box(fill: luma(240), inset: (x: 2.5pt), outset: (y: 2.5pt), radius: 2pt, it)
#show raw.where(block: true): it => block(width: 100%, fill: rgb("#f3f1ea"), inset: 9pt, radius: 4pt,
  stroke: (left: 2.5pt + c-run), it)
#set heading(numbering: "1.1")
#show heading: set text(font: ("Noto Sans CJK SC"), weight: "bold")
#show heading.where(level: 1): it => block(above: 1.4em, below: 0.8em)[
  #text(15pt, fill: c-syn, it) #v(-0.5em) #line(length: 100%, stroke: 0.8pt + c-syn.lighten(50%))]
#show heading.where(level: 2): set text(12pt, fill: c-sem)
#set list(marker: text(fill: c-syn)[▸])

// inlined from rel's doc/tbl.typ (fixed columns): this note lives in another repository
#let soft(c) = c.lighten(88%)
#let tbl(color, cols, head, ..cells) = table(
  columns: cols, stroke: none, inset: (x: 6pt, y: 4.5pt),
  fill: (_, y) => if y == 0 { color } else if calc.even(y) { soft(color) } else { white },
  table.header(..head.map(h => text(fill: white, weight: "bold", font: "Noto Sans CJK SC", h))),
  ..cells, table.hline(stroke: 0.8pt + color))
#let card(color, title, body) = block(width: 100%, fill: soft(color), stroke: (left: 3pt + color),
  inset: 9pt, radius: (right: 4pt))[#text(weight: "bold", fill: color, font: "Noto Sans CJK SC", title) \ #body]

#align(center)[
  #text(24pt, weight: "bold", font: "Noto Sans CJK SC", fill: c-syn)[找出若干引理共同的一般定理] \
  #v(2pt) #text(11pt, fill: gray.darken(30%))[先按语句形状发现族，再用已知结构命名与核对] \
  #v(2pt) #text(9pt, fill: gray)[lean-refactor ee51c5c · 被测仓库 rel 868d698 · 2026-12-05 · 设计，待审]
]
#v(6pt)

= 一个实例：左除 `\`

`Rel/Core/Div.lean:32` 的 `le_ldiv_iff`：`X ⊑ R \ S ↔ R ≫ X ⊑ S`。记 `l X = R ≫ X`，`u S = R \ S`，它就是
`l X ⊑ S ↔ X ⊑ u S`。只用这一条 iff 和 `⊑` 的自反、传递，就能推出下表左列；右列是 rel 里手写的同一句话。

#tbl(c-syn, (auto, auto, 1fr, auto),
  ([由 iff 推出], [代入 l、u], [rel 里手写的引理], [证明节点数]),
  [`l (u y) ⊑ y`], [`R ≫ (R \ S) ⊑ S`], [`Tm.left_div_comp_le_den`（`Rel/Lang/Laws/AopS2_30.lean:66`）], [220],
  [`u` 保持 `∩`], [`R \ (S ∩ T) = R\S ∩ R\T`], [`Tm.left_div_inter_den`（同文件 `:76`）], [280],
  [`l` 保持 `∪`], [`R ≫ (S ∪ T) = R≫S ∪ R≫T`], [`comp_union`（`Rel/Core/Rel.lean:160`）], [—],
  [`l` 单调], [`S ⊑ T → R ≫ S ⊑ R ≫ T`], [`lcompLe`（`Rel/Lang/Laws/AopA6_6b_SortConcrete.lean:20`）], [—],
)

- 这四条引理各自逐点证明（`le_iff.2 fun a c ⟨b, h₁, h₂⟩ => …`），没有一条引用 `le_ldiv_iff`。
- `le_ldiv_iff` 在全仓库只有 3 处使用（索引 `use_site`：`Core.Along` 2 处、`Core.Div` 1 处）。
- 一般规律：一个事实 `P(c₁,…,cₖ)` 若只靠常量 `c₁…cₖ` 的几条性质成立，那么把 `c₁…cₖ` 换成变量、把那几条性质变成前提，
  就得到一条一般定理；每条手写引理是它的一个实例。
- 伴随只是其中一种。要找的是*任何*这样的一般定理，所以主机制不查目录（§2），目录是第二机制（§3）。

= 机制一：不靠目录的发现

== 追踪一对

`Rel/Lang/Den.lean:1356` 与 `:1362`：

```
ldiv_le : S ⊑ S' → U ⊑ U' → V ⊑ V' → ldivDen R S U V ⊑ ldivDen R S' U' V'      -- skel_size 397
rdiv_le : R ⊑ R' → U ⊑ U' → V ⊑ V' → rdivDen R S U V ⊑ rdivDen R' S U' V'      -- skel_size 398
```

- 把变化的常量 `ldivDen`/`rdivDen` 换成洞 `?F`：两条语句同为 `x ⊑ x' → U ⊑ U' → V ⊑ V' → ?F … ⊑ ?F …`（除了被替换的参数位置）。
- 两个证明项结构相同，只在一处叶子不同：一个引用 `ldivDen_iff`，另一个引用 `rdivDen_iff`。
- 所以候选一般定理 = 那条带洞的语句；它的前提 = 叶子处被引用的引理，对洞重新表述（`?F` 的逐点刻画）。
- 今天的索引看不到这一对：`stmt_key` 不同（常量不同），`skel` 也不同（`skeletonOf` 保留常量名）。
  全仓库 `skel` 相等的组只有 32 组 71 个声明（索引实测，`skel_size ≥ 20`）。

== 三个键

#tbl(c-run, (auto, 1fr, 1fr),
  ([键], [怎样算], [相等说明什么]),
  [`shape`], [语句 `Expr`：binder 规范排序（§2.3）后，把*被测包自己定义的*常量换成洞，洞按首次出现编号；
    洞的应用只保留显式参数。工具链的常量（`Eq` `Iff` `And` `Nat` …）保留], [两条语句除常量外同形：同一个族的候选],
  [`askel`], [证明项骨架，同 `skel`，但：语句里成了洞的常量用洞号；其余被测包常量（被引用的引理）用*该引理的* `shape`], [证明是同一个，只是换了常量并引用了同形的引理],
  [`leaf` 行], [每个声明一张小表：`askel` 遍历中遇到的每个被引用引理（位置号、引理名）], [族内逐位置对比，得出前提],
)

- 洞「按首次出现编号」使 `?1 X ⊑ ?1 X'` 与 `?1 X ⊑ ?2 X'` 不同：前者是单调性，后者不是。
- 「被测包自己定义的」是声明的性质（所在模块属于被索引的包），不是名字；因此 `⊑` 自己也先成洞。
- 桶内再做 anti-unification（最小一般化）：族内取值唯一的洞还原成常量。`⊑` 在整个族里都是 `Rel.le`，就还原；
  `ldivDen`/`rdivDen` 取值不同，留作变量。还原后的语句就是候选一般定理。

== binder 规范排序

- `Expr.hash` 对 binder 名和 binder 种类（隐式/显式）不敏感（`Lean/Expr.lean:488–490`，只混入类型与 body 的 hash），
  但对 binder *顺序* 敏感（de Bruijn 下标）。
- 规范化：拆开开头的 `∀` 链；`Prop` 类型的 binder（假设）按各自的 hash 排序；项变量按「结论先、假设后」的首次出现重新编号；
  结论头是对称关系（`Iff`、`Eq`）时两侧按 hash 排序。
- `shape` 与 §3 的 `stmt_nkey` 用同一个规范化函数，只写一次。

== 在哪里运行

#tbl(c-run, (auto, 1fr),
  ([步骤], [位置]),
  [`shape`、`askel`、`leaf`], [`LeanRefactor/OleanRows.lean`：`skeletonOf.go` 一次遍历同时返回 `(skel, askel)`，
    `.const c` 分支多算一个值；语句走同一个 `go`。不加第二次遍历。只读 `.olean`，不 import],
  [洞应用的显式参数掩码], [同一遍里从 `ConstantInfo.type` 的 binder 种类取；跨模块，所以先收齐全部模块的常量表再算键（现在是逐模块）],
  [存储], [`decl_info` 加三列 `shape`、`askel`、`askel_size`；新表 `decl_hole(name, i, const)`、`decl_leaf(name, i, const)`],
  [族的报告], [`dup --general`，在 `LeanRefactor/Query.lean`：按 `shape` 分组是 SQL；anti-unification 只对入选的族读回其成员的 `.olean`],
  [打印一般语句], [只对排名前 N 的族 import 环境，用 delaborator `ppExpr` 打印（洞成局部变量）；不拼字符串],
)

== 打印什么

```
family 17   n=15   shape 3f2a…   class A (one proof)   saved ≈ 14 × 397
  general:  theorem _ {F : …} (h₁ : ∀ …, F … b c ↔ …) : x ⊑ x' → … → F … ⊑ F …
  holes:    ?1 ∈ {ldivDen, rdivDen}       restored: ⊑ = Rel.Core.Rel.le
  premises: leaf 3: {ldivDen_iff, rdivDen_iff}  (shape 91c0…)      leaf 1: le_iff (constant)
  members:  Rel.Lang.ldiv_le  Rel/Lang/Den.lean:1356   Rel.Lang.rdiv_le  :1362
```

- 一族两类。*A 类*：`askel` 也相等 —— 一条一般定理加前提即可替换全族。*B 类*：`shape` 相等、`askel` 不等 ——
  这是一条*性质*（如「`?F` 单调」），各实例证明不同；它该成为一个结构的字段或一个谓词的实例，而不是一条定理。
- `premises` 合起来指认结构：只有 `l x ⊑ y ↔ x ⊑ u y` → 伴随；`F(𝟙)=𝟙`、`F(R≫S)=F R≫F S` → 函子；
  对不上任何已知结构 → 一个还没有名字的结构，照样报告。

== 排名

- A 类：`(n − 1) × askel_size` —— 一条一般证明替换 `n` 条后省下的证明节点数。
- B 类：`n × 语句节点数`，单独一栏；它省的是重复陈述，不是证明。
- 平分时按被使用次数（`use_site` 行数）排，使用多的族先看。

== 不被平凡族淹没

每条过滤都是声明的*性质*，不是名字：

#tbl(c-rs, (auto, 1fr, auto),
  ([过滤], [性质], [rel 上的量（索引实测）]),
  [`rfl` 形证明], [证明项的头是 `rfl`/`Eq.refl`（`skeletonKey` 已有）], [—],
  [宏生成的声明], [语法遍没有给它签名（`decl_info.stmt` 为空）：它没有自己的声明语法节点], [4670 条非内部定理中 1553 条],
  [太小], [`askel_size < 20`（与 `dup` 现有阈值相同）或族大小 `< 3`], [—],
  [没有洞], [`shape` 无洞即语句全同，`stmt_key` 已报告], [66 组 145 条],
  [编译器生成], [现有 `internal` 列], [16298 条定理中 11628 条],
)

- 宏生成的族不丢弃，另列一栏：`rel_program` 为每个程序生成 `proof.sound`、`proof.shares`、`proof.all` 各 346 条，
  其中 `shares` 的 `skel_size` 全是 116 而 `skel` 两两不同 —— 正是「同一证明换常量」。它按排名公式是第一名（345 × 116），
  但改的是宏，不是 346 处源码，所以分开报告。

= 机制二：目录

目录的作用有两个：给机制一找到的族*命名并核对*；找出语句是已知结构的实例、而*证明碰巧不同*的引理（机制一把它们归入 B 类或漏掉）。

== 目录是什么

- 目录不是工具里的一张表。它是被测仓库中「以函数为参数、值为 `Prop`」的定义：rel 里已有
  `Monotonic`（`Rel/Core/Fix.lean:18`）、`MonoRelator`、`Relator`（`Rel/Core/Relator.lean:124–135`），待加 `Galois`（§4）。
- 命令：`lean-refactor instances <概念名>`。工具对任何这样的定义都适用，不认识「伴随」这个词。

== 步 1：找见证（MetaM 合一，不看文本）

- 展开概念的定义体，例如 `Galois le₁ le₂ l u ≡ ∀ x y, le₂ (l x) y ↔ le₁ x (u y)`；`le₁ le₂ l u` 成元变量。
- 候选：索引中 `conc_head` 与定义体结论头相同的定理（这里是 534 条 `Iff`），不扫全部。
- 对每个候选：`forallTelescope` 引入它的 binder 为自由变量；枚举哪两个自由变量充当 `x`、`y`；`isDefEq`（reducible 透明度）。
  `?l x =?= R ≫ x` 是 Miller pattern，解出 `?l := fun x => R ≫ x`。再查 `l` 不含 `y`、`u` 不含 `x`。
- 结论头对称（`Iff`、`Eq`）时两个方向都试：`le_ldiv_iff` 写成 `X ⊑ R\S ↔ R≫X ⊑ S`，与定义体方向相反。
- 位置：`LeanRefactor/Query.lean` 的新命令，import 被索引模块的环境（不重新 elaborate）；候选集来自 `OleanRows.concHead` 填的列。
  不放在 rel：它对任何仓库、任何概念都一样。
- 打印：每个见证一行 —— 定理名与位置、`l`、`u`、两个序、方向、*剩下的假设*（有假设即条件伴随，如 `any_le_iff_le_pull` 的三条）。

== 步 2：实例化每条推论，查已有引理

`stmt_key` 的规范化*不够*。对照 `OleanRows.lean:104–122`（`canon = (stripMData (normLevels e)).hash`）：

#tbl(c-rs, (auto, 1fr, auto),
  ([差异], [例], [stmt_key 相等？]),
  [binder 名、隐式/显式], [`{R S}` 对 `(R S)`], [相等],
  [universe 参数名], [`{u v}` 对 `{v u}`（按位置改名）], [相等],
  [记号], [`⊑`、`≫` 在 `Expr` 里已是 `Rel.le`、`Rel.comp`], [相等],
  [binder 顺序、假设顺序], [`∀ R S X` 对 `∀ S R X`], [*不等*],
  [`Iff`/`Eq` 的方向], [`le_ldiv_iff` 对 Galois 形], [*不等*],
  [未化简的实例], [`(fun X => R ≫ X) S`、未展开的 `Monotonic (…)`], [*不等*],
  [更特殊的类型], [Core 在 `Type u`；Lang 的引理在 `Obj.El A : Type`], [*不等*],
  [层次不同], [`(Tm.comp S (Tm.ldiv S X id id)).den ρ ⊑ X.den ρ` 要先 `simp only [Tm.den, ldivDen_id]` 才是 Core 的语句；
    `ldivDen`（带两个 universe 参数）与 `ldiv` 是不同常量], [*不等*],
  [序的写法], [`Rel.le` 对 `LE.le` 实例；`≥` 对 `≤`], [*不等*],
)

所以步 2 分两级：

- *`stmt_nkey`*：实例化 → beta → 展开概念自己的定义与实例投影 → §2.3 的 binder 规范排序 → hash。
  它消掉前三种「不等」。等键即同一语句：查 `decl_info` 一次 SQL。
- *合一*：对「更特殊的类型」与「层次不同」，hash 无法相等。用 `isDefEq` 把实例化的推论对候选引理匹配；
  候选 = `conc_head` 相同且依赖（`dep` 表）包含见证里的常量的定理。层次之间的桥（`Tm.den`、`ldivDen_id`）
  作为命令的参数给出（一组改写引理），工具不猜。
- 打印：每个 (见证, 推论) 一行 —— 命中的已有引理、命中级别（`nkey` / 合一 / 过桥）、该引理的 `skel_size`、使用次数；没有命中也打印一行。

== 已有的手写证明删不删

#tbl(c-sem, (auto, 1fr),
  ([引理种类], [处理（由 no one-liner wrappers 规则决定，不是开放问题）]),
  [辅助引理（如 `lcompLe`、Lang 的 `*_le`）], [删除；调用处直接写 `(galois_ldiv).l_mono h`。留下就是一行包装],
  [本身是交付物的语句（`AopS2_30` 的 `Tm.<name>_den`，对应 freyd 的编号定理）], [语句保留，证明体改成对一般定理的一次调用],
  [`@[simp]` 引理、被 `rw` 按名使用的等式（`comp_union`）], [保留名字，证明体改成一次调用；删除要先看 `use_site`],
)

= rel 侧的请求：`Galois` 放进 `Rel.Core`

这一节是对 rel 的请求；搜索工具本身属于 lean-refactor。

== 怎样陈述

推荐：对*显式给出的两个关系*陈述，不用 type class。

```
-- Rel/Core/Order.lean（新文件，只 import 工具链）
def Galois (le₁ : α → α → Prop) (le₂ : β → β → Prop) (l : α → β) (u : β → α) : Prop :=
  ∀ x y, le₂ (l x) y ↔ le₁ x (u y)
```

- 它就是 preorder 上的一般 Galois connection：`⊑`、`Nat` 的 `≤`、`List` 的 `⊆`、`Sems.le` 都以传入关系的方式使用，
  不限于关系。自反、传递作为*需要它的那条推论*的假设出现。
- 为什么不用 `[LE α] [Std.IsPreorder α]`（工具链 `Init/Data/Order/Classes.lean:54` 已有）：
  - 对偶：`u` 保持 `∩` 是 `l` 保持 `∪` 在翻转的序上的同一条定理。显式关系时翻转是 `fun a b => le b a`，一条证明给两条推论；
    type class 时需要一个 `OrderDual` 类型，rel 没有 Mathlib。
  - 反变伴随同理：`X / (S₁ ∪ S₂) = X/S₁ ∩ X/S₂`（`Tm.div_union_den`）是一侧翻转的伴随。
  - 实例化后语句的头就是 `Rel.le`，与已有引理的 `Expr` 一致（§3.3 的「序的写法」不出现）；`⊑` 的 382 条结论不变。
  - `Rel/Core/Rel.lean` 的头注：core 不设 class。
- 公理：定义与推论只用 `Iff` 与假设，`{propext, Quot.sound}` 之内（等式形的推论经 `le_antisymm`，它用 `propext`/`funext`）。
- DRY：`le_ldiv_iff`、`le_rdiv_iff` 改写成见证 `galois_ldiv : Galois (· ⊑ ·) (· ⊑ ·) (R ≫ ·) (ldiv R)`，
  不是在旁边再加一条；iff 只此一处。`Monotonic` 是同一文件里的另一个概念，从 `Fix.lean` 移来。

== 放哪些推论

只放 rel 中有引理是其实例的（右列为手数，见 §5）：

#tbl(c-sem, (auto, 1fr, 1fr),
  ([推论], [语句（g : Galois le₁ le₂ l u）], [rel 中的实例]),
  [`l_mono`], [`le₁ x x' → le₂ (l x) (l x')`（需 `le₁` 传递、`le₂` 自反）], [`lcompLe`、`Tm.pickBranchLe_den`、`comp_le'` 的每一半],
  [`u_mono`], [`le₂ y y' → le₁ (u y) (u y')`（`l_mono` 的对偶）], [Core 中没有；`ldiv_le` 是 `ldivDen` 的，只在 `U = V = 𝟙` 时是实例],
  [`counit`], [`le₂ (l (u y)) y`], [`Tm.left_div_comp_le_den`、`Tm.div_comp_le_den`],
  [`unit`], [`le₁ x (u (l x))`], [`Tm.one_le_div_self_den`（`x = 𝟙`，过 `id_comp`）],
  [`l_lub`], [`j` 是 `x, x'` 的上确界 → `l j` 是 `l x, l x'` 的上确界；空族即保持最小元], [`comp_union`、`union_comp`、`comp_zero`、`zero_comp`],
  [`u_glb`], [`l_lub` 的对偶], [`Tm.left_div_inter_den`、`Tm.div_inter_eq_den`；反变形：`Tm.div_union_den`],
  [`lul`], [`l (u (l x))` 与 `l x` 互相 `le₂`], [`Tm.div_self_comp_den`、`Tm.div_self_comp_self_den`],
  [`comp`], [两个伴随的复合是伴随；右伴随唯一], [`Tm.div_comp_assoc_den`、`Tm.left_div_comp_den`、`pull_comp`（由 `any_comp`）],
)

- 不放：闭包算子、不动点对应、Galois 插入 —— rel 中没有看到实例。

= 手工探查（手数，不是工具测量）

方法：索引 SQL（`decl_info.stmt` 的文本过滤只用来圈候选）加按行读源码。下面的数字除标明「索引实测」者外都是手数。

== 伴随见证

- 534 条 `Iff` 定理中，两侧都有序关系的 16 条（文本圈出）；读后是 `l x ⊑ y ↔ x ⊑ u y` 形的 *4 条*，全在 `Rel.Core`：

#tbl(c-syn, (auto, auto, 1fr),
  ([见证], [位置], [l ⊣ u；条件]),
  [`le_ldiv_iff`], [`Core/Div.lean:32`], [`R ≫ _ ⊣ R \ _`；无条件],
  [`le_rdiv_iff`], [`Core/Div.lean:27`], [`_ ≫ S ⊣ _ / S`；无条件],
  [`any_le_iff_le_pull`], [`Core/Along.lean:70`], [`∃_f ⊣ f*`；`P` coreflexive、`f` simple、`P ⊑ dom f`],
  [`pull_le_iff_le_every`], [`Core/Along.lean:30`], [`f* ⊣ ∀_f`；`X`、`P` coreflexive],
)

- 估计总数 4–6：Lang 层没有以 iff 形式重述的伴随；converse（`R° ⊑ S ↔ R ⊑ S°`）、`Λ`/`∋`、map 的 shunting 在索引里没有 iff 形的引理。
- 见证 `le_ldiv_iff` + `le_rdiv_iff` 的实例：Core 4 条（`comp_union`、`union_comp`、`comp_zero`、`zero_comp`），
  Lang 2 条（`lcompLe`、`Tm.pickBranchLe_den`），`AopS2_30.lean:25–84` 的全部 12 条 `Tm.*_den`
  （每条 `skel_size` 154–386，索引实测）。合计约 *18 条*。
- 见证 `any_le_iff_le_pull` 的实例：`pull_comp`、`Tm.pullDef_comp`（由 `any_comp` 与右伴随唯一）。约 *2 条*。
- `Rel.Lang.ldivDen_iff`（`Den.lean:67`）*不是*伴随的重述：它是 `ldivDen` 的逐点展开，`ldivDen` 多两个 universe 参数；
  与 Core 的桥是 `ldivDen_id`。

== 最大的几个语句形状族

#tbl(c-syn, (auto, auto, 1fr, 1fr),
  ([族], [大小], [形状；成员举例], [结构；已有的一般定理]),
  [宏生成的 `proof.*`], [3 × 346（索引实测）], [`rel_program` 每个程序的 `sound`、`shares`、`all`；`shares` 的 `skel_size` 全为 116],
    [A 类；改宏而不是改引理，单列],
  [单调性], [约 27], [`X ⊑ X' → F(…X…) ⊑ F(…X'…)`：`Den.lean:1340–1405` 连续 15 条（`comp_le'` … `foldI_le`），
    另有 `pDen_mono`、`mapDen_mono`、`keyOf_mono`、`rprodMap_mono`、`sumMap_mono`、`mu_mono` 等 12 条],
    [B 类（证明各异）；`Monotonic`、`MonoRelator.map_mono`；Tm 层已有 `Tm.den_mono`（按极性，`Den.lean:1630`）],
  [relator 定律], [约 17], [`F(𝟙)=𝟙`、`F(R)≫F(S)=F(R≫S)`、`F(R°)=F(R)°`、单调：`rprodMap`、`sumMap`、`mapDen`、`pDen` 各 3–4 条，`EDen_comp`],
    [`Relator`（`Core/Relator.lean:131`）已存在；`mapDen`、`pDen` 的定律是否经它陈述未查],
  [前缀点归纳], [约 9], [`φ X ⊑ X → μ ⊑ X` 及对偶：`foldDen_le_of_prefixed`、`cstar_le_of_preorder`、`Tm.hylo_le_of_prefixed_den` …],
    [最小不动点；`mu_le`、`le_nu`（`Core/Fix.lean:27–29`）],
  [Core 定律在 Tm 层的重述], [至少 8 对], [`cstar_simulation` / `Tm.star_simulation_den`、`preorder_prefixed` / `Tm.preorder_prefixed_den` …（`AopA6_7.lean`）],
    [`Tm.den` 是同态；Tm 层语句多为交付物，证明应是一次调用],
  [converse 镜像对], [至少 6 对], [`ldiv_le`/`rdiv_le`（397/398）、`fold_le`/`foldr_le`（731/729）、`leq_le`/`lt_le`（351/351）、
    `ldivDen_id`/`rdivDen_id`（171/173）、`left_div_inter`/`div_inter_eq`（280/285）],
    [`ldiv R S = (rdiv S° R°)°` 是定义；一半可由另一半经 converse 得到],
)

- 结论头为 `⊑` 且带 `⊑` 假设的定理共 110 条、名字以 `_iff` 结尾的逐点展开 145 条（索引实测，文本过滤）：前者含上面三族，后者没有一般定理可言。
- 读法：伴随约 20 条实例，单调性约 27 条，镜像对与层次重述加起来不比伴随少。这是把「只找伴随」改成「先发现、后命名」的数据依据。

= 待定：两个问题

== 问题一：`Galois` 的陈述形式（§4.1）

- *H* —— 显式关系参数 `Galois le₁ le₂ l u`。对偶与反变伴随不需要新类型；实例语句的头仍是 `Rel.le`。*推荐。*
- *I* —— `[LE α] [Std.IsPreorder α]`，并给 `Rel α β` 加 `LE` 实例。用宿主已有的 `≤`；代价是 `OrderDual` 要自己造，
  且实例化后的语句头是 `LE.le`，步 2 多一层展开。

== 问题二：先做哪一个

- *J* —— 先做机制一（`shape`、`askel`、`dup --general`），拿到实测的族排名后，再决定哪些结构进 `Rel.Core`。
  依据：手数里伴随不是最大的族。*推荐。*
- *K* —— 现在就把 `Galois` 与 §4.2 的 8 条推论加进 `Rel.Core`，并改写约 20 条实例；机制一并行做。
- *L* —— 只做机制二（`instances` 命令 + `Galois`），不做机制一。

== 已按规则决定，不再问

- 工具与本文档在 lean-refactor；rel 只收 §4 的请求。
- 过滤按声明的性质；目录是仓库里的定义，不是工具里的表。
- 辅助引理删除、交付物语句保留并改成一次调用（§3.4）。
- `stmt_key` 不改；新增 `shape`、`askel`、`stmt_nkey`，共用一个规范化函数。
