### 演算法與計算理論第 14 週作業：
* 使用gemini
* gemini對話內容:

#### 1. [重做 Lambda Calculus](./LambdaCalculus.lean)

本專案使用定理證明器 Lean 4（不依賴外部 mathlib，僅使用標準核心庫）對無型別 Lambda 演算（Untyped $\lambda$-Calculus）進行完整形式化。內容涵蓋抽象語法樹（AST）定義、基於 De Bruijn 索引的捕獲避免替換（Capture-Avoiding Substitution）、單步與多步 $\beta$-歸約（Multi-step $\beta$-Reduction）推導系統，以及 Church 布林邏輯（Church Booleans） 條件判斷運算子的機器查核證明。

##### * 專案結構

```text
.
├── LambdaCalculus.lean   # Lambda 演算資料型別、歸約規則與定理證明
└── README.md             # 專案說明與證明重點整理

##### * 系統架構與形式化設計流程

在定理證明器中實作程式語言或演算系統的語意時，最核心的工程與理論挑戰在於變數綁定（Variable Binding）與替換時的變數捕獲（Variable Capture）。本專案依照以下四個階段逐步建構完整的形式化模型：

階段一：抽象語法與 De Bruijn 索引（Term）

在傳統具名語法中（例如 $\lambda x.\ \lambda y.\ x$），結構相同但綁定變數名稱不同的項次（如 $\lambda a.\ \lambda b.\ a$）在語法樹上並不相等，必須額外定義 $\alpha$-等價（$\alpha$-equivalence）關係。

為消除變數命名帶來的冗餘與歧義，本專案採用 De Bruijn 索引（De Bruijn Indices），以自然數表示變數距離其綁定 $\lambda$ 的層數（0 代表最內層）：

inductive Term : Type where
  | var : Nat → Term          -- 索引為 n 的變數（綁定距離或自由變數）
  | app : Term → Term → Term  -- 函數應用 (t u)
  | lam : Term → Term         -- 函數抽象 λ. t（省略變數名稱）
  deriving Repr, DecidableEq


經典項次對照表：

恆等函數 $\lambda x.\ x$ $\longrightarrow$ lam (var 0)

Church 布林值 $\text{true} \equiv \lambda x.\ \lambda y.\ x$ $\longrightarrow$ lam (lam (var 1))

Church 布林值 $\text{false} \equiv \lambda x.\ \lambda y.\ y$ $\longrightarrow$ lam (lam (var 0))

階段二：索引位移與捕獲避免替換（shift 與 subst）

當一個包含自由變數的項次 $s$ 被代換進入另一個 $\lambda$ 抽象內部時，原本指向外層的自由變數索引若未同步增加，就會意外被內層的 $\lambda$ 綁定（即「變數捕獲」）。因此替換必須拆分為兩個互補操作：

1. 索引位移（shift d c t）

將項次 t 中所有大於或等於切點（cutoff）c 的自由變數索引加上位移量 d：

遇到 var n：若 n < c，代表該變數綁定於當前層級內部，保持不變；若 n ≥ c，代表指向外層，調整為 n + d。

遇到 lam t：進入一層新的綁定，因此遞迴呼叫時切點變為 c + 1。

2. 捕獲避免替換（subst j s t）

將項次 t 中索引為 j 的目標變數替換為 s（記作 $t[j := s]$）：

遇到 var n：

若 n == j：命中目標變數，直接替換為 s。

若 j < n：由於外層少了一層 $\lambda$ 綁定（消去紅枝後），大於 j 的外層變數索引需減 1（即 var (n - 1)）。

若 n < j：內層綁定變數不受影響，維持 var n。

遇到 lam t：穿過一層 $\lambda$ 時，目標索引遞增為 j + 1，同時必須透過 shift 1 0 s 將 s 內部的自由變數整體上移 1 層，確保安全跨越新的綁定域。

階段三：單步與多步 $\beta$-歸約（BetaRedex 與 MultiStep）

完成靜態語法與替換函數後，接著以歸納謂詞（Inductive Proposition, Prop）定義動態計算語意（Small-step Operational Semantics）：

1. 單步歸約關係（BetaRedex）

定義 $\beta$-紅枝（$\beta$-redex）的收縮規則以及結構同餘規則（Congruence Rules），允許在任意子項位置進行簡化：

redex：$(\lambda.\ \text{body})\ \text{arg} \rightarrow_\beta \text{body}[0 := \text{arg}]$

appL / appR：若 $t \rightarrow_\beta t'$，則 $(t\ u) \rightarrow_\beta (t'\ u)$ 且 $(u\ t) \rightarrow_\beta (u\ t')$

lamB：若 $t \rightarrow_\beta t'$，則 $(\lambda.\ t) \rightarrow_\beta (\lambda.\ t')$

2. 多步歸約閉包（MultiStep / ⇒*）

透過定義任意二元關係 R 的自反遞移閉包（Reflexive-Transitive Closure），建立多步推導能力：

inductive MultiStep (R : Term → Term → Prop) : Term → Term → Prop where
  | refl (t : Term) : MultiStep R t t
  | step {t u v : Term} : R t u → MultiStep R u v → MultiStep R t v


並針對 ⇒* 證明了三個關鍵結構組合引理（Structural Combinators），使高階項次的證明得以模組化拆解：

multiStep_trans：若 $t \Rightarrow^* u$ 且 $u \Rightarrow^* v$，則 $t \Rightarrow^* v$。

multiStep_appL：若 $t \Rightarrow^* t'$，則 $(t\ u) \Rightarrow^* (t'\ u)$。

multiStep_appR：若 $u \Rightarrow^* u'$，則 $(t\ u) \Rightarrow^* (t\ u')$。

階段四：Church 布林邏輯與條件分支定理證明流程

在無型別 Lambda 演算中，控制流程完全透過高階函數編碼實現。條件判斷式 churchIf 定義為：

$$\text{churchIf} \equiv \lambda b.\ \lambda x.\ \lambda y.\ b\ x\ y$$

在 De Bruijn 索引下表示為 lam (lam (lam (app (app (var 2) (var 1)) (var 0))))。

定理推導流程解析（以 churchIf_true 為例）

目標定理：對於任意項次 $t, u$，證明 (((churchIf churchTrue) t) u) ⇒* t。

在 Lean 4 策略模式（Tactic Mode）中，整個歸約鏈被拆解為 5 個嚴謹的單步 $\beta$-歸約串接：

代換條件式 $b := \text{churchTrue}$：
利用 multiStep_trans 與兩層 multiStep_appL 深入最左側紅枝，將 (churchIf churchTrue) 歸約為 $\lambda x.\ \lambda y.\ \text{churchTrue}\ x\ y$。

代換真值分支 $x := t$：
再次套用 multiStep_appL，將外層參數 $t$ 代入，得到 $\lambda y.\ \text{churchTrue}\ t\ y$。

代換假值分支 $y := u$：
執行最外層 redex，將 $u$ 代入，展開為具體函數應用 (churchTrue t) u。

展開 churchTrue 的第一層應用：
呼叫 simp only [subst, shift] 化簡索引計算後，將 ((\lambda.\ \lambda.\ \text{var } 1)\ t) 歸約為內層抽象（此時原索引 1 降階並替換為 $t$，配合外層參數 u 調整位移）。

消除第二個參數並收斂至 $t$：
執行最後一次單步 redex，丟棄第二個參數 $u$，精確還原為目標項次 $t$，完成證明。

同理，churchIf_false 遵循完全對稱的 5 步歸約路徑，最終捨棄 $t$ 並收斂至假值分支 $u$（(((churchIf churchFalse) t) u) ⇒* u）。

3. 環境建置與驗證指令

方式一：單檔直接編譯檢查（無需建立專案）

確保本機已安裝 Lean 4（建議透過 elan 安裝），於檔案所在目錄執行：

lean LambdaCalculus.lean


若終端機無任何錯誤或警告輸出（exit code 0），即代表所有定義與定理皆通過 Lean 核心型別檢查器（Kernel）驗證。

方式二：整合至 Lake 專案

若欲納入標準 Lean 4 專案結構中管理：

lake env lean LambdaCalculus.lean
# 或執行完整建置
lake build


4. 延伸擴充方向

本專案架構具備良好的模組化基礎，後續可進一步擴充以下計算理論主題：

Church 數目（Church Numerals）：定義自然數編碼 $c_n \equiv \lambda f.\ \lambda x.\ f^n(x)$，並證明加法（add）與乘法（mult）的歸約正確性。

替換引理（Substitution Lemma）：形式化證明 $t[j := s][k := u] = t[k+1 := u][j := s[k := u]]$（當 $j \le k$）。

合流性（Confluence / Church-Rosser 定理）：透過定義平行歸約（Parallel Reduction）證明 $\beta$-歸約的正規形式唯一性。
