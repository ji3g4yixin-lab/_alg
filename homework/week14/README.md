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
