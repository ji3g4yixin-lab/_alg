* 第14週習題
* 使用gemini
* gemini對話內容:
1.  [重做 Lambda Calculus](./LambdaCalculus.lean)
# 演算法與計算理論第 14 週作業：無型別 Lambda 演算形式化（Lean 4）

本專案使用 **Lean 4** 針對 **無型別 Lambda 演算（Untyped λ-Calculus）** 建立抽象語法、替換運算（Substitution）、多步 β-歸約（Multi-step β-Reduction）與 **Church 布林邏輯（Church Booleans）** 條件分支的歸約定理證明。

## 1. 專案結構

```text
.
├── LambdaCalculus.lean   # Lambda 演算資料型別、歸約規則與定理證明
└── README.md             # 專案說明與證明重點整理
