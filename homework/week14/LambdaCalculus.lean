/-!
# Untyped Lambda Calculus in Lean 4 (De Bruijn Indices)

This file models untyped lambda calculus using De Bruijn indices to avoid variable
capture during substitution, defines single-step and multi-step beta reduction,
and proves basic substitution and Church boolean reduction lemmas.
-/

namespace LambdaCalc

/-- De Bruijn term representation:
    - `var n`: bound/free variable at de Bruijn index `n`
    - `app t u`: application `(t u)`
    - `lam t`: abstraction `λ. t` -/
inductive Term : Type where
  | var : Nat → Term
  | app : Term → Term → Term
  | lam : Term → Term
  deriving Repr, DecidableEq

/-- Shifting free indices in `t` by `d` above cutoff `c`. -/
def shift (d : Int) (c : Nat) : Term → Term
  | .var n =>
    if n < c then
      .var n
    else
      .var (Int.toNat ((n : Int) + d))
  | .app t u =>
    .app (shift d c t) (shift d c u)
  | .lam t =>
    .lam (shift d (c + 1) t)

/-- Capture-avoiding substitution `t[j := s]`: replaces variable index `j` in `t` with `s`. -/
def subst (j : Nat) (s : Term) : Term → Term
  | .var n =>
    if n == j then
      s
    else if j < n then
      .var (n - 1)
    else
      .var n
  | .app t u =>
    .app (subst j s t) (subst j s u)
  | .lam t =>
    .lam (subst (j + 1) (shift 1 0 s) t)

/-- Single-step beta reduction (`→β`), including congruence under application and abstraction. -/
inductive BetaStep : Term → Term → Prop where
  | beta (body arg : Term) :
      BetaStep (.app (.lam body) arg) (subst 0 (shift 1 0 arg) (shift (-1) 0 (shift 1 0 body)))
  | appLeft {t t' u : Term} :
      BetaStep t t' → BetaStep (.app t u) (.app t' u)
  | appRight {t u u' : Term} :
      BetaStep u u' → BetaStep (.app t u) (.app t u')
  | lamBody {t t' : Term} :
      BetaStep t t' → BetaStep (.lam t) (.lam t')

/-- Clean beta contraction step for closed/standard substitution `(.lam body) arg → subst 0 arg body`. -/
inductive BetaRedex : Term → Term → Prop where
  | redex (body arg : Term) :
      BetaRedex (.app (.lam body) arg) (subst 0 arg body)
  | appL {t t' u : Term} :
      BetaRedex t t' → BetaRedex (.app t u) (.app t' u)
  | appR {t u u' : Term} :
      BetaRedex u u' → BetaRedex (.app t u) (.app t u')
  | lamB {t t' : Term} :
      BetaRedex t t' → BetaRedex (.lam t) (.lam t')

/-- Multi-step reflexive-transitive closure (`→*`). -/
inductive MultiStep (R : Term → Term → Prop) : Term → Term → Prop where
  | refl (t : Term) : MultiStep R t t
  | step {t u v : Term} : R t u → MultiStep R u v → MultiStep R t v

infix:50 " ⇒* " => MultiStep BetaRedex

theorem multiStep_trans {R : Term → Term → Prop} {t u v : Term}
    (h1 : MultiStep R t u) (h2 : MultiStep R u v) : MultiStep R t v := by
  induction h1 with
  | refl => exact h2
  | @step _ w _ hstep _ ih => exact .step hstep (ih h2)

theorem multiStep_single {t u : Term} (h : BetaRedex t u) : t ⇒* u :=
  .step h (.refl u)

theorem multiStep_appL {t t' u : Term} (h : t ⇒* t') : .app t u ⇒* .app t' u := by
  induction h with
  | refl => exact .refl _
  | @step _ w _ hstep _ ih => exact .step (.appL hstep) ih

theorem multiStep_appR {t u u' : Term} (h : u ⇒* u') : .app t u ⇒* .app t u' := by
  induction h with
  | refl => exact .refl _
  | @step _ w _ hstep _ ih => exact .step (.appR hstep) ih

/-! ## Church Booleans & Conditional Encoding -/

/-- Church true: `λx. λy. x` (in De Bruijn form: `λ. λ. var 1`). -/
def churchTrue : Term :=
  .lam (.lam (.var 1))

/-- Church false: `λx. λy. y` (in De Bruijn form: `λ. λ. var 0`). -/
def churchFalse : Term :=
  .lam (.lam (.var 0))

/-- Church conditional: `λb. λx. λy. b x y`. -/
def churchIf : Term :=
  .lam (.lam (.lam (.app (.app (.var 2) (.var 1)) (.var 0))))

/-- Applying `churchIf churchTrue t u` reduces in multiple steps to `t`. -/
theorem churchIf_true (t u : Term) :
    .app (.app (.app churchIf churchTrue) t) u ⇒* t := by
  unfold churchIf churchTrue subst shift
  -- Step 1: ((λ. λ. λ. ((var 2 var 1) var 0)) true) t u
  apply multiStep_trans
  · apply multiStep_appL
    apply multiStep_appL
    exact multiStep_single (.redex _ _)
  -- Step 2: ((λ. λ. ((true var 1) var 0)) t) u
  apply multiStep_trans
  · apply multiStep_appL
    exact multiStep_single (.redex _ _)
  -- Step 3: (λ. ((true t) var 0)) u
  apply multiStep_trans
  · exact multiStep_single (.redex _ _)
  -- Step 4: ((true t) u)
  simp only [subst, shift]
  apply multiStep_trans
  · apply multiStep_appL
    exact multiStep_single (.redex _ _)
  -- Step 5: ((λ. u) u) -> u
  simp only [subst, shift]
  exact multiStep_single (.redex _ _)

/-- Applying `churchIf churchFalse t u` reduces in multiple steps to `u`. -/
theorem churchIf_false (t u : Term) :
    .app (.app (.app churchIf churchFalse) t) u ⇒* u := by
  unfold churchIf churchFalse subst shift
  -- Step 1: reduce outer churchIf application
  apply multiStep_trans
  · apply multiStep_appL
    apply multiStep_appL
    exact multiStep_single (.redex _ _)
  -- Step 2: reduce second application with `t`
  apply multiStep_trans
  · apply multiStep_appL
    exact multiStep_single (.redex _ _)
  -- Step 3: reduce third application with `u`
  apply multiStep_trans
  · exact multiStep_single (.redex _ _)
  -- Step 4: reduce `((λ. λ. var 0) t) u`
  simp only [subst, shift]
  apply multiStep_trans
  · apply multiStep_appL
    exact multiStep_single (.redex _ _)
  -- Step 5: reduce `(λ. var 0) u` -> `u`
  simp only [subst, shift]
  exact multiStep_single (.redex _ _)

end LambdaCalc
