/- Adapted from Brown CS1715 and LoVe chapter 9. Copyright © 2018–2026 Anne Baanen,
Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl,
and Jannis Limperg. See ../LICENSE-LoVe.txt and ../README.md. -/
import Mathlib.Tactic

namespace Execution

/- ## 1. What does a program read? -/
-- (Slide 1: Operational semantics)
/- Instructor. 0–10 min. Connect the variable environment to a store. Predict the number of iterations before opening the rules. -/
abbrev State := String → Nat
def State.update (s : State) (k : String) (n : Nat) : State :=
  fun v => if v = k then n else s v

local notation s "[" k " ↦ " n "]" => State.update s k n

inductive Stmt : Type where
  | skip       : Stmt
  | assign     : String → (State → ℕ) → Stmt
  | seq        : Stmt → Stmt → Stmt
  | ifThenElse : (State → Prop) → Stmt → Stmt → Stmt
  | whileDo    : (State → Prop) → Stmt → Stmt

infixr:90 "; " => Stmt.seq

abbrev guardXY (s : State) := s "x" > s "y"
def body := Stmt.skip; Stmt.assign "x" (fun s => s "x" - 1)
def sillyLoop := Stmt.whileDo guardXY body
def zero : State := fun _ => 0
def start := zero["x" ↦ 1]
#eval (start "x", start "y")

/- ## 2. How does the loop finish? -/
-- (Slide 2: A terminating execution)
/- Instructor. 10–30 min. Draw the body derivation. Ask for the intermediate store, then the guard needed for the last while rule. -/
inductive BigStep : Stmt × State → State → Prop where
  | skip (s) :
    BigStep (Stmt.skip, s) s
  | assign (x a s) :
    BigStep (Stmt.assign x a, s) (s[x ↦ a s])
  | seq (S T s t u) (hS : BigStep (S, s) t)
      (hT : BigStep (T, t) u) :
    BigStep (S; T, s) u
  | if_true (B S T s t) (hcond : B s)
      (hbody : BigStep (S, s) t) :
    BigStep (Stmt.ifThenElse B S T, s) t
  | if_false (B S T s t) (hcond : ¬ B s)
      (hbody : BigStep (T, s) t) :
    BigStep (Stmt.ifThenElse B S T, s) t
  | while_true (B S s t u) (hcond : B s)
      (hbody : BigStep (S, s) t)
      (hrest : BigStep (Stmt.whileDo B S, t) u) :
    BigStep (Stmt.whileDo B S, s) u
  | while_false (B S s) (hcond : ¬ B s) :
    BigStep (Stmt.whileDo B S, s) s

infix:110 " ⟹ " => BigStep

theorem decrement_start : start["x" ↦ start "x" - 1] = zero := by
  funext k
  by_cases hk : k = "x" <;> simp [State.update, start, zero, hk]

-- 2.1. Construct the execution of the body.
theorem body_from_1 : (body, start) ⟹ zero := by
  rw [← decrement_start]
  exact .seq _ _ _ _ _ (.skip _) (.assign _ _ _)

-- 2.2. Which while rule applies after the body?
theorem sillyLoop_from_1_BigStep : (sillyLoop, start) ⟹ zero := by
  apply BigStep.while_true _ _ _ zero
  · decide
  · exact body_from_1
  · exact .while_false _ _ _ (by decide)

/- ## 3. Can two derivations disagree? -/
-- (Slide 3: Determinism)
/- Instructor. 30–50 min. Work the sequence case. Ask why induction follows a derivation and why the other final state is generalized. Trace the while case orally. Use skip_right as practice or homework. -/
theorem BigStep_deterministic {Ss l r} (hl : Ss ⟹ l)
      (hr : Ss ⟹ r) :
    l = r :=
  by
    induction hl generalizing r with
    | skip s =>
      cases hr with
      | skip => rfl
    | assign x a s =>
      cases hr with
      | assign => rfl
    | seq S T s l₀ l hS hT ihS ihT =>
      cases hr with
      | seq _ _ _ r₀ _ hS' hT' =>
        cases ihS hS' with
        | refl =>
          cases ihT hT' with
          | refl => rfl
    | if_true B S T s l hB hS ih =>
      cases hr with
      | if_true _ _ _ _ _ hB' hS'  => apply ih hS'
      | if_false _ _ _ _ _ hB' hS' => aesop
    | if_false B S T s l hB hT ih =>
      cases hr with
      | if_true _ _ _ _ _ hB' hS'  => aesop
      | if_false _ _ _ _ _ hB' hS' => apply ih hS'
    | while_true B S s l₀ l hB hS hw ihS ihw =>
      cases hr with
      | while_true _ _ _ r₀ hB' hB' hS' hw' =>
        cases ihS hS' with
        | refl =>
          cases ihw hw' with
          | refl => rfl
      | while_false _ _ _ hB' => aesop
    | while_false B S s hB =>
      cases hr with
      | while_true _ _ _ s' _ hB' hS hw => aesop
      | while_false _ _ _ hB'           => rfl

example {t} (h : (sillyLoop, start) ⟹ t) : t = zero :=
  BigStep_deterministic h sillyLoop_from_1_BigStep

-- 3.1. Invert a sequence ending in skip (LoVe exercise sheet 9).
theorem skip_right (S : Stmt) (s t : State) : (S; Stmt.skip, s) ⟹ t ↔ (S, s) ⟹ t := by
  constructor
  · intro h
    cases h with
    | seq _ _ _ _ _ hS hskip =>
      cases hskip
      exact hS
  · exact fun h => .seq _ _ _ _ _ h (.skip _)

/- ## 4. What remains after one step? -/
-- (Slide 4: The residual program)
/- Instructor. 50–60 min. Unfold the loop and select the branch separately. When will the store first change? -/
inductive SmallStep : Stmt × State → Stmt × State → Prop where
  | assign (x a s) :
    SmallStep (Stmt.assign x a, s) (Stmt.skip, s[x ↦ a s])
  | seq_step (S S' T s s') (hS : SmallStep (S, s) (S', s')) :
    SmallStep (S; T, s) (S'; T, s')
  | seq_skip (T s) :
    SmallStep (Stmt.skip; T, s) (T, s)
  | if_true (B S T s) (hcond : B s) :
    SmallStep (Stmt.ifThenElse B S T, s) (S, s)
  | if_false (B S T s) (hcond : ¬ B s) :
    SmallStep (Stmt.ifThenElse B S T, s) (T, s)
  | whileDo (B S s) :
    SmallStep (Stmt.whileDo B S, s)
      (Stmt.ifThenElse B (S; Stmt.whileDo B S) Stmt.skip, s)

infixr:100 " ⇒ " => SmallStep

theorem unfoldLoop (s : State) :
    (sillyLoop, s) ⇒ (Stmt.ifThenElse guardXY (body; sillyLoop) Stmt.skip, s) :=
  SmallStep.whileDo _ _ _

-- 4.1. Choose the branch at start. Which command will execute next?
theorem takeBody : (Stmt.ifThenElse guardXY (body; sillyLoop) Stmt.skip, start) ⇒
    (body; sillyLoop, start) := by
  exact .if_true _ _ _ _ (by decide)

-- Zero or more small steps.
local infixr:100 " ⇒* " => Relation.ReflTransGen SmallStep

-- 4.2. Follow the residual program until skip.
theorem sillyLoop_from_1_SmallStep : (sillyLoop, start) ⇒* (Stmt.skip, zero) := by
  refine .head (unfoldLoop start) ?_
  refine .head takeBody ?_
  refine .head (SmallStep.seq_step _ _ _ _ _ (.seq_skip _ _)) ?_
  refine .head (SmallStep.seq_step _ _ _ _ _ (.assign _ _ _)) ?_
  rw [decrement_start]
  refine .head (SmallStep.seq_skip _ _) ?_
  refine .head (unfoldLoop zero) ?_
  exact .single (.if_false _ _ _ _ (by decide))

end Execution
