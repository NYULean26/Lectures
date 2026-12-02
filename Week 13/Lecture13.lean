/- Adapted from Brown CS1715 and LoVe chapter 9. Copyright © 2018–2026 Anne Baanen,
Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl,
and Jannis Limperg. See LICENSE-LoVe.txt and README.md. -/
import Mathlib.Tactic

/- NYU · December 2, 2026 · Reconstructing operational semantics -/
namespace Execution

/- ## 1. Two assignments in WHILE -/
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

def addXY := Stmt.assign "x" (fun s => s "x" + s "y")
def clearY := Stmt.assign "y" (fun _ => 0)
def start : State := ((fun _ => 0) : State)["x" ↦ 3]["y" ↦ 5]
def middle := start["x" ↦ 8]
def finish := middle["y" ↦ 0]

-- 1.1. Intermediate and final stores
#eval ((middle "x", middle "y"), (finish "x", finish "y"))

/- ## 2. Big-step semantics -/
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


-- 2.1. A big-step derivation for x := x + y; y := 0
theorem add_clear_big : (addXY; clearY, start) ⟹ finish := by
  sorry

-- 2.2. Program equivalence of `skip; S` and `S`
theorem skip_left {S s t} : ((Stmt.skip; S, s) ⟹ t) ↔ ((S, s) ⟹ t) := by
  sorry

-- 2.3. Inversion for skip and assignment
theorem BigStep_skip_Iff {s t} : ((Stmt.skip, s) ⟹ t) ↔ t = s := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .skip _

theorem BigStep_assign_Iff {x a s t} :
    ((Stmt.assign x a, s) ⟹ t) ↔ t = s[x ↦ a s] := by
  sorry

-- 2.4. Uniqueness of the final store
theorem BigStep_deterministic {c t u} (ht : c ⟹ t) (hu : c ⟹ u) : t = u := by
  induction ht generalizing u with
  | skip | assign =>
    cases hu
    rfl
  | seq _ _ _ _ _ _ _ ihS ihT =>
    cases hu with
    | seq _ _ _ _ _ hS hT =>
      sorry
  | if_true _ _ _ _ _ hb _ ih =>
    cases hu with
    | if_true _ _ _ _ _ _ h => exact ih h
    | if_false _ _ _ _ _ hn _ => exact (hn hb).elim
  | if_false _ _ _ _ _ hn _ ih =>
    cases hu with
    | if_false _ _ _ _ _ _ h => exact ih h
    | if_true _ _ _ _ _ hb _ => exact (hn hb).elim
  | while_true _ _ _ _ _ hb _ _ ihS ihW =>
    cases hu with
    | while_true _ _ _ _ _ _ hS hW =>
      cases ihS hS
      exact ihW hW
    | while_false _ _ _ hn => exact (hn hb).elim
  | while_false _ _ _ hn =>
    cases hu with
    | while_true _ _ _ _ _ hb _ _ => exact (hn hb).elim
    | while_false => rfl

-- The same determinism proof using grind.
example {c t u} (ht : c ⟹ t) (hu : c ⟹ u) : t = u := by
  induction ht generalizing u <;> cases hu <;> grind

example {t} (h : (addXY; clearY, start) ⟹ t) : t = finish :=
  BigStep_deterministic h add_clear_big

/- ## 3. Small-step semantics -/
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

-- A path consists of zero or more transitions.
local infixr:100 " ⇒* " => Relation.ReflTransGen SmallStep

-- 3.1. Assignment under sequential composition
theorem first_write : (addXY; clearY, start) ⇒ (Stmt.skip; clearY, middle) := by
  sorry

-- 3.2. A three-step execution
theorem add_clear_small : (addXY; clearY, start) ⇒* (Stmt.skip, finish) := by
  refine .head first_write ?_
  sorry

-- 3.3. Finality of skip
theorem skip_final {S s t} : ¬ ((Stmt.skip, s) ⇒ (S, t)) := by
  sorry

-- 3.4. Uniqueness of the next configuration
theorem SmallStep_deterministic {c d e} (hd : c ⇒ d) (he : c ⇒ e) : d = e := by
  induction hd generalizing e <;> cases he <;> grind [skip_final]

example {c} (h : (addXY; clearY, start) ⇒ c) : c = (Stmt.skip; clearY, middle) :=
  SmallStep_deterministic h first_write

/- ## 4. Unfolding a loop -/
abbrev loop (B : State → Prop) (S : Stmt) := Stmt.whileDo B S
abbrev unroll (B : State → Prop) (S : Stmt) :=
  Stmt.ifThenElse B (S; loop B S) Stmt.skip

-- 4.1. The transition rule for while
theorem loop_step (B S s) : (loop B S, s) ⇒ (unroll B S, s) := by
  sorry

-- 4.2. Big-step equivalence of a loop and its unfolding
theorem loop_unroll {B S s t} :
    ((loop B S, s) ⟹ t) ↔ ((unroll B S, s) ⟹ t) := by
  constructor
  · intro h
    cases h with
    | while_true _ _ _ _ _ hb hbody hrest => sorry
    | while_false _ _ _ hb => sorry
  · intro h
    sorry

/- ## 5. Partial correctness -/
def PartialHoare (P : State → Prop) (S : Stmt) (Q : State → Prop) : Prop :=
  ∀ s t, P s → ((S, s) ⟹ t) → Q t

-- 5.1. Partial correctness of addition followed by clearing
theorem add_clear_spec (n : ℕ) :
    PartialHoare (fun s => s "x" + s "y" = n) (addXY; clearY)
      (fun t => t "x" = n ∧ t "y" = 0) := by
  sorry

end Execution
