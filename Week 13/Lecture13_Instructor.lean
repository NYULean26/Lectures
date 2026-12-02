/- Adapted from Brown CS1715 and LoVe chapter 9. Copyright © 2018–2026 Anne Baanen,
Alexander Bentkamp, Jasmin Blanchette, Xavier Généreux, Johannes Hölzl,
and Jannis Limperg. See LICENSE-LoVe.txt and README.md. -/
import Mathlib.Tactic

/- NYU · December 2, 2026 · Reconstructing operational semantics -/
namespace Execution

/- ## 1. Two assignments in WHILE -/
-- (Slide 4: The WHILE language)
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

/- 0–6 min. Start with the two implementations on slide 2 and Watt’s quotation on slide 3. Give only the initial values. Ask students for both stores on paper before running the check. Which value of y did the first assignment read? -/
def addXY := Stmt.assign "x" (fun s => s "x" + s "y")
def clearY := Stmt.assign "y" (fun _ => 0)
def start : State := ((fun _ => 0) : State)["x" ↦ 3]["y" ↦ 5]
def middle := start["x" ↦ 8]
def finish := middle["y" ↦ 0]

-- 1.1. Intermediate and final stores
#eval ((middle "x", middle "y"), (finish "x", finish "y"))

/- ## 2. Big-step semantics -/
-- (Slides 5–6: Big-step semantics and its inductive predicate)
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

/- 6–22 min. Draw the sequence rule with a hole for the middle store. In 2.1 apply seq before choosing either assignment rule. Use skip inversion in 2.3 to introduce the uniqueness proof in 2.4. Leave the left-skip law and assignment inversion for practice. -/
-- 2.1. A big-step derivation for x := x + y; y := 0
theorem add_clear_big : (addXY; clearY, start) ⟹ finish := by
  apply BigStep.seq _ _ _ middle
  · exact .assign _ _ _
  · exact .assign _ _ _

-- 2.2. Program equivalence of `skip; S` and `S`
theorem skip_left {S s t} : ((Stmt.skip; S, s) ⟹ t) ↔ ((S, s) ⟹ t) := by
  constructor
  · intro h
    cases h with
    | seq _ _ _ _ _ hskip hS =>
      cases hskip
      exact hS
  · intro hS
    exact .seq _ _ _ _ _ (.skip _) hS

/- Demonstrate skip inversion. In the sequence case, which induction hypothesis identifies the two intermediate stores? Rewrite that equality before applying the second hypothesis. -/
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
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .assign _ _ _

-- 2.4. Uniqueness of the final store
theorem BigStep_deterministic {c t u} (ht : c ⟹ t) (hu : c ⟹ u) : t = u := by
  induction ht generalizing u with
  | skip | assign =>
    cases hu
    rfl
  | seq _ _ _ _ _ _ _ ihS ihT =>
    cases hu with
    | seq _ _ _ _ _ hS hT =>
      cases ihS hS
      exact ihT hT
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
-- (Slides 7–8: Small-step semantics and the three-step execution)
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

/- 22–40 min. Draw columns for command, x, and y. After the first write students often propose clearY as the residual command. Ask which rule could remove skip during that same transition. Ask what a second thread reading y could observe between the writes. The residual program locates the read before clearY. Use .head to expose one transition and the remaining path. -/
-- 3.1. Assignment under sequential composition
theorem first_write : (addXY; clearY, start) ⇒ (Stmt.skip; clearY, middle) := by
  exact .seq_step _ _ _ _ _ (.assign _ _ _)

-- 3.2. A three-step execution
theorem add_clear_small : (addXY; clearY, start) ⇒* (Stmt.skip, finish) := by
  refine .head first_write ?_
  refine .head (.seq_skip _ _) ?_
  exact .single (.assign _ _ _)

-- 3.3. Finality of skip
theorem skip_final {S s t} : ¬ ((Stmt.skip, s) ⇒ (S, t)) := by
  intro h
  cases h

/- Compare two derivations from the same sequence. If the last rules differ, one premise would step from bare skip. Reuse 3.3 to eliminate that branch. -/
-- 3.4. Uniqueness of the next configuration
theorem SmallStep_deterministic {c d e} (hd : c ⇒ d) (he : c ⇒ e) : d = e := by
  induction hd generalizing e <;> cases he <;> grind [skip_final]

example {c} (h : (addXY; clearY, start) ⇒ c) : c = (Stmt.skip; clearY, middle) :=
  SmallStep_deterministic h first_write

/- ## 4. Unfolding a loop -/
-- (Slide 9: Loop unfolding)
abbrev loop (B : State → Prop) (S : Stmt) := Stmt.whileDo B S
abbrev unroll (B : State → Prop) (S : Stmt) :=
  Stmt.ifThenElse B (S; loop B S) Stmt.skip

/- 40–52 min. Write last-rule names in two columns: while_true corresponds to if_true with seq; while_false corresponds to if_false with skip. Have students construct the forward implication. For the converse expose the derivation of the chosen branch; seq gives the intermediate store and skip identifies the endpoints. Use the completed converse if short on time. -/
-- 4.1. The transition rule for while
theorem loop_step (B S s) : (loop B S, s) ⇒ (unroll B S, s) := by
  exact .whileDo _ _ _

-- 4.2. Big-step equivalence of a loop and its unfolding
theorem loop_unroll {B S s t} :
    ((loop B S, s) ⟹ t) ↔ ((unroll B S, s) ⟹ t) := by
  constructor
  · intro h
    cases h with
    | while_true _ _ _ _ _ hb hbody hrest =>
      exact .if_true _ _ _ _ _ hb (.seq _ _ _ _ _ hbody hrest)
    | while_false _ _ _ hb =>
      exact .if_false _ _ _ _ _ hb (.skip _)
  · intro h
    cases h with
    | if_true _ _ _ _ _ hb hseq =>
      cases hseq with
      | seq _ _ _ _ _ hbody hrest =>
        exact .while_true _ _ _ _ _ hb hbody hrest
    | if_false _ _ _ _ _ hb hskip =>
      cases hskip
      exact .while_false _ _ _ hb

-- (Slide 10: Equivalence of big-step and small-step semantics)
/- 52–56 min. Ask where the intermediate store in the big-step sequence rule appears
in the small-step trace. The first induction hypothesis gives a path for S; lift it
under sequence, take seq_skip, then use the induction hypothesis for T. For the
converse, work backwards along the path from the skip derivation at its endpoint. -/
/- ## 5. Partial correctness -/
def PartialHoare (P : State → Prop) (S : Stmt) (Q : State → Prop) : Prop :=
  ∀ s t, P s → ((S, s) ⟹ t) → Q t

/- 56–60 min. Ask for an assertion true after the first assignment and strong enough
for the postcondition after clearY. In the proof the sequence gives two derivations;
inverting the assignments exposes the two updates. Leave the Lean proof for practice. -/
-- 5.1. Partial correctness of addition followed by clearing
theorem add_clear_spec (n : ℕ) :
    PartialHoare (fun s => s "x" + s "y" = n) (addXY; clearY)
      (fun t => t "x" = n ∧ t "y" = 0) := by
  intro s t hsum hrun
  cases hrun with
  | seq _ _ _ _ _ hadd hclear =>
    cases hadd
    cases hclear
    simpa [State.update] using hsum

end Execution
