import Lecture12.Box
import Mathlib.Tactic.NormNum
import ProofWidgets.Component.HtmlDisplay

namespace Week12

-- (Slide 2: Proofs by reflection)

/- ## 1. Compute with rational bounds -/

/- Instructor. 0–10 min. Draw the four products on the board. Use the square
as the running example and compare a denominator of fixed sign with one
crossing zero. The arithmetic and its proofs are in Lecture12.Box. -/
example (x : ℝ) : 0 ≤ (x - 1) * (x - 1) := mul_self_nonneg _

-- Board: arithmetic on endpoints.
def unitDomain := Box.interval (-1) 1

#eval unitDomain * unitDomain
#eval Box.point 1 / unitDomain

-- (Slide 3: Reifying a goal)

/- ## 2. Use the enclosure theorems -/

/- Instructor. 10–25 min. Read Encloses and Encloses_2 aloud. The same real
input occurs twice in x*x, so both premises use the same membership proof.
Leave the arithmetic module folded. Return to this proof in the multiplication
case of range_sound. -/
#print Encloses
#print Encloses_2
#check Box.neg.encloses
#check Box.mul.encloses

example : Encloses (fun x => x*x) (fun I => I*I) := by
  intro I x hx
  exact Box.mul.encloses hx hx

/- ## 3. Interpreting arithmetic expressions -/

/- Instructor. 25–50 min. Compare the real and box evaluations line by line.
Read the pointwise hypothesis on the two environments. Ask students to identify the function being verified
and its real interpretation before stating range_sound. Prove the multiplication
case using the two induction hypotheses. Break for five minutes afterward. -/
-- The arithmetic language from Weeks 7 and 8.
inductive Operation where
  | plus | minus | times | div
  deriving Repr

inductive Expr (α : Type) where
  | const : ℚ → Expr α
  | var : α → Expr α
  | prim : Operation → Expr α → Expr α → Expr α
  deriving Repr

def Operation.eval [Add β] [Sub β] [Mul β] [Div β] (op : Operation) (a b : β) : β :=
  match op with
  | .plus => a + b
  | .minus => a - b
  | .times => a * b
  | .div => a / b

-- (Slide 4: Interpreting the representation)
noncomputable def Expr.eval (e : Expr α) (values : α → ℝ) : ℝ :=
  match e with
  | .const q => q
  | .var i => values i
  | .prim op a b => op.eval (a.eval values) (b.eval values)

instance : Coe ℚ (Expr α) := ⟨.const⟩
instance (n : Nat) : OfNat (Expr α) n := ⟨.const n⟩
instance : Add (Expr α) := ⟨.prim .plus⟩
instance : Sub (Expr α) := ⟨.prim .minus⟩
instance : Mul (Expr α) := ⟨.prim .times⟩
instance : Div (Expr α) := ⟨.prim .div⟩
instance : Neg (Expr α) := ⟨fun e => 0 - e⟩
instance : Inv (Expr α) := ⟨fun e => 1 / e⟩

def Expr.pow (e : Expr α) : Nat → Expr α
  | 0 => 1
  | n + 1 => e.pow n * e

instance : Pow (Expr α) Nat := ⟨Expr.pow⟩

@[simp] theorem Expr.eval_ratCast (q : ℚ) (v : α → ℝ) : (q : Expr α).eval v = q := rfl

@[simp] theorem Expr.eval_ofNat (n : Nat) (v : α → ℝ) :
    (ofNat(n) : Expr α).eval v = (n : ℝ) := by
  simp [Expr.eval]

@[simp] theorem Expr.eval_add (p q : Expr α) (v : α → ℝ) :
    (p + q).eval v = p.eval v + q.eval v := rfl

@[simp] theorem Expr.eval_sub (p q : Expr α) (v : α → ℝ) :
    (p - q).eval v = p.eval v - q.eval v := rfl

@[simp] theorem Expr.eval_mul (p q : Expr α) (v : α → ℝ) :
    (p * q).eval v = p.eval v * q.eval v := rfl

@[simp] theorem Expr.eval_div (p q : Expr α) (v : α → ℝ) :
    (p / q).eval v = p.eval v / q.eval v := rfl

def Expr.range (e : Expr α) (boxes : α → Box) : Box :=
  match e with
  | .const q => Box.point q
  | .var i => boxes i
  | .prim op a b => op.eval (a.range boxes) (b.range boxes)

-- (Slide 5: Proving the checker sound)
def EnclosesEnv {α : Type} (f : (α → ℝ) → ℝ) (F : (α → Box) → Box) : Prop :=
  ∀ {values : α → ℝ} {boxes : α → Box},
    (∀ i, (boxes i).Contains (values i)) → (F boxes).Contains (f values)

-- 3.1. What does the variable case need from the two environments?
theorem Expr.range_sound (e : Expr α) : EnclosesEnv e.eval e.range := by
  intro values boxes h
  induction e with
  | const q => exact Box.point.encloses q
  | var i => exact h i
  | prim op a b ha hb =>
    cases op with
    | plus => exact Box.add.encloses ha hb
    | minus => exact Box.sub.encloses ha hb
    | times => exact Box.mul.encloses ha hb
    | div => exact Box.div.encloses ha hb

-- Subdivision below bisects the domain of a single variable.
abbrev Poly := Expr Unit

def shiftedSquare : Poly :=
  let t := Expr.var () - 1
  t * t

#eval shiftedSquare.range (fun _ => Box.interval 0 2)

/- Ask for the tree before expanding its evaluation. After rewriting the goal,
pause on range_sound: x is arbitrary, while checkPos computes whether the lower endpoint is positive. -/
-- 3.2. Prove strict positivity by evaluating an expression tree.
example (x : ℝ) (hl : -1 ≤ x) (hu : x ≤ 1) : 0 < 2 - x^2 := by
  let p : Poly := 2 - Expr.var () * Expr.var ()
  have heval : 2 - x^2 = p.eval (fun _ => x) := by
    simp [p, Expr.eval, Operation.eval, pow_two]
  rw [heval]
  let input := Box.ofBounds hl hu
  have h := p.range_sound (values := fun _ => x) (boxes := fun _ => input.val)
    (fun _ => input.property)
  apply Box.pos_of_check h
  with_unfolding_all rfl

/- ## 4. Bounding the range by subdivision -/


/- Instructor. 55–78 min. Predict the range on each half before running recBounds. The input
split and the output hull play different roles. Trace the proof at the shared
midpoint and then generalize the input interval for the recursive calls.
Prove nonneg_of_bounds and apply it manually, pausing on the closed rational
test before decide +kernel. checkNonneg returns false for an unknown box. The reflected proof covers irrational x as well. -/
@[simp] def Box.left : Box → Box
  | some ⟨lo, hi⟩ => Box.interval lo ((lo + hi) / 2)
  | none => none

@[simp] def Box.right : Box → Box
  | some ⟨lo, hi⟩ => Box.interval ((lo + hi) / 2) hi
  | none => none

theorem Box.mem_left_or_right {I : Box} {x : ℝ} (hx : I.Contains x) :
    I.left.Contains x ∨ I.right.Contains x := by
  rcases I with _ | ⟨lo, hi⟩ <;> simp_all
  grind

def Poly.recBounds (p : Poly) (I : Box) : Nat → Box
  | 0 => p.range (fun _ => I)
  | n + 1 => (p.recBounds I.left n).hull (p.recBounds I.right n)

#eval shiftedSquare.recBounds (Box.interval 0 2) 1

-- 4.1. Pick the half containing x, then include its result in the hull.
theorem Poly.bounds_sound (p : Poly) (n : Nat) {I : Box} {x : ℝ} (hx : I.Contains x) :
    (p.recBounds I n).Contains (p.eval (fun _ => x)) := by
  induction n generalizing I with
  | zero => exact p.range_sound (fun _ => hx)
  | succ n ih =>
    apply Box.hull.encloses
    exact (Box.mem_left_or_right hx).imp (ih (I := I.left)) (ih (I := I.right))

-- 4.2. Transfer the computed lower bound to the value at an arbitrary real x.
theorem Poly.nonneg_of_bounds (p : Poly) (I : Box) (n : Nat) {x : ℝ}
    (hx : I.Contains x) (h : (p.recBounds I n).checkNonneg = true) : 0 ≤ p.eval (fun _ => x) := by
  exact Box.nonneg_of_check (p.bounds_sound n hx) h

-- 4.3. Reify an ordinary inequality by hand.
theorem reflected {x : ℝ} (hx : (Box.interval 0 2).Contains x) :
    0 ≤ (x - 1) * (x - 1) := by
  have target : 0 ≤ shiftedSquare.eval (fun _ => x) := by
    apply Poly.nonneg_of_bounds shiftedSquare (Box.interval 0 2) 1 hx
    decide +kernel
  simpa [shiftedSquare, Expr.eval] using target

#print reflected

/- ## 5. Stopping subdivisions as soon as we can -/

-- (Slide 6: Decidable propositions)
-- 5.1. Does this box lie entirely on one side of 2?
abbrev OneSide (I : Box) : Prop :=
  I.endpoints?.any (fun (lo, hi) => decide (hi ≤ 2 ∨ 2 ≤ lo)) = true

#eval decide (OneSide (Box.interval 0 8))
#eval decide (OneSide (Box.interval 4 8))

inductive Cover (P : Box → Prop) : Box → Type where
  | leaf (I : Box) (accepted : P I) : Cover P I
  | split {I : Box} : Cover P I.left → Cover P I.right → Cover P I

-- 5.2. Keep a passing box, even when the remaining depth is zero.
def Box.certify (I : Box) (P : Box → Prop) [DecidablePred P] (maxDepth : Nat) :
    Option (Cover P I) :=
  if h : P I then some (.leaf I h)
  else match maxDepth with
    | 0 => none
    | n + 1 => do
      let left ← I.left.certify P n
      let right ← I.right.certify P n
      return .split left right

def Cover.leaves {P I} : Cover P I → List Box
  | .leaf A _ => [A]
  | .split l r => l.leaves ++ r.leaves

-- [4, 8] passes immediately. Only [0, 4] needs another split.
def sideCover (maxDepth : Nat) := (Box.interval 0 8).certify OneSide maxDepth

#eval (sideCover 1).isSome
#eval (sideCover 3).map Cover.leaves

-- 5.3. Every point in the original box belongs to an accepted leaf.
theorem Cover.covers {P I} (c : Cover P I) {x : ℝ} (hx : I.Contains x) :
    ∃ A ∈ c.leaves, A.Contains x ∧ P A := by
  induction c with
  | leaf A accepted => exact ⟨A, by simp [leaves], hx, accepted⟩
  | split l r ihl ihr =>
    rcases Box.mem_left_or_right hx with h | h
    · obtain ⟨A, hm, hA⟩ := ihl h
      exact ⟨A, List.mem_append_left _ hm, hA⟩
    · obtain ⟨A, hm, hA⟩ := ihr h
      exact ⟨A, List.mem_append_right _ hm, hA⟩

-- (Slide 7: Where does the computation run?)
example : (sideCover 2).isSome := by decide +kernel

-- 5.4. If P on a box guarantees Q at every point in it, a successful check proves Q.
theorem Box.of_certify {P : Box → Prop} [DecidablePred P] {Q : ℝ → Prop}
    (sound : ∀ {A x}, A.Contains x → P A → Q x) (I : Box) {depth : Nat} {x : ℝ}
    (hx : I.Contains x) (ok : (I.certify P depth).isSome) : Q x := by
  obtain ⟨A, _, hA, accepted⟩ := ((I.certify P depth).get ok).covers hx
  exact sound hA accepted

/- ## 6. Automate the reflected proof -/

/- Instructor. Skip the implementation inside the next section. Start live at 6.1 and
inspect the goal immediately after reify_ineq. Build the macro from that proof. -/
section

@[simp] theorem Expr.eval_pow (p : Expr α) (v : α → ℝ) (n : Nat) :
    (p.pow n).eval v = (p.eval v)^n := by
  induction n with
  | zero => simp [Expr.pow]
  | succ n ih =>
    change (p.pow n).eval v * p.eval v = _
    rw [ih, pow_succ]

open Lean Meta Elab Tactic
open Qq

-- Translate the same arithmetic nodes used by Week 11's polynomialJSON.
private partial def readPoly (x e : Lean.Expr) : MetaM Term := do
  let e := e.consumeMData
  if e == x then return ← `((Expr.var () : Poly))
  if e.isAppOfArity ``Neg.neg 3 then return ← `(- $(← readPoly x e.appArg!))
  if e.isAppOfArity ``Inv.inv 3 then return ← `(($(← readPoly x e.appArg!))⁻¹)
  if e.isAppOfArity ``HPow.hPow 6 then
    let some n ← getNatValue? e.appArg! | throwError "expected a natural numeral exponent"
    return ← `(Expr.pow $(← readPoly x e.appFn!.appArg!) $(quote n))
  for op in [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv] do
    if e.isAppOfArity op 6 then
      let a ← readPoly x e.appFn!.appArg!
      let b ← readPoly x e.appArg!
      if op == ``HAdd.hAdd then return ← `($a + $b)
      if op == ``HSub.hSub then return ← `($a - $b)
      if op == ``HDiv.hDiv then return ← `($a / $b)
      return ← `($a * $b)
  let some res ← observing? (Mathlib.Meta.NormNum.deriveRat (α := q(ℝ)) e q(inferInstanceAs (DivisionRing ℝ)))
    | throwError "expected a rational constant or an arithmetic expression in {x}, found {e}"
  let r := res.1
  let c ← `((Expr.const ($(quote r.num.natAbs) / $(quote r.den)) : Poly))
  if r < 0 then return ← `(- $c) else return c

-- Turn a ≤ b into nonnegativity of the reified difference b - a.
elab "reify_ineq " x:ident " as " p:ident : tactic =>
  withMainContext do
    let goal ← getMainTarget
    unless goal.isAppOfArity ``LE.le 4 do throwError "expected a real inequality a ≤ b"
    let v ← getFVarId x
    let a ← readPoly (.fvar v) goal.appFn!.appArg!
    let b ← readPoly (.fvar v) goal.appArg!
    evalTactic (← `(tactic| (
      let $p : Poly := $b - $a
      suffices h : 0 ≤ ($p).eval (fun _ => $x) by
        apply sub_nonneg.mp
        unfold $p at h
        norm_num [Expr.eval, Operation.eval, sub_eq_add_neg, div_eq_mul_inv] at h ⊢
        exact h)))

macro "reify_ineq " x:ident : tactic =>
  `(tactic| (reify_ineq $x as p; dsimp only [p]))

end

-- (Slide 8: Assembling the proof)
abbrev Poly.nonnegOn (p : Poly) (I : Box) : Prop :=
  (p.range (fun _ => I)).checkNonneg = true

-- 6.1. Certify the reified polynomial on [0, 2].
example (x : ℝ) (hl : 0 ≤ x) (hu : x ≤ 2) : 0 ≤ (x - 1) * (x - 1) := by
  reify_ineq x as p
  let I := Box.interval 0 2
  let cert := I.certify p.nonnegOn 1
  have ok : cert.isSome := by decide +kernel
  have hx : I.Contains x := by
    simpa [I] using And.intro hl hu
  refine Box.of_certify (Q := fun y => 0 ≤ p.eval (fun _ => y)) ?_ I hx ok
  intro A y hy accepted
  apply Box.nonneg_of_check _ accepted
  exact p.range_sound (fun _ => hy)

-- The last three lines work for every polynomial.
theorem Poly.nonnegOn_sound (p : Poly) {A : Box} {x : ℝ}
    (hx : A.Contains x) (h : p.nonnegOn A) : 0 ≤ p.eval (fun _ => x) := by
  apply Box.nonneg_of_check _ h
  exact p.range_sound (fun _ => hx)

-- 6.2. Turn the preceding proof into a tactic parameterized by box and depth.
macro "polynomial_ineq " x:ident " on " "[" lo:term "," hi:term "]" " depth " depth:num : tactic =>
  `(tactic| (
    reify_ineq $x as p
    let I := Box.interval $lo $hi
    let cert := I.certify p.nonnegOn $depth
    have ok : cert.isSome := by decide +kernel
    refine Box.of_certify (Poly.nonnegOn_sound p) I ?_ ok
    rw [Box.contains_interval]
    constructor <;> norm_num <;> assumption))

-- 6.3. Predict which depth first closes the goal.
theorem automated (x : ℝ) (hl : 0 ≤ x) (hr : x ≤ 2) : 0 ≤ (x - 1) * (x - 1) := by
  fail_if_success polynomial_ineq x on [0, 2] depth 0
  polynomial_ineq x on [0, 2] depth 1

#print automated
#print axioms automated

example (x : ℝ) (hl : 1/2 ≤ x) (hr : x ≤ 2) : (1/2 : ℝ) ≤ x^2 + 1/2 := by
  polynomial_ineq x on [1/2, 2] depth 0

-- 6.4. How many bisections certify this inequality?
example (x : ℝ) (hl : 0 ≤ x) (hr : x ≤ 1) : x ≤ x^2 + 1/2 := by
  fail_if_success polynomial_ineq x on [0, 1] depth 1
  polynomial_ineq x on [0, 1] depth 2

-- The denominator first gives [0, 2]. Each half gives [1, 2].
example (x : ℝ) (hl : -1 ≤ x) (hr : x ≤ 1) : 0 ≤ 1 / (1 + x*x) := by
  fail_if_success polynomial_ineq x on [-1, 1] depth 0
  polynomial_ineq x on [-1, 1] depth 1

/- ## 7. Optional: proofwidgets -/


/- Instructor. The minimum is 1/2048 at x = 1/3. Trace the branch containing 1/3.
The depth-four box still crosses the axis in its output enclosure. Its two children pass. -/
namespace proofwidgets
open ProofWidgets

-- 7.1. Which branch needs another split near the minimum?
def nearZero : Poly :=
  let t := Expr.var () - (1/3 : ℚ)
  t * t + (1/2048 : ℚ)

#guard ((Box.interval 0 1).certify nearZero.nonnegOn 4).isNone
#eval ((Box.interval 0 1).certify nearZero.nonnegOn 5).map Cover.leaves

private def tag (name : String) (attrs : Array (String × String)) (children : Array Html) : Html :=
  .element name (attrs.map fun (k, v) => (k, Lean.toJson v)) children

-- Keep the axes fixed as the subdivision depth changes.
def plot (p : Poly) (I : Box) (level : Nat) : Html := Id.run do
  let some (xmin, xmax) := I.endpoints? | return .text "The plot needs a finite domain."
  let some cover := I.certify p.nonnegOn level
    | return .text s!"No cover certified nonnegativity within depth {level}."
  let leaves := cover.leaves.map fun A => (A, p.range (fun _ => A))
  let first :: rest := leaves.map Prod.snd | return .text "Empty cover."
  let some result := (rest.foldl Box.hull first).endpoints? | return .text "No finite range."
  let raw := (p.range (fun _ => I)).endpoints?.getD result
  let low := min 0 raw.1 - 1/8
  let high := max 0 raw.2 + 1/8
  let X := fun (x : ℚ) => (32 + 400 * (x-xmin) / (xmax-xmin)).floor
  let Y := fun (y : ℚ) => (12 + 170 * (high-y) / (high-low)).floor
  let boxes := leaves.toArray.filterMap fun (domain, value) => do
    let (left, right) ← domain.endpoints?
    let (bottom, top) ← value.endpoints?
    return tag "rect" #[("x", toString (X left)), ("y", toString (Y top)),
      ("width", toString (max 1 (X right - X left))),
      ("height", toString (max 1 (Y bottom - Y top))),
      ("fill", "#b9d9ef"), ("stroke", "#39779f")] #[
        tag "title" #[] #[.text s!"x ∈ [{left}, {right}], y ∈ [{bottom}, {top}]"]]
  let some points := (List.range 81).mapM (fun (i : Nat) => do
    let x := xmin + (xmax-xmin) * i / 80
    let (bottom, _) ← (p.range (fun _ => Box.point x)).endpoints?
    return s!"{X x},{Y bottom}")
    | return .text "A sample has no finite bound."
  let label := fun (x y : Int) (value : String) =>
    tag "text" #[("x", toString x), ("y", toString y), ("fill", "#666")] #[.text value]
  let drawing := #[tag "title" #[] #[.text "Polynomial curve and certified interval bounds"]] ++
    boxes ++ #[
      tag "line" #[("x1", "32"), ("x2", "432"), ("y1", toString (Y 0)),
        ("y2", toString (Y 0)), ("stroke", "#444")] #[],
      tag "polyline" #[("points", String.intercalate " " points), ("fill", "none"),
        ("stroke", "#7e2269"), ("strokeWidth", "2")] #[],
      label 12 (Y 0 + 4) "0", label 32 200 (toString xmin), label 432 200 (toString xmax)]
  let caption := s!"Depth limit {level} · {leaves.length} leaves · certified range [{result.1}, {result.2}]"
  return tag "figure" #[] #[
    tag "svg" #[("viewBox", "0 0 464 204"), ("width", "464"), ("role", "img")] drawing,
    tag "figcaption" #[] #[.text caption]]

-- Place the cursor on this command. Compare depth limits 4 and 5.
#html plot nearZero (Box.interval 0 1) 5

end proofwidgets
end Week12
