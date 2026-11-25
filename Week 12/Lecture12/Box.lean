import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Option.NAry

namespace Week12

structure Bounds (α : Type := ℚ) where
  lo : α
  hi : α
  deriving Repr, DecidableEq

@[simp] def Bounds.Contains (I : Bounds) (x : ℝ) : Prop := I.lo ≤ x ∧ x ≤ I.hi

def Bounds.point (x : α) : Bounds α := ⟨x, x⟩

def Bounds.hull [LinearOrder α] (I J : Bounds α) : Bounds α := ⟨min I.lo J.lo, max I.hi J.hi⟩

def Bounds.endpoints [LinearOrder β] (I : Bounds α) (f : α → Bounds β) : Bounds β :=
  (f I.lo).hull (f I.hi)

-- Enclose the four corner values by taking two successive hulls.
def Bounds.lift₂ [LinearOrder γ] (f : α → β → γ) (I : Bounds α) (J : Bounds β) : Bounds γ :=
  I.endpoints fun x => J.endpoints fun y => .point (f x y)

def Bounds.add : Bounds → Bounds → Bounds := Bounds.lift₂ (· + ·)
def Bounds.mul : Bounds → Bounds → Bounds := Bounds.lift₂ (· * ·)
def Bounds.neg (I : Bounds) : Bounds := I.endpoints fun x => .point (-x)


/-- A finite rational enclosure, or an unknown bound covering every real. -/
def Box := Option Bounds
  deriving DecidableEq

instance : Repr Box where
  reprPrec I _ := match I with
    | none => "Box.unknown"
    | some J => f!"[{J.lo}, {J.hi}]"

def Box.Contains (I : Box) (x : ℝ) : Prop :=
  match I with
  | none => True
  | some J => J.Contains x

@[simp] theorem Box.contains_none (x : ℝ) : Box.Contains none x := trivial
@[simp] theorem Box.contains_some {I : Bounds} {x : ℝ} : Box.Contains (some I) x ↔ I.Contains x := Iff.rfl

def Encloses (f : ℝ → ℝ) (F : Box → Box) : Prop :=
  ∀ {I x}, I.Contains x → (F I).Contains (f x)

def Encloses_2 (f : ℝ → ℝ → ℝ) (F : Box → Box → Box) : Prop :=
  ∀ {I J x y}, I.Contains x → J.Contains y → (F I J).Contains (f x y)

def Box.interval (lo hi : ℚ) : Box := some ⟨lo, hi⟩

@[simp] theorem Box.contains_interval {lo hi : ℚ} {x : ℝ} :
    (Box.interval lo hi).Contains x ↔ (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ) := Iff.rfl

def Box.ofBounds {lo hi : ℚ} {x : ℝ} (hl : (lo : ℝ) ≤ x) (hu : x ≤ (hi : ℝ)) :
    {I : Box // I.Contains x} :=
  ⟨Box.interval lo hi, hl, hu⟩

open Lean Meta Elab Term Qq in
/-- Infer rational endpoints from real inequalities written with numeric literals. -/
elab "Box.ofBounds " hl:term:arg hu:term:arg : term => do
  let endpoint (h : Term) (lower : Bool) : TermElabM Term := do
    let ty ← inferType (← elabTerm h none)
    unless ty.isAppOfArity ``LE.le 4 do throwErrorAt h "expected an inequality"
    let e := if lower then ty.appFn!.appArg! else ty.appArg!
    if e.isAppOfArity ``Rat.cast 3 then return ← exprToSyntax e.appArg!
    let ⟨r, _⟩ ← Mathlib.Meta.NormNum.deriveRat (α := q(ℝ)) e q(inferInstanceAs (DivisionRing ℝ))
    let q ← `(($(quote r.num.natAbs) / $(quote r.den) : ℚ))
    if r < 0 then `(-$q) else pure q
  let lo ← endpoint hl true
  let hi ← endpoint hu false
  let x ← exprToSyntax (← inferType (← elabTerm hl none)).appArg!
  elabTerm (← `(@Week12.Box.ofBounds $lo $hi $x
    (by have h := $hl; norm_num at h ⊢ <;> exact h)
    (by have h := $hu; norm_num at h ⊢ <;> exact h))) none

def Box.unknown : Box := none

def Box.point (q : ℚ) : Box := some (Bounds.point q)
def Box.hull : Box → Box → Box := Option.map₂ Bounds.hull
def Box.add : Box → Box → Box := Option.map₂ Bounds.add
def Box.mul : Box → Box → Box := Option.map₂ Bounds.mul
def Box.neg (I : Box) : Box := Option.map Bounds.neg I

def Bounds.inv? (I : Bounds) : Option Bounds :=
  if 0 < I.lo ∨ I.hi < 0 then some ⟨I.hi⁻¹, I.lo⁻¹⟩ else none

def Box.inv (I : Box) : Box := Option.bind I Bounds.inv?
def Box.sub (I J : Box) : Box := I.add J.neg
def Box.div (I J : Box) : Box := I.mul J.inv

instance : Add Box := ⟨Box.add⟩
instance : Mul Box := ⟨Box.mul⟩
instance : Neg Box := ⟨Box.neg⟩
instance : Inv Box := ⟨Box.inv⟩
instance : Sub Box := ⟨Box.sub⟩
instance : Div Box := ⟨Box.div⟩

@[simp] theorem Bounds.mem_point (q : ℚ) : (Bounds.point q).Contains q := ⟨le_rfl, le_rfl⟩

-- Either input gives a bound in the hull.
theorem Bounds.mem_hull {I J : Bounds} {x : ℝ} (h : I.Contains x ∨ J.Contains x) :
    (I.hull J).Contains x := by
  simp [Contains, hull] at *
  grind

theorem Bounds.mem_add {I J : Bounds} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x + y) := by
  simp [Contains, add, lift₂, endpoints, hull, point] at *
  grind

theorem Bounds.mem_neg {I : Bounds} {x : ℝ} (hx : I.Contains x) : I.neg.Contains (-x) := by
  simp [Contains, neg, endpoints, hull, point] at *
  grind

-- A product lies between the endpoint products when one factor is fixed.
private theorem between_mul {K : Bounds} {a x b t : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hl : K.Contains (a*t)) (hr : K.Contains (b*t)) : K.Contains (x*t) := by
  simp [Bounds.Contains] at *
  rcases le_total 0 t with ht | ht
  · grind [mul_le_mul_of_nonneg_right ha ht, mul_le_mul_of_nonneg_right hb ht]
  · grind [mul_le_mul_of_nonpos_right ha ht, mul_le_mul_of_nonpos_right hb ht]

theorem Bounds.mem_mul {I J : Bounds} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  apply between_mul hx.1 hx.2
  all_goals
    rw [mul_comm _ y]
    apply between_mul hy.1 hy.2
  all_goals simp [Contains, mul, lift₂, endpoints, hull, point]
  all_goals grind [mul_comm]

theorem Bounds.mem_inv {I : Bounds} {x : ℝ} (hx : I.Contains x) :
    Box.Contains I.inv? x⁻¹ := by
  unfold inv?
  split
  · rename_i h
    simp [Bounds.Contains] at hx ⊢
    rcases h with hp | hn
    · have hlo : 0 < (I.lo : ℝ) := by exact_mod_cast hp
      exact ⟨inv_anti₀ (hlo.trans_le hx.1) hx.2, inv_anti₀ hlo hx.1⟩
    · have hhi : (I.hi : ℝ) < 0 := by exact_mod_cast hn
      grind [inv_le_inv_of_neg]
  · simp

@[simp] theorem Box.point.encloses (q : ℚ) : (Box.point q).Contains q := Bounds.mem_point q

theorem Box.hull.encloses {I J : Box} {x : ℝ} (h : I.Contains x ∨ J.Contains x) :
    (I.hull J).Contains x := by
  cases I <;> cases J <;> simp_all [hull, Bounds.mem_hull, -Bounds.Contains]

theorem Box.neg.encloses : Encloses (- ·) (- ·) := by
  intro I x hx
  cases I <;> try exact contains_none _
  exact Bounds.mem_neg hx

theorem Box.inv.encloses : Encloses (·⁻¹) (·⁻¹) := by
  intro I x hx
  cases I <;> try exact contains_none _
  exact Bounds.mem_inv hx

theorem Box.add.encloses : Encloses_2 (· + ·) (· + ·) := by
  intro I J x y hx hy
  cases I <;> cases J <;> try exact contains_none _
  exact Bounds.mem_add hx hy

theorem Box.mul.encloses : Encloses_2 (· * ·) (· * ·) := by
  intro I J x y hx hy
  cases I <;> cases J <;> try exact contains_none _
  exact Bounds.mem_mul hx hy

theorem Box.sub.encloses : Encloses_2 (· - ·) (· - ·) := by
  intro I J x y hx hy
  change (I + -J).Contains (x - y)
  simpa only [sub_eq_add_neg] using Box.add.encloses hx (Box.neg.encloses hy)

theorem Box.div.encloses : Encloses_2 (· / ·) (· / ·) := by
  intro I J x y hx hy
  change (I * J⁻¹).Contains (x / y)
  simpa only [div_eq_mul_inv] using Box.mul.encloses hx (Box.inv.encloses hy)

def Box.endpoints? (I : Box) : Option (ℚ × ℚ) := Option.map (fun J => (J.lo, J.hi)) I

def Box.checkNonneg (I : Box) : Bool := Option.any (fun (J : Bounds) => decide (0 ≤ J.lo)) I

theorem Box.nonneg_of_check {I : Box} {x : ℝ} (hx : I.Contains x)
    (h : I.checkNonneg = true) : 0 ≤ x := by
  cases I <;> simp_all [checkNonneg, Bounds.Contains]
  exact le_trans (by exact_mod_cast h) hx.1

def Box.checkPos (I : Box) : Bool := Option.any (fun (J : Bounds) => decide (0 < J.lo)) I

theorem Box.pos_of_check {I : Box} {x : ℝ} (hx : I.Contains x)
    (h : I.checkPos = true) : 0 < x := by
  cases I <;> simp_all [checkPos, Bounds.Contains]
  exact lt_of_lt_of_le (by exact_mod_cast h) hx.1

section
private def numerator := Box.interval 2 4
#guard numerator / Box.interval (-2) (-1) == Box.interval (-4) (-1)
#guard numerator / Box.interval 2 4 == Box.interval (1/2) 2
#guard numerator / Box.interval 0 1 == Box.unknown
#guard numerator / Box.interval (-1) 1 == Box.unknown
#guard numerator + Box.unknown == Box.unknown
end

end Week12
