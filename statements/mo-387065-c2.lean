-- corrects: mo-387065
import Mathlib

namespace OMA.S_mo_387065_c2

/-!
https://mathoverflow.net/questions/387065
Two counterexamples to universal dominance suffice, so we work on the fixed
simple cubic graph K₃,₃. Each edge has a unique left-to-right representation.
Natural lengths are special cases of real lengths. As in the claw picture,
we inspect the complete weighted graph on an endpoint and its three original
neighbors. We specify the missing lengths explicitly. Within each part the
entry at i is the length between the other two vertices. These auxiliary
edges never participate in a cover. Either endpoint can certify a diagonal.
-/

abbrev I := Fin 3
abbrev Edge := I × I

structure Lengths where
  cross : I → I → ℕ
  left : I → ℕ
  right : I → ℕ

def wt (w : Lengths) (e : Edge) := w.cross e.1 e.2

/-- A perfect matching in the claw completion pairs the center to one
neighbor and pairs the remaining two neighbors together. -/
def diagonal (w : Lengths) (e : Edge) : Bool :=
  decide ((∀ j : I, w.cross e.1 j + w.right j ≤ wt w e + w.right e.2) ∨
          (∀ i : I, w.cross i e.2 + w.left i ≤ wt w e + w.left e.1))

/-- In each row a spanning 2-factor omits exactly one column. Each column
also has degree two precisely when the three omissions are distinct. -/
def cover (a b c : I) : Bool := decide (a ≠ b ∧ a ≠ c ∧ b ≠ c)

def omitted (a b c : I) : List Edge := [(0,a), (1,b), (2,c)]

def cost (w : Lengths) (a b c : I) : ℕ :=
  ∑ e : Edge, if e ∈ omitted a b c then 0 else wt w e

/-- Exactly the remaining edges whose deletion preserves some cover. -/
def oracle (d : List Edge) (e : Edge) : Bool :=
  decide (e ∉ d ∧ ∃ a b c : I, cover a b c = true ∧
    (e :: d).all (fun f => decide (f ∈ omitted a b c)) = true)

def eligible (w : Lengths) (localRule : Bool) (d : List Edge) (e : Edge) : Bool :=
  oracle d e && (!localRule || diagonal w e)

/-- Require a unique longest eligible edge to make tie breaking irrelevant. -/
def step (w : Lengths) (localRule : Bool) (d : List Edge) (e : Edge) : Bool :=
  eligible w localRule d e && decide (∀ i j : I,
    eligible w localRule d (i,j) = true → (i,j) ≠ e → wt w (i,j) < wt w e)

def run (w : Lengths) (localRule : Bool) (x y z : Edge) : Bool :=
  step w localRule [] x && step w localRule [x] y && step w localRule [y,x] z

/-- The winning run leaves a minimum cover. Even optimal continuation
after the other rule's first move gives a strictly heavier cover. -/
def beats (w : Lengths) (localRule : Bool) (x y z u v t : Edge) (a b c : I) : Bool :=
  run w localRule x y z && run w (!localRule) u v t &&
  cover a b c && [x,y,z].all (fun e => decide (e ∈ omitted a b c)) &&
  decide (∀ i j k : I, cover i j k = true →
    cost w a b c ≤ cost w i j k ∧
    (u ∈ omitted i j k → cost w a b c < cost w i j k))

/-- Neither longest-first nor longest-diagonal-first dominates the other,
even on K₃,₃ with both strategies defined all the way to a cycle cover. -/
theorem main :
    ∀ localRule : Bool, ∃ (w : Lengths) (x y z u v t : Edge) (a b c : I),
      beats w localRule x y z u v t a b c = true := by sorry

end OMA.S_mo_387065_c2
