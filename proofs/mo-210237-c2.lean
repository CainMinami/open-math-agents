import OMAStatements.S_mo_210237_c2

namespace OMA.S_mo_210237_c2
open Ty Tm
variable {G A : Ty}

/- A model with two successor chains. Only the first root is zero.
The computation rules leave the second root unconstrained. -/
def Val : Ty → Type
  | nat => ℕ × Bool
  | prod a b => Val a × Val b
  | arr a b => Val a → Val b

def point : (a : Ty) → Val a
  | nat => (0, false)
  | prod a b => (point a, point b)
  | arr _ b => fun _ => point b

def iterVal {X : Type} (x : X) (f : X → X) : ℕ → X
  | 0 => x
  | k + 1 => f (iterVal x f k)

def recVal {X : Type} (x : X) (f : (ℕ × Bool) → X → X) (b : Bool) : ℕ → X
  | 0 => if b then f (0, b) x else x
  | k + 1 => f (k, b) (recVal x f b k)

def eval : {g a : Ty} → Tm g a → Val g → Val a
  | _, _, .var, r => r
  | _, _, .sub x u, r => eval x (eval u r)
  | _, _, .fst, r => r.1
  | _, _, .snd, r => r.2
  | _, _, .pair x y, r => (eval x r, eval y r)
  | _, _, .lam x, r => fun v => eval x (r, v)
  | _, _, .app f x, r => eval f r (eval x r)
  | _, _, .zero, _ => (0, false)
  | _, _, .succ n, r => ((eval n r).1 + 1, (eval n r).2)
  | _, _, .cata n x f, r => iterVal (eval x r) (eval f r) (eval n r).1
  | _, _, .para n x f, r => recVal (eval x r) (eval f r) (eval n r).2 (eval n r).1

theorem sound {x y : Tm G A} (h : Conv x y) : eval x = eval y := by
  induction h with
  | sym _ ih => exact ih.symm
  | trans _ _ ih ij => exact ih.trans ij
  | subCong _ _ i j | pairCong _ _ i j | appCong _ _ i j =>
    funext r
    simp only [eval, i, j] <;> rfl
  | lamCong _ i | succCong _ i =>
    funext r
    simp only [eval, i] <;> rfl
  | cataCong _ _ _ i j k | paraCong _ _ _ i j k =>
    funext r
    simp only [eval, i, j, k]
  | _ => rfl

theorem evalNum (k : ℕ) (r : Val G) : eval (numeral (G := G) k) r = (k, false) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [numeral, eval, ih] <;> rfl

theorem derivedSucc (x : Tm G A) (f : Tm G (arr A A)) (n : Tm G nat) :
    Conv (derived (succ n) x f) (app f (derived n x f)) := by
  apply (Conv.paraSucc n x (lam (sub f fst))).trans
  refine .appCong ?_ (.refl _)
  exact (Conv.beta (sub f fst) n).trans ((Conv.assoc f fst (pair var n)).trans
    ((Conv.subCong (.refl f) (.betaFst var n)).trans (.rightId f)))

end OMA.S_mo_210237_c2

open OMA.S_mo_210237_c2
open OMA.S_mo_210237_c2.Ty OMA.S_mo_210237_c2.Tm

theorem OMA.solution : type_of% @OMA.S_mo_210237_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G m n h
    have e := congrFun (sound h) (point G)
    rw [evalNum, evalNum] at e
    exact congrArg Prod.fst e
  · intro G A x f
    have z : Conv (derived zero x f) x := .paraZero _ _
    refine ⟨z, derivedSucc x f, ?_⟩
    intro k
    induction k with
    | zero => exact (Conv.cataZero x f).trans z.sym
    | succ k ih =>
      exact (Conv.cataSucc (numeral k) x f).trans
        ((Conv.appCong (.refl f) ih).trans (derivedSucc x f (numeral k)).sym)
  · intro h
    have e := congrFun (sound h) (0, true)
    change ((0, false) : ℕ × Bool) = (1, false) at e
    exact Nat.zero_ne_one (congrArg Prod.fst e)
