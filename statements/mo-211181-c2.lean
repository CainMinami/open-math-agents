-- corrects: mo-211181
import Mathlib

/-!
MathOverflow 211181, Darío G. We address the stability question and the
request for examples of failure. The base has two equivalence relations
on a grid, equality of rows and equality of columns. Two new unary
predicates on this same model give opposite outcomes.

Formulas use de Bruijn indices. Stability of the complete theory of a
structure means each partitioned formula has a finite bound on ladder
lengths (the order property criterion, by compactness).
-/
namespace OMA.S_mo_211181_c2
inductive F (R : Nat → Type) : Nat → Type where
 | eq {n} : Fin n → Fin n → F R n
 | rel {n k} : R k → (Fin k → Fin n) → F R n
 | neg {n} : F R n → F R n
 | conj {n} : F R n → F R n → F R n
 | ex {n} : F R (n+1) → F R n

def Sat {R : Nat → Type} {M : Type} (I : ∀ k, R k → (Fin k → M) → Prop) : ∀ {n}, F R n → (Fin n → M) → Prop
 | _, .eq i j, v => v i = v j
 | _, .rel r f, v => I _ r (v ∘ f)
 | _, .neg p, v => ¬ Sat I p v
 | _, .conj p q, v => Sat I p v ∧ Sat I q v
 | _, .ex p, v => ∃ x, Sat I p (Fin.cons x v)

def Stable {R : Nat → Type} {M : Type} (I : ∀ k, R k → (Fin k → M) → Prop) :=
 ∀ a b (p : F R (a+b)), ∃ k : Nat, ¬ ∃ (x : Fin k → Fin a → M) (y : Fin k → Fin b → M), ∀ i j, Sat I p (Fin.append (x i) (y j)) ↔ i < j

inductive Plus (R : Nat → Type) : Nat → Type where
 | old {k} : R k → Plus R k
 | pred : Plus R 1

def expand {R : Nat → Type} {M : Type} (I : ∀ k, R k → (Fin k → M) → Prop) (P : M → Prop) : ∀ k, Plus R k → (Fin k → M) → Prop
 | _, .old r, v => I _ r v
 | _, .pred, v => P (v 0)

abbrev Point := ℕ × ℕ

inductive Grid : ℕ → Type where
 | row : Grid 2
 | col : Grid 2

def grid : ∀ k, Grid k → (Fin k → Point) → Prop
 | _, .row, v => (v 0).1 = (v 1).1
 | _, .col, v => (v 0).2 = (v 1).2

def diagonal (x : Point) := x.1 = x.2
def below (x : Point) := x.1 < x.2

def Definable (P : Point → Prop) :=
  ∃ d : F Grid 1, ∀ x, P x ↔ Sat grid d (fun _ => x)

theorem main : Stable grid ∧
    (¬ Definable diagonal ∧ Stable (expand grid diagonal)) ∧
    (¬ Definable below ∧ ¬ Stable (expand grid below)) := by sorry

end OMA.S_mo_211181_c2
