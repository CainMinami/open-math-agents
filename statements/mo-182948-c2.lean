-- corrects: mo-182948
import Mathlib

/-!
MathOverflow 182948. Index the positions from right to left and the labels
from zero. Each balanced word has equal weight. The recurrence builds words
by prepending labels, retaining only the counts, a bounded prefix and a hit bit.
The constant true test with width one gives the normalizing count.
-/
namespace OMA.S_mo_182948_c2

variable {a : ℕ}

def balanced (b : ℕ) (w : List (Fin a)) : Prop :=
  ∀ x : Fin a, w.count x = b

def hit (k : ℕ) (test : List (Fin a) → Bool) (w : List (Fin a)) : Prop :=
  ∃ i : ℕ, i + k ≤ w.length ∧ test ((w.drop i).take k) = true

open scoped Classical in
noncomputable def mass (a b : ℕ) (event : List (Fin a) → Prop) : ℕ :=
  (Finset.univ.filter fun f : Fin (a*b) → Fin a =>
    balanced b (List.ofFn f).reverse ∧ event (List.ofFn f).reverse).card

def countDP (b k : ℕ) (test : List (Fin a) → Bool) :
    ℕ → (Fin a → ℕ) → List (Fin a) → Bool → ℕ
  | 0, c, _, seen => if (∀ x, c x = b) ∧ seen = true then 1 else 0
  | n+1, c, p, seen =>
    ∑ x : Fin a,
      let q := (x :: p).take k
      countDP b k test n (fun y => c y + if x == y then 1 else 0)
        q (seen || (decide (q.length = k) && test q))

def ways (b k : ℕ) (test : List (Fin a) → Bool) : ℕ :=
  countDP b k test (a*b) (fun _ => 0) [] false

def distinct (w : List (Fin a)) : Bool := decide w.Nodup

def covers (w : List (Fin a)) : Bool := decide (∀ x : Fin a, x ∈ w)

theorem main : ∀ a b : ℕ, 0 < a → 0 < b →
    let total := mass a b (fun _ => True)
    let z := ways (a := a) b 1 (fun _ => true)
    0 < total ∧ total = z ∧
    (mass a b (hit a distinct) : ℚ) / total = (ways (a := a) b a distinct : ℚ) / z ∧
    (mass a b (hit (2*a) covers) : ℚ) / total =
      (ways (a := a) b (2*a) covers : ℚ) / z := by sorry

end OMA.S_mo_182948_c2
