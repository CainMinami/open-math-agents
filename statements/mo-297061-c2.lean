-- corrects: mo-297061
import Mathlib

/-!
Source https://mathoverflow.net/questions/297061

Uniform unit-step binary register machine. Four registers, no unbounded
constants or multiplication. Increment and left shift grow a word by at
most one bit, so even a linear scan per instruction costs only polynomial
overhead. A call runs a subprogram on the first input in a fresh frame
and copies its result to register 2. Tests cost one step each.
-/
namespace OMA.S_mo_297061_c2

abbrev Reg := Fin 4
abbrev Store := Reg → ℕ

def start (x y : ℕ) : Store := ![x, y, 0, 0]

inductive Op where
  | zero
  | copy (i : Reg)
  | inc (i : Reg)
  | pred (i : Reg)
  | twice (i : Reg)
  | half (i : Reg)
  | eq (i j : Reg)
  | minimum (i j : Reg)

def Op.eval (s : Store) : Op → ℕ
  | .zero => 0
  | .copy i => s i
  | .inc i => s i + 1
  | .pred i => s i - 1
  | .twice i => s i * 2
  | .half i => s i / 2
  | .eq i j => if s i = s j then 1 else 0
  | .minimum i j => min (s i) (s j)

inductive Prog where
  | set (i : Reg) (op : Op)
  | seq (p q : Prog)
  | loop (i j : Reg) (body : Prog)
  | call (p : Prog)

inductive Run : Prog → Store → Store → ℕ → Prop where
  | set (s i op) : Run (.set i op) s (Function.update s i (Op.eval s op)) 1
  | seq {p q s u v m n} : Run p s u m → Run q u v n → Run (.seq p q) s v (m+n)
  | stop {s : Store} {i j b} : s j ≤ s i → Run (.loop i j b) s s 1
  | step {s : Store} {i j b u v m n} : s i < s j → Run b s u m →
      Run (.loop i j b) u v n → Run (.loop i j b) s v (1+m+n)
  | call {s : Store} {p u n} : Run p (start (s 0) 0) u n →
      Run (.call p) s (Function.update s 2 (u 2)) (n+1)

def Computes (f t : ℕ → ℕ) : Prop :=
  ∃ p, ∀ x, ∃ s n, Run p (start x 0) s n ∧ s 2 = f x ∧ n ≤ t x.size

def DecidesGraph (f t : ℕ → ℕ) : Prop :=
  ∃ p, ∀ x y, ∃ s n, Run p (start x y) s n ∧
    s 2 = (if f x = y then 1 else 0) ∧ n ≤ t (x.size + y.size)

/-- A time bound transfers to graph membership. The converse fails
even for linear graph time versus arbitrary polynomial function time.
Binary zero has length zero (using one bit changes bounds by constants). -/
theorem main :
    (∀ f t, Monotone t → Computes f t → DecidesGraph f (fun n => t n + 2)) ∧
    DecidesGraph (fun x => 2 ^ x) (fun n => 4 * n + 6) ∧
    (∀ c k : ℕ, ¬ Computes (fun x => 2 ^ x) (fun n => c * (n+1)^k)) := by sorry

end OMA.S_mo_297061_c2
