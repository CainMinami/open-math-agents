-- corrects: mo-301055
import Mathlib

/-!
MathOverflow 301055 asks for other rings or groups with understood square-root
complexity. Fix a finite group G of odd exponent, possibly noncommutative.
The instances range over all direct powers G^n, encoded by n letters of G.
A unique root represents the entire solution set.

We count transitions of a deterministic finite-state transducer with a
read-only input stream and explicit output. Each transition consumes one
letter and emits at most one. End of input terminates the run. The transition
table is fixed independently of n. The output bound also applies to any
computation that writes at most one letter per step.
-/
namespace OMA.S_mo_301055_c2

structure Machine (G S : Type) where
  start : S
  step : S → G → S × Option G

def run {G S : Type} (M : Machine G S) : S → List G → List G × ℕ
  | _, [] => ([], 0)
  | s, a :: xs =>
    let (t, b) := M.step s a
    let (ys, time) := run M t xs
    (b.toList ++ ys, time + 1)

theorem main : ∀ (G : Type) [Group G] [Fintype G],
    (∃ k : ℕ, ∀ a : G, a ^ (2*k + 1) = 1) →
    (∃ M : Machine G Unit, ∀ (n : ℕ) (x : Fin n → G),
      ∃ y : Fin n → G, run M M.start (List.ofFn x) = (List.ofFn y, n) ∧
        ∀ z : Fin n → G, z ^ 2 = x ↔ z = y) ∧
    (∀ (S : Type) [Fintype S] (M : Machine G S) (xs : List G),
      (run M M.start xs).1.length ≤ (run M M.start xs).2) ∧
    (∀ (n : ℕ) (y : Fin n → G) (time : ℕ),
      (List.ofFn y).length ≤ time → n ≤ time) := by sorry

end OMA.S_mo_301055_c2
