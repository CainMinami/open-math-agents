-- corrects: mo-192035
import Mathlib

/-!
MathOverflow 192035. Split two weights in ratio 1:2 and merge two other
pairs in the same ratio. Equal total mass on the two sides balances the
entropy increments. The inequalities keep both lists sorted, e.g.
(x,y,z,w) = (3,30,4,29). Any larger increasing tail is allowed.
The rule on these inputs extends to all increasing positive lists by
leaving unmatched lists unchanged.
-/
namespace OMA.S_mo_192035_c2

noncomputable def prob {m : ℕ} (a : Fin m → ℕ) (i : Fin m) : ℝ :=
  (a i : ℝ) / (∑ j, (a j : ℝ))

noncomputable def entropy {m : ℕ} (a : Fin m → ℕ) : ℝ :=
  -∑ i, prob a i * Real.logb 2 (prob a i)

def block {n : ℕ} (a b c d e f : ℕ) (t : Fin n → ℕ) : Fin (n+6) → ℕ :=
  Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e (Fin.cons f t)))))

theorem main : ∀ (n x y z w : ℕ) (t : Fin n → ℕ),
    0 < x → x < z → 2*z < 3*x → 10*x ≤ y → x+y = z+w →
    StrictMono t → (∀ i, 3*y < t i) →
    let a := block x (2*x) (3*z) y (2*y) (3*w) t
    let b := block z (2*z) (3*x) w (2*w) (3*y) t
    StrictMono a ∧ (∀ i, 0 < a i) ∧ StrictMono b ∧ (∀ i, 0 < b i) ∧
      (∑ i, a i) = (∑ i, b i) ∧ prob a ≠ prob b ∧ entropy a = entropy b := by sorry

end OMA.S_mo_192035_c2
