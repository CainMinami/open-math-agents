-- corrects: mo-436138
import Mathlib

/-!
MathOverflow 436138, Detecting symmetries in polynomials that lead to nice geometric properties
https://mathoverflow.net/questions/436138

将“纯粹利用对称性来判断”理解为由所有保值双射及其在原空间上的作用给出充要判据。
这也涵盖只观察其中的线性、仿射、等距或坐标置换对称的判据，因为只需限制双射的范围。
允许判据任意复杂，甚至无需可计算。问题不排除对特殊多项式有用的充分条件。
-/

namespace OMA.S_mo_436138_c2

def symmetries {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Set (Equiv.Perm (Fin n → ℝ)) :=
  {g | ∀ x, MvPolynomial.eval (g x) p = MvPolynomial.eval x p}

def nice {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ x, IsLocalMin (fun z => MvPolynomial.eval z p) x →
    ∀ y, MvPolynomial.eval x p ≤ MvPolynomial.eval y p

/-- 在每个多元维数中，仅凭完整的对称作用都无法判定所有局部极小点是否全局最优。 -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    ¬ ∃ criterion : Set (Equiv.Perm (Fin n → ℝ)) → Prop,
      ∀ p : MvPolynomial (Fin n) ℝ, criterion (symmetries p) ↔ nice p := by
  sorry

end OMA.S_mo_436138_c2
