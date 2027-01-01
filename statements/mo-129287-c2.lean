-- corrects: mo-129287
import Mathlib

/-!
MathOverflow 129287 的相对转移（relative transfer）解答。
以第 0 个变量为特选变量。两个置换属于其稳定子 S_n 的同一左陪集
当且仅当它们将 0 映到同一位置。因此 τ 恰好遍历所有按像编号的代表系。
第一式把原构造识别为相对转移，第二式给出全群 trace 的精确倍数。
https://mathoverflow.net/questions/129287
-/

namespace OMA.S_mo_129287_c2
open MvPolynomial

theorem main : ∀ (R : Type) [CommRing R] (n : ℕ) (p : MvPolynomial (Fin n) R)
    (u : Polynomial R), p.IsSymmetric →
    let h := Polynomial.aeval (X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) u *
      rename Fin.succ p
    let q := ∑ i : Fin (n + 1), Polynomial.aeval (X i : MvPolynomial (Fin (n + 1)) R) u *
      rename i.succAbove p
    (∀ τ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)), (∀ i, τ i 0 = i) →
      (∑ i, rename (τ i) h) = q) ∧
    (∑ σ : Equiv.Perm (Fin (n + 1)), rename σ h) = n.factorial • q := by sorry

end OMA.S_mo_129287_c2
