-- corrects: mo-324640
import Mathlib

/-!
# Binary Hessians by polarization
Source https://mathoverflow.net/questions/324640
See A. Abdesselam's answer https://mathoverflow.net/a/324650 for the proposed
evectant interpretation and its reference to J. Chipalkatti, §5. Here we give
a direct alternative explanation, valid for every degree d = n+2.

The recursion contracts one slot of a symmetric tensor with (x,y). Thus
form d a has coefficients choose(d,i) aᵢ on x^(d-i) y^i (Pascal recursion).
These coordinates are unrestricted in characteristic zero. Only a₀ through
a_d are read. The catalecticant of split (2,n) has rows (aᵢ,aᵢ₊₁,aᵢ₊₂),
0 ≤ i ≤ n. The two Hessian columns are contractions of its first and last
two columns respectively. By bilinearity, contracting their determinants
gives a linear combination of minors. For j < i the displayed bracket
aᵢ aⱼ₊₂ - aᵢ₊₁ aⱼ₊₁ need not itself be a minor of this matrix.
We therefore use the split (1,n+1) for the general formula, with columns
(aᵢ,aᵢ₊₁) and (aⱼ₊₁,aⱼ₊₂). For quartics the second clause explicitly
converts this contraction to the original split (2,2), in increasing pairs
01,02,12 (reverse order of deleted indices). Dividing the determinant by
3 gives the posted factor 48. The post's 1/6 would give 24.
-/

namespace OMA.S_mo_324640_c2
open MvPolynomial
noncomputable section
variable {K : Type} [Field K]
abbrev P (K : Type) [Field K] := MvPolynomial (Fin 2) K

def shift {α : Type} (a : ℕ → α) (i : ℕ) := a (i+1)

def contract : ℕ → (ℕ → P K) → P K
  | 0, b => b 0
  | n+1, b => X 0 * contract n b + X 1 * contract n (shift b)

def form (n : ℕ) (a : ℕ → K) : P K := contract n (fun i => C (a i))

def hess (f : P K) : P K :=
  pderiv 0 (pderiv 0 f) * pderiv 1 (pderiv 1 f) - pderiv 0 (pderiv 1 f) ^ 2

def bracket (a : ℕ → K) (i j : ℕ) : K :=
  a i * a (j+1) - a (i+1) * a j

def minors (n : ℕ) (a : ℕ → K) : P K :=
  contract n fun i => contract n fun j => C (bracket a i (j+1))

def g (a : ℕ → K) : P K :=
  let pairs : Fin 3 → ℕ × ℕ := ![(0,1),(0,2),(1,2)]
  ∑ i : Fin 3, ∑ j : Fin 3,
    C (a ((pairs i).1 + (pairs j).1) * a ((pairs i).2 + (pairs j).2) -
       a ((pairs i).1 + (pairs j).2) * a ((pairs i).2 + (pairs j).1)) *
      X 0 ^ (4 - i.val - j.val) * X 1 ^ (i.val + j.val)

theorem main : ∀ (K : Type) [Field K] [CharZero K] (a : ℕ → K),
    (∀ n : ℕ, hess (form (n+2) a) =
      (((n : P K)+2) * (n+1)) ^ 2 * minors n a) ∧
    minors 2 a = g a := by sorry

end
end OMA.S_mo_324640_c2
