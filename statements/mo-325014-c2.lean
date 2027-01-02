-- corrects: mo-325014
import Mathlib.Init

/-!
Lifting a smooth point on a conic, https://mathoverflow.net/questions/325014
Credit: @pankajarm
Partial answer following Ariyan Javanpeykar's lifting comment. Fix one
coordinate in an affine conic chart, leaving an integral quadratic Q.
Given a root modulo p and an inverse d of its derivative there, iteration
of x ↦ x − dQ(x) gives compatible roots modulo all powers of p. This treats
the lifting step only, without global or scheme classification results.
-/

namespace OMA.S_mo_325014_c2

def Q (a b c x : Int) : Int := a*x^2 + b*x + c
def derivQ (a b x : Int) : Int := 2*a*x + b

def liftRoot (a b c d x : Int) : Nat → Int
  | 0 => x
  | n+1 => let t := liftRoot a b c d x n
           t - d * Q a b c t

theorem main : ∀ (p a b c d x : Int), 1 < p →
    p ∣ Q a b c x → p ∣ d * derivQ a b x - 1 →
    let u := liftRoot a b c d x
    u 0 = x ∧ ∀ n : Nat,
      p^(n+1) ∣ Q a b c (u n) ∧
      p^(n+1) ∣ u (n+1) - u n ∧
      p ∣ d * derivQ a b (u n) - 1 := by sorry

end OMA.S_mo_325014_c2
