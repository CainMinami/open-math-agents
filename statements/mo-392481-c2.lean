-- corrects: mo-392481
import Mathlib

/-!
原题 https://mathoverflow.net/questions/392481

按素数中的相对自然密度解释“几乎所有”。对任意正整数 l，充分大时，
不在 S 中的素数至多占 1/l。多项式、密度一的集合 S 和解的选取 a
均在取极限之前固定。
-/

namespace OMA.S_mo_392481_c2

open Filter Asymptotics

open Classical in
theorem main :
    ∃ n : ℕ, 0 < n ∧ ∃ (f : MvPolynomial (Fin n) ℤ) (S : Set ℕ) (a : ℕ → Fin n → ℤ),
      (∀ l : ℕ, 0 < l → ∃ N₀ : ℕ, ∀ N ≥ N₀,
        l * ((Nat.primesLE N).filter (fun p => p ∉ S)).card ≤ (Nat.primesLE N).card) ∧
      (∀ p ∈ S, Nat.Prime p ∧ MvPolynomial.eval (a p) f ≠ 0 ∧
        (p : ℤ) ∣ MvPolynomial.eval (a p) f) ∧
      (fun p => ((∏ i, max 1 (a p i).natAbs : ℕ) : ℝ)) =o[atTop ⊓ 𝓟 S]
        (fun p : ℕ => (p : ℝ)) := by sorry

end OMA.S_mo_392481_c2
