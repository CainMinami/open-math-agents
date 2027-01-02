-- corrects: mo-491457
import Mathlib

/-!
Selecting Frobenius elements for CM elliptic curves via congruence conditions,
https://mathoverflow.net/questions/491457
Credit: @pankajarm
This is a partial answer about the question's worked example y² = x³ - x (CM by ℤ[i], ordinary
primes p ≡ 1 mod 4). The question says N(π) = p and π ≡ 1 (mod 2(1+i)) select π_p uniquely; this
is false. For every such p the elements of ℤ[i] with these two properties are exactly two, π and
its conjugate π̄ (distinct), and N(π - 1) = N(π̄ - 1), so the count N(π_p - 1) is still determined.
ℤ[i] is Mathlib's `GaussianInt`, i is `Zsqrtd.sqrtd`, N is `Zsqrtd.norm`, conjugation is `star`.
Other CM curves (the question's general ask) are not covered.
-/

namespace OMA.S_mo_491457_c2

/-- Elements `π` of `ℤ[i]` with `N(π) = p` and `π ≡ 1 (mod 2(1+i))`. -/
def selected (p : ℕ) : Set GaussianInt :=
  {π | π.norm = p ∧ (2 * (1 + Zsqrtd.sqrtd) : GaussianInt) ∣ π - 1}

theorem main : ∀ p : ℕ, p.Prime → p % 4 = 1 →
    ∃ π : GaussianInt, π ≠ star π ∧ selected p = {π, star π} ∧
      (star π - 1).norm = (π - 1).norm := by sorry

end OMA.S_mo_491457_c2
