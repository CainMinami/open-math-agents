-- corrects: mo-204519
import Mathlib

/-!
MathOverflow 204519, Largest Fourier coefficient of sparse boolean function.
https://mathoverflow.net/questions/204519

We use the unnormalised transform of the indicator itself. The zero function
precludes any positive lower bound depending only on an upper bound t on
the support size. We therefore retain its actual size s in the estimate.
For s = t the first bound gives F(n,t) = (2^k min(t,n-k) - t)/(2^k - 1).
The second bound makes the linear regime explicit. For any fixed c, choose
k positive with 2^k ≥ 4c. If n ≥ 2k and s ≤ t ≤ cn, a nonzero frequency
has coefficient at least min(s,n/4), even when s exceeds n.
-/

namespace OMA.S_mo_204519_c2

abbrev Cube (n : ℕ) := Fin n → ZMod 2

def support {n : ℕ} (f : Cube n → Bool) : Finset (Cube n) :=
  Finset.univ.filter fun x => f x = true

def dot {n : ℕ} (x γ : Cube n) : ZMod 2 := ∑ i, x i * γ i

def sign (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

def walsh {n : ℕ} (f : Cube n → Bool) (γ : Cube n) : ℤ :=
  ∑ x ∈ support f, sign (dot x γ)

theorem main :
    ∀ (n t k : ℕ) (f : Cube n → Bool),
      let s := (support f).card
      s ≤ t → 0 < k → k ≤ n →
      ∃ γ : Cube n, γ ≠ 0 ∧
        ((2 : ℤ)^k - 1) * walsh f γ ≥
          (2 : ℤ)^k * (min s (n - k) : ℕ) - s ∧
        (2 * k ≤ n → 4 * t ≤ 2^k * n →
          min (4 * (s : ℤ)) (n : ℤ) ≤ 4 * walsh f γ) := by sorry

end OMA.S_mo_204519_c2
