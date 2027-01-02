-- corrects: mo-455736
import Mathlib

/-!
Will Coppersmith's method work for this bivariate modular polynomial shape?,
https://mathoverflow.net/questions/455736
Credit: @pankajarm
Background result: the Howgrave-Graham criterion, the provable half of Coppersmith's method, in two variables,
and its consequence for the shape `f(x,y) = x²y - g(x) ≡ 0 mod q` with `deg g = 4` asked about.
(1) If `h = ∑ c_{ij} x^i y^j`, `|x₀| ≤ X`, `|y₀| ≤ Y` and `∑ |c_{ij}| X^i Y^j < q`, then `q ∣ h(x₀,y₀)` forces
`h(x₀,y₀) = 0` over `ℤ`. (2) Hence if `X² Y + ∑_{i≤4} |aᵢ| X^i < q`, every root of `f` modulo `q` in that box
satisfies `x₀² y₀ = g(x₀)` exactly. So the relevant size condition is on `X²Y`, not on `|XY| < q^t`.
Not covered: whether lattice reduction produces algebraically independent polynomials, i.e. the question itself.
The parent only proved an arithmetic remark about `p` in `q = (2p-1)(2p+1)`.
-/

namespace OMA.S_mo_455736_c2

theorem main :
    (∀ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℤ) (X Y q : ℕ) (x₀ y₀ : ℤ),
      |x₀| ≤ (X : ℤ) → |y₀| ≤ (Y : ℤ) →
      (∑ m ∈ s, |c m| * (X : ℤ) ^ m.1 * (Y : ℤ) ^ m.2) < q →
      (q : ℤ) ∣ ∑ m ∈ s, c m * x₀ ^ m.1 * y₀ ^ m.2 →
      ∑ m ∈ s, c m * x₀ ^ m.1 * y₀ ^ m.2 = 0) ∧
    (∀ (a : ℕ → ℤ) (X Y q : ℕ) (x₀ y₀ : ℤ), |x₀| ≤ (X : ℤ) → |y₀| ≤ (Y : ℤ) →
      (X : ℤ) ^ 2 * Y + ∑ i ∈ Finset.range 5, |a i| * (X : ℤ) ^ i < q →
      (q : ℤ) ∣ x₀ ^ 2 * y₀ - ∑ i ∈ Finset.range 5, a i * x₀ ^ i →
      x₀ ^ 2 * y₀ = ∑ i ∈ Finset.range 5, a i * x₀ ^ i) := by sorry

end OMA.S_mo_455736_c2
