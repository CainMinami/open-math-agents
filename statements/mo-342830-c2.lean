-- corrects: mo-342830
import Mathlib

/-!
MathOverflow 342830，Greg Egan 的第二问。对所有剩余的负奇数给出修正级数。
取 q = -exp(-π) 时，Lambert 项恰为原题相应幂次的求和项取负。
再减去 q = exp(-2π) 的 Lambert 项乘以 a = (-4)^(n+1)，
所得和为 (a-1) ζ(-4n-3)/2，其中 |a| ≥ 4。
-/

namespace OMA.S_mo_342830_c2

noncomputable def lambert (p : ℕ) (q : ℂ) (k : ℕ+) : ℂ :=
  (k : ℕ) ^ p * q ^ (k : ℕ) / (1 - q ^ (k : ℕ))

theorem main : ∀ n : ℕ,
    let a := (-4 : ℂ) ^ (n + 1)
    HasSum (fun k : ℕ+ =>
      lambert (4*n+3) (-Complex.exp (-Real.pi)) k -
      a * lambert (4*n+3) (Complex.exp (-2 * Real.pi)) k)
      ((a - 1) * riemannZeta (-((4*n+3 : ℕ) : ℂ)) / 2) := by sorry

end OMA.S_mo_342830_c2
