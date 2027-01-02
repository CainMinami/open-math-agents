import OMAStatements.S_oeis_a127632

-- Problem: A127632: Expansion of c(x*c(x)), where c(x) is the g.f. for A000108.
-- Upstream: formal-conjectures statements/oeis-a127632.lean:0 (declaration OMA.S_oeis_a127632.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Split 4XG as 1 + T - V - TV. The combinations V+TV and V-2TV
each satisfy a first-order equation involving only V and TV. Three
successive coefficient equations then eliminate the radicals. -/

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a127632.main := fun
  | T, U, V, G, t, _, u, v, _, g, _, m+3, _ => by
    have a k := congrArg (coeff (k+1)) (show 4*X*G = 1+T-V-T*V by
      linear_combination (1+T)*(g-G*u) + G*t)
    have w : V^2 = 2*T-1 := by linear_combination v - 2*u
    clear g v u
    have d := congrArg (d⁄dX ℚ) (show T*T = 1-4 • X by grind)
    have e := congrArg (d⁄dX ℚ) (show V*V = 2 • T-1 by grind)
    simp [Derivation.leibniz, -nsmul_eq_mul] at d e
    have r k := congrArg (coeff (k+1)) (show
        2 • d⁄dX ℚ T + 4 • T = 8 • (X*d⁄dX ℚ T) by grind)
    have b k := congrArg (coeff (k+1)) (show
        (6-32*X)*(d⁄dX ℚ V + d⁄dX ℚ (T*V)) + 12*(V + 2*(T*V)) = 0 by
      rw [Derivation.leibniz]; simp only [smul_eq_mul]; grind)
    have c k := congrArg (coeff (k+1)) (show
        (2-8*X)*(d⁄dX ℚ V - 2*d⁄dX ℚ (T*V)) = 12*(T*V) by
      rw [Derivation.leibniz]; simp only [smul_eq_mul]; grind)
    generalize T*V = W at a b c
    simp [add_mul, sub_mul, mul_assoc, coeff_one, coeff_derivative,
      -nsmul_eq_mul, ← map_ofNat (C (R := ℚ))] at a r b c ⊢
    let n : ℚ := m+3
    linear_combination (norm := (simp [n]; ring))
      (3*n*(n-1)*(n+1)*(4*n-9)*a (m+3) - 8*n*(n-1)*(20*n^2-67*n+48)*a (m+2)
       + 8*(n-1)*(4*n-5)*(22*n^2-94*n+99)*a (m+1)
       - 8*(2*n-5)*(4*n-11)*(4*n-9)*(4*n-5)*a m
       + (3*n*(n-1)*(4*n-9)*r (m+2) - 2*(n-1)*(4*n-5)*(14*n-33)*r (m+1)
          + 4*(4*n-11)*(4*n-9)*(4*n-5)*r m
          - n*(n-1)*(4*n-9)*b (m+2) + 8*(n-1)*(4*n^2-15*n+13)*b (m+1)
          - 4*(2*n-5)^2*(4*n-5)*b m - 2*(n-1)*(4*n-9)*c (m+1)
          + 4*(2*n-5)*(4*n-5)*c m)/2)/4
