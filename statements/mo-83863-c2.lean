-- corrects: mo-83863
import Mathlib

/-!
Explicit form of maximal orders of finite representation type, https://mathoverflow.net/questions/83863
Credit: @pankajarm

This is a partial answer: it gives an explicit maximal order over R = k[[u,v]] for the curve u⁴ = v⁴ and proves it
maximal. That it has infinite representation type is not proved here (the question deduces it from Artin's list),
and the curve v³ = u⁵ is not covered.
The order Λ is generated over R by i, j with i² = v − u, j² = (v + u)(v² + u²), ji = −ij, inside the quaternion
algebra Q over the fraction field with the same relations. R is modelled as k[[u]][[v]].
`main`, for k algebraically closed of characteristic 0: (1) the relations hold, and i²j² = v⁴ − u⁴; (2) Λ is free over
R with basis 1, i, j, ij, and the trace form of this basis has determinant −16 (v⁴ − u⁴)², so Λ is unramified off the
curve; (3) Q is a division algebra; (4) Λ is an order (its elements are integral over R), and it is maximal: any
larger subalgebra of Q whose elements are integral over R equals Λ.
-/

namespace OMA.S_mo_83863_c2

open PowerSeries Quaternion

variable (k : Type) [Field k]

/-- `k[[u,v]]`, written as `k[[u]][[v]]`. -/
abbrev R : Type := PowerSeries (PowerSeries k)

noncomputable def u : R k := C X
noncomputable def v : R k := X
noncomputable def a : R k := v k - u k
noncomputable def b : R k := (v k + u k) * (v k ^ 2 + u k ^ 2)

/-- The quaternion algebra over the fraction field with `i² = a`, `j² = b`, `ji = -ij`. -/
abbrev Q : Type :=
  ℍ[FractionRing (R k), algebraMap (R k) (FractionRing (R k)) (a k), algebraMap (R k) (FractionRing (R k)) (b k)]

noncomputable def i : Q k := ⟨0, 1, 0, 0⟩
noncomputable def j : Q k := ⟨0, 0, 1, 0⟩

/-- The order generated over `R` by `i` and `j`. -/
noncomputable def Λ : Subalgebra (R k) (Q k) := Algebra.adjoin (R k) {i k, j k}

/-- The reduced trace of `Q`. -/
noncomputable def trace (x : Q k) : FractionRing (R k) := 2 * x.re

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
    (i k * i k = algebraMap (R k) (Q k) (a k) ∧ j k * j k = algebraMap (R k) (Q k) (b k) ∧
      j k * i k = -(i k * j k) ∧ a k * b k = v k ^ 4 - u k ^ 4) ∧
    (let e : Fin 4 → Q k := ![1, i k, j k, i k * j k];
      (∀ x : Q k, x ∈ Λ k ↔ ∃! r : Fin 4 → R k, x = ∑ n, r n • e n) ∧
      (Matrix.of fun m n => trace k (e m * e n)).det =
        algebraMap (R k) (FractionRing (R k)) (-16 * (v k ^ 4 - u k ^ 4) ^ 2)) ∧
    (∀ x : Q k, x ≠ 0 → IsUnit x) ∧
    (∀ x ∈ Λ k, IsIntegral (R k) x) ∧
    ∀ Γ : Subalgebra (R k) (Q k), Λ k ≤ Γ → (∀ x ∈ Γ, IsIntegral (R k) x) → Γ = Λ k := by sorry

end OMA.S_mo_83863_c2
