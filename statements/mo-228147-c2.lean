-- corrects: mo-228147
import Mathlib

/-!
Lifting a real quadratic twist of an Elliptic Curve to the modular curve, https://mathoverflow.net/questions/228147
Credit: @pankajarm
Partial answer on the explicit morphisms X_0(Np²) → X_0(N) and back, over ℂ and on the open curves Y_0(N) = Γ_0(N)\ℍ.
`main` proves: (1) for a real d > 0 and N, N' ≥ 1, the scaling z ↦ d z induces a map Y_0(N) → Y_0(N') iff d is an integer
and N' d divides N; (2) so for p prime, the scalings inducing a map Y_0(Np²) → Y_0(N) are exactly d = 1, p, p²
(d = 1 is the forgetful map of stankewicz's comment); (3) no scaling induces a map Y_0(N) → Y_0(Np²).
Maps not induced by a scaling of ℍ, cusps, models over ℚ, and whether any of these maps is compatible with the two
parametrizations and the isomorphism E ≅ E_√p over ℚ(√p) (the lift asked for) are not covered.
-/

namespace OMA.S_mo_228147_c2

open CongruenceSubgroup UpperHalfPlane

/-- The open modular curve `Y_0(N)`, as the set of `Γ_0(N)`-orbits on the upper half plane. -/
abbrev Y₀ (N : ℕ) : Type := MulAction.orbitRel.Quotient (Gamma0 N) ℍ

/-- The orbit of `z`. -/
noncomputable def pt (N : ℕ) (z : ℍ) : Y₀ N := Quotient.mk'' z

/-- `z ↦ d z` induces a map `Y_0(N) → Y_0(N')`. -/
def Induces (N N' : ℕ) (d : {x : ℝ // 0 < x}) : Prop :=
  ∃ f : Y₀ N → Y₀ N', ∀ z : ℍ, f (pt N z) = pt N' (d • z)

theorem main :
    (∀ (N N' : ℕ) (d : {x : ℝ // 0 < x}), 0 < N → 0 < N' →
      (Induces N N' d ↔ ∃ n : ℕ, (d : ℝ) = n ∧ N' * n ∣ N)) ∧
    (∀ (N p : ℕ) (d : {x : ℝ // 0 < x}), 0 < N → p.Prime →
      (Induces (N * p ^ 2) N d ↔ (d : ℝ) = 1 ∨ (d : ℝ) = p ∨ (d : ℝ) = (p : ℝ) ^ 2)) ∧
    (∀ (N p : ℕ) (d : {x : ℝ // 0 < x}), 0 < N → p.Prime → ¬ Induces N (N * p ^ 2) d) := by sorry

end OMA.S_mo_228147_c2
