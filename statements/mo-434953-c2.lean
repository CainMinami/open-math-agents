-- corrects: mo-434953
import Mathlib

/-!
How to see δ₂(χ̂(V)) = χ(V) in differential cohomology?, https://mathoverflow.net/questions/434953
Credit: @pankajarm
Chain-level proof that the Cheeger-Simons character χ̂(z) = Q(y) + P(w) mod ℤ, for z = π_*(y) + ∂w, is a well-defined
homomorphism on cycles, that a real cochain T with T = χ̂ mod ℤ on cycles exists, and that for EVERY such T there is a unique
integral c with δT = P - c, and c - e is an integral coboundary, where e is the integral Euler cocycle; so δ₂(χ̂) = [e].
This is a partial answer: M, SV and the forms enter only through singular chains and the following standard facts, taken as
the fields of `SphereBundle` and not proved here: π_* is onto in degree 2n; every cycle z is π_*(y) + ∂w (as the question
states); a cycle y with π_*(y) = 0 is a multiple of the fibre up to ∂κ with π_*κ = 0 (M connected); dQ = π^*P; the
Euler cocycle e pulls back to the coboundary of a cochain u with value 1 on the fibre. Unlike the earlier version, no chain
section of SV → M and no retraction onto cycles is assumed; the retraction is derived from freeness of
C_{2n-1}(M) and of its boundary group in C_{2n-2}(M).
-/

namespace OMA.S_mo_434953_c2

/-- Chains of π : SV → M in degrees 2n, 2n-1, 2n-2 (written 2, 1, 0), with the forms Q, P as real cochains. -/
structure SphereBundle (M₂ M₁ M₀ S₂ S₁ S₀ : Type) [AddCommGroup M₂] [AddCommGroup M₁] [AddCommGroup M₀]
    [AddCommGroup S₂] [AddCommGroup S₁] [AddCommGroup S₀] where
  dM : M₂ →ₗ[ℤ] M₁
  dM' : M₁ →ₗ[ℤ] M₀
  dS : S₂ →ₗ[ℤ] S₁
  dS' : S₁ →ₗ[ℤ] S₀
  dM_sq : ∀ w, dM' (dM w) = 0
  dS_sq : ∀ τ, dS' (dS τ) = 0
  free : Module.Free ℤ M₁
  free' : Module.Free ℤ (LinearMap.range dM')
  π₂ : S₂ →ₗ[ℤ] M₂
  π₁ : S₁ →ₗ[ℤ] M₁
  comm : ∀ τ, π₁ (dS τ) = dM (π₂ τ)
  onto : Function.Surjective π₂
  decomp : ∀ z, dM' z = 0 → ∃ y w, dS' y = 0 ∧ z = π₁ y + dM w
  /-- the fundamental cycle of a fibre sphere -/
  fib : S₁
  vertical : ∀ y, dS' y = 0 → π₁ y = 0 → ∃ (m : ℤ) (κ : S₂), π₂ κ = 0 ∧ y = m • fib + dS κ
  Q : S₁ →ₗ[ℤ] ℝ
  P : M₂ →ₗ[ℤ] ℝ
  dQ : ∀ τ, Q (dS τ) = P (π₂ τ)
  Q_fib : Q fib = 1
  /-- the integral Euler cocycle -/
  e : M₂ →ₗ[ℤ] ℤ
  u : S₁ →ₗ[ℤ] ℤ
  du : ∀ τ, u (dS τ) = e (π₂ τ)
  u_fib : u fib = 1

theorem main : ∀ (M₂ M₁ M₀ S₂ S₁ S₀ : Type) [AddCommGroup M₂] [AddCommGroup M₁] [AddCommGroup M₀]
    [AddCommGroup S₂] [AddCommGroup S₁] [AddCommGroup S₀] (D : SphereBundle M₂ M₁ M₀ S₂ S₁ S₀),
    ∃ χ : LinearMap.ker D.dM' →+ AddCircle (1 : ℝ),
      (∀ (z : LinearMap.ker D.dM') (y : S₁) (w : M₂), D.dS' y = 0 → (z : M₁) = D.π₁ y + D.dM w →
        χ z = ((D.Q y + D.P w : ℝ) : AddCircle (1 : ℝ))) ∧
      (∃ T : M₁ →ₗ[ℤ] ℝ, ∀ z : LinearMap.ker D.dM', ((T z : ℝ) : AddCircle (1 : ℝ)) = χ z) ∧
      (∀ T : M₁ →ₗ[ℤ] ℝ, (∀ z : LinearMap.ker D.dM', ((T z : ℝ) : AddCircle (1 : ℝ)) = χ z) →
        ∃ c : M₂ →ₗ[ℤ] ℤ, (∀ w, T (D.dM w) = D.P w - c w) ∧
          (∀ c' : M₂ →ₗ[ℤ] ℤ, (∀ w, T (D.dM w) = D.P w - c' w) → c' = c) ∧
          ∃ k : M₁ →ₗ[ℤ] ℤ, ∀ w, c w - D.e w = k (D.dM w)) := by sorry

end OMA.S_mo_434953_c2
