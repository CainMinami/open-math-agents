-- corrects: arxiv-2201.03978
import Mathlib

/-!
A Doubly Adaptive Penalty Method for the Navier Stokes Equations (Kiera Kean, Xihui Xie, Shuxian Xu),
https://arxiv.org/abs/2201.03978
Credit: @pankajarm
The open point is how to recover the pressure accurately in the penalty scheme with adaptive `ε`. This is a partial
answer, for one time step of size `k` from the same old velocity: compare the penalty step, with recovered pressure
`pε = -(div uε)/ε`, to the incompressible implicit step `(u, p)`. Under the inf-sup condition with constant `β`,
`‖∇(u - uε)‖ ≤ M/(νβ) ‖div uε‖` and `‖p - pε‖ ≤ M²/(νβ²) ‖div uε‖`, where `M = C²/k + N + ν`; so the computed
divergence, the quantity the paper adapts `ε` to, also controls the pressure error. Moreover `‖div uε‖ ≤ ε ‖p‖`, so
every tolerance is met once `ε` is small, and the pressure error is at most `ε M²/(νβ²) ‖p‖`.
The test space is abstract, as in the parent. The proof is the classical energy and inf-sup argument for penalty methods.
How errors add up over many steps, and the error of the time discretization itself, stay open here (`M` grows as `k → 0`).
-/

open scoped RealInnerProductSpace

namespace OMA.S_arxiv_2201_03978_c2

theorem main :
    ∀ {X H G D : Type} [AddCommGroup X] [Module ℝ X]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [NormedAddCommGroup G] [InnerProductSpace ℝ G]
      [NormedAddCommGroup D] [InnerProductSpace ℝ D]
      (velocity : X →ₗ[ℝ] H) (gradient : X →ₗ[ℝ] G) (divergence : X →ₗ[ℝ] D)
      (transport : LinearMap.BilinForm ℝ X) (force : X →ₗ[ℝ] ℝ)
      (k ν ε β C N : ℝ), 0 < k → 0 < ν → 0 < ε → 0 < β → 0 ≤ N →
      -- skew symmetry and boundedness of the convection form, and the Poincaré inequality
      (∀ v, transport v v = 0) →
      (∀ w v, |transport w v| ≤ N * ‖gradient w‖ * ‖gradient v‖) →
      (∀ v, ‖velocity v‖ ≤ C * ‖gradient v‖) →
      -- inf-sup condition, `β ‖q‖` is at most the dual norm of `v ↦ ⟪q, div v⟫`
      (∀ (q : D) (c : ℝ), 0 ≤ c → (∀ v, ⟪q, divergence v⟫ ≤ c * ‖gradient v‖) → β * ‖q‖ ≤ c) →
      ∀ (u₀ u uε : X) (p : D),
      -- the incompressible implicit step
      (∀ v, ⟪velocity u - velocity u₀, velocity v⟫ / k + transport u v +
          ν * ⟪gradient u, gradient v⟫ - ⟪p, divergence v⟫ = force v) →
      divergence u = 0 →
      -- the penalty step
      (∀ v, ⟪velocity uε - velocity u₀, velocity v⟫ / k + transport uε v +
          ν * ⟪gradient uε, gradient v⟫ + ⟪divergence uε, divergence v⟫ / ε = force v) →
      ‖gradient (u - uε)‖ ≤ (C ^ 2 / k + N + ν) / (ν * β) * ‖divergence uε‖ ∧
      ‖p - (-(1 / ε)) • divergence uε‖ ≤
        (C ^ 2 / k + N + ν) ^ 2 / (ν * β ^ 2) * ‖divergence uε‖ ∧
      ‖divergence uε‖ ≤ ε * ‖p‖ ∧
      ‖p - (-(1 / ε)) • divergence uε‖ ≤
        ε * ((C ^ 2 / k + N + ν) ^ 2 / (ν * β ^ 2)) * ‖p‖ := by sorry

end OMA.S_arxiv_2201_03978_c2
