-- corrects: mo-78862-c2
import Mathlib

/-!
# Monodromy under right composition by the Euler derivative

Source: https://mathoverflow.net/questions/78862

Given a monic linear ordinary differential operator `D₀ = ∂^n - ∑ i < n, a i * ∂^i` in the
Euler derivative `∂ = q d/dq` (for any order `n : ℕ`, including `n = 0`) with analytic
coefficients on an open ordinary locus `U ⊆ ℂ \ {0}`, let `D = D₀ ∘ ∂`.

This edition builds on the germ-level analytic continuation setup and the `∂` vs `∂ - 1`
counterexample from `mo-78862-c2`, and completes the mathematical formalization of both
questions from the source:

1. **Exact relation between the monodromy representations of `D` and `D₀`.**
   For every order `n : ℕ` (including `n = 0`), every monic Euler operator `D₀ = eulerOp a`
   with analytic coefficients on an open `U ⊆ ℂ \ {0}`, and every basepoint `b ∈ U`, the
   analytic solution germs at `b` form `ℂ`-vector spaces `V₀` (dimension `n`) and `V`
   (dimension `n + 1`) carrying unique monodromy representations
   `ρ₀ : FundamentalGroup U b →* (V₀ ≃ₗ[ℂ] V₀)` and
   `ρ : FundamentalGroup U b →* (V ≃ₗ[ℂ] V)` determined by analytic continuation along loops.
   Constant germs `ι : ℂ →ₗ[ℂ] V` and Euler differentiation `π : V →ₗ[ℂ] V₀` form a short
   exact sequence of `π₁(U, b)`-representations `0 → ℂ_triv → V → V₀ → 0`.
   Moreover, `D = D₀ ∘ ∂` has only regular singularities on `ℙ¹` if and only if `D₀` does.

2. **Non-determination even for regular-singular equations.**
   On `U₀ = ℂ \ {0}` with basepoint `1`, there exist order-1 regular-singular operators
   `D₁` and `D₂` (namely `∂` and `∂ - 1`) such that `D₁, D₂, D₁ ∘ ∂, D₂ ∘ ∂` all have only
   regular singularities on `ℙ¹` (at `0`, `∞`, and every finite nonzero point), the monodromy
   representations of `D₁` and `D₂` on `FundamentalGroup U₀ 1` are isomorphic, and the
   monodromy representations of `D₁ ∘ ∂` and `D₂ ∘ ∂` on `FundamentalGroup U₀ 1` are not
   isomorphic.
-/

namespace OMA.S_mo_78862_c3
noncomputable section

open Complex Filter
open scoped Topology

abbrev Fn := ℂ → ℂ

/-- The Euler differential operator `∂ = q d/dq`. -/
def euler (f : Fn) (q : ℂ) : ℂ := q * deriv f q

/-- Monic order-`n` linear differential operator in the Euler derivative `∂`. -/
def eulerOp {n : ℕ} (a : Fin n → Fn) (f : Fn) (q : ℂ) : ℂ :=
  (euler^[n]) f q - ∑ i : Fin n, a i q * (euler^[i.val]) f q

/-- Coefficients of `eulerOp a ∘ euler` as a monic order-`(n + 1)` Euler operator. -/
def shiftCoeff {n : ℕ} (a : Fin n → Fn) : Fin (n + 1) → Fn :=
  Fin.cons (fun _ => 0) a

/-- Fuchs regular-singularity criterion at every point of `ℙ¹ = ℂ ∪ {∞}` for a monic Euler
operator `∂^n - ∑ i < n, a i * ∂^i`:
- at `0`, each `a i` extends analytically;
- at `∞` (in coordinate `w = 1/q`, where `∂_q = -∂_w`), each `w ↦ a i w⁻¹` extends
  analytically at `0`;
- at every finite `q₀ ≠ 0`, each `q ↦ (q - q₀)^(n - i) * a i q` extends analytically at `q₀`. -/
def HasOnlyRegularSingularities {n : ℕ} (a : Fin n → Fn) : Prop :=
  (∀ i : Fin n, ∃ g : Fn, AnalyticAt ℂ g 0 ∧ a i =ᶠ[𝓝[≠] 0] g) ∧
  (∀ i : Fin n, ∃ g : Fn, AnalyticAt ℂ g 0 ∧ (fun w => a i w⁻¹) =ᶠ[𝓝[≠] 0] g) ∧
  (∀ q₀ : ℂ, q₀ ≠ 0 → ∀ i : Fin n, ∃ g : Fn, AnalyticAt ℂ g q₀ ∧
    (fun q => (q - q₀) ^ (n - i.val) * a i q) =ᶠ[𝓝[≠] q₀] g)

/-- Analytic solution germs of a differential operator `D` at `q`. -/
def SolGermSet (D : Fn → Fn) (q : ℂ) : Set (Germ (𝓝 q) ℂ) :=
  { g | ∃ f : Fn, (f : Germ (𝓝 q) ℂ) = g ∧ AnalyticAt ℂ f q ∧ D f =ᶠ[𝓝 q] 0 }

/-- Analytic continuation of a solution germ of `D` along a continuous path `γ` in `U`. -/
def AnalyticContinuation {U : Set ℂ} {x y : U} (γ : Path x y) (D : Fn → Fn)
    (f : Germ (𝓝 (x : ℂ)) ℂ) (g : Germ (𝓝 (y : ℂ)) ℂ) : Prop :=
  ∃ F : unitInterval → Fn,
    (F 0 : Germ (𝓝 (x : ℂ)) ℂ) = f ∧
    (F 1 : Germ (𝓝 (y : ℂ)) ℂ) = g ∧
    (∀ t, AnalyticAt ℂ (F t) (γ t : ℂ) ∧ D (F t) =ᶠ[𝓝 (γ t : ℂ)] 0) ∧
    (∀ t, ∀ᶠ s in 𝓝 t, F s =ᶠ[𝓝 (γ s : ℂ)] F t)

/-- A group homomorphism `ρ : π₁(U, b) → GL(V)` is the monodromy representation of `D` on `V`
when every loop class acts by analytic continuation of solution germs along the loop. -/
def IsMonodromyRep {U : Set ℂ} (b : U) (D : Fn → Fn)
    (V : Submodule ℂ (Germ (𝓝 (b : ℂ)) ℂ))
    (ρ : FundamentalGroup U b →* (V ≃ₗ[ℂ] V)) : Prop :=
  ∀ (γ : Path b b) (v : V),
    AnalyticContinuation γ D v.1 ((ρ (Path.Homotopic.Quotient.mk γ) v).1)

theorem main :
    (∀ (n : ℕ) (a : Fin n → Fn),
      eulerOp (shiftCoeff a) = eulerOp a ∘ euler ∧
      (HasOnlyRegularSingularities (shiftCoeff a) ↔ HasOnlyRegularSingularities a)) ∧
    (∀ (n : ℕ) (a : Fin n → Fn) (U : Set ℂ) (_ : IsOpen U) (_ : (0 : ℂ) ∉ U)
      (_ : ∀ i : Fin n, AnalyticOnNhd ℂ (a i) U) (b : U),
      ∃ (V₀ V : Submodule ℂ (Germ (𝓝 (b : ℂ)) ℂ)),
        (V₀ : Set _) = SolGermSet (eulerOp a) b ∧
        (V : Set _) = SolGermSet (eulerOp a ∘ euler) b ∧
        Module.finrank ℂ V₀ = n ∧
        Module.finrank ℂ V = n + 1 ∧
        ∃ (ρ₀ : FundamentalGroup U b →* (V₀ ≃ₗ[ℂ] V₀))
          (ρ : FundamentalGroup U b →* (V ≃ₗ[ℂ] V)),
          (∀ ρ₀', IsMonodromyRep b (eulerOp a) V₀ ρ₀' ↔ ρ₀' = ρ₀) ∧
          (∀ ρ', IsMonodromyRep b (eulerOp a ∘ euler) V ρ' ↔ ρ' = ρ) ∧
          ∃ (ι : ℂ →ₗ[ℂ] V) (π : V →ₗ[ℂ] V₀),
            (∀ c : ℂ, (ι c).1 = ((fun _ => c : Fn) : Germ (𝓝 (b : ℂ)) ℂ)) ∧
            (∀ (v : V) (f : Fn), (f : Germ (𝓝 (b : ℂ)) ℂ) = v.1 →
              (π v).1 = (euler f : Germ (𝓝 (b : ℂ)) ℂ)) ∧
            Function.Injective ι ∧
            LinearMap.ker π = LinearMap.range ι ∧
            Function.Surjective π ∧
            (∀ (g : FundamentalGroup U b) (c : ℂ), ρ g (ι c) = ι c) ∧
            (∀ (g : FundamentalGroup U b) (v : V), π (ρ g v) = ρ₀ g (π v))) ∧
    (let U₀ : Set ℂ := { q : ℂ | q ≠ 0 }
     let b₀ : U₀ := ⟨1, one_ne_zero⟩
     ∃ (a₁ a₂ : Fin 1 → Fn),
       (∀ i, AnalyticOnNhd ℂ (a₁ i) U₀) ∧
       (∀ i, AnalyticOnNhd ℂ (a₂ i) U₀) ∧
       HasOnlyRegularSingularities a₁ ∧
       HasOnlyRegularSingularities (shiftCoeff a₁) ∧
       HasOnlyRegularSingularities a₂ ∧
       HasOnlyRegularSingularities (shiftCoeff a₂) ∧
       ∃ (V₁ V₂ W₁ W₂ : Submodule ℂ (Germ (𝓝 (1 : ℂ)) ℂ))
         (ρ₁ : FundamentalGroup U₀ b₀ →* (V₁ ≃ₗ[ℂ] V₁))
         (ρ₂ : FundamentalGroup U₀ b₀ →* (V₂ ≃ₗ[ℂ] V₂))
         (τ₁ : FundamentalGroup U₀ b₀ →* (W₁ ≃ₗ[ℂ] W₁))
         (τ₂ : FundamentalGroup U₀ b₀ →* (W₂ ≃ₗ[ℂ] W₂)),
         (V₁ : Set _) = SolGermSet (eulerOp a₁) 1 ∧
         (V₂ : Set _) = SolGermSet (eulerOp a₂) 1 ∧
         (W₁ : Set _) = SolGermSet (eulerOp a₁ ∘ euler) 1 ∧
         (W₂ : Set _) = SolGermSet (eulerOp a₂ ∘ euler) 1 ∧
         IsMonodromyRep b₀ (eulerOp a₁) V₁ ρ₁ ∧
         IsMonodromyRep b₀ (eulerOp a₂) V₂ ρ₂ ∧
         IsMonodromyRep b₀ (eulerOp a₁ ∘ euler) W₁ τ₁ ∧
         IsMonodromyRep b₀ (eulerOp a₂ ∘ euler) W₂ τ₂ ∧
         (∃ e : V₁ ≃ₗ[ℂ] V₂,
           ∀ (g : FundamentalGroup U₀ b₀) (v : V₁), e (ρ₁ g v) = ρ₂ g (e v)) ∧
         ¬ ∃ e : W₁ ≃ₗ[ℂ] W₂,
           ∀ (g : FundamentalGroup U₀ b₀) (w : W₁), e (τ₁ g w) = τ₂ g (e w)) := by
  sorry

end
end OMA.S_mo_78862_c3
