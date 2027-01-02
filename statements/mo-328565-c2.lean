-- corrects: mo-328565
import Mathlib

/-!
MathOverflow 328565. We use (1.1), (1.3) and (1.4) of Copetti, El Arwadi
and Youssef, On the theoretical and numerical stability of the thermoviscoelastic
Bresse system (HAL 02021821). In particular the second velocity is ψ_t,
w denotes ω, and both temperature deviations are fields. Initial data are
arbitrary since the identity is local in positive time.
-/
namespace OMA.S_mo_328565_c2
open Set
noncomputable section

abbrev Field := ℝ → ℝ → ℝ
def T (f : Field) : Field := fun t x => deriv (fun s => f s x) t
def X (f : Field) : Field := fun t x => deriv (f t) x

structure Beam where
  L : ℝ
  R : ℝ
  ρ₁ : ℝ
  ρ₂ : ℝ
  b : ℝ
  k : ℝ
  k₀ : ℝ
  α : ℝ
  γ₁ : ℝ
  γ₂ : ℝ
  γ₀ : ℝ
  φ : Field
  ψ : Field
  ω : Field
  θ₁ : Field
  θ₂ : Field

namespace Beam
variable (u : Beam)
def l := 1 / u.R
def Positive : Prop :=
  0 < u.L ∧ 0 < u.R ∧ 0 < u.ρ₁ ∧ 0 < u.ρ₂ ∧ 0 < u.b ∧ 0 < u.k ∧
  0 < u.k₀ ∧ 0 < u.α ∧ 0 < u.γ₁ ∧ 0 < u.γ₂ ∧ 0 < u.γ₀

def shear : Field := fun t x => X u.φ t x + u.ψ t x + u.l * u.ω t x
def axial : Field := fun t x => X u.ω t x - u.l * u.φ t x
def shearRate : Field := fun t x => X (T u.φ) t x + T u.ψ t x + u.l * T u.ω t x
def axialRate : Field := fun t x => X (T u.ω) t x - u.l * T u.φ t x

def Q : Field := fun t x => u.k * u.shear t x + u.γ₁ * u.shearRate t x
def M : Field := fun t x =>
  u.b * X u.ψ t x + u.γ₂ * X (T u.ψ) t x - u.α * u.θ₂ t x
def N : Field := fun t x =>
  u.k₀ * u.axial t x + u.γ₀ * u.axialRate t x - u.α * u.θ₁ t x

/-- The three momentum balances in stress form and the two heat equations. -/
def System : Prop := ∀ t > 0, ∀ x ∈ Ioo 0 u.L,
  HasDerivAt (u.Q t) (u.ρ₁ * T (T u.φ) t x - u.l * u.N t x) x ∧
  HasDerivAt (u.M t) (u.ρ₂ * T (T u.ψ) t x + u.Q t x) x ∧
  HasDerivAt (u.N t) (u.ρ₁ * T (T u.ω) t x + u.l * u.Q t x) x ∧
  HasDerivAt (X u.θ₁ t) (T u.θ₁ t x + u.α * u.axialRate t x) x ∧
  HasDerivAt (X u.θ₂ t) (T u.θ₂ t x + u.α * X (T u.ψ) t x) x

def Boundary : Prop := ∀ t > 0, ∀ x : ℝ, x = 0 ∨ x = u.L →
  u.φ t x = 0 ∧ u.ψ t x = 0 ∧ u.ω t x = 0 ∧ u.θ₁ t x = 0 ∧ u.θ₂ t x = 0

def density : Field := fun t x =>
  (u.ρ₁ * T u.φ t x ^ 2 + u.ρ₂ * T u.ψ t x ^ 2 + u.ρ₁ * T u.ω t x ^ 2 +
   u.b * X u.ψ t x ^ 2 + u.k * u.shear t x ^ 2 + u.k₀ * u.axial t x ^ 2 +
   u.θ₁ t x ^ 2 + u.θ₂ t x ^ 2) / 2

def loss : Field := fun t x =>
  u.γ₁ * u.shearRate t x ^ 2 + u.γ₂ * X (T u.ψ) t x ^ 2 +
  u.γ₀ * u.axialRate t x ^ 2 + X u.θ₁ t x ^ 2 + X u.θ₂ t x ^ 2

def flux : Field := fun t x =>
  u.Q t x * T u.φ t x + u.M t x * T u.ψ t x + u.N t x * T u.ω t x +
  X u.θ₁ t x * u.θ₁ t x + X u.θ₂ t x * u.θ₂ t x

def rate : Field := fun t x =>
  u.ρ₁ * T u.φ t x * T (T u.φ) t x + u.ρ₂ * T u.ψ t x * T (T u.ψ) t x +
  u.ρ₁ * T u.ω t x * T (T u.ω) t x + u.b * X u.ψ t x * X (T u.ψ) t x +
  u.k * u.shear t x * u.shearRate t x + u.k₀ * u.axial t x * u.axialRate t x +
  u.θ₁ t x * T u.θ₁ t x + u.θ₂ t x * T u.θ₂ t x

/-- Classical derivatives, including equality of the mixed partials. -/
def Mechanical (f : Field) (t x : ℝ) : Prop :=
  HasDerivAt (fun s => f s x) (T f t x) t ∧
  HasDerivAt (fun s => T f s x) (T (T f) t x) t ∧
  HasDerivAt (f t) (X f t x) x ∧ HasDerivAt (T f t) (X (T f) t x) x ∧
  HasDerivAt (fun s => X f s x) (X (T f) t x) t

def Thermal (f : Field) (t x : ℝ) : Prop :=
  HasDerivAt (fun s => f s x) (T f t x) t ∧ HasDerivAt (f t) (X f t x) x

def Regular : Prop :=
  ContinuousOn (Function.uncurry u.rate) (Ioi 0 ×ˢ Icc 0 u.L) ∧
  ∀ t > 0, ContinuousOn (u.density t) (Icc 0 u.L) ∧
    ContinuousOn (u.flux t) (Icc 0 u.L) ∧ ContinuousOn (u.loss t) (Icc 0 u.L) ∧
    ∀ x ∈ Icc 0 u.L, Mechanical u.φ t x ∧ Mechanical u.ψ t x ∧
      Mechanical u.ω t x ∧ Thermal u.θ₁ t x ∧ Thermal u.θ₂ t x
end Beam

theorem main : ∀ u : Beam, u.Positive → u.Regular → u.System → u.Boundary →
    ∀ t > 0, HasDerivAt (fun s => ∫ x in (0:ℝ)..u.L, u.density s x)
      (-(∫ x in (0:ℝ)..u.L, u.loss t x)) t ∧
      -(∫ x in (0:ℝ)..u.L, u.loss t x) ≤ 0 := by sorry
end
end OMA.S_mo_328565_c2
