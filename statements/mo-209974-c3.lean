-- corrects: mo-209974-c2
import Mathlib

/-!
[Finding singularities from power series](https://mathoverflow.net/questions/209974/finding-singularities-from-power-series).

The single-row geometric construction and formal Laurent-monomial action
from mo-209974-c2 extend to fixed coefficient arrays that work with both
parameters arbitrarily large and positive. For every positive location
prescribed for the new pole, the parameters can be chosen so that the pole
lies strictly inside the Taylor disk of Γ in the scaled variable. The
statement gives the exact convergence region and the simple pole of the
rational continuation. The sums defining A and B keep the order n, k, m.
-/

namespace OMA.S_mo_209974_c3

noncomputable section

abbrev Coeff := ℕ → ℕ → ℂ

structure Term where
  c : ℂ
  p : ℤ
  q : ℕ

def evaluate (u : Term) (t s : ℂ) : ℂ := u.c * t ^ u.p * s ^ u.q

/-- Formal ∂ₛ⁻¹ ∂ₜ, with zero integration constant. -/
def alpha (u : Term) : Term :=
  ⟨u.c * u.p / (u.q + 1 : ℂ), u.p - 1, u.q + 1⟩

def termA (a : Coeff) (τ : ℂ) (m k : ℕ) : Term :=
  ⟨a m k / τ ^ (m + k + 1), k, m⟩

def termB (b : Coeff) (τ : ℂ) (m k : ℕ) : Term :=
  ⟨b m k / τ ^ m, -((k : ℤ) + 1), m + k⟩

def DoubleSum (u : Coeff) (v : ℂ) : Prop :=
  ∃ r : ℕ → ℂ, (∀ m, HasSum (u m) (r m)) ∧ HasSum r v

def InputSum (a b : Coeff) (τ t s v : ℂ) : Prop :=
  DoubleSum (fun m k => evaluate (termA a τ m k) t s +
    evaluate (termB b τ m k) t s) v

def ActionSum (γ : ℕ → ℂ) (u : ℕ → ℕ → Term) (t s v : ℂ) : Prop :=
  ∃ r : Coeff,
    (∀ m k, HasSum (fun n => γ n * evaluate (alpha^[n] (u m k)) t s) (r m k)) ∧
    DoubleSum r v

def GammaSum (γ : ℕ → ℂ) (a b : Coeff) (τ t s v : ℂ) : Prop :=
  ∃ A B : ℂ, ActionSum γ (termA a τ) t s A ∧
    ActionSum γ (termB b τ) t s B ∧ A + B = v

def row : Coeff := fun m _ => if m = 0 then 1 else 0

def Γ (z : ℂ) : ℂ := (1 - z)⁻¹

def continuation (τ t s : ℂ) : ℂ := (τ - t - s)⁻¹

open Filter Topology

theorem main :
    (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => (1 : ℂ) * z ^ n) (Γ z)) ∧
    (∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ Γ z) ∧
    (∀ τ t : ℂ, τ ≠ 0 → t ≠ 0 → ‖t / τ‖ < 1 →
      AnalyticOnNhd ℂ (fun _ : ℂ => (τ - t)⁻¹) Set.univ ∧
      (∀ s, InputSum row 0 τ t s (τ - t)⁻¹) ∧
      (∀ s v, GammaSum (fun _ => 1) row 0 τ t s v ↔
        ‖(t + s) / τ‖ < 1 ∧ v = continuation τ t s) ∧
      (∀ s, s ≠ τ - t → AnalyticAt ℂ (continuation τ t) s) ∧
      Tendsto (fun s => (s - (τ - t)) * continuation τ t s)
        (𝓝[≠] (τ - t)) (𝓝 (-1))) ∧
    (∀ M p : ℝ, 0 < p → ∃ τ t : ℝ, M < τ ∧ M < t ∧ 0 < τ ∧ 0 < t ∧
      τ - t = p ∧ ‖(t : ℂ) / (τ : ℂ)‖ < 1 ∧ ‖(p : ℂ) / (t : ℂ)‖ < 1) := by
  sorry

end

end OMA.S_mo_209974_c3
