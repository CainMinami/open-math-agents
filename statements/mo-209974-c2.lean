-- corrects: mo-209974
import Mathlib

/-! MathOverflow 209974, tst, Finding singularities from power series.
At fixed τ = t = 1 the input is entire, yet the transformed germ is
3/(1-2s), with a simple pole inside the disk of Γ. The sums below are
ordered as in the question. Each Laurent monomial retains its t exponent
until after the formal differentiation and integration. -/
namespace OMA.S_mo_209974_c2
noncomputable section

abbrev Coeff := ℕ → ℕ → ℂ

structure Term where
  c : ℂ
  p : ℤ
  q : ℕ

def evaluate (u : Term) (t s : ℂ) := u.c * t ^ u.p * s ^ u.q

/-- Formal ∂ₛ⁻¹ ∂ₜ on c t^p s^q with zero integration constant. -/
def alpha (u : Term) : Term :=
  ⟨u.c * u.p / (u.q + 1 : ℂ), u.p - 1, u.q + 1⟩

def termA (a : Coeff) (τ : ℂ) (m k : ℕ) : Term :=
  ⟨a m k / τ^(m+k+1), k, m⟩

def termB (b : Coeff) (τ : ℂ) (m k : ℕ) : Term :=
  ⟨b m k / τ^m, -((k : ℤ)+1), m+k⟩

def action (a b : Coeff) (τ t s : ℂ) (m k n : ℕ) :=
  evaluate (alpha^[n] (termA a τ m k)) t s +
  evaluate (alpha^[n] (termB b τ m k)) t s

def DoubleSum (u : Coeff) (v : ℂ) : Prop :=
  ∃ r : ℕ → ℂ, (∀ m, HasSum (u m) (r m)) ∧ HasSum r v

def InputSum (a b : Coeff) (τ t s v : ℂ) : Prop :=
  DoubleSum (fun m k => action a b τ t s m k 0) v

def GammaSum (γ : ℕ → ℂ) (a b : Coeff) (τ t s v : ℂ) : Prop :=
  ∃ u : Coeff, (∀ m k, HasSum (fun n => γ n * action a b τ t s m k n) (u m k)) ∧
    DoubleSum u v

def exampleA : Coeff := fun m k => if m = 0 then (2/3 : ℂ)^k else 0

def G (z : ℂ) := (1-z)⁻¹

theorem main :
    (∃ f : ℂ → ℂ, (∀ s, InputSum exampleA 0 1 1 s (f s)) ∧ AnalyticOnNhd ℂ f Set.univ) ∧
    (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => (1 : ℂ) * z^n) (G z)) ∧
    (∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ G z) ∧
    (∀ s : ℂ, ‖s‖ < 1/2 → GammaSum (fun _ => 1) exampleA 0 1 1 s (3/(1-2*s))) ∧
    (‖(1/2 : ℂ) / 1‖ < 1 ∧ AnalyticAt ℂ G ((1/2 : ℂ) / 1) ∧
      ¬ ∃ v, GammaSum (fun _ => 1) exampleA 0 1 1 (1/2) v) := by sorry

end
end OMA.S_mo_209974_c2
