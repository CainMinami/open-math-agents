-- corrects: mo-353541
import Mathlib

/-!
MathOverflow 353541. Deterministic accelerated proximal search in exact arithmetic.
The smooth part has global lower and upper quadratic models. The second oracle
is the prox of the convex penalty at scale 1/L, specified by its optimality
condition for every linear perturbation. Only smooth value queries are counted.
D bounds initial energy. Empirical speed and floating-point effects are separate
from this worst-case guarantee.
-/

open scoped InnerProductSpace
namespace OMA.S_mo_353541_c2
noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

def sample (y : Space n) (h : ℝ) (j : Fin n × Bool) : Space n :=
  y + EuclideanSpace.single j.1 (if j.2 then h else -h)

def estimate (h : ℝ) (values : Fin n × Bool → ℝ) : Space n :=
  WithLp.toLp 2 fun i => (values (i,true) - values (i,false)) / (2*h)

def extrapolate (θ : ℝ) (x v : Space n) := (1+θ)⁻¹ • (x+θ • v)

def update (prox : Space n → Space n → Space n) (μ L θ h : ℝ)
    (v y : Space n) (values : Fin n × Bool → ℝ) : Space n × Space n :=
  let p := prox y (estimate h values)
  (p, (1-θ) • v + θ • y - (θ/μ) • (L • (y-p)))

/-- A batch supplies one oracle reply per index and charges its cardinality. -/
def batch {I : Type} [Fintype I] (f : Space n → ℝ) (points : I → Space n) :
    (I → ℝ) × ℕ := (f ∘ points, Fintype.card I)

def run (f : Space n → ℝ) (prox : Space n → Space n → Space n)
    (μ L θ h : ℝ) (start : Space n) : ℕ → (Space n × Space n) × ℕ
  | 0 => ((start,start),0)
  | k+1 =>
    let s := run f prox μ L θ h start k
    let y := extrapolate θ s.1.1 s.1.2
    let replies := batch f (sample y h)
    (update prox μ L θ h s.1.2 y replies.1, s.2 + replies.2)

def radius (n : ℕ) (L θ ε : ℝ) :=
  2 * (Real.sqrt ε / 2 * (1 - Real.sqrt (1-θ)) / Real.sqrt (2/L)) /
    (Real.sqrt n * L)

def rounds (θ D ε : ℝ) : ℕ :=
  ⌈2 / θ * Real.log (2 * Real.sqrt D / Real.sqrt ε)⌉₊

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (f g : Space n → ℝ) (prox : Space n → Space n → Space n)
      (μ L D ε : ℝ), 0 < μ → μ ≤ L → 0 < ε → ε ≤ D →
    (∀ y, ∃ d : Space n, ∀ u,
      f y + ⟪d,u-y⟫_ℝ + μ/2 * ‖u-y‖^2 ≤ f u ∧
      f u ≤ f y + ⟪d,u-y⟫_ℝ + L/2 * ‖u-y‖^2) →
    ConvexOn ℝ Set.univ g →
    (∀ y a u, let p := prox y a
              g p + ⟪L • (y-p) - a,u-p⟫_ℝ ≤ g u) →
    ∀ z start, (∀ u, f z + g z ≤ f u + g u) →
    f start + g start - (f z + g z) + μ/2 * ‖start-z‖^2 ≤ D →
    let θ := Real.sqrt (μ/L)
    let h := radius n L θ ε
    let out := run f prox μ L θ h start (rounds θ D ε)
    0 < h ∧ out.2 = 2*n*⌈2 / θ * Real.log (2 * Real.sqrt D / Real.sqrt ε)⌉₊ ∧
      f out.1.1 + g out.1.1 - (f z + g z) ≤ ε := by sorry

end
end OMA.S_mo_353541_c2
