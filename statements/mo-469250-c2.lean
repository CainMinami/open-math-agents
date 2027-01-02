-- corrects: mo-469250
import Mathlib

/-!
MathOverflow 469250. We use the posted normalization (half the weighted sum
of squared moduli for real weights) and transpose without conjugation.
Complex weights define an iteration even when there is no real objective.
The delay describes apparent stationarity at finite resolution in exact
arithmetic. It cannot identify a particular MATLAB implementation error.
-/
namespace OMA.S_mo_469250_c2
noncomputable section

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ
variable {m n : ℕ}

def grad (A W : Mat m n) (L : Mat n n) : Mat n n :=
  let D : Mat n n := fun p q => ∑ i, W i q * star (A i p) * (A * L) i q
  fun p q => (D p q + D q p) / 2

def run (A W : Mat m n) (α : ℝ) (L : Mat n n) : ℕ → Mat n n
  | 0 => L
  | k+1 => run A W α L k - (α : ℂ) • grad A W (run A W α L k)

def weights (w : Fin m → Fin n → ℝ) : Mat m n := fun i q => w i q

def energy (L : Mat n n) : ℝ := ∑ p, ∑ q, ‖L p q‖ ^ 2

def loss (A : Mat m n) (w : Fin m → Fin n → ℝ) (L : Mat n n) : ℝ :=
  ∑ i, ∑ q, w i q * ‖(A * L) i q‖ ^ 2

def bound (A : Mat m n) (w : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ q, w i q * (∑ p, ‖A i p‖ ^ 2)

def diag (a b : ℂ) : Mat 2 2 := !![a, 0; 0, b]

/-- Exact stalls persist. Nonnegative weights and a conservative step
control both the objective and the iterates. With A = I and one active
weight z, the multiplier gives the sharp instability test (including
real z > 0 with α z > 2, or negative z with α > 0). -/
theorem main :
    (∀ {m n : ℕ} (A W : Mat m n) (α : ℝ) (L : Mat n n), L.IsSymm →
      let X := run A W α L
      (∀ k, (X k).IsSymm) ∧
      (∀ k, X (k+1) = X k → ∀ j : ℕ, X (k+j) = X k)) ∧
    (∀ {m n : ℕ} (A : Mat m n) (w : Fin m → Fin n → ℝ),
      (∀ i q, 0 ≤ w i q) → ∀ α : ℝ, 0 ≤ α → α * bound A w ≤ 2 →
      ∀ L : Mat n n, L.IsSymm →
      let X := run A (weights w) α L
      Antitone (fun k => energy (X k)) ∧
      (∀ k, loss A w (X (k+1)) ≤ loss A w (X k) -
        α * (2 - α * bound A w) * energy (grad A (weights w) (X k)))) ∧
    (∀ (z : ℂ) (α : ℝ), 1 < ‖1 - (α : ℂ) * z‖ →
      ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      let X := run 1 (diag 0 z) α (diag 1 δ)
      (∀ k, X k = diag 1 ((1 - (α : ℂ) * z)^k * δ)) ∧
      (∀ k ≤ N, ‖X k 1 1‖ < ε) ∧
      Filter.Tendsto (fun k => ‖X k 1 1‖) Filter.atTop Filter.atTop) := by sorry

end
end OMA.S_mo_469250_c2
