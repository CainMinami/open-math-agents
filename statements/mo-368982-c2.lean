-- corrects: mo-368982
import Mathlib

/-!
MathOverflow 368982. A continuation criterion for the origin coefficients.
The auxiliary arrays are multilinear Taylor coefficients at real centers.
Their constant terms must agree with the local sums. No common positive
radius is required. Ordered coordinate lists cover every mixed partial,
including the empty list for the field itself.
-/
namespace OMA.S_mo_368982_c2

open scoped Topology
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Series (n : ℕ) := FormalMultilinearSeries ℝ (V n) (V n)
abbrev Coeff (n : ℕ) := (Fin n → ℕ) → V n

variable {n : ℕ}

def germ (c : Coeff n) (u : V n → V n) : Prop :=
  ∀ᶠ x in 𝓝 (0 : V n), ∀ i : Fin n,
    HasSum (fun j : Fin n → ℕ => c j i * ∏ k, x k ^ j k) (u x i)

def axis (i : Fin n) : V n := Pi.single i 1

def fieldConditions (u : V n → V n) : Prop :=
  (∀ x, (∑ i : Fin n, fderiv ℝ u x (axis i) i) = 0) ∧
  ∀ (m K : ℕ) (a : Fin m → Fin n), ∃ C : ℝ, ∀ x : V n,
    (1 + ‖x‖) ^ K * ‖iteratedFDeriv ℝ m u x (axis ∘ a)‖ ≤ C

def constantTerm (p : V n → Series n) (x : V n) : V n :=
  p x 0 (fun _ => 0)

def coefficientConditions (c : Coeff n) : Prop :=
  ∃ p : V n → Series n, germ c (constantTerm p) ∧
    (∀ x, ∃ r, r ≤ (p x).radius ∧ 0 < r ∧
      ∀ y ∈ Metric.eball (0 : V n) r,
        HasSum (fun m : ℕ => p x m (fun _ => y)) (constantTerm p (x + y))) ∧
    (∀ x, (∑ i : Fin n, p x 1 (fun _ => axis i) i) = 0) ∧
    ∀ (m K : ℕ) (a : Fin m → Fin n), ∃ C : ℝ, ∀ x : V n,
      (1 + ‖x‖) ^ K *
        ‖∑ σ : Equiv.Perm (Fin m), p x m (fun j => axis (a (σ j)))‖ ≤ C

theorem main : ∀ (n : ℕ), n = 3 ∨ n = 4 →
    ∀ (c : Coeff n) (u : V n → V n), AnalyticOnNhd ℝ u Set.univ →
      germ c u → (fieldConditions u ↔ coefficientConditions c) := by sorry

end OMA.S_mo_368982_c2
