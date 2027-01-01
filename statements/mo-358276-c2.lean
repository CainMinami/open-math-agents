-- corrects: mo-358276
import Mathlib

namespace OMA.S_mo_358276_c2

noncomputable section

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Grid (n d : ℕ) := Fin d → Fin (n + 1)
abbrev Form (d : ℕ) := Point d →ₗ[ℝ] ℝ

def location {n d : ℕ} (p : Grid n d) : Point d := fun i => (p i).val

def boundary {n d : ℕ} (p : Grid n d) : Prop :=
  ∃ i, (p i).val = 0 ∨ (p i).val = n

/- A tuple spans a hyperplane precisely when it lies on a unique hyperplane.
   Uniqueness concerns the zero set, allowing all rescalings of an equation. -/
def spans {n d : ℕ} (p : Fin d → Grid n d) (L : Form d) (b : ℝ) : Prop :=
  L ≠ 0 ∧ (∀ j, L (location (p j)) = b) ∧
  ∀ M : Form d, ∀ c : ℝ, M ≠ 0 → (∀ j, M (location (p j)) = c) →
    ∀ x, M x = c ↔ L x = b

abbrev Cut (n d : ℕ) := {p : Fin d → Grid n d //
  (∀ j, boundary (p j)) ∧ ∃ L b, spans p L b}

variable {n d : ℕ}

def normal (i : Cut n d) : Form d := i.property.2.choose
def offset (i : Cut n d) : ℝ := i.property.2.choose_spec.choose

/- Count realized strict sign patterns. Each nonempty cell is an open convex
   intersection of half-spaces with the open cube, hence one full-dimensional
   region. Repeated equations and choices of orientation do not split cells. -/
open Classical in
def chambers (n d : ℕ) : Finset (Finset (Cut n d)) :=
  Finset.univ.filter fun s => ∃ x : Point d,
    (∀ k, 0 < x k ∧ x k < (n : ℝ)) ∧
    (∀ i : Cut n d, normal i x ≠ offset i) ∧
    ∀ i : Cut n d, i ∈ s ↔ offset i < normal i x

def regionCount (n d : ℕ) : ℕ := (chambers n d).card

/- Two-sided polynomial growth for every fixed dimension at least two.
   In particular log a(n,d) has order log n as n tends to infinity. -/
open Asymptotics Filter in
theorem main : (∀ n : ℕ, 1 ≤ n → regionCount n 1 = 1) ∧
    ∀ d : ℕ, 2 ≤ d →
    (∀ n : ℕ, 1 ≤ n → n ^ d ≤ regionCount n d ∧
      regionCount n d ≤ (d + 1) * ((n + 1) ^ d - (n - 1) ^ d) ^ (d ^ 2)) ∧
    (fun n : ℕ => Real.log (regionCount n d : ℝ)) =Θ[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) := by sorry

end
end OMA.S_mo_358276_c2
