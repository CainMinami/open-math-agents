-- corrects: mo-40994
import Mathlib

/-!
# Complementation of boxed plane partitions

The question at https://mathoverflow.net/questions/40994 asks for occurrences.
We give a uniform combinatorial answer using R. Stanley, "Symmetries of
plane partitions" (1986), https://math.mit.edu/~rstan/pubs/pubfiles/65.pdf.
For every box the entire lattice of weakly decreasing height arrays identifies
with its cube ideals. Rotation of the array through 180 degrees followed by
subtraction from the height bound corresponds exactly to taking the complement
of the reflected ideal. The last clause determines which boxes admit a
self-complementary plane partition. This answers the request by an infinite
family, without assigning a numerical meaning to frequency.
-/

namespace OMA.S_mo_40994_c2

abbrev Plane (m n h : ℕ) :=
  {p : Fin m × Fin n → ℕ // Antitone p ∧ ∀ x, p x ≤ h}

abbrev Box (m n h : ℕ) := (Fin m × Fin n) × Fin h

def reflectBox {m n h : ℕ} (x : Box m n h) : Box m n h :=
  ((x.1.1.rev, x.1.2.rev), x.2.rev)

theorem main : ∀ m n h : ℕ,
    Function.Involutive (@reflectBox m n h) ∧ Antitone (@reflectBox m n h) ∧
    ∃ (D : Plane m n h ≃o LowerSet (Box m n h)) (C : Plane m n h → Plane m n h),
      (∀ p x k, (x, k) ∈ D p ↔ k.val < p.val x) ∧
      (∀ p i j, (C p).val (i, j) = h - p.val (i.rev, j.rev)) ∧
      (∀ p, (D (C p) : Set (Box m n h)) = (reflectBox '' (D p : Set (Box m n h)))ᶜ) ∧
      Function.Involutive C ∧ Antitone C ∧
      ((∃ p, C p = p) ↔ Even (m * n * h)) := by sorry

end OMA.S_mo_40994_c2
