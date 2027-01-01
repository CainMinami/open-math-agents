-- corrects: mo-421176
import Mathlib

/-!
# Relations on ordered distinct tuples
https://mathoverflow.net/questions/421176

For each f we describe the entire vanishing ideal by elimination from
the graph equations. We also characterize the union over all f.
-/
namespace OMA.S_mo_421176_c2
open MvPolynomial

abbrev Tuple (k n : ℕ) := Fin k ↪ Fin n

variable {k n : ℕ}

noncomputable def Lambda (f : MvPolynomial (Fin k) ℂ) (x : Fin n → ℂ) (i : Tuple k n) : ℂ :=
  eval (x ∘ i) f

noncomputable def graphIdeal (f : MvPolynomial (Fin k) ℂ) (n : ℕ) :
    Ideal (MvPolynomial (Fin n ⊕ Tuple k n) ℂ) :=
  Ideal.span (Set.range fun i : Tuple k n =>
    X (Sum.inr i) - rename (fun j => Sum.inl (i j)) f)

theorem main : ∀ (k n : ℕ), k < n → ∀ P : MvPolynomial (Tuple k n) ℂ,
    (∀ f : MvPolynomial (Fin k) ℂ,
      (∀ x : Fin n → ℂ, eval (Lambda f x) P = 0) ↔
        rename Sum.inr P ∈ graphIdeal f n) ∧
    ((∃ f : MvPolynomial (Fin k) ℂ, ∀ x : Fin n → ℂ, eval (Lambda f x) P = 0) ↔
      ∃ c : ℂ, eval (fun _ => c) P = 0) := by sorry

end OMA.S_mo_421176_c2
