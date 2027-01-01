-- corrects: mo-280908
import Mathlib

/-!
For n+3 labelled complex projective points the three distinguished labels
are normalized to infinity, zero and one. The remaining n cross-ratios
form a tuple. Relabelling acts on realizable tuples by the explicit
rational formula obtained by taking brackets of the normalized lifts.
Source: https://mathoverflow.net/questions/280908
-/
namespace OMA.S_mo_280908_c2

abbrev Label (n : ℕ) := Option (Option (Option (Fin n)))
abbrev Point := ℂ × ℂ
variable {n : ℕ}

def bracket (u v : Point) : ℂ := u.1 * v.2 - u.2 * v.1

def Distinct (p : Label n → Point) : Prop :=
  ∀ i j, i ≠ j → bracket (p i) (p j) ≠ 0

noncomputable def ratios (p : Label n → Point) (i : Fin n) : ℂ :=
  let x := p (some (some (some i)))
  let a := p none
  let b := p (some none)
  let c := p (some (some none))
  (bracket x b * bracket c a) / (bracket x a * bracket c b)

def frame (z : Fin n → ℂ) : Label n → Point
  | none => (1, 0)
  | some none => (0, 1)
  | some (some none) => (1, 1)
  | some (some (some i)) => (z i, 1)

abbrev Tuples (n : ℕ) := {z : Fin n → ℂ // ∃ p, Distinct p ∧ ratios p = z}

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ action : Equiv.Perm (Label n) →* Equiv.Perm (Tuples n),
      ∀ (σ : Equiv.Perm (Label n)) (z : Tuples n),
        (action σ z).val = ratios (frame z.val ∘ σ.symm) ∧
        ∀ p, Distinct p → ratios p = z.val →
          (action σ z).val = ratios (p ∘ σ.symm) := by sorry

end OMA.S_mo_280908_c2
