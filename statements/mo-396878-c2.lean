-- corrects: mo-396878
import Mathlib

/-!
For https://mathoverflow.net/questions/396878 we seek a nonzero complex tuple.
Only real rescaling is used. Products retain their order and may contain
quaternion constants anywhere. Degrees alone cannot determine existence.
The second criterion uses finite tests at every positive integer resolution.
The annulus bounds both integer components of each grid numerator by 3m.
-/
namespace OMA.S_mo_396878_c2
noncomputable section

abbrev H := Quaternion ℝ
abbrev Point (n : ℕ) := Fin (n+1) → ℂ

inductive Poly (n : ℕ) : ℕ → Type
  | C (a : H) : Poly n 0
  | X (i : Fin (n+1)) : Poly n 1
  | add {d : ℕ} (p q : Poly n d) : Poly n d
  | mul {d e : ℕ} (p : Poly n d) (q : Poly n e) : Poly n (d+e)

variable {n d : ℕ}

def Poly.eval {d : ℕ} : Poly n d → Point n → H
  | .C a, _ => a
  | .X i, x => Quaternion.ofComplex (x i)
  | .add p q, x => p.eval x + q.eval x
  | .mul p q, x => p.eval x * q.eval x

def Poly.bound {d : ℕ} : Poly n d → ℝ
  | .C a => ‖a‖
  | .X _ => 3
  | .add p q => p.bound + q.bound
  | .mul p q => p.bound * q.bound

def Poly.lip {d : ℕ} : Poly n d → ℝ
  | .C _ => 0
  | .X _ => 1
  | .add p q => p.lip + q.lip
  | .mul p q => p.lip * q.bound + p.bound * q.lip

abbrev System (D : Fin n → ℕ) := (i : Fin n) → Poly n (D i)

def Solvable {D : Fin n → ℕ} (P : System D) : Prop :=
  ∃ x : Point n, x ≠ 0 ∧ ∀ i, (P i).eval x = 0

def lattice (a b : Fin (n+1) → ℤ) : Point n := fun i => ⟨a i, b i⟩

def GridTest {D : Fin n → ℕ} (P : System D) (m : ℕ) : Prop :=
  ∃ a b : Fin (n+1) → ℤ,
    let y := (m : ℝ)⁻¹ • lattice a b
    1 ≤ ‖y‖ ∧ ‖y‖ ≤ 3 ∧ ∀ i, ‖(P i).eval y‖ ≤ (P i).lip * (m : ℝ)⁻¹

theorem main :
    (∀ (n : ℕ) (_ : 0 < n) (D : Fin n → ℕ), (∀ i, 0 < D i) →
      ∃ P Q : System D, Solvable P ∧ ¬ Solvable Q) ∧
    (∀ (n : ℕ) (D : Fin n → ℕ) (P : System D),
      Solvable P ↔ ∀ m : ℕ, 0 < m → GridTest P m) := by sorry

end
end OMA.S_mo_396878_c2
