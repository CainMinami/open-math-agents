-- corrects: mo-219703
import Mathlib

namespace OMA.S_mo_219703_c2

noncomputable section

def quad {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ) : ℝ :=
  dotProduct p (M.mulVec p)

def score {d n r : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (a : Fin r → ℝ) (p : Fin d → ℝ) : ℝ :=
  Real.log (∑ k, Real.exp (-(∑ i, Real.log (1 + a i * quad (A k) p))))

/-!
Maximizing the composite objective by a nonconvex quadratically constrained
quadratic program (QCQP). The displayed problem uses b = a. Separate positive
coefficients also cover the two sequences mentioned in the text.

For each summand, x stores its quadratic form and u stores successive reciprocal
products. All auxiliary variables are real. The constraints below have degree
at most two, including the last equality defining the linear objective t.
-/

variable {d n r m : ℕ}

def feasible (C : Fin m → Matrix (Fin d) (Fin d) ℝ) (β : Fin m → ℝ)
    (p : Fin d → ℝ) : Prop :=
  ∀ j, quad (C j) p ≤ β j

def chain (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (a : Fin r → ℝ)
    (p : Fin d → ℝ) (x : Fin n → ℝ) (u : Fin n → Fin (r+1) → ℝ) : Prop :=
  ∀ k, x k = quad (A k) p ∧ u k 0 = 1 ∧
    ∀ i : Fin r, u k i.succ * (1 + a i * x k) = u k i.castSucc

def lifted (A B : Fin n → Matrix (Fin d) (Fin d) ℝ) (a b : Fin r → ℝ)
    (C : Fin m → Matrix (Fin d) (Fin d) ℝ) (β : Fin m → ℝ)
    (p : Fin d → ℝ) (t : ℝ) : Prop :=
  feasible C β p ∧ ∃ x y u v, chain A a p x u ∧ chain B b p y v ∧
    t * (∑ k, v k (Fin.last r)) = ∑ k, u k (Fin.last r)

end

/-- Maximize t over the QCQP and project onto p. The graph identity also
allows threshold searches when a finite maximum is not attained. -/
theorem main :
    ∀ (d n r m : ℕ) (A B : Fin n → Matrix (Fin d) (Fin d) ℝ)
      (a b : Fin r → ℝ) (C : Fin m → Matrix (Fin d) (Fin d) ℝ) (β : Fin m → ℝ),
    0 < n → (∀ k, (A k).PosSemidef) → (∀ k, (B k).PosSemidef) →
    (∀ j, (C j).PosSemidef) → (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    (∀ p t, lifted A B a b C β p t ↔
      feasible C β p ∧ t = Real.exp (score A a p - score B b p)) ∧
    (∀ p, (feasible C β p ∧ ∀ q, feasible C β q →
        score A a q - score B b q ≤ score A a p - score B b p) ↔
      ∃ t, lifted A B a b C β p t ∧
        ∀ q s, lifted A B a b C β q s → s ≤ t) := by sorry

end OMA.S_mo_219703_c2
