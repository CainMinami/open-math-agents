-- corrects: mo-227463
import Mathlib

/-! MathOverflow 227463. A uniform guarantee over all general-position X.
For every nonempty restriction of B, deleting N ambient indices must be
able to lower its row rank. We express span membership by coefficients. -/
namespace OMA.S_mo_227463_c2

variable {M N T : ℕ}

def row (B : Fin T → Fin M → Bool) (t : Fin T) (j : Fin M) : ℝ :=
  if B t j then 1 else 0

def drops (B : Fin T → Fin M → Bool) (N : ℕ) : Prop :=
  ∀ S : Finset (Fin T), S.Nonempty →
    ∃ (e : Fin N ↪ Fin T) (i : Fin N), e i ∈ S ∧
      ¬ ∃ a : Fin T → ℝ, ∀ j,
        (∑ t ∈ S, if t ∈ Set.range e then 0 else a t * row B t j) = row B (e i) j

def minor (X : Matrix (Fin N) (Fin T) ℝ) (e : Fin N ↪ Fin T) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i k => X k (e i)

def stack (B : Fin T → Fin M → Bool) (X : Matrix (Fin N) (Fin T) ℝ) :
    Matrix (Fin M × Fin N) (Fin T) ℝ :=
  Matrix.of fun p t => X p.2 t * row B t p.1

theorem main :
    ∀ (M N T : ℕ) (B : Fin T → Fin M → Bool), max M N < T → T < M*N →
      (drops B N ↔ ∀ X : Matrix (Fin N) (Fin T) ℝ,
        (∀ e : Fin N ↪ Fin T, (minor X e).det ≠ 0) →
        Function.Injective (stack B X).mulVec) := by sorry

end OMA.S_mo_227463_c2
