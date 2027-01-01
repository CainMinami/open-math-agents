-- corrects: mo-308840
import Mathlib

namespace OMA.S_mo_308840_c2

noncomputable section

variable {n r : ℕ}

def power (p : ℕ) (x : Fin n → ℝ) : ℝ := ∑ i, |x i| ^ p

abbrev Grid (r p : ℕ) := Fin r → Fin (p + 1)

def samples (p : ℕ) (X : Submodule ℝ (Fin n → ℝ)) (v : Fin r → X)
    (a : Grid r p) : ℝ :=
  power p (↑(∑ i, ((a i).val : ℝ) • v i) : Fin n → ℝ)

/-- The error of the best uniform fit to a rational table on the integer grid
{0,...,p}^r, using r vectors in the radius R ball of X. -/
def error (p R : ℕ) (X : Submodule ℝ (Fin n → ℝ)) (q : Grid r p → ℚ) : ℝ :=
  Metric.infDist (fun a => (q a : ℝ))
    (samples p X '' {v : Fin r → X | ∀ i, power p (v i).val ≤ (R : ℝ) ^ p})

/-- A countable numerical classification for even p. Each space is tested
independently against the same rational tables. Only tuples of length dim X
are needed. No identification of the two spaces enters the invariants.
Source https://mathoverflow.net/questions/308840 -/
theorem main :
    ∀ (n p : ℕ) (X Y : Submodule ℝ (Fin n → ℝ)), 0 < p → Even p →
      ((∃ U : X ≃ₗ[ℝ] Y, ∀ x : X, power p x.val = power p (U x).val) ↔
        Module.finrank ℝ X = Module.finrank ℝ Y ∧
        ∀ (R : ℕ) (q : Grid (Module.finrank ℝ X) p → ℚ),
          error p R X q = error p R Y q) := by sorry

end
end OMA.S_mo_308840_c2
