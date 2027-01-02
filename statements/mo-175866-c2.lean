-- corrects: mo-175866
import Mathlib

/-!
# Streaming Cholesky columns from observations

For MathOverflow 175866, samples are columns. Use the unbiased covariance.
At each step keep the first remaining row as pivot, emit the column of
projections, and subtract each projection from its row. A zero pivot emits
zeros. The residual can overwrite the input row by row. The active part of
each output column is a vector, with implicit leading zeros. The recursion
below specifies the entries of this stream, with the residual shared for
the entire tail. No covariance entries are needed by the algorithm.
-/

namespace OMA.S_mo_175866_c2

noncomputable section

abbrev Rows (d n : ℕ) := Fin d → Fin n → ℝ

def centered {d n : ℕ} (P : Rows d n) : Rows d n :=
  fun i k => P i k - (∑ t, P i t) / (n : ℝ)

def direction {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  (Real.sqrt (x ⬝ᵥ x))⁻¹ • x

def project {n : ℕ} (q x : Fin n → ℝ) : Fin n → ℝ :=
  x - (x ⬝ᵥ q) • q

def step {d n : ℕ} (X : Rows (d+1) n) : (Fin (d+1) → ℝ) × Rows d n :=
  let q := direction (X 0)
  (fun i => X i ⬝ᵥ q, fun i => project q (X i.succ))

def columns {n : ℕ} : (d : ℕ) → Rows d n → Fin d → Fin d → ℝ
  | 0, _ => Fin.elim0
  | d+1, X =>
    let s := step X
    let tail := columns d s.2
    Fin.cons s.1 (fun j => Fin.cons 0 (tail j))

def factor {d n : ℕ} (P : Rows d n) (i j : Fin d) : ℝ :=
  columns d (centered P) j i / Real.sqrt ((n : ℝ) - 1)

theorem main :
    ∀ (d n : ℕ), 2 ≤ n → ∀ (P : Rows d n),
      (∀ i j, i < j → factor P i j = 0) ∧
      (∀ i, 0 ≤ factor P i i) ∧
      (∀ i j, (∑ k, factor P i k * factor P j k) =
        (∑ t, centered P i t * centered P j t) / ((n : ℝ) - 1)) := by
  sorry

end

end OMA.S_mo_175866_c2
