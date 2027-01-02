-- corrects: mo-288605
import Mathlib

/-!
MathOverflow 288605, https://mathoverflow.net/questions/288605
We take largest magnitudes over all square restrictions. The empty minor
has value one and does not affect either maximum for nonempty sign matrices.
The bounds imply that bounded p forces bounded rank and bounded d.
The two maxima also measure projected parallelotope volume and absolute
imbalance between positive and negative perfect matchings, respectively.
-/
namespace OMA.S_mo_288605_c2
open Matrix MeasureTheory
noncomputable section

def values {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (f : ∀ {s : ℕ}, Matrix (Fin s) (Fin s) ℝ → ℝ) : Set ℝ :=
  {x | ∃ (s : ℕ) (u : Fin s ↪ Fin m) (v : Fin s ↪ Fin n), f (A.submatrix u v) = x}

def boxVolume {s : ℕ} (B : Matrix (Fin s) (Fin s) ℝ) : ℝ :=
  (volume (B.toLin' '' Set.Icc (0 : Fin s → ℝ) 1)).toReal

open scoped Classical in
def imbalance {s : ℕ} (B : Matrix (Fin s) (Fin s) ℝ) : ℝ :=
  |((Finset.univ.filter fun σ : Equiv.Perm (Fin s) =>
      (∏ i, B (σ i) i) = 1).card : ℝ) -
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin s) =>
      (∏ i, B (σ i) i) = -1).card : ℝ)|

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
    (∀ i j, A i j = 1 ∨ A i j = -1) →
    ∀ (r : ℕ) (d p : ℝ), A.rank = r →
    IsGreatest (values A (fun B => |B.det|)) d →
    IsGreatest (values A (fun B => |B.permanent|)) p →
    d ≤ (r.factorial : ℝ) ∧
    (∀ k : ℕ, (2^k * (k-1) < r ∨ ((2^k * (k-1)).factorial : ℝ) < d) →
      (k.factorial : ℝ) ≤ p) ∧
    IsGreatest (values A boxVolume) d ∧ IsGreatest (values A imbalance) p := by sorry
end
end OMA.S_mo_288605_c2
