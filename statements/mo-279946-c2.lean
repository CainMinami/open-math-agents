-- corrects: mo-279946
import Mathlib

/-!
MathOverflow 279946. We test the proposed exact mean of one.
The coefficient box is uniform, conditioned on irreducibility.
The root enumeration is specified by complete factorization and the
nonnegative singular value by the least eigenvalue of the Gram matrix.
-/
namespace OMA.S_mo_279946_c2
open Polynomial Matrix
open scoped Classical
noncomputable section

def poly {n : ℕ} (a : Fin n → ℤ) : ℤ[X] :=
  X ^ n + ∑ i, C (a i) * X ^ i.val

def samples (n H : ℕ) : Finset (Fin n → ℤ) :=
  (Finset.Icc (fun _ => -(H : ℤ)) (fun _ => (H : ℤ))).filter
    (fun a => Irreducible (poly a))

def gramRoot {n : ℕ} (z : Fin n → ℂ) (t : ℝ) : Prop :=
  let V := vandermonde z
  (V.conjTranspose * V - (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0

theorem main : ∀ n H : ℕ, 0 < n → 0 < H → (samples n H).Nonempty →
    ∃ (z : (Fin n → ℤ) → Fin n → ℂ) (s : (Fin n → ℤ) → ℝ),
      (∀ a ∈ samples n H,
        (poly a).map (Int.castRingHom ℂ) = ∏ i, (X - C (z a i)) ∧
        0 ≤ s a ∧ IsLeast {t : ℝ | gramRoot (z a) t} (s a ^ 2)) ∧
      (∑ a ∈ samples n H, s a) / (samples n H).card = 1 := by sorry

end
end OMA.S_mo_279946_c2
