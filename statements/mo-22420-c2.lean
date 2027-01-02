-- corrects: mo-22420
import Mathlib

/-!
A direct finite sum for the entire family in https://mathoverflow.net/questions/22420.
The mathematical computation is addressed here, independently of bibliographic priority.
Reflection at -1 allows unrestricted weighted words in three letters.
-/
namespace OMA.S_mo_22420_c2

variable {R : Type} [CommRing R]

def base (n k : ℕ) : Matrix (Fin n) (Fin n) R := Matrix.of fun i j =>
  if k ≤ i.val + j.val ∧ (i.val + j.val - k) % 2 = 0 ∧
    i.val ≤ j.val + k ∧ j.val ≤ i.val + k then 1 else 0

def H (n : ℕ) (c : R) (p : ℕ) : ℕ → Matrix (Fin n) (Fin n) R :=
  Nat.rec (fun k => base n k)
    (fun _ ih k => Nat.casesOn k (c • ih 0 + ih 1)
      (fun t => ih t + c • ih (t + 1) + ih (t + 2))) p

def band (i j : ℕ) (z : ℤ) : R :=
  if 0 ≤ z ∧ z.toNat ≤ i + j ∧ (i + j - z.toNat) % 2 = 0 ∧
    i ≤ j + z.toNat ∧ j ≤ i + z.toNat then 1 else 0

def step (a : Fin 3) : ℤ := (a.val : ℤ) - 1

def walk (c : R) (p i j : ℕ) (z : ℤ) : R :=
  ∑ w : Fin p → Fin 3,
    (∏ t, if w t = 1 then c else 1) *
      (band i j (z + ∑ t, step (w t)) - band i j (-2 - (z + ∑ t, step (w t))))

theorem main : ∀ (R : Type) [CommRing R] (n p k : ℕ) (c : R),
    (H n c p k).det =
      if 0 < n ∧ n + p ≤ k then 0 else
        ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
          ∏ i, walk c p (σ i).val i.val k := by sorry

end OMA.S_mo_22420_c2
