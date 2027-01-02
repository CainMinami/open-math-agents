-- corrects: mo-446499
import Mathlib

/-!
For a Hermitian Gram matrix H of arbitrary signature, B encodes the
antilinear map J(v) = B conj(v). Compatibility says J² = id and
h(Jv,Jw) = conj(h(v,w)). The formula for the automorphism is J A J.
The flag special selects SU(H) when true and U(H) when false.
-/
namespace OMA.S_mo_446499_c2
open Matrix
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}
noncomputable def bar : M n →+* M n := (starRingEnd ℂ).mapMatrix
def Compatible (H B : M n) : Prop :=
  B * bar B = 1 ∧ star B * H * B = bar H

def G (H : M n) (special : Bool) : Subgroup (M n)ˣ where
  carrier := {a | star (a.val) * H * a.val = H ∧ (special = true → a.val.det = 1)}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨ha, da⟩ ⟨hb, db⟩
    change star (a.val * b.val) * H * (a.val * b.val) = H ∧ _
    constructor
    · rw [star_mul, mul_assoc, mul_assoc, ← mul_assoc H, ← mul_assoc (star a.val), ← mul_assoc (star a.val), ha, ← mul_assoc, hb]
    · intro h
      simp [det_mul, da h, db h]
  inv_mem' := by
    rintro a ⟨ha, da⟩
    constructor
    · change star a.inv * H * a.inv = H
      calc
        _ = star a.inv * (star a.val * H * a.val) * a.inv := by rw [ha]
        _ = H := by rw [← mul_assoc, ← mul_assoc, ← star_mul, a.val_inv, star_one,
          one_mul, mul_assoc, a.val_inv, mul_one]
    · intro h
      have e := congrArg Matrix.det a.val_inv
      rw [det_mul, da h, one_mul, det_one] at e
      exact e

theorem main : ∀ (n : ℕ), 3 ≤ n → ∀ H : M n, H.IsHermitian → H.det ≠ 0 →
    (∃ B, Compatible H B) ∧
    ∀ B, Compatible H B → ∀ special : Bool, ∃ σ : MulAut (G H special),
      (∀ a, (σ a).val.val = B * bar a.val.val * bar B) ∧
      Function.Involutive σ ∧ ¬ ∃ g, ∀ a, σ a = g * a * g⁻¹ := by sorry
end OMA.S_mo_446499_c2
