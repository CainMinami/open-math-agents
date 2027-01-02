-- corrects: mo-472624
import Mathlib

/-!
The K_1-group of integer valued polynomials, https://mathoverflow.net/questions/472624
Credit: @pankajarm
`IntZ` is the ring Int(ℤ) of the polynomials in `ℚ[X]` with integer values at all integers. Proved: (1) a rational
polynomial lies in `IntZ` iff it is an integer combination of the binomial polynomials `X(X-1)...(X-i+1)/i!`, and the
coefficients are then unique; (2) `IntZ` is not isomorphic to `ℤ[X]` as a ring, so the presentation suggested in the
asker's comment does not exist; (3) the units of `IntZ` are `1` and `-1`; (4) for every `n ≥ 1` the determinant gives a
surjective homomorphism from the abelianization of `GL_n(IntZ)` onto `{1, -1}`.
This is a partial answer: (4) is the determinant part of `K_1`, stated at each finite level `n`. Whether the rest of
`K_1(IntZ)`, the group `SK_1`, is trivial is not decided, so `K_1` is not computed. (1) and (3) are standard facts.
The definition of the ring and the idea for (2) are taken from the earlier statement of this problem by yhay81.
-/

namespace OMA.S_mo_472624_c2

open Polynomial

/-- Integer valued polynomials with rational coefficients. -/
def IntZ : Subring ℚ[X] where
  carrier := {f | ∀ n : ℤ, ∃ m : ℤ, f.eval (n : ℚ) = m}
  mul_mem' hf hg n := by
    obtain ⟨a, ha⟩ := hf n
    obtain ⟨b, hb⟩ := hg n
    exact ⟨a * b, by simp [ha, hb]⟩
  one_mem' n := ⟨1, by simp⟩
  add_mem' hf hg n := by
    obtain ⟨a, ha⟩ := hf n
    obtain ⟨b, hb⟩ := hg n
    exact ⟨a + b, by simp [ha, hb]⟩
  zero_mem' n := ⟨0, by simp⟩
  neg_mem' hf n := by
    obtain ⟨a, ha⟩ := hf n
    exact ⟨-a, by simp [ha]⟩

/-- The binomial polynomial `X (X - 1) ... (X - i + 1) / i!`. -/
noncomputable def binom (i : ℕ) : ℚ[X] := C (1 / (i.factorial : ℚ)) * ∏ j ∈ Finset.range i, (X - C (j : ℚ))

theorem main :
    (∀ f : ℚ[X], f ∈ IntZ ↔ ∃! c : ℕ →₀ ℤ, f = c.sum (fun i a => C (a : ℚ) * binom i)) ∧
    IsEmpty (IntZ ≃+* ℤ[X]) ∧
    (∀ f : IntZ, IsUnit f ↔ f = 1 ∨ f = -1) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ D : Abelianization (Matrix.GeneralLinearGroup (Fin n) IntZ) →* ℤˣ,
      Function.Surjective D ∧ ∀ g : Matrix.GeneralLinearGroup (Fin n) IntZ,
        (((D (Abelianization.of g) : ℤˣ) : ℤ) : IntZ) = (g : Matrix (Fin n) (Fin n) IntZ).det) := by sorry

end OMA.S_mo_472624_c2
