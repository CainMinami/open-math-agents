import OMAStatements.S_mo_349741_c2
import Mathlib

namespace W1_349741

open OMA.S_mo_349741_c2 MvPolynomial

lemma odd_cast (m : ℕ) : (((2 * m + 1 : ℕ)) : ZMod 2) = 1 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  push_cast
  rw [h2]
  ring

/-- in rank `2m+2` the top class has `Sq² c_{2m+2} = c₁ c_{2m+2}` since `c_{2m+3} = 0`. -/
lemma sq2_top (m : ℕ) :
    sq2 (2 * m + 2) (X ⟨2 * m + 1, by omega⟩) = X ⟨0, by omega⟩ * X ⟨2 * m + 1, by omega⟩ := by
  have h0 : 0 < 2 * m + 2 := by omega
  have h2 : ¬ (2 * m + 1 + 1 < 2 * m + 2) := by omega
  simp only [sq2, MvPolynomial.mkDerivation_X, wu, dif_pos h0]
  rw [dif_neg h2]
  simp

/-- in rank `n > 2m+2`, `Sq² c_{2m+2} = c₁ c_{2m+2} + c_{2m+3}` since `2m+1` is odd. -/
lemma sq2_mid (m n : ℕ) (hn : 2 * m + 2 < n) :
    sq2 n (X ⟨2 * m + 1, by omega⟩) =
      X ⟨0, by omega⟩ * X ⟨2 * m + 1, by omega⟩ + X ⟨2 * m + 2, hn⟩ := by
  have h0 : 0 < n := by omega
  have h2 : 2 * m + 1 + 1 < n := by omega
  simp only [sq2, MvPolynomial.mkDerivation_X, wu, dif_pos h0]
  rw [dif_pos h2]
  have hv : ((⟨2 * m + 1, by omega⟩ : Fin n).val : ZMod 2) = 1 := odd_cast m
  rw [hv, one_smul]

lemma no_factor (m n : ℕ) (hn : 2 * m + 2 < n) (g : H n) :
    g * X ⟨2 * m + 1, by omega⟩ ≠ X ⟨0, by omega⟩ * X ⟨2 * m + 1, by omega⟩ + X ⟨2 * m + 2, hn⟩ := by
  intro h
  -- kill `c_{2m+2}` by evaluating it at `0`
  let e : Fin n → H n := fun i => if i.val = 2 * m + 1 then 0 else X i
  have := congrArg (MvPolynomial.aeval (R := ZMod 2) e) h
  simp only [map_mul, map_add, MvPolynomial.aeval_X, e] at this
  simp at this
  exact MvPolynomial.X_ne_zero _ this.symm

end W1_349741

open W1_349741 in
theorem OMA.solution : type_of% @OMA.S_mo_349741_c2.main := by
  intro m n hn ⟨f, hf1, hf⟩
  have key := hf (MvPolynomial.X ⟨2 * m + 1, by omega⟩)
  rw [sq2_top, map_mul, hf1, sq2_mid m n hn] at key
  exact no_factor m n hn (f (MvPolynomial.X ⟨0, by omega⟩)) key
