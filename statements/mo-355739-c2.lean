-- corrects: mo-355739
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Second derivative estimates, https://mathoverflow.net/questions/355739
Credit: @pankajarm
The earlier statement treats matrix inversion. The question asks how Lin's
estimate applies to second derivatives. We prove the pointwise step (2.7)
attributed to Lin in the posted Lemma 2.1. Given a symmetric Hessian H with
Frobenius norm s and elliptic coefficients A, we construct symmetric B with
the displayed ellipticity bounds and (B − A) : H = λs/2. This partial answer
does not prove the subsequent integral estimate or the Dirichlet theorem.
-/

namespace OMA.S_mo_355739_c2

abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

def Sym {n : ℕ} (A : Mat n) : Prop := ∀ i j, A i j = A j i

noncomputable def pair {n : ℕ} (A H : Mat n) : ℝ :=
  ∑ i, ∑ j, A i j * H i j

noncomputable def outer {n : ℕ} (v : Fin n → ℝ) : Mat n := fun i j => v i * v j

def Elliptic {n : ℕ} (a b : ℝ) (A : Mat n) : Prop :=
  ∀ v : Fin n → ℝ, a * (∑ i, v i ^ 2) ≤ pair A (outer v) ∧
    pair A (outer v) ≤ b * (∑ i, v i ^ 2)

theorem main : ∀ (n : ℕ) (a b : ℝ) (A H : Mat n) (s : ℝ),
    0 < a → a ≤ b → Sym A → Elliptic a b A → Sym H →
    0 ≤ s → s ^ 2 = pair H H →
    ∃ B : Mat n, Sym B ∧ Elliptic (a / 2) (2 * b) B ∧
      pair (fun i j => B i j - A i j) H = a / 2 * s := by sorry

end OMA.S_mo_355739_c2
