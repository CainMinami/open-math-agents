-- corrects: mo-436687
import Mathlib

/-!
https://mathoverflow.net/questions/436687
There are k+1 variables, so even k=0 means one variable. Restriction to the
first coordinate axis gives a width obstruction. The consecutive powers
attain it for every degree budget, including the proposed affine bound.
-/
namespace OMA.S_mo_436687_c2
open MvPolynomial

abbrev Col (F : Type) [Field F] (n k : ℕ) :=
  Matrix (Fin n) (Fin 1) (MvPolynomial (Fin (k+1)) F)

def Fits {F : Type} [Field F] {n k : ℕ} (c : Col F n k) (d w : ℕ) : Prop :=
  ∃ r ≤ w, ∃ (a : Matrix (Fin n) (Fin r) (MvPolynomial (Fin (k+1)) F))
    (b : Col F r k), a * b = c ∧ ∀ i j, (a i j).totalDegree ≤ d

noncomputable def axis (F : Type) [Field F] (k : ℕ) :=
  (Polynomial.mapRingHom (eval (fun _ : Fin k => (0 : F)))).comp
    (finSuccEquiv F k).toRingEquiv.toRingHom

noncomputable def powers (F : Type) [Field F] (n k : ℕ) : Col F n k :=
  Matrix.of fun i _ => X 0 ^ i.val

theorem main :
    ∀ (F : Type) [Field F] (n k : ℕ), k+1 < n →
    (∀ (c : Col F n k) (d w : ℕ),
      LinearIndependent F (fun i => axis F k (c i 0)) →
      Fits c d w → n ≤ w * (d+1)) ∧
    (∀ i j, degreeOf j (powers F n k i 0) < n) ∧
    (∀ d w, Fits (powers F n k) d w ↔ n ≤ w * (d+1)) ∧
    (2 * (k+1) < n → ¬ Fits (powers F n k) 1 (k+1)) := by sorry

end OMA.S_mo_436687_c2
