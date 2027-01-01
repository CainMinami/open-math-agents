-- corrects: mo-500081
import Mathlib

/-!
MathOverflow 500081. Each degree uses its own invertible matrix of row forms.
The test uses the first syzygy module of the whole family. It asks whether
its generators reduce to zero modulo the explicit pairwise Koszul relations.
Writing the alternating matrix as B - Bᵀ also enforces zero diagonal in
characteristic two. The criterion applies over any nonzero commutative ring,
including every field and ℤ.
-/
namespace OMA.S_mo_500081_c2

abbrev Poly (R : Type) [CommRing R] (n : ℕ) := MvPolynomial (Fin n) R

noncomputable def mixed {R : Type} [CommRing R] {n : ℕ}
    (A : Fin n → Matrix.GeneralLinearGroup (Fin n) R) (i : Fin n) : Poly R n :=
  ∑ t ∈ Finset.univ.powersetCard (i.val + 1),
    ∏ j ∈ t, ∑ k, MvPolynomial.C ((A i).val j k) * MvPolynomial.X k

def KoszulTest {S : Type} [CommRing S] {n : ℕ} (f : Fin n → S) : Prop :=
  ∀ a : Fin n → S, ∑ i, a i * f i = 0 →
    ∃ B : Fin n → Fin n → S, ∀ i, a i = ∑ j, (B i j - B j i) * f j

theorem main : ∀ (R : Type) [CommRing R] [Nontrivial R] (n : ℕ)
    (A : Fin n → Matrix.GeneralLinearGroup (Fin n) R),
    RingTheory.Sequence.IsRegular (Poly R n) (List.ofFn (mixed A)) ↔
      KoszulTest (mixed A) := by
  sorry
end OMA.S_mo_500081_c2
