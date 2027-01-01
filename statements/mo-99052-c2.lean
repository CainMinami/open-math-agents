-- corrects: mo-99052
import Mathlib

/-!
# Image under coordinatewise squaring
https://mathoverflow.net/questions/99052

Use homogeneous coordinates over an algebraically closed field. V may contain
one or several nonzero representatives per projective point. Vanishing on
all scalar multiples encodes the entire homogeneous ideal, including sums
of forms of different degrees. The result works even for nonclosed sets.

To compute generators, use target variables Y and source variables X.
Write each squarefree monomial X^s times f_i in the basis X^t over K[X²]
by grouping exponents modulo two. With Y = X² these columns, together
with the negative unit column at t = ∅, give a polynomial matrix with
2^(n+1) rows. Compute its syzygies and keep their first entries.
The defining identity below expresses the row equations simultaneously.
-/

namespace OMA.S_mo_99052_c2
open MvPolynomial
noncomputable section

variable {K : Type} [Field K] {n r : ℕ}

abbrev Poly (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin (n+1)) K

def vanishing (V : Set (Fin (n+1) → K)) : Ideal (Poly K n) where
  carrier := {p | ∀ x ∈ V, ∀ a : K, eval (fun j => a * x j) p = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq x hx a
    rw [map_add, hp x hx a, hq x hx a, add_zero]
  smul_mem' := by
    intro c p hp x hx a
    rw [smul_eq_mul, map_mul, hp x hx a, mul_zero]

def square (x : Fin (n+1) → K) := fun j => x j ^ 2

def pull : Poly K n →+* Poly K n := eval₂Hom C (fun j => X j ^ 2)

def sf (s : Finset (Fin (n+1))) : Poly K n := ∏ j ∈ s, X j

abbrev Vec (K : Type) [Field K] (n r : ℕ) :=
  Poly K n × (Fin r → Finset (Fin (n+1)) → Poly K n)

def relations (f : Fin r → Poly K n) : Submodule (Poly K n) (Vec K n r) where
  carrier := {v | pull v.1 = ∑ i, (∑ s, pull (v.2 i s) * sf s) * f i}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    change pull u.1 = _ at hu
    change pull v.1 = _ at hv
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      map_add, hu, hv, add_mul, Finset.sum_add_distrib]
  smul_mem' := by
    intro c v hv
    change pull v.1 = _ at hv
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, map_mul, hv, mul_assoc, ← Finset.mul_sum]

theorem main : ∀ {K : Type} [Field K] [IsAlgClosed K] {n r : ℕ}
    (V : Set (Fin (n+1) → K)) (_ : (0 : Fin (n+1) → K) ∉ V)
    (f : Fin r → Poly K n) (_ : ∀ i, ∃ d, (f i).IsHomogeneous d),
    vanishing V = Ideal.span (Set.range f) →
    (relations f).FG ∧
    ∀ G : Finset (Vec K n r), Submodule.span (Poly K n) (↑G : Set (Vec K n r)) = relations f →
      vanishing (square '' V) = Ideal.span (Prod.fst '' (↑G : Set (Vec K n r))) := by sorry

end
end OMA.S_mo_99052_c2
