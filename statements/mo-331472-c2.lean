-- corrects: mo-331472
import Mathlib

/-!
MathOverflow 331472, at the level of k-points. In coordinates [X:Y] the
section F of O(n) is represented by F(X,1), with a zero of multiplicity
n - deg F(X,1) at [1:0]. Thus the complete linear system is the
projectivization of the space of polynomials of degree at most n.
-/
namespace OMA.S_mo_331472_c2
open Polynomial
noncomputable section

variable (k : Type) [Field k] (n : ℕ)

abbrev P1 (K : Type) := Option K

def coords : P1 k → Fin 2 → k
  | none => ![1, 0]
  | some a => ![a, 1]

/-- PGL₂ in its permutation representation on the projective line. -/
def PGL2 := {g : Equiv.Perm (P1 k) //
  ∃ A : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k), ∀ p : P1 k,
    ∃ c : kˣ, A (coords k p) = (c : k) • coords k (g p)}

abbrev LinearSystem := Projectivization k (degreeLE k n)
abbrev DivN (K : Type) (d : ℕ) := {D : Multiset (P1 K) // D.card = d}

/-- Embeddings are ordered tuples off the weak diagonal. -/
abbrev Config (K : Type) (d : ℕ) := Fin d ↪ P1 K

def forgetOrder (x : Config k n) : Multiset (P1 k) :=
  (Finset.univ.map x).val

def relabel (x : Config k n) (σ : Equiv.Perm (Fin n)) : Config k n :=
  σ.toEmbedding.trans x

def move (g : PGL2 k) (x : Config k n) : Config k n :=
  x.trans g.val.toEmbedding

/-- The orbit quotient of labelled configurations, i.e. M₀,ₙ for n ≥ 3. -/
def orbit (x y : Config k n) : Prop := ∃ g : PGL2 k, move k n g x = y

abbrev M0n := Quot (orbit k n)

def mark (x : Config k n) : M0n k n := Quot.mk _ x

/-- The full divisor correspondence restricts to the symmetric quotient
on the reduced locus. Ordering the distinct roots recovers configurations.
Modulo projective changes of coordinates, forgetting the labels amounts
to taking the permutation quotient of M₀,ₙ. -/
theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ),
    ∃ (e : LinearSystem k n ≃ DivN k n) (f : Config k n → LinearSystem k n),
      (∀ (p : degreeLE k n) (hp : p ≠ 0),
        (e (Projectivization.mk k p hp)).val =
          p.val.roots.map some + Multiset.replicate (n - p.val.natDegree) none) ∧
      (∀ x, (e (f x)).val = forgetOrder k n x) ∧
      (∀ L, (∃ x, f x = L) ↔ (e L).val.Nodup) ∧
      (∀ x y, f x = f y ↔ ∃ σ, relabel k n x σ = y) ∧
      (∀ x y, mark k n x = mark k n y ↔ orbit k n x y) ∧
      (∀ x y, (∃ g : PGL2 k, (e (f x)).val.map g.val = (e (f y)).val) ↔
        ∃ σ, mark k n (relabel k n x σ) = mark k n y) := by sorry

end
end OMA.S_mo_331472_c2
