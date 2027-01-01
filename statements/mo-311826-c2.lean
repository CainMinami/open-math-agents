-- corrects: mo-311826
import Mathlib

/-!
MathOverflow 311826. We distinguish the quotient group A from the coefficient
ring R and take M = R with trivial action. We give a necessary and sufficient
criterion for the prescribed correspondence to extend to a graded R-algebra
isomorphism when the product side is generated over R by degree one.
We specify the cup products by their inhomogeneous cocycle formula.
-/

namespace OMA.S_mo_311826_c2

open groupCohomology

variable (R G : Type) [CommRing R] [Group G]

abbrev coeff := Rep.trivial R G R
abbrev H (n : ℕ) := ↥(groupCohomology (coeff R G) n)
abbrev Z1 := ↥(cocycles₁ (coeff R G))

noncomputable def scalarClass (r : R) : H R G 0 :=
  (H0IsoOfIsTrivial (coeff R G)).inv r

noncomputable def firstClass (x : Z1 R G) : H R G 1 :=
  H1π (coeff R G) x

structure Cup where
  mul : ∀ p q, H R G p → H R G q → H R G (p + q)
  formula : ∀ (p q : ℕ) (x : cocycles (coeff R G) p) (y : cocycles (coeff R G) q),
    ∃ z : cocycles (coeff R G) (p + q),
      (∀ t : Fin (p + q) → G,
        iCocycles (coeff R G) (p + q) z t =
          (iCocycles (coeff R G) p x (fun i => t (Fin.castAdd q i)) : R) *
          (iCocycles (coeff R G) q y (fun i => t (Fin.natAdd p i)) : R)) ∧
      π (coeff R G) (p + q) z =
        mul p q (π (coeff R G) p x) (π (coeff R G) q y)

/-- Homogeneous expressions with degree-one variables and constant coefficients. -/
inductive Expr (K X : Type) : ℕ → Type
  | const (r : K) : Expr K X 0
  | gen (x : X) : Expr K X 1
  | zero (n : ℕ) : Expr K X n
  | sub {n} : Expr K X n → Expr K X n → Expr K X n
  | cup {p q} : Expr K X p → Expr K X q → Expr K X (p + q)

variable {R G} {X : Type}

noncomputable def eval (c : Cup R G) (v : X → H R G 1) :
    ∀ {n}, Expr R X n → H R G n
  | _, .const r => scalarClass R G r
  | _, .gen x => v x
  | _, .zero _ => 0
  | _, .sub a b => eval c v a - eval c v b
  | _, .cup a b => c.mul _ _ (eval c v a) (eval c v b)

def Generates (c : Cup R G) (v : X → H R G 1) : Prop :=
  ∀ n, Function.Surjective (eval c v (n := n))

variable {E : Type} [Group E]

def Extends (c : Cup R G) (d : Cup R E) (f : H R G 1 ≃+ H R E 1) : Prop :=
  ∃ F : ∀ n, H R G n ≃+ H R E n,
    (∀ r, F 0 (scalarClass R G r) = scalarClass R E r) ∧
    (∀ x, F 1 x = f x) ∧
    ∀ p q x y, F (p + q) (c.mul p q x y) = d.mul p q (F p x) (F q y)

theorem main : ∀ (A B E R : Type) [Group A] [CommGroup B] [Group E] [CommRing R]
    (S : GroupExtension B E A)
    (central : ∀ b e, S.inl b * e = e * S.inl b)
    (nonsplit : IsEmpty S.Splitting)
    (c : Cup R (A × B)) (d : Cup R E)
    (f : H R (A × B) 1 ≃+ H R E 1) (g : Z1 R (A × B) ≃ Z1 R E)
    (compat : ∀ x, f (firstClass R (A × B) x) = firstClass R E (g x))
    (gen : Generates c (firstClass R (A × B))),
    Extends c d f ↔
      Generates d (firstClass R E ∘ g) ∧
      ∀ n (a : Expr R (Z1 R (A × B)) n),
        eval c (firstClass R (A × B)) a = 0 ↔ eval d (firstClass R E ∘ g) a = 0 := by
  sorry

end OMA.S_mo_311826_c2
