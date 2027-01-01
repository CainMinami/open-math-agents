-- corrects: mo-480024
import Mathlib

/-!
Action (of a graded monoid) required, https://mathoverflow.net/questions/480024
Credit: @pankajarm

The question: for graded monoids M, N and a graded homomorphism φ : ⊔ M_p × N_p → ⊔ N_p, each φ_p being an action in the example, which
known action-like structure is this? This is a partial answer: one such structure is a lax monoidal functor to sets.
Setting (`Interchange`): M is a graded monoid, each M_p is also a monoid under a second product `star`, and the two products satisfy the
interchange law, as for M_p = S(p) with concatenation. Then M gives a monoidal category `Cat S`: objects are the degrees p ∈ ℕ,
the endomorphisms of p are M_p, there are no other morphisms, composition is `star` and tensor is the product of M.
For a graded monoid N with an action of every monoid M_p on N_p (`DegreewiseAction`), `functor A` is the functor p ↦ N_p.
`main` proves: φ_{p+q}(m m', n n') = φ_p(m, n) φ_q(m', n') holds for all p, q if and only if the product N_p × N_q → N_{p+q} and the
unit 1 ∈ N_0 make that functor lax monoidal. So, in this setting, φ is exactly a lax monoidal functor structure on p ↦ N_p.
Not covered: the case where the φ_p are not actions, that the permutation example satisfies the hypotheses (not formalised),
literature references, and the operad side. The earlier statement records that the degreewise product is a graded monoid and the
identity defining φ; the question asks for an action-like structure given by φ.
-/

namespace OMA.S_mo_480024_c2

open CategoryTheory MonoidalCategory

/-- A graded monoid `M` (degree `deg`) with a second product `star` on each degree, with units `e p`, and the interchange law.
The values of `star` on elements of different degrees play no role. -/
structure Interchange (M : Type) [Monoid M] where
  deg : M → ℕ
  deg_one : deg 1 = 0
  deg_mul : ∀ x y, deg (x * y) = deg x + deg y
  star : M → M → M
  e : ℕ → M
  deg_star : ∀ x y, deg x = deg y → deg (star x y) = deg x
  deg_e : ∀ p, deg (e p) = p
  star_assoc : ∀ x y z, deg x = deg y → deg y = deg z → star (star x y) z = star x (star y z)
  e_star : ∀ p x, deg x = p → star (e p) x = x
  star_e : ∀ p x, deg x = p → star x (e p) = x
  e_zero : e 0 = 1
  e_add : ∀ p q, e (p + q) = e p * e q
  interchange : ∀ x x' y y', deg x = deg x' → deg y = deg y' → star x x' * star y y' = star (x * y) (x' * y')

/-- The objects of the monoidal category attached to `M`: the degrees. -/
structure Cat {M : Type} [Monoid M] (S : Interchange M) where
  n : ℕ

variable {M : Type} [Monoid M] {S : Interchange M}

/-- Morphisms `p ⟶ q` exist only for `p = q` and are then the elements of degree `p`; `f ≫ g` is `star g f`. -/
instance : Category (Cat S) where
  Hom p q := {m : M // S.deg m = p.n ∧ p.n = q.n}
  id p := ⟨S.e p.n, S.deg_e _, rfl⟩
  comp f g := ⟨S.star g.1 f.1, by
    rw [S.deg_star _ _ (by rw [g.2.1, f.2.1, f.2.2]), g.2.1, f.2.2], f.2.2.trans g.2.2⟩
  id_comp f := Subtype.ext (S.star_e _ _ f.2.1)
  comp_id f := Subtype.ext (S.e_star _ _ (f.2.1.trans f.2.2))
  assoc f g h := Subtype.ext (S.star_assoc _ _ _ (by rw [h.2.1, g.2.1, g.2.2]) (by rw [g.2.1, f.2.1, f.2.2])).symm

/-- The identity of `p`, seen as an isomorphism `p ≅ q` when `p = q`. -/
def unitIso {p q : Cat S} (h : p.n = q.n) : p ≅ q where
  hom := ⟨S.e p.n, S.deg_e _, h⟩
  inv := ⟨S.e p.n, by rw [S.deg_e, h], h.symm⟩
  hom_inv_id := Subtype.ext (S.star_e _ _ (S.deg_e _))
  inv_hom_id := Subtype.ext (by
    show S.star (S.e p.n) (S.e p.n) = S.e q.n
    rw [S.star_e _ _ (S.deg_e _), h])

/-- Tensor product: addition of degrees and the product of `M`. -/
instance : MonoidalCategoryStruct (Cat S) where
  tensorObj p q := ⟨p.n + q.n⟩
  tensorHom f g := ⟨f.1 * g.1, by rw [S.deg_mul, f.2.1, g.2.1], by rw [f.2.2, g.2.2]⟩
  whiskerLeft p _ _ g := ⟨S.e p.n * g.1, by rw [S.deg_mul, S.deg_e, g.2.1], by rw [g.2.2]⟩
  whiskerRight f q := ⟨f.1 * S.e q.n, by rw [S.deg_mul, S.deg_e, f.2.1], by rw [f.2.2]⟩
  tensorUnit := ⟨0⟩
  associator p q r := unitIso (Nat.add_assoc _ _ _)
  leftUnitor p := unitIso (Nat.zero_add _)
  rightUnitor p := unitIso (Nat.add_zero _)

instance : MonoidalCategory (Cat S) := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := fun p q => Subtype.ext (S.e_add _ _).symm)
  (id_tensorHom := fun _ _ _ _ => rfl)
  (tensorHom_id := fun _ _ => rfl)
  (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => Subtype.ext
    (S.interchange _ _ _ _ (by rw [g₁.2.1, f₁.2.1, f₁.2.2]) (by rw [g₂.2.1, f₂.2.1, f₂.2.2])).symm)
  (associator_naturality := fun {p q r p' q' r'} f₁ f₂ f₃ => Subtype.ext (by
    show S.star (S.e (p'.n + q'.n + r'.n)) (f₁.1 * f₂.1 * f₃.1) = S.star (f₁.1 * (f₂.1 * f₃.1)) (S.e (p.n + q.n + r.n))
    rw [S.e_star _ _ (by rw [S.deg_mul, S.deg_mul, f₁.2.1, f₂.2.1, f₃.2.1, f₁.2.2, f₂.2.2, f₃.2.2]), ← mul_assoc,
      S.star_e _ _ (by rw [S.deg_mul, S.deg_mul, f₁.2.1, f₂.2.1, f₃.2.1])]))
  (leftUnitor_naturality := fun {p q} f => Subtype.ext (by
    show S.star (S.e (0 + q.n)) (S.e 0 * f.1) = S.star f.1 (S.e (0 + p.n))
    rw [S.e_zero, one_mul, S.e_star _ _ (by rw [f.2.1, f.2.2, Nat.zero_add]), S.star_e _ _ (by rw [f.2.1, Nat.zero_add])]))
  (rightUnitor_naturality := fun {p q} f => Subtype.ext (by
    show S.star (S.e (q.n + 0)) (f.1 * S.e 0) = S.star f.1 (S.e (p.n + 0))
    rw [S.e_zero, mul_one, S.e_star _ _ (by rw [f.2.1, f.2.2, Nat.add_zero]), S.star_e _ _ (by rw [f.2.1, Nat.add_zero])]))
  (pentagon := fun p q r s => Subtype.ext (by
    have h := fun k => S.star_e k (S.e k) (S.deg_e k)
    show S.star (S.star (S.e p.n * S.e (q.n + r.n + s.n)) (S.e (p.n + (q.n + r.n) + s.n))) (S.e (p.n + q.n + r.n) * S.e s.n)
      = S.star (S.e (p.n + q.n + (r.n + s.n))) (S.e (p.n + q.n + r.n + s.n))
    simp only [← S.e_add, ← Nat.add_assoc, h]))
  (triangle := fun p q => Subtype.ext (by
    have h := fun k => S.star_e k (S.e k) (S.deg_e k)
    show S.star (S.e p.n * S.e (0 + q.n)) (S.e (p.n + 0 + q.n)) = S.e (p.n + 0) * S.e q.n
    simp only [← S.e_add, Nat.zero_add, Nat.add_zero, h]))

/-- A graded monoid `N` with an action of every monoid `(M_p, star)` on `N_p`. -/
structure DegreewiseAction (S : Interchange M) (N : Type) [Monoid N] where
  deg : N → ℕ
  deg_one : deg 1 = 0
  deg_mul : ∀ x y, deg (x * y) = deg x + deg y
  act : M → N → N
  deg_act : ∀ m n, S.deg m = deg n → deg (act m n) = deg n
  e_act : ∀ p n, deg n = p → act (S.e p) n = n
  star_act : ∀ m m' n, S.deg m = S.deg m' → S.deg m' = deg n → act (S.star m m') n = act m (act m' n)

variable {N : Type} [Monoid N]

/-- The functor `p ↦ N_p`. -/
def functor (A : DegreewiseAction S N) : Cat S ⥤ Type where
  obj p := {n : N // A.deg n = p.n}
  map f := TypeCat.ofHom fun n => ⟨A.act f.1 n.1, by rw [A.deg_act _ _ (by rw [f.2.1, n.2]), n.2, f.2.2]⟩
  map_id p := by
    ext n
    exact A.e_act _ _ n.2
  map_comp f g := by
    ext n
    exact A.star_act _ _ _ (by rw [g.2.1, f.2.1, f.2.2]) (by rw [f.2.1, n.2])

theorem main : ∀ (M N : Type) [Monoid M] [Monoid N] (S : Interchange M) (A : DegreewiseAction S N),
    (∀ m n m' n', S.deg m = A.deg n → S.deg m' = A.deg n' → A.act (m * m') (n * n') = A.act m n * A.act m' n') ↔
      ∃ L : (functor A).LaxMonoidal,
        (∀ u, L.ε u = (⟨1, A.deg_one⟩ : {n : N // A.deg n = 0})) ∧
        ∀ (p q : Cat S) (n : {n : N // A.deg n = p.n}) (n' : {n : N // A.deg n = q.n}),
          L.μ p q (n, n') = (⟨n.1 * n'.1, by rw [A.deg_mul, n.2, n'.2]⟩ : {n : N // A.deg n = p.n + q.n}) := by sorry

end OMA.S_mo_480024_c2
