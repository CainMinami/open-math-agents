-- corrects: mo-327844-c2
import Mathlib

/-!
Space of algebraic closures of ℚ.

Original question: https://mathoverflow.net/questions/327844

This corrects `mo-327844-c2`, from which we retain the groupoid formulation `Closure` of algebraic
closures of `ℚ` with `ℚ`-algebra isomorphisms and its equivalence with `SingleObj G`, where
`G = Gal(AlgebraicClosure ℚ / ℚ)` is treated as a discrete group.

`mo-327844-c2` restricted carriers of algebraic closures to `Type 0`, did not state the `K(G, 1)`
homotopy-group properties (`π₁ ≃* G` and trivial `πₙ` for `n ≥ 2`), and did not state that each
algebraic closure determines a distinct canonical basepoint in the space.

Here we generalize `Closure` to an arbitrary universe `u`, construct its Milnor classifying space
`space.{u} = EClosure.{u} / G` as the orbit space of the Milnor join of framed algebraic closures
under the free `G`-action (with the subspace product topology on `EClosure.{u}` and quotient
topology on `space.{u}`), define the canonical basepoint map `point : Closure.{u} → space.{u}`,
and state:
1. the groupoid equivalence `SingleObj G ≌ Closure.{u}`;
2. injectivity of `point` and independence of `point L` from the choice of framing isomorphism;
3. path-connectedness of `space.{u}`;
4. `π₁(space.{u}, x) ≃* G` for every basepoint `x`;
5. triviality of `πₙ(space.{u}, x)` for all `n ≥ 2` and every basepoint `x`.
-/

open CategoryTheory
open scoped Topology

namespace OMA.S_mo_327844_c3

universe u

/-- An algebraic closure of `ℚ` with carrier in universe `u`. -/
structure Closure where
  carrier : Type u
  [field : Field carrier]
  [alg : Algebra ℚ carrier]
  [closed : IsAlgClosure ℚ carrier]

instance (L : Closure.{u}) : Field L.carrier := L.field
instance (L : Closure.{u}) : Algebra ℚ L.carrier := L.alg
instance (L : Closure.{u}) : IsAlgClosure ℚ L.carrier := L.closed

/-- The groupoid of algebraic closures of `ℚ` in universe `u` and `ℚ`-algebra isomorphisms. -/
instance : Groupoid Closure.{u} where
  Hom L M := L.carrier ≃ₐ[ℚ] M.carrier
  id L := AlgEquiv.refl
  comp f g := f.trans g
  inv f := f.symm
  inv_comp f := AlgEquiv.symm_trans_self f
  comp_inv f := AlgEquiv.self_trans_symm f

/-- The absolute Galois group `G_ℚ = Gal(AlgebraicClosure ℚ / ℚ)`. -/
abbrev G :=
  letI : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
  AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

/-- An algebraic closure of `ℚ` in universe `u` equipped with a framing isomorphism to
`AlgebraicClosure ℚ`. -/
structure FramedClosure where
  closure : Closure.{u}
  equiv :
    letI : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
    closure.carrier ≃ₐ[ℚ] AlgebraicClosure ℚ

/-- Left action of `G` on framed closures by postcomposition. -/
noncomputable instance : MulAction G FramedClosure.{u} where
  smul g x := ⟨x.closure, x.equiv.trans g⟩
  one_smul x := by
    cases x
    exact congrArg (FramedClosure.mk _) (by ext a; rfl)
  mul_smul g₁ g₂ x := by
    cases x
    exact congrArg (FramedClosure.mk _) (by ext a; rfl)

/-- The Milnor join of `FramedClosure.{u}`: finitely supported probability weights on
`ℕ × FramedClosure.{u}` with at most one framed closure carrying positive weight at each index `n`,
equipped with the subspace topology from `ℕ → FramedClosure.{u} → ℝ`. -/
def EClosure : Type (u + 1) :=
  { f : ℕ → FramedClosure.{u} → ℝ //
    (Function.support (Function.uncurry f)).Finite ∧
    (∀ n x, 0 ≤ f n x) ∧
    (∑' p : ℕ × FramedClosure.{u}, f p.1 p.2 = 1) ∧
    (∀ n x y, 0 < f n x → 0 < f n y → x = y) }

instance : TopologicalSpace EClosure.{u} :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- Left action of `G` on `EClosure.{u}` induced from the action on `FramedClosure.{u}`. -/
noncomputable instance : MulAction G EClosure.{u} where
  smul g f :=
    ⟨fun n x => f.1 n (g⁻¹ • x),
      (f.2.1.preimage ((Equiv.prodCongr (Equiv.refl ℕ) (MulAction.toPerm g⁻¹)).injective.injOn)),
      fun n x => f.2.2.1 n (g⁻¹ • x),
      (Equiv.tsum_eq (Equiv.prodCongr (Equiv.refl ℕ) (MulAction.toPerm g⁻¹))
        (Function.uncurry f.1)).trans f.2.2.2.1,
      fun n x y hx hy => (MulAction.toPerm g⁻¹).injective (f.2.2.2.2 n _ _ hx hy)⟩
  one_smul f := by
    apply Subtype.ext
    funext n x
    change f.1 n ((1 : G)⁻¹ • x) = f.1 n x
    simp
  mul_smul g₁ g₂ f := by
    apply Subtype.ext
    funext n x
    change f.1 n ((g₁ * g₂)⁻¹ • x) = f.1 n (g₂⁻¹ • (g₁⁻¹ • x))
    rw [mul_inv_rev, mul_smul]

/-- The classifying space of algebraic closures of `ℚ` in universe `u`, defined as the orbit space
`EClosure.{u} / G` with the quotient topology. -/
def space : Type (u + 1) :=
  Quotient (MulAction.orbitRel G EClosure.{u})

instance : TopologicalSpace space.{u} :=
  inferInstanceAs (TopologicalSpace (Quotient _))

/-- The `0`-th coordinate vertex in `EClosure.{u}` associated to a framed closure. -/
noncomputable def vertex (x : FramedClosure.{u}) : EClosure.{u} :=
  letI := Classical.decEq FramedClosure.{u}
  ⟨fun n y => if n = 0 ∧ y = x then (1 : ℝ) else 0,
    (Set.finite_singleton ((0 : ℕ), x)).subset (fun p hp => by
      simp only [Function.mem_support, Function.uncurry, ne_eq, Set.mem_singleton_iff] at hp ⊢
      split_ifs at hp with h
      · exact Prod.ext h.1 h.2
      · exact absurd rfl hp),
    fun n y => by
      dsimp only
      split_ifs <;> norm_num,
    by
      have h : (fun p : ℕ × FramedClosure.{u} => if p.1 = 0 ∧ p.2 = x then (1 : ℝ) else 0) =
          (fun p : ℕ × FramedClosure.{u} => if p = (0, x) then (1 : ℝ) else 0) := by
        ext ⟨n, y⟩
        simp [Prod.ext_iff]
      rw [h, tsum_ite_eq],
    fun n y z hy hz => by
      dsimp only at hy hz
      split_ifs at hy hz with h₁ h₂
      · exact h₁.2.trans h₂.2.symm
      · exact absurd hz (by norm_num)
      · exact absurd hy (by norm_num)
      · exact absurd hy (by norm_num)⟩

/-- The canonical basepoint in `space.{u}` corresponding to an algebraic closure `L`. -/
noncomputable def point (L : Closure.{u}) : space.{u} :=
  letI : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ
  Quotient.mk (MulAction.orbitRel G EClosure.{u})
    (vertex ⟨L, IsAlgClosure.equiv ℚ L.carrier (AlgebraicClosure ℚ)⟩)

theorem main :
    Nonempty (SingleObj G ≌ Closure.{u}) ∧
    Function.Injective point.{u} ∧
    (∀ x : FramedClosure.{u},
      Quotient.mk (MulAction.orbitRel G EClosure.{u}) (vertex x) = point x.closure) ∧
    PathConnectedSpace space.{u} ∧
    (∀ x : space.{u}, Nonempty (π_ 1 space.{u} x ≃* G)) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ x : space.{u}, Subsingleton (π_ n space.{u} x)) := by
  sorry

end OMA.S_mo_327844_c3
