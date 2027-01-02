-- corrects: mo-124660
import Mathlib

/-!
Correspondences of schemes induced by a finite Galois extension, https://mathoverflow.net/questions/124660
Credit: @pankajarm
The second half of the exercise (Mazza-Voevodsky-Weibel 1.11), the part whose surjectivity the
asker could not prove: Cor_k(S,Y) = Cor_k(T,Y)^G for S = Spec k, T = Spec L, L/k finite Galois with
group G. Here Y = Spec A for a k-algebra A of finite type, so Cor_k(S,Y) is the free abelian group
on the maximal ideals of A, and Cor_k(T,Y) the one on the maximal ideals of A tensor_k L, with G
acting through L. `main` proves that the pull-back, which gives each maximal ideal M of
A tensor_k L the coefficient of the maximal ideal of A below it, is an isomorphism onto the
G-invariant cycles. That all multiplicities in this pull-back are one is the last clause: the
fibre ring (A/m) tensor_k L is reduced for every maximal ideal m.
This is a partial answer: Y is affine (smoothness is not used), and the identification of
Cor_k(T,T) with Z[G] is not repeated here. The two groups of cycles are written down directly;
the category of correspondences itself is not formalized.
-/

open scoped TensorProduct

namespace OMA.S_mo_124660_c2

/-- The action of `g` on `A ⊗ L` through the second factor. -/
noncomputable def gal (k L A : Type) [Field k] [Field L] [Algebra k L] [CommRing A] [Algebra k A]
    (g : L ≃ₐ[k] L) : A ⊗[k] L →ₐ[k] A ⊗[k] L :=
  Algebra.TensorProduct.map (AlgHom.id k A) g.toAlgHom

/-- The cycles on `Spec (A ⊗ L)` that are invariant under the Galois group of `L/k`. -/
def invariants (k L A : Type) [Field k] [Field L] [Algebra k L] [CommRing A] [Algebra k A] :
    AddSubgroup (MaximalSpectrum (A ⊗[k] L) →₀ ℤ) where
  carrier := {c | ∀ (g : L ≃ₐ[k] L) (M N : MaximalSpectrum (A ⊗[k] L)),
    N.asIdeal = M.asIdeal.comap (gal k L A g) → c N = c M}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := fun ha hb g M N h => by simp [ha g M N h, hb g M N h]
  neg_mem' := fun ha g M N h => by simp [ha g M N h]

theorem main : ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
    [IsGalois k L] [CommRing A] [Algebra k A] [Algebra.FiniteType k A],
    (∃ e : (MaximalSpectrum A →₀ ℤ) ≃+ invariants k L A,
      ∀ (c : MaximalSpectrum A →₀ ℤ) (M : MaximalSpectrum (A ⊗[k] L)) (m : MaximalSpectrum A),
        m.asIdeal = M.asIdeal.comap (algebraMap A (A ⊗[k] L)) → (e c).1 M = c m) ∧
    (∀ M : MaximalSpectrum (A ⊗[k] L), (M.asIdeal.comap (algebraMap A (A ⊗[k] L))).IsMaximal) ∧
    (∀ m : MaximalSpectrum A, IsReduced ((A ⧸ m.asIdeal) ⊗[k] L)) := by sorry

end OMA.S_mo_124660_c2
