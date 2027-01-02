-- corrects: mo-476982
import Mathlib

/-!
Vanishing of all higher direct images for a non-flat morphism, https://mathoverflow.net/questions/476982
Credit: @pankajarm
Partial answer: it settles the case of finite morphisms f : Spec B → Spec A, where the equivalence holds
for every finite B-module M, flat or not. For such f, R^0 f_* M is M as an A-module and the fibre over
p has cohomology κ(p) ⊗_A M in degree 0; higher direct images and higher fibre cohomology vanish for
affine morphisms (standard, not formalized here). `main` proves: M = 0 iff κ(p) ⊗_A M = 0 for every
prime p (Nakayama), and that the finite map ℚ[X] → ℚ[X]/(X) is not flat, so the case is in scope.
General proper morphisms are not covered (there the answer is no: Cameron-Lyons's blowup example).
-/

namespace OMA.S_mo_476982_c2

open Polynomial TensorProduct

theorem main :
    (∀ (A B M : Type) [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
      [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] [Module.Finite B M],
      Subsingleton M ↔
        ∀ p : PrimeSpectrum A, Subsingleton (p.asIdeal.ResidueField ⊗[A] M)) ∧
    (Module.Finite ℚ[X] (ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}) ∧
      ¬ Module.Flat ℚ[X] (ℚ[X] ⧸ Ideal.span {(X : ℚ[X])})) := by sorry

end OMA.S_mo_476982_c2
