-- corrects: mo-403921
import Mathlib

namespace OMA.S_mo_403921_c2

noncomputable def wedge (A : Type) [CommRing A] (a b : A) : ⋀[ℤ]^2 A :=
  exteriorPower.ιMulti ℤ 2 ![a, b]

def relations (A : Type) [CommRing A] : Submodule ℤ (⋀[ℤ]^2 A) :=
  Submodule.span ℤ {x | ∃ (u : Aˣ) (a b : A),
    x = wedge A ((u : A)^2 * a) ((u : A)^2 * b) - wedge A a b}

abbrev Coinvariants (A : Type) [CommRing A] := (⋀[ℤ]^2 A) ⧸ relations A

/-!
原题 https://mathoverflow.net/questions/403921 询问该商是否消失以及剩余域大小的作用。
即使固定剩余域为二元域，消失和不消失都可能发生。这里比较两个非域的局部整环。
-/

theorem main :
    (∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsLocalRing A),
      ¬ IsField A ∧ Nonempty (IsLocalRing.ResidueField A ≃+* ZMod 2) ∧ Subsingleton (Coinvariants A)) ∧
    (∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsLocalRing A),
      ¬ IsField A ∧ Nonempty (IsLocalRing.ResidueField A ≃+* ZMod 2) ∧ Nontrivial (Coinvariants A)) := by sorry

end OMA.S_mo_403921_c2
