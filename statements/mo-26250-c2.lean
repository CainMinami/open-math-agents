-- corrects: mo-26250
import Mathlib

namespace OMA.S_mo_26250_c2

/-! MathOverflow 26250. We use the semilocal presentation of algebraic K₁
in Weibel, The K-book, III, Example 1.3.7 and Lemma 1.4. Semilocality
means that the quotient by the Jacobson radical is left Artinian.
The relations involve arbitrary ring elements, including nonunits. -/

class abbrev Semilocal (R : Type) [Ring R] : Prop :=
  IsArtinianRing (R ⧸ Ring.jacobson R)

def relations (R : Type) [Ring R] : Set Rˣ :=
  {w | ∃ (a b : R) (u v : Rˣ), ↑u = 1 + a*b ∧ ↑v = 1 + b*a ∧ w = u * v⁻¹}

abbrev W (R : Type) [Ring R] := Subgroup.normalClosure (relations R)

abbrev K₁ (R : Type) [Ring R] [Semilocal R] := Rˣ ⧸ W R

variable {R S : Type} [Ring R] [Ring S] [Semilocal R] [Semilocal S]

def K₁map (f : R →+* S) : K₁ R →* K₁ S :=
  QuotientGroup.map (W R) (W S) (Units.map f.toMonoidHom) (by
    apply Subgroup.normalClosure_le_normal
    rintro w ⟨a,b,u,v,hu,hv,rfl⟩
    change Units.map f.toMonoidHom _ ∈ W S
    rw [map_mul, map_inv]
    apply Subgroup.subset_normalClosure
    exact ⟨f a, f b, _, _, by change f ↑u = _; simp [hu],
      by change f ↑v = _; simp [hv], rfl⟩)

theorem main : ∀ (f : R →+* S), Function.Injective f →
    (K₁map f).ker = ((W S).comap (Units.map f.toMonoidHom)).map
      (QuotientGroup.mk' (W R)) ∧
    (Function.Injective (K₁map f) ↔
      (Units.map f.toMonoidHom).range ⊓ W S = (W R).map (Units.map f.toMonoidHom)) := by
  sorry

end OMA.S_mo_26250_c2
