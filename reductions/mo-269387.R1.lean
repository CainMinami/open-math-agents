import OMAStatements.S_mo_269387

/-!
Reduction R1 for `mo-269387`.

Splits common finite etale cover existence for smooth projective curves of genus `≥ 2` over
`𝔽̄_p` into characteristic `2` versus odd characteristic:
* `H1`: characteristic `p = 2`;
* `H2`: odd prime characteristics `2 < p`.
-/

namespace OMA.R_mo_269387_R1

open AlgebraicGeometry CategoryTheory Opposite OMA.S_mo_269387

/-- Common finite etale cover for genus `≥ 2` curves in characteristic `2`. -/
def H1 : Prop :=
  ∀ {X Y : Scheme.{0}}
    (πX : X ⟶ FieldSpectrum (AlgebraicClosure (ZMod 2)))
    (πY : Y ⟶ FieldSpectrum (AlgebraicClosure (ZMod 2))),
    IsSmoothProjectiveCurve πX → IsSmoothProjectiveCurve πY →
    GenusAtLeastTwo πX → GenusAtLeastTwo πY →
    ∃ (D : Scheme.{0}) (πD : D ⟶ FieldSpectrum (AlgebraicClosure (ZMod 2)))
      (f : D ⟶ X) (g : D ⟶ Y),
      IsSmoothProjectiveCurve πD ∧ f ≫ πX = πD ∧ g ≫ πY = πD ∧
      IsFinite f ∧ Etale f ∧ Function.Surjective f ∧
      IsFinite g ∧ Etale g ∧ Function.Surjective g

/-- Common finite etale cover for genus `≥ 2` curves in odd prime characteristic `p > 2`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ {X Y : Scheme.{0}}
    (πX : X ⟶ FieldSpectrum (AlgebraicClosure (ZMod p)))
    (πY : Y ⟶ FieldSpectrum (AlgebraicClosure (ZMod p))),
    IsSmoothProjectiveCurve πX → IsSmoothProjectiveCurve πY →
    GenusAtLeastTwo πX → GenusAtLeastTwo πY →
    ∃ (D : Scheme.{0}) (πD : D ⟶ FieldSpectrum (AlgebraicClosure (ZMod p)))
      (f : D ⟶ X) (g : D ⟶ Y),
      IsSmoothProjectiveCurve πD ∧ f ≫ πX = πD ∧ g ≫ πY = πD ∧
      IsFinite f ∧ Etale f ∧ Function.Surjective f ∧
      IsFinite g ∧ Etale g ∧ Function.Surjective g

theorem main : H1 → H2 → type_of% @OMA.S_mo_269387.main := by
  intro h1 h2 p hp X Y πX πY hX hY gX gY
  have hp2 : 2 ≤ p := hp.out.two_le
  by_cases hpeq : p = 2
  · subst hpeq
    exact h1 πX πY hX hY gX gY
  · exact h2 p (by omega) πX πY hX hY gX gY

end OMA.R_mo_269387_R1
