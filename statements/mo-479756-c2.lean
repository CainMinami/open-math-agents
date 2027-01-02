-- corrects: mo-479756
import Mathlib

/-!
MathOverflow 479756. We use the arithmetic conductor of the finite local
parameters of the standard L-function. Only inertia and monodromy enter
the Artin–Deligne formula. Frobenius, weight and archimedean data are immaterial.

Take a common finite inertia quotient for the parameter and the cyclotomic
character modulo q. Subdivide the upper numbering at all breaks using mesh
1/e. The first e cells represent (-1,0] (full inertia), then the positive
cells give the Swan integral. At cell j local reciprocity identifies the
cyclotomic image with the p-local units of depth floor(j/e), i.e. the
kernel of reduction to q / p^(v_p(q) - floor(j/e)), truncated at depth v_p(q).
These are input data for the local computation, independent of the choice
of primitive character. The cutoff is taken beyond all ramification.
-/

namespace OMA.S_mo_479756_c2
noncomputable section

abbrev V (d : ℕ) := Fin d → ℂ

structure LocalData (d q p : ℕ) where
  I : GrpCat.{0}
  [finiteI : Finite I]
  ρ : I →* (V d ≃ₗ[ℂ] V d)
  N : Module.End ℂ (V d)
  nilpotent : IsNilpotent N
  comm : ∀ g x, N (ρ g x) = ρ g (N x)
  cyc : I →* (ZMod q)ˣ
  e : ℕ
  pos : 0 < e
  H : ℕ → Subgroup I
  decreasing : Antitone H
  inertia : ∀ j, j < e → H j = ⊤
  B : ℕ
  bound : q.factorization p * e ≤ B
  tameBound : e ≤ B
  ends : ∀ j, B ≤ j → H j = ⊥
  level : ℕ → ℕ
  divides : ∀ j, level j ∣ q
  depth : ∀ j, level j = q / p ^ (q.factorization p - j / e)
  reciprocity : ∀ j, (H j).map cyc = (ZMod.unitsMap (divides j)).ker


variable {d q p : ℕ}

/-- In the tame term take inertia invariants in ker N. In the Swan
integral take invariants in the whole space. The scalar multiplies ρ. -/
def fixed (D : LocalData d q p) (ψ : (ZMod q)ˣ →* ℂˣ) (j : ℕ) :
    Submodule ℂ (V d) where
  carrier := {x | (j < D.e → D.N x = 0) ∧
    ∀ g ∈ D.H j, (ψ (D.cyc g) : ℂ) • D.ρ g x = x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨fun h => by rw [map_add, hx.1 h, hy.1 h, add_zero],
      fun g hg => by rw [map_add, smul_add, hx.2 g hg, hy.2 g hg]⟩
  smul_mem' := by
    intro c x hx
    exact ⟨fun h => by rw [map_smul, hx.1 h, smul_zero],
      fun g hg => by rw [map_smul, smul_comm, hx.2 g hg]⟩

/-- The numerator of the Artin–Deligne exponent with denominator e. -/
def mass (D : LocalData d q p) (ψ : (ZMod q)ˣ →* ℂˣ) : ℕ :=
  ∑ j ∈ Finset.range D.B, (d - Module.finrank ℂ (fixed D ψ j))

def IsConductor (π : ∀ p : ℕ, p.Prime → LocalData d q p)
    (ψ : (ZMod q)ˣ →* ℂˣ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ p hp, mass (π p hp) ψ = n.factorization p * (π p hp).e

/-- For level one (r = 1) this gives q^d, in particular q² for the
degree-two parameters of a full-level Hecke eigenform. -/
theorem main :
    ∀ (d q r : ℕ), 0 < d → 0 < q →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ π : ∀ p : ℕ, p.Prime → LocalData d q p,
      IsConductor π 1 r → q.Coprime r →
      ∀ n : ℕ, IsConductor π χ.toUnitHom n ↔ n = q ^ d * r := by
  sorry

end
end OMA.S_mo_479756_c2
