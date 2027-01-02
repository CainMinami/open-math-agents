-- corrects: mo-446179
import Mathlib

/-!
Complete Lie algebras and its nilradical, https://mathoverflow.net/questions/446179
Credit: @pankajarm

`L` is a solvable Lie algebra over a field `K` (any characteristic) and `N` its nilradical, that is, a nilpotent ideal
containing all nilpotent ideals. `L` acts on `N` by derivations, `rho : L → Der N`. Proved: (1) the centralizer of `N`
lies in `N`, and the kernel of `rho` is the center of `N`, so `L / Z(N)` is a Lie algebra of derivations of `N`;
(2) if `L` is complete, the image of `rho` is exactly the set of derivations of `N` that extend to `L`, and a derivation
of `L` is determined by its restriction to `N` up to `ad z` with `z ∈ Z(N)`; (3) if `L` has zero center, `L` is complete
if and only if every derivation of `L` agrees on `N` with some `ad x`, and every derivation of `L` that is zero on `N`
is `ad z` with `z ∈ Z(N)`. This is a precise form of the sentence quoted in the question, for solvable `L`. It is a
partial answer: non-solvable `L` is left out, and how `L` is rebuilt as an extension of `L / Z(N)` by `Z(N)` is not
described.
-/

namespace OMA.S_mo_446179_c2

variable (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]

/-- Every derivation of `L` is inner. -/
def AllInner : Prop := ∀ D : LieDerivation K L L, ∃ x : L, ∀ y, D y = ⁅x, y⁆

/-- `L` is complete: zero center, and every derivation is inner. -/
def IsComplete : Prop := LieAlgebra.center K L = ⊥ ∧ AllInner K L

variable {K L}

/-- `N` is the largest nilpotent ideal of `L`. -/
def IsNilradical (N : LieIdeal K L) : Prop :=
  LieRing.IsNilpotent N ∧ ∀ I : LieIdeal K L, LieRing.IsNilpotent I → I ≤ N

/-- `z ∈ Z(N)`. -/
def InCenter (N : LieIdeal K L) (z : L) : Prop := z ∈ N ∧ ∀ n ∈ N, ⁅z, n⁆ = 0

/-- The action of `L` on the ideal `N` by derivations, `rho x n = ⁅x, n⁆`. -/
def rho (N : LieIdeal K L) : L →ₗ⁅K⁆ LieDerivation K N N where
  toFun x :=
    { toFun := fun n => ⟨⁅x, (n : L)⁆, lie_mem_right K L N x n n.2⟩
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp
      leibniz' := fun a b => by
        ext
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LieSubmodule.coe_sub, LieIdeal.coe_bracket_of_module,
          LieSubmodule.coe_bracket]
        rw [leibniz_lie x (a : L) (b : L), ← lie_skew ⁅x, (a : L)⁆ (b : L)]
        abel }
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp
  map_lie' {x y} := by ext; simp

theorem main : ∀ (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] [LieAlgebra.IsSolvable L]
    (N : LieIdeal K L), IsNilradical N →
    ((∀ x : L, (∀ n ∈ N, ⁅x, n⁆ = 0) → x ∈ N) ∧ (∀ x : L, x ∈ (rho N).ker ↔ InCenter N x)) ∧
    (IsComplete K L →
      (∀ d : LieDerivation K N N, d ∈ (rho N).range ↔
        ∃ D : LieDerivation K L L, ∀ n : N, D (n : L) = (d n : L)) ∧
      (∀ D₁ D₂ : LieDerivation K L L, (∀ n ∈ N, D₁ n = D₂ n) ↔
        ∃ z, InCenter N z ∧ ∀ y, D₁ y = D₂ y + ⁅z, y⁆)) ∧
    (LieAlgebra.center K L = ⊥ →
      (IsComplete K L ↔
        (∀ D : LieDerivation K L L, ∃ x : L, ∀ n ∈ N, D n = ⁅x, n⁆) ∧
        (∀ D : LieDerivation K L L, (∀ n ∈ N, D n = 0) → ∃ z, InCenter N z ∧ ∀ y, D y = ⁅z, y⁆))) := by sorry

end OMA.S_mo_446179_c2
