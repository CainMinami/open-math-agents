-- corrects: mo-315142
import Mathlib

/-!
MathOverflow 315142. We use the complex convention. Multiplication on G is
the superbracket, with false for even and true for odd. The even inner group
is represented on the whole superalgebra by products of exponentials of
nilpotent even adjoints. On the even reductive algebra this gives the usual
inner group (in particular it contains all root subgroups). We take the
image of the Cartan normalizer on H, killing the centralizer.

The formula works for every splitting of the root multiset into opposite
halves, in particular for the positive roots of any triangular decomposition.
Multiset difference counts the positive roots lost under w with multiplicity.
-/
namespace OMA.S_mo_315142_c2
noncomputable section

variable {G : Type} [NonUnitalNonAssocRing G] [Module ℂ G]
  [SMulCommClass ℂ G G] [IsScalarTower ℂ G G]

def stable (E U : Submodule ℂ G) : Prop :=
  ∀ x ∈ E, ∀ y ∈ U, x * y ∈ U

/-- Classicality via complete reducibility under the even part, graded
simplicity and a nondegenerate even supersymmetric invariant form. -/
structure BasicClassical (P : Bool → Submodule ℂ G) : Prop where
  split : IsCompl (P false) (P true)
  grade : ∀ i j, ∀ x ∈ P i, ∀ y ∈ P j, x * y ∈ P (xor i j)
  skew : ∀ i j, ∀ x ∈ P i, ∀ y ∈ P j,
    x * y = if i && j then y * x else -(y * x)
  evenJacobi : ∀ x ∈ P false, ∀ y z : G, x * (y * z) = y * (x * z) + (x * y) * z
  oddJacobi : ∀ x ∈ P true, ∀ j, ∀ y ∈ P j, ∀ z : G,
    x * (y * z) = (x * y) * z + (if j then -(y * (x * z)) else y * (x * z))
  nonabelian : ∃ x y : G, x * y ≠ 0
  simple : ∀ I : Submodule ℂ G, I = (I ⊓ P false) ⊔ (I ⊓ P true) →
    stable ⊤ I → I = ⊥ ∨ I = ⊤
  reductive : ∀ U : Submodule ℂ G, stable (P false) U →
    ∃ V, stable (P false) V ∧ IsCompl U V
  form : ∃ B : G →ₗ[ℂ] G →ₗ[ℂ] ℂ, Function.Injective B ∧
    (∀ x y z, B (x * y) z = B x (y * z)) ∧
    (∀ i j, ∀ x ∈ P i, ∀ y ∈ P j,
      B x y = if i = j then (if i then -B y x else B y x) else 0)

def weightSpace (H U : Submodule ℂ G) (a : Module.Dual ℂ H) : Submodule ℂ G where
  carrier := {x | x ∈ U ∧ ∀ h : H, (h : G) * x = a h • x}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
    exact ⟨U.add_mem hx hy, fun h => by rw [mul_add, ex, ey, smul_add]⟩
  smul_mem' := by
    rintro c x ⟨hx, ex⟩
    exact ⟨U.smul_mem c hx, fun h => by rw [mul_smul_comm, ex, smul_comm]⟩

def Cartan (P : Bool → Submodule ℂ G) (H : Submodule ℂ G) : Prop :=
  weightSpace H (P false) 0 = H ∧
  ∀ i, (⨆ a : Module.Dual ℂ H, weightSpace H (P i) a) = P i

open Classical in
def PositiveHalf (H U : Submodule ℂ G) (p : Multiset (Module.Dual ℂ H)) : Prop :=
  ∀ a, p.count a + p.count (-a) =
    if a = 0 then 0 else Module.finrank ℂ (weightSpace H U a)

variable [Module ℚ G]

def generators (E : Submodule ℂ G) : Set (Module.End ℂ G) :=
  {f | ∃ x ∈ E, IsNilpotent (LinearMap.mulLeft ℂ x) ∧
    f = IsNilpotent.exp (LinearMap.mulLeft ℂ x)}

def weylGroup (E H : Submodule ℂ G) : Set (H ≃ₗ[ℂ] H) :=
  {w | ∃ F : G ≃ₗ[ℂ] G, F.toLinearMap ∈ Submonoid.closure (generators E) ∧
    ∀ h : H, F h = (w h : G)}

open Classical in
theorem main :
  ∀ (G : Type) [NonUnitalNonAssocRing G] [Module ℂ G] [Module ℚ G]
    [SMulCommClass ℂ G G] [IsScalarTower ℂ G G] [IsScalarTower ℚ ℂ G] [FiniteDimensional ℂ G]
    (P : Bool → Submodule ℂ G) (H : Submodule ℂ G)
    (even odd : Multiset (Module.Dual ℂ H)) (w : H ≃ₗ[ℂ] H),
    BasicClassical P → Cartan P H →
    PositiveHalf H (P false) even → PositiveHalf H (P true) odd →
    w ∈ weylGroup (P false) H →
    let W := w.symm.dualMap
    let ρ := (1 / 2 : ℂ) • (even.sum - odd.sum)
    (∀ i a, Module.finrank ℂ (weightSpace H (P i) (W a)) =
      Module.finrank ℂ (weightSpace H (P i) a)) ∧
    W ρ = ρ + (odd - odd.map W).sum - (even - even.map W).sum := by sorry

end
end OMA.S_mo_315142_c2
