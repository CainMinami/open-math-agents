-- corrects: mo-126741
import Mathlib

/-!
MathOverflow 126741. For fixed composable maps and a reference composite x,
a candidate composite with a comparison homotopy is an object of Under x
in the mapping groupoid. Morphisms are commuting triangles. Forgetting the
comparison instead gives the full component of x.

For a complex supported in degrees 1 and 0 over a field the mapping space
is a 1-type. The chain homotopy groupoid models it directly since degree
two maps vanish and vector spaces are projective. Thus the groupoid
distinction suffices here without changing the complex.
-/
namespace OMA.S_mo_126741_c2
open CategoryTheory

/-- Criterion for equivalence to the terminal category. -/
def Contractible (C : Type) [Category.{0} C] : Prop :=
  Nonempty C ∧ ∀ a b : C, ∃! _ : a ⟶ b, True

/-- The same criterion in the full subgroupoid on objects reachable from x. -/
def ComponentContractible {G : Type} [Groupoid.{0} G] (x : G) : Prop :=
  ∀ a b : G, Nonempty (x ⟶ a) → Nonempty (x ⟶ b) → ∃! _ : a ⟶ b, True

abbrev Op (K A : Type) [Field K] [AddCommGroup A] [Module K A] := A →ₗ[K] A
variable {K A : Type} [Field K] [AddCommGroup A] [Module K A]

structure EndMap (d : Op K A) where
  lo : Op K A
  hi : Op K A
  comm : d.comp hi = lo.comp d

def identity (d : Op K A) : EndMap d := ⟨LinearMap.id, LinearMap.id, by simp⟩

variable {d : Op K A}
def Homotopy (f g : EndMap d) :=
  {h : Op K A // g.lo - f.lo = d.comp h ∧ g.hi - f.hi = h.comp d}

instance : Groupoid.{0} (EndMap d) where
  Hom := Homotopy
  id f := ⟨0, by simp⟩
  comp {f g k} p q := ⟨p.val + q.val, by
    rw [LinearMap.comp_add, LinearMap.add_comp, ← p.property.1, ← p.property.2,
      ← q.property.1, ← q.property.2]
    constructor <;> abel⟩
  inv p := ⟨-p.val, by
    rw [LinearMap.comp_neg, LinearMap.neg_comp, ← p.property.1, ← p.property.2]
    simp⟩
  id_comp p := Subtype.ext (zero_add p.val)
  comp_id p := Subtype.ext (add_zero p.val)
  assoc p q r := Subtype.ext (add_assoc p.val q.val r.val)
  inv_comp p := Subtype.ext (neg_add_cancel p.val)
  comp_inv p := Subtype.ext (add_neg_cancel p.val)

/-- Both homology spaces are A when d = 0. -/
def QuasiIsoZero (f : EndMap (0 : Op K A)) : Prop :=
  Function.Bijective f.lo ∧ Function.Bijective f.hi

theorem main :
    (∀ (G : Type) [Groupoid.{0} G] (x : G),
      Contractible (Under x) ∧ (ComponentContractible x ↔ Subsingleton (x ⟶ x))) ∧
    (∀ (K A : Type) [Field K] [CharZero K] [AddCommGroup A] [Module K A] [Nontrivial A],
      let e := identity (0 : Op K A)
      QuasiIsoZero e ∧
      (∀ f, Nonempty (e ⟶ f) ↔ f = e) ∧
      Contractible (Under e) ∧ Infinite (e ⟶ e) ∧ ¬ ComponentContractible e) := by sorry

end OMA.S_mo_126741_c2
