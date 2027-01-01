-- corrects: mo-228526
import Mathlib

/-!
For an abstract group use the directed Cayley graph with all labels. The edge
(x,g) goes to x*g. Its formal reverse uses inverse transport, and is distinct
from the separately labelled edge (x*g,g⁻¹). A frame chooses a point in each
circle torsor. The connection is normalized on edges out of 1 and projective:
replacing two successive labels by their product costs a constant rotation.
This extra condition singles out the connections corresponding to extensions.

The correspondence is on a fixed framed bundle. Changing the section also
changes the chosen lifts of the edge labels. The last clause shows why the
resulting Wilson loop cannot descend to an invariant of the bare extension.
-/

namespace OMA.S_mo_228526_c2

variable {G E : Type} [Group G]

structure Framed (p : E → G) (A : Circle → E → E) (s : G → E) : Prop where
  section_eq : ∀ x, p (s x) = x
  vertical : ∀ z e, p (A z e) = p e
  unit : ∀ e, A 1 e = e
  action : ∀ z w e, A z (A w e) = A (z*w) e
  torsor : ∀ e f, p e = p f → ∃! z, A z e = f

/-- Group axioms in terms of multiplication. The kernel inclusion is
z ↦ A z (s 1), with both its left and right translations specified. -/
structure Extension (p : E → G) (A : Circle → E → E) (s : G → E)
    (m : E → E → E) : Prop where
  assoc : ∀ a b c, m (m a b) c = m a (m b c)
  left : ∀ e, m (s 1) e = e
  right : ∀ e, m e (s 1) = e
  inverse : ∀ e, ∃ f, m e f = s 1 ∧ m f e = s 1
  project : ∀ e f, p (m e f) = p e * p f
  central : ∀ z e, m (A z (s 1)) e = A z e ∧ m e (A z (s 1)) = A z e

structure Connection (p : E → G) (A : Circle → E → E) (s : G → E)
    (T : G → E → E) : Prop where
  covers : ∀ g e, p (T g e) = p e * g
  equivariant : ∀ g z e, T g (A z e) = A z (T g e)
  bijective : ∀ g, Function.Bijective (T g)
  based : ∀ g, T g (s 1) = s g
  identity : ∀ e, T 1 e = e
  projective : ∀ g h, ∃ z, ∀ e, T h (T g e) = A z (T (g*h) e)

def transport (T : G → E → E) : List G → E → E
  | [], e => e
  | g :: l, e => transport T l (T g e)

noncomputable def integral (θ : G → G → Circle) : G → List G → Circle
  | _, [] => 1
  | x, g :: l => θ x g * integral θ (x*g) l

def Holonomy (p : E → G) (A : Circle → E → E) (T : G → E → E)
    (l : List G) (z : Circle) : Prop :=
  ∀ e, p e = 1 → transport T l e = A z e

theorem main :
    (∀ {G E : Type} [Group G] [Group E] (π : E →* G), Function.Surjective π →
      ∀ ι : Circle →* E, Function.Injective ι →
      (∀ e, π e = 1 ↔ e ∈ Set.range ι) → (∀ z e, ι z * e = e * ι z) →
      ∃ s : G → E, Framed (⇑π) (fun z e => ι z * e) s ∧
        Extension (⇑π) (fun z e => ι z * e) s (· * ·)) ∧
    ∀ {G E : Type} [Group G] (p : E → G) (A : Circle → E → E) (s : G → E),
      Framed p A s →
      (∀ m, Extension p A s m → ∃! T, Connection p A s T ∧
        ∀ g e, T g e = m e (s g)) ∧
      (∀ T, Connection p A s T → ∃! m, Extension p A s m ∧
        ∀ g e, T g e = m e (s g)) ∧
      (∀ T, Connection p A s T → ∃! θ : G → G → Circle,
        (∀ x g, T g (s x) = A (θ x g) (s (x*g))) ∧
        ∀ l : List G, l.prod = 1 → ∀ z, Holonomy p A T l z ↔ z = integral θ 1 l) ∧
      (∀ m, Extension p A s m → ∀ g : G, g ≠ 1 →
        ∃ ρ : G → Circle, ρ 1 = 1 ∧
          Framed p A (fun x => A (ρ x) (s x)) ∧
          Extension p A (fun x => A (ρ x) (s x)) m ∧
          ∃ z w, z ≠ w ∧ Holonomy p A (fun h e => m e (s h)) [g,g⁻¹] z ∧
            Holonomy p A (fun h e => m e (A (ρ h) (s h))) [g,g⁻¹] w) := by sorry

end OMA.S_mo_228526_c2
