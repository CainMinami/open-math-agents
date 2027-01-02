-- corrects: mo-453148
import Mathlib.Init

/-!
Composition of averaged maps between spaces, https://mathoverflow.net/questions/453148
Credit: @pankajarm
Partial answer for mlbj. Replace identity maps by isometric references.
Two midpoint-averaged maps compose to a 3/4-averaged map when the second
reference preserves midpoints. We use relations meaning distance at most r
and the stated convexity and barycenter laws for interpolation. In affine
spaces third and quarter below weight their second arguments by 2/3 and 3/4.
The result concerns composition and nonexpansiveness, without iteration.
-/

namespace OMA.S_mo_453148_c2

def NE {R X Y : Type} (A : R → X → X → Prop) (B : R → Y → Y → Prop)
    (f : X → Y) : Prop := ∀ r x y, A r x y → B r (f x) (f y)

def Iso {R X Y : Type} (A : R → X → X → Prop) (B : R → Y → Y → Prop)
    (f : X → Y) : Prop := ∀ r x y, A r x y ↔ B r (f x) (f y)

def Convex {R X : Type} (A : R → X → X → Prop) (m : X → X → X) : Prop :=
  ∀ r x y u v, A r x y → A r u v → A r (m x u) (m y v)

def Avg {R X Y : Type} (A : R → X → X → Prop) (B : R → Y → Y → Prop)
    (m : Y → Y → Y) (i f : X → Y) : Prop :=
  ∃ u : X → Y, NE A B u ∧ ∀ x, f x = m (i x) (u x)

theorem main : ∀ (R H G K : Type) (A : R → H → H → Prop)
    (B : R → G → G → Prop) (C : R → K → K → Prop)
    (mid : G → G → G) (half third quarter : K → K → K)
    (i f : H → G) (j g : G → K),
    Iso A B i → Iso B C j → Convex B mid → Convex C half → Convex C third →
    (∀ x y, j (mid x y) = half (j x) (j y)) →
    (∀ x y z, half (half x y) z = quarter x (third y z)) →
    Avg A B mid i f → Avg B C half j g →
    Iso A C (j ∘ i) ∧ NE A C (g ∘ f) ∧ Avg A C quarter (j ∘ i) (g ∘ f) := by sorry

end OMA.S_mo_453148_c2
