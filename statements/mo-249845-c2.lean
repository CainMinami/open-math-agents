-- corrects: mo-249845
import Mathlib

/-!
# Real dimension of the compact symmetric space E VI, with the misprint fixed

Source: https://mathoverflow.net/questions/249845

The post asks whether its proposed description of the compact E₇ symmetric spaces is
correct. Its second paragraph calls E VI a 32-dimensional symmetric space, but its fourth
paragraph lists the dimensions 22, 32, 38 of the "one dimensional versions" as smaller by 32
than the first ones, which gives 54, 64, 70 for E VII, E VI, E V. We formalize the dimension
of E VI that the post's own count gives.

What was corrected (review issue #323465, reported by Cameron-Lyons): the previous edition
`mo-249845` isolated the slip "32-dimensional" in the second paragraph, so its accepted
disproof refutes only that misprint. This edition states the value 64 that the fourth
paragraph implies (also 133 − 66 − 3 = 64 for the compact symmetric pair with isotropy
algebra so(12) ⊕ sp(1)). The root-space model and every definition are unchanged.

Credit: corrected statement: @TataSatyaPratheek; the misprint was pointed out in review issue
#323465 (Cameron-Lyons).

Not stated here: the post's questions on the involutions, the fixed spaces and the
Barton–Sudbery construction.

We use the root-space model for the complexified tangent at the identity coset.
In the standard E₇ root system in the hyperplane perpendicular to e₇ + e₈,
take α = e₇ − e₈. The toral involution given by the coroot α acts on the β root
line by the sign of the parity of ⟨β, α∨⟩. Its fixed roots are the D₆ roots
on the first six coordinates and the two A₁ roots ±α. The compact symmetric
pair with this fixed Lie algebra is E VI (Yokota, Exceptional Lie Groups,
Theorem 4.11.15). The Cartan directions are fixed. Each odd root contributes
one complex line to the complexified tangent. Complexification preserves dimension
when passing from real dimension to complex dimension.
-/

namespace OMA.S_mo_249845_c2

/-- An increasing pair of indices for a root of D₆. -/
abbrev D6Indices := {p : Fin 6 × Fin 6 // p.1 < p.2}

/-- Signs on the first six coordinates of an E₇ half-integral root.
The last two signs are opposite, so the first six must have odd minus parity. -/
abbrev HalfSigns := {s : Fin 6 → Bool //
  ((Finset.univ.filter fun i => s i = true).card) % 2 = 1}

/-- The three families of E₇ roots: D₆, A₁, and half-integral roots. -/
abbrev E7Root := (D6Indices × Bool × Bool) ⊕ (Bool ⊕ (HalfSigns × Bool))

def sign (minus : Bool) : ℤ := if minus then -1 else 1

/-- Twice the coordinates of the root, with indices starting at zero. -/
def twiceRoot : E7Root → Fin 8 → ℤ
  | .inl (p, a, b), i =>
      if i.val = p.val.1.val then 2 * sign a
      else if i.val = p.val.2.val then 2 * sign b
      else 0
  | .inr (.inl a), i =>
      if i = 6 then 2 * sign a
      else if i = 7 then -2 * sign a
      else 0
  | .inr (.inr (s, a)), i =>
      if h : i.val < 6 then sign (s.val ⟨i.val, h⟩)
      else if i = 6 then sign a
      else -sign a

/-- The coroot equals α in this normalization. The difference of the last
two doubled coordinates is twice its pairing with the root. -/
def tangentRoot (r : E7Root) : Prop :=
  (twiceRoot r 6 - twiceRoot r 7) % 4 = 2

instance (r : E7Root) : Decidable (tangentRoot r) := by
  unfold tangentRoot
  infer_instance

/-- Root coordinates on the complexification of the real tangent to E VI. -/
abbrev EVIComplexTangent := ({r : E7Root // tangentRoot r} → ℂ)

/-- E VI has real dimension 64, as the post's own dimension count gives. -/
theorem main : Module.finrank ℂ EVIComplexTangent = 64 := by sorry

end OMA.S_mo_249845_c2
