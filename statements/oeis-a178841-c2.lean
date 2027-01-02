-- corrects: oeis-a178841
import Mathlib.Init

/-!
A178841. Bergeron–Reutenauer basis in degrees three and four.
Source: https://oeis.org/A178841
Credit: F. Bergeron and C. Reutenauer, @pankajarm

The parent tested an inequality against a stored list. Here we prove
integral basis changes in the first two nontrivial degrees. We use the
entry's published pure inverting indices 21, then 121 and 211.
Coordinates are coefficients of monomial quasisymmetric functions M.

Degree three has rows 3,21,12,111 and columns m3,m21,m111,M21.
Degree four has rows 4,31,13,22,211,121,112,1111 and columns
m4,m31,m22,m211,m1111,M1*M21,M121,M211. Lowercase m denotes the
symmetric sum of the distinct rearrangements. The product in column
six expands by inserting a 1 or increasing one part of 21, giving
M121 + 2 M211 + M31 + M22. The two-sided inverses give both spanning
and uniqueness. We take the indices and multiplication rule as given
and make no assertion in higher degrees.
-/

namespace OMA.S_oeis_a178841_c2

abbrev V3 := Int × Int × Int × Int
abbrev V4 := Int × Int × Int × Int × Int × Int × Int × Int

def expand3 (x : V3) : V3 :=
  let (a,b,c,u) := x
  (a,b+u,b,c)

def expand4 (x : V4) : V4 :=
  let (a,b,c,d,e,z,u,v) := x
  (a,b+z,b,c+z,d+2*z+v,d+z+u,d,e)

def basis (V : Type) (expand : V → V) : Prop :=
  ∃ coordinates : V → V,
    (∀ x, expand (coordinates x) = x) ∧ (∀ x, coordinates (expand x) = x)

theorem main : basis V3 expand3 ∧ basis V4 expand4 := by sorry

end OMA.S_oeis_a178841_c2
