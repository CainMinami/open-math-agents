-- corrects: mo-416285
import Mathlib

/-!
MathOverflow 416285. A linear-algebraic parametrization over any field.
For each cofactor H, take formal coefficient symbols e_n, impose e_0 = 0
and the indicated finite rows, and choose a basis of the resulting space.
Assign arbitrary scalars to this basis except for the all-zero assignment.
Each output coefficient is the finite linear combination obtained by expressing
e_n in that basis. The basis choice for infinitely many rows is noncomputable.
The second family uses just four shifted entries and the cofactor convolution.
-/

namespace OMA.S_mo_416285_c2

noncomputable section
open MvPowerSeries
abbrev Idx := Bool →₀ ℕ
abbrev Series (k : Type) := MvPowerSeries Bool k
abbrev Row (k : Type) [Zero k] := Idx →₀ k
variable {k : Type} [Field k]

def D (A B F : Series k) : Series k :=
  A * pderiv k false F + B * pderiv k true F

def Solution (A B F : Series k) : Prop :=
  F ≠ 0 ∧ ¬ IsUnit F ∧ F ∣ D A B F

def entry (n : Idx) : Row k := Finsupp.single n 1

def diffEntry (i : Bool) (n : Idx) : Row k :=
  ((n i : k) + 1) • (entry (k := k) (n + Finsupp.single i 1))

def conv (C : Series k) (v : Idx → Row k) (n : Idx) : Row k :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 C • v p.2

def rows (A B H : Series k) (n : Idx) : Row k :=
  conv A (diffEntry false) n + conv B (diffEntry true) n - conv H entry n

def shift (m : Idx) (i : Bool) (n : Idx) : Row k :=
  if m ≤ n then diffEntry i (n - m) else 0

def specialRows (H : Series k) (n : Idx) : Row k :=
  shift (k := k) (Finsupp.single false 1 + Finsupp.single true 1) false n +
  shift (k := k) (Finsupp.single false 3) false n +
  (shift (k := k) (Finsupp.single true 2) true n + shift (k := k) (Finsupp.single true 3) true n) -
  conv H entry n

def relations (r : Idx → Row k) : Submodule k (Row k) :=
  Submodule.span k (insert (entry 0) (Set.range r))

abbrev Space (r : Idx → Row k) := Row k ⧸ relations r
abbrev Data (r : Idx → Row k) := Module.Basis.ofVectorSpaceIndex k (Space r) → k

def generate (r : Idx → Row k) (a : Data r) : Series k :=
  fun n => (Module.Basis.ofVectorSpace k (Space r)).constr k a ((relations r).mkQ (entry n))

def Classifies (A B : Series k) (R : Series k → Idx → Row k) : Prop :=
  (∀ H, Function.Injective (generate (R H))) ∧
  (∀ H a, a ≠ 0 → Solution A B (generate (R H) a) ∧
    D A B (generate (R H) a) = generate (R H) a * H) ∧
  (∀ F, Solution A B F ↔ ∃ H, ∃ a : Data (R H), a ≠ 0 ∧ generate (R H) a = F)

theorem main : ∀ (k : Type) [Field k],
    (∀ A B : Series k, Classifies A B (rows A B)) ∧
    Classifies (k := k) (X false * (X true + X false ^ 2))
      (X true ^ 2 * (1 + X true)) specialRows := by sorry

end
end OMA.S_mo_416285_c2
