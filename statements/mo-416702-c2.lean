-- corrects: mo-416702
import Mathlib.Init

/-!
Normalizing the log canonical threshold on a curve, https://mathoverflow.net/questions/416702
Credit: @pankajarm
Partial answer using Dori Bejleri's normalization. In the multiplicity model
for the projective line with O(d), one boundary point of weight a/b and other
multiplicities in a list, we test log canonicity coefficient by coefficient.
The sharp uniform normalized threshold is the positive (b-a)/(bd), tested
on rational parameters r/s. Scaling the unnormalized sum, as in the question,
admits no positive uniform parameter. No higher dimensional geometry is proved.
-/

namespace OMA.S_mo_416702_c2

def normalized (d a b r s : Nat) : Prop :=
  ∀ (m x : Nat) (ys : List Nat), 0 < m → x + ys.sum = d*m →
    b*r*x ≤ (b-a)*s*m ∧ ∀ y ∈ ys, r*y ≤ s*m

def original (d a b r s : Nat) : Prop :=
  ∀ (m x : Nat) (ys : List Nat), 0 < m → x + ys.sum = d*m →
    r*(b*x+a) ≤ b*s ∧ ∀ y ∈ ys, r*y ≤ s

theorem main : ∀ d a b r s : Nat, 0 < d → 0 < a → a < b → 0 < s →
    (normalized d a b r s ↔ b*r*d ≤ (b-a)*s) ∧
    (original d a b r s ↔ r = 0) := by sorry

end OMA.S_mo_416702_c2
