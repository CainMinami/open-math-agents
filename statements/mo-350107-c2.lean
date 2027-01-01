-- corrects: mo-350107
import Mathlib

namespace OMA.S_mo_350107_c2
noncomputable section
open Finset

abbrev Word (k : ℕ) := Fin k → Bool
abbrev Blocks (m k : ℕ) := Fin m → Word k
abbrev PairPoly := AddMonoidAlgebra ℕ (ℕ × ℕ)
abbrev Table := AddMonoidAlgebra ℕ (ℕ × ℕ × ℕ × ℕ)

def bit (x z : Bool) : ℕ := if x = z then 0 else 1
def dist {k : ℕ} (x z : Word k) := ∑ j, bit (x j) (z j)
def used (n : ℕ) : ℕ := if n = 0 then 0 else 1

def count {m k : ℕ} (x y : Blocks m k) (a b c : ℕ) : ℕ :=
  (univ.filter fun z : Blocks m k =>
    (∑ i, dist (x i) (z i)) = a ∧ (∑ i, dist (y i) (z i)) = b ∧
    (∑ i, used (dist (x i) (z i))) ≤ c ∧
    (∑ i, used (dist (y i) (z i))) ≤ c).card

/-! 每位贡献 1+XY 或 X+Y。块内乘完后再引入两个块计数变量。
四元表最多有 (mk+1)²(m+1)² 个系数，可供所有查询共用。 -/
def term (p q : ℕ) : PairPoly := AddMonoidAlgebra.single (p,q) 1

def localPoly {k : ℕ} (x y : Word k) : PairPoly :=
  ∏ j, if x j = y j then term 0 0 + term 1 1 else term 1 0 + term 0 1

def mark : ((ℕ × ℕ) →₀ ℕ) →+ Table :=
  Finsupp.liftAddHom fun d => AddMonoidAlgebra.singleAddHom
    (d.1, d.2, used d.1, used d.2)

def table {m k : ℕ} (x y : Blocks m k) : Table :=
  ∏ i, mark (localPoly (x i) (y i)).coeff

def query (a b c : ℕ) : ((ℕ × ℕ × ℕ × ℕ) →₀ ℕ) →+ ℕ :=
  Finsupp.liftAddHom fun t =>
    if t.1 = a ∧ t.2.1 = b ∧ t.2.2.1 ≤ c ∧ t.2.2.2 ≤ c then AddMonoidHom.id ℕ else 0

theorem main : ∀ (m k : ℕ) (x y : Blocks m k) (a b c : ℕ),
    count x y a b c = query a b c (table x y).coeff := by sorry

end
end OMA.S_mo_350107_c2
