-- corrects: mo-299998
import Mathlib

/-!
MathOverflow 299998，问题 1 和 2。取 Catalan 恒等式
C(2n+1,n) = (2n+1) Catalan(n)，将循环旋转提升为扩域乘法。
子集提升为 Grassmannian 上的点，项 [2n+1]q 是每条轨道的点数。
于是轨道数给出 Gaussian 二项式 [2n+1 choose n]q / [2n+1]q，
即通常的 [2n choose n]q / [n+1]q。这里计数的是有理点的轨道。
-/
namespace OMA.S_mo_299998_c2
open scoped Pointwise

abbrev Cycle (n : ℕ) := Multiplicative (ZMod (2*n+1))

def subsets (n : ℕ) : SubMulAction (Cycle n) (Set (Cycle n)) where
  carrier := {s | s.ncard = n}
  smul_mem' a s h := (Set.ncard_smul_set a s).trans h

variable (K L : Type) [Field K] [Field L] [Algebra K L]

noncomputable def planes (n : ℕ) : SubMulAction Lˣ (Submodule K L) where
  carrier := {W | Module.finrank K W = n}
  smul_mem' a W h := by
    let e := (LinearEquiv.smulOfUnit (M := L) a).restrictScalars K
    exact (e.finrank_map_eq W).trans h

def qInt (q d : ℕ) := ∑ i ∈ Finset.range d, q ^ i

def falling (q d n : ℕ) := ∏ i ∈ Finset.range n, qInt q (d-i)

def catalanRule (q n c : ℕ) : Prop :=
  falling q (2*n+1) n = qInt q (2*n+1) * c * falling q n n

theorem main :
    (∀ n : ℕ,
      catalanRule 1 n (catalan n) ∧
      (∀ s : subsets n, Nat.card (MulAction.orbit (Cycle n) s) = qInt 1 (2*n+1)) ∧
      Nat.card (Quotient (MulAction.orbitRel (Cycle n) (subsets n))) = catalan n ∧
      (2*n+1).choose n = qInt 1 (2*n+1) * catalan n) ∧
    (∀ (n : ℕ) (F E : Type) [Field F] [Field E] [Algebra F E] [Finite F] [Finite E],
      Module.finrank F E = 2*n+1 →
      catalanRule (Nat.card F) n (Nat.card (Quotient (MulAction.orbitRel Eˣ (planes F E n)))) ∧
      (∀ W : planes F E n, Nat.card (MulAction.orbit Eˣ W) = qInt (Nat.card F) (2*n+1)) ∧
      Nat.card (planes F E n) = qInt (Nat.card F) (2*n+1) *
        Nat.card (Quotient (MulAction.orbitRel Eˣ (planes F E n)))) := by sorry

end OMA.S_mo_299998_c2
