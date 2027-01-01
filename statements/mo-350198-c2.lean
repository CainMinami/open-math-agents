-- corrects: mo-350198
import Mathlib

namespace OMA.S_mo_350198_c2
abbrev V (K : Type) (n : ℕ) := Fin n → K
abbrev A (K : Type) [Field K] (n : ℕ) := ExteriorAlgebra K (V K n)

/-!
对任意有限域，按商模的 socle 逐维扩张。U 是已选空间，D 是排除的向量集。
每次只考虑模 U 被所有一次元消去的非零类。按任意单射编号取目标理想中
第一个符合条件的向量，将编号更小的候选全部排除，从而对每个理想只计一次。
递推右端只使用域上的线性运算、外乘和有限求和，深度至多为外代数的维数。
-/

variable {K : Type} [Field K] {n : ℕ}

def candidates (U : Submodule K (A K n)) : Set (A K n) :=
  {x | x ∉ U ∧ ∀ v : V K n, ExteriorAlgebra.ι K v * x ∈ U}

def extend (U : Submodule K (A K n)) (x : A K n) : Submodule K (A K n) :=
  U ⊔ Submodule.span K {x}

def exclude (num : A K n ↪ ℕ) (U : Submodule K (A K n)) (D : Set (A K n))
    (x : A K n) : Set (A K n) :=
  D ∪ {y | y ∈ candidates U ∧ num y < num x}

open scoped Classical in
noncomputable def count (num : A K n ↪ ℕ) :
    ℕ → Submodule K (A K n) → Set (A K n) → ℕ
  | 0, U, D => if ∃ x ∈ U, x ∈ D then 0 else 1
  | k + 1, U, D => if ∃ x ∈ U, x ∈ D then 0 else
      1 + ∑ᶠ x : candidates U, count num k (extend U x.val) (exclude num U D x.val)

theorem main : ∀ (K : Type) [Field K] [Finite K] (n : ℕ) (num : A K n ↪ ℕ),
    Nat.card (Submodule (A K n) (A K n)) = count num (2 ^ n) ⊥ ∅ := by sorry

end OMA.S_mo_350198_c2
