-- corrects: mo-439170
import Mathlib

/-!
https://mathoverflow.net/questions/439170

单形维数无界。自同构在无限顶点上任意，
在有限顶点上由同一个奇素数置换诱导。下面给出该置换的算术判据，
只需检查互素的整数对。顶点取全幂集，零的支持为全体奇素数。
-/

namespace OMA.S_mo_439170_c2

abbrev OddPrime := {p : ℕ // p.Prime ∧ 2 < p}
abbrev Vertex := Set OddPrime

def P (a : ℤ) : Vertex := {p | (p.val : ℤ) ∣ a}

def Realizes (A B C : Vertex) : Prop :=
  ∃ x y : ℤ, P x = A ∧ P y = B ∧ P (x + y) = C

def Simplex (S : Set Vertex) : Prop :=
  S.Finite ∧ ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, A ≠ B → A ≠ C → B ≠ C → Realizes A B C

def IsAut (e : Equiv.Perm Vertex) : Prop :=
  ∀ S : Set Vertex, Simplex S ↔ Simplex (e '' S)

/-- 互素加法的算术检验。输入的三个支持两两不交。 -/
def PreservesSums (σ : Equiv.Perm OddPrime) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → P x ≠ P y → P x ≠ P (x+y) → P y ≠ P (x+y) →
    ∃ u v : ℤ, P u = σ '' P x ∧ P v = σ '' P y ∧ P (u+v) = σ '' P (x+y)

theorem main :
    (∀ n : ℕ, ∃ f : Fin n → Vertex, Function.Injective f ∧ Simplex (Set.range f)) ∧
    (∃ e : Equiv.Perm Vertex, IsAut e ∧ e ≠ 1) ∧
    (∀ e : Equiv.Perm Vertex, IsAut e ↔
      ∃ σ : Equiv.Perm OddPrime, PreservesSums σ ∧ PreservesSums σ.symm ∧
        ∀ A : Vertex, A.Finite → e A = σ '' A) := by sorry

end OMA.S_mo_439170_c2
