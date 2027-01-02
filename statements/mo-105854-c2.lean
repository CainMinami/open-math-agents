-- corrects: mo-105854
import Mathlib

/-!
MathOverflow 105854, https://mathoverflow.net/questions/105854

对每个有限群 G，在群代数中令 W 为所有词值逆元的和，C 为所有交换子的和，
两者都按出现次数计重。判据要求从 a = 0 到 |G|ⁿ 的全部因子 W² − a²C
的乘积为零。对给定的 G，这一等式只涉及群乘法表和整数运算。
这是对所有有限群的词映射判据，未给出自由群中词的句法分类。
-/

namespace OMA.S_mo_105854_c2

noncomputable section

variable {n : ℕ} {G : Type} [Group G]

def wordCount (w : FreeGroup (Fin n)) (g : G) : ℂ :=
  (Nat.card {x : Fin n → G // FreeGroup.lift x w = g} : ℂ)

def IsCharacter (f : G → ℂ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ G V), f = ρ.character

def IsVirtual (f : G → ℂ) : Prop :=
  ∃ χ ψ : G → ℂ, IsCharacter χ ∧ IsCharacter ψ ∧ f = χ - ψ

variable (G) [Fintype G]

def wordSum (w : FreeGroup (Fin n)) : MonoidAlgebra ℂ G :=
  ∑ x : Fin n → G, MonoidAlgebra.of ℂ G (FreeGroup.lift x w)⁻¹

def commutatorSum : MonoidAlgebra ℂ G :=
  ∑ h : G, ∑ g : G, MonoidAlgebra.of ℂ G (g * h * g⁻¹ * h⁻¹)

def hasIdentity (w : FreeGroup (Fin n)) : Prop :=
  ((List.range (Fintype.card G ^ n + 1)).map fun (a : ℕ) =>
    wordSum G w ^ 2 - (a : ℂ) ^ 2 • commutatorSum G).prod = 0

theorem main : ∀ (n : ℕ) (w : FreeGroup (Fin n)),
    (∀ (H : Type) [Group H] [Fintype H], IsVirtual (wordCount w : H → ℂ)) ↔
    (∀ (H : Type) [Group H] [Fintype H], hasIdentity H w) := by
  sorry

end

end OMA.S_mo_105854_c2
