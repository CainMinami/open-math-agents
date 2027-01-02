-- corrects: mo-398071
import Mathlib

namespace OMA.S_mo_398071_c2

/-!
https://mathoverflow.net/questions/398071

采用原题给出的 U(n) 特征标表述。用 ℤ[ℤⁿ] 表示极大环面上的 Laurent 多项式。
Weyl 公式的移位取 (0, -1, ..., 1-n)，与通常阶梯相差常向量，
因此分子和分母同时乘了同一个可逆单项式。最高权允许任意整数分量。
-/

abbrev Lattice (n : ℕ) := Fin n → ℤ
abbrev Weight (n : ℕ) := {a : Lattice n // Antitone a}
abbrev Laurent (n : ℕ) := AddMonoidAlgebra ℤ (Lattice n)

variable {n : ℕ}

def shift (a : Weight n) : Lattice n := fun i => a.val i - (i.val : ℤ)

noncomputable def alternant (b : Lattice n) : Laurent n :=
  ∑ σ : Equiv.Perm (Fin n), AddMonoidAlgebra.single (b ∘ σ) (Equiv.Perm.sign σ : ℤ)

noncomputable def denom (n : ℕ) : Laurent n :=
  alternant (fun i : Fin n => -(i.val : ℤ))

/-- 任意正秩的广义 Schur 特征标由 Weyl 公式唯一确定。两个特征标的乘积
有唯一的有限整系数分解，ν 的重数为从 A(λ+δ) s_μ 中提取的 ν+δ 项系数。 -/
theorem main : ∀ n : ℕ, 0 < n →
    ∃ s : Weight n → Laurent n,
      (∀ a, denom n * s a = alternant (shift a)) ∧
      (∀ t : Weight n → Laurent n, (∀ a, denom n * t a = alternant (shift a)) → t = s) ∧
      ∀ a b : Weight n, ∃ c : Weight n →₀ ℤ,
        s a * s b = c.sum (fun v m => m • s v) ∧
        (∀ v, c v = (alternant (shift a) * s b).coeff (shift v)) ∧
        ∀ d : Weight n →₀ ℤ, s a * s b = d.sum (fun v m => m • s v) → d = c := by
  sorry

end OMA.S_mo_398071_c2
