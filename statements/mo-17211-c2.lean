-- corrects: mo-17211
import Mathlib

/-!
# 从 Spec R 判定 Witt 向量环的额外素理想

https://mathoverflow.net/questions/17211

原题中的两族自然素理想分别来自向 W(R/P) 的映射和向 R/P 的第零坐标映射。
这里给出一般的存在性判据，并对每个严格特化 P < Q 指定一族额外素理想。
取任意 a ∈ Q ∖ P，第 n 个素理想中 [a] 等于 p^(n+1)，这也刻画了这族
素理想所满足的不同关系。特别地，任何非域的完美整环都有无穷多个额外素理想。
-/

namespace OMA.S_mo_17211_c2

variable (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R]

/-- 所有坐标均落在 P 中的 Witt 向量。 -/
noncomputable def horizontal (P : Ideal R) : Ideal (WittVector p R) :=
  RingHom.ker (WittVector.map (p := p) (Ideal.Quotient.mk P))

/-- 第零坐标落在 P 中的 Witt 向量。 -/
noncomputable def vertical (P : Ideal R) : Ideal (WittVector p R) :=
  Ideal.comap WittVector.constantCoeff P

/-- 排除两族自然素理想，包括零素理想（当 R 是整环时）。 -/
def Extra (I : Ideal (WittVector p R)) : Prop :=
  I.IsPrime ∧ ∀ P : Ideal R, P.IsPrime → I ≠ horizontal p P ∧ I ≠ vertical p P

/-- 自然的两族穷尽整个谱当且仅当基环的谱离散。每个严格特化都给出
一族两两不可比的额外素理想，位于对应的两个自然素理想之间。 -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p] [PerfectRing R p],
      ((¬ ∃ I : Ideal (WittVector p R), Extra p I) ↔ DiscreteTopology (PrimeSpectrum R)) ∧
      (∀ P Q : Ideal R, P.IsPrime → Q.IsPrime → P < Q →
        ∀ a : R, a ∈ Q → a ∉ P →
          ∃ F : ℕ → Ideal (WittVector p R),
            (∀ n, Extra p (F n) ∧ horizontal p P < F n ∧ F n < vertical p Q ∧
              WittVector.teichmuller p a - (p : WittVector p R) ^ (n + 1) ∈ F n) ∧
            ∀ m n, m ≠ n → ¬ F m ≤ F n) := by
  sorry

end OMA.S_mo_17211_c2
