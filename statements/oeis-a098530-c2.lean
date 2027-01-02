-- corrects: oeis-a098530
import Mathlib

/-!
# A098530 的第一列与 A007426 的素因子公式

来源 https://oeis.org/A098530 和 https://oeis.org/A007426

用四维非负整数格中的有限下闭集表示 solid partition。每个缩小结果按所得
分拆计一次。原猜想是第一列等于有序四因子分解数，行号从 1 开始。
下述加强形式还给出任意正维数的素因子公式，其中 d 是维数减一。
-/

namespace OMA.S_oeis_a098530_c2

def IsPartition {r : ℕ} (m : ℕ) (S : Finset (Fin r → ℕ)) : Prop :=
  S.card = m ∧ ∀ ⦃x y⦄, x ∈ S → y ≤ x → y ∈ S

noncomputable def shrinkings {r : ℕ} (n : ℕ) (S : Finset (Fin r → ℕ)) : ℕ :=
  Set.ncard {U : Finset (Fin r → ℕ) | IsPartition n U ∧ U ⊆ S}

noncomputable def column (r n k : ℕ) : ℕ :=
  Set.ncard {S : Finset (Fin r → ℕ) | IsPartition (n + 1) S ∧ shrinkings n S = k}

noncomputable def T (n k : ℕ) : ℕ := column 4 n k

noncomputable def orderedFactors (r m : ℕ) : ℕ :=
  Set.ncard {a : Fin r → ℕ | (∀ i, 0 < a i) ∧ (∏ i, a i) = m}

theorem main :
    (∀ n : ℕ, 1 ≤ n → T n 1 = orderedFactors 4 (n + 1)) ∧
    (∀ d n : ℕ, column (d + 1) n 1 =
      ∏ p ∈ (n + 1).primeFactors, ((n + 1).factorization p + d).choose d) := by
  sorry

end OMA.S_oeis_a098530_c2
