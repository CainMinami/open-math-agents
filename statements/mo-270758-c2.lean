-- corrects: mo-270758
import Mathlib

/-!
MathOverflow 270758, Concentration of Reduced words.
原题 https://mathoverflow.net/questions/270758
按随机游走的解释，以满足前缀条件的约化词占全部同长度约化词的比例衡量集中程度。
固定有限群及对称生成集后，对任意 m < |G|（包括 ⌊|G| / |S|⌋），
允许随词长重新选取最优集合，最大比例仍趋于零。

第一步在 S 上均匀选取，之后在顶点 x 排除上一字母的逆元 f，
其余 |S| - 1 个选择等概率。每步右乘后检查是否属于 B，初始单位元不受限制。
-/
namespace OMA.S_mo_270758_c2

variable {G : Type} [Group G] [DecidableEq G]

noncomputable def tailProb (S B : Finset G) : ℕ → G → G → ℝ
  | 0, _, _ => 1
  | k + 1, x, f =>
    (∑ s ∈ S.erase f, if x * s ∈ B then tailProb S B k (x * s) s⁻¹ else 0) /
      ((S.erase f).card : ℝ)

noncomputable def trapped (S B : Finset G) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    (∑ s ∈ S, if s ∈ B then tailProb S B k s s⁻¹ else 0) / (S.card : ℝ)

theorem main : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G), 2 ≤ S.card → (∀ s ∈ S, s⁻¹ ∈ S) →
    Subgroup.closure (S : Set G) = ⊤ →
    ∀ m : ℕ, m < Fintype.card G →
    ∃ best : ℕ → Finset G,
      (∀ k, (best k).card = m ∧
        ∀ B : Finset G, B.card ≤ m → trapped S B k ≤ trapped S (best k) k) ∧
      Filter.Tendsto (fun k => trapped S (best k) k) Filter.atTop (nhds 0) := by sorry

end OMA.S_mo_270758_c2
