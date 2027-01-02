-- corrects: mo-181449
import Mathlib

/-!
# 固定点处的多项式界
原题 https://mathoverflow.net/questions/181449

以自然数系数多项式 P 表示 f(x) = P(-x)，从而 cₙ = (-1)ⁿ νₙ。
用最大模作分母，允许采样点上出现零值。常数项为 1 保证分母为正。
第一部分给出一个充分条件，即 (1-f(x))/x 按 d-x 展开时系数非负，
并证明双侧的对数小 o 结论。第二部分说明仅凭原题应用中的系数条件，
甚至单侧的次指数上界也不成立。
-/

namespace OMA.S_mo_181449_c2

open Polynomial Filter

noncomputable def value (P : ℕ[X]) (x : ℝ) : ℝ :=
  (P.map (Nat.castRingHom ℝ)).eval (-x)

noncomputable def ratio (d : ℕ) (P : ℕ[X]) : ℝ :=
  |value P (-1)| / (Finset.range (d+1)).sup'
    ⟨0, by simp⟩ (fun k => |value P k|)

theorem main :
    (∀ P : ℕ → ℕ[X], (∀ d ≥ 2, (P d).natDegree = d ∧
      ∃ Q : ℕ[X], P d = 1 + X * Q.comp (C d + X)) →
      Tendsto (fun d => Real.log (ratio d (P d)) / (d : ℝ)) atTop (nhds 0)) ∧
    (∃ c : ℝ, 1 < c ∧ ∀ N : ℕ, ∃ d ≥ N, ∃ P : ℕ[X],
      P.natDegree = d ∧ P.coeff 0 = 1 ∧ c ^ d ≤ ratio d P) := by
  sorry

end OMA.S_mo_181449_c2
