-- corrects: mo-400612
import Mathlib

/-!
# MathOverflow 400612 的几乎处处下界

原题 https://mathoverflow.net/questions/400612 也接受对几乎所有 n 成立的改进。
取 N = 2^(6k+10)。在区间 [2N,128N) 内，统计存在正整数 m ≤ kN 满足整除条件的 n。
这些区间首尾相接，覆盖所有充分大的 n。例外数上界为 O(k^5 2^(4k))，
除以区间长度 126N 后趋于零。对区间内其余的 n，每个满足条件的正整数 m 都有
m > kN > kn/128，由此得到 n log n 量级的下界。
-/

namespace OMA.S_mo_400612_c2

open Finset

theorem main : ∀ k : ℕ, 1 ≤ k →
    let N := 2 ^ (6*k+10)
    let B := 2 ^ (2*k+6)
    let G := (2*k)*(6*k+20)+1
    ((Ico (2*N) (128*N)).filter fun n =>
      ∃ m ∈ Icc 1 (k*N), (2^n-1) ∣ (3^m-1)).card ≤
        (128*B) * (k*B+1) * (2*k+1) * G * (2*k+1) := by sorry

end OMA.S_mo_400612_c2
