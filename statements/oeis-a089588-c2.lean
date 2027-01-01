-- corrects: oeis-a089588
import Mathlib

/-!
OEIS A089588 评论中的必要条件猜想，关于 A089587 的所有正整数输入。
https://oeis.org/A089588
-/
namespace OMA.S_oeis_a089588_c2

def descCount (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n - 1),
    if (k ^ (i + 2) % n) < (k ^ (i + 1) % n) then 1 else 0

noncomputable def A089587 (n : ℕ) : ℕ :=
  if n = 1 then 0 else if n = 2 then 1 else
    sInf {k : ℕ | 0 < k ∧ k < n ∧ ∀ j : ℕ, 0 < j → j < n → descCount n j ≤ descCount n k}

theorem main : ∀ n : ℕ, 0 < n → A089587 n = 2 → ∃ j : ℕ, n = 2 ^ (2 ^ j) + 1 := by
  sorry

end OMA.S_oeis_a089588_c2
