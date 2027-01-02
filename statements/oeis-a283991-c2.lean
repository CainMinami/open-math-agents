-- corrects: oeis-a283991
import Mathlib

/-!
OEIS A283991. Karttunen 猜想的加法公式，指标从 1 开始。
B 是 Stern 多项式，偶数项为 X * B(n)，奇数项为 B(n) + B(n+1)。
-/

namespace OMA.S_oeis_a283991_c2

open Polynomial

noncomputable def B (n : ℕ) : ℤ[X] :=
  if h : n < 2 then C (n : ℤ)
  else if n % 2 = 0 then X * B (n / 2)
  else B (n / 2) + B (n / 2 + 1)
termination_by n
decreasing_by all_goals omega

open Classical in
noncomputable def a (n : ℕ) : ℕ :=
  if 1 < n ∧ Irreducible (B n) then 1 else 0

def A010051 (n : ℕ) : ℕ := if n.Prime then 1 else 0

open Classical in
noncomputable def A305892 (n : ℕ) : ℕ :=
  if (1 < n ∧ ¬ n.Prime) ∧ Irreducible (B n) then 1 else 0

theorem main : ∀ n : ℕ, 1 ≤ n → a n = A010051 n + A305892 n := by sorry

end OMA.S_oeis_a283991_c2
