-- corrects: mo-20135
import Mathlib

/-!
原题 https://mathoverflow.net/questions/20135 的遗传图类情形。按标号计数。
用 g(s) = s ⌊log₂ s⌋，取 c = 1，离散阈值为首个 g(s) > n 的 s，
即检查所有 g(s) ≤ n 的大小（包含原帖末段要求的端点）。
下界中的任意自然数倍表示指数为 ω(n log n)。
-/

namespace OMA.S_mo_20135_c2
open Filter

abbrev Family := ∀ n : ℕ, SimpleGraph (Fin n) → Prop

def localClass (A : Family) (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ s : ℕ, s * Nat.log 2 s ≤ n → ∀ e : Fin s ↪ Fin n, A s (G.comap e)

theorem main : ∃ A : Family,
    (∀ n G, A n G → ∀ s (e : Fin s ↪ Fin n), A s (G.comap e)) ∧
    (∃ C : ℕ, ∀ᶠ n in atTop, {G | A n G}.ncard ≤ 2 ^ (C * (n * Nat.log 2 n))) ∧
    (∀ D : ℕ, ∀ᶠ n in atTop,
      2 ^ (D * (n * Nat.log 2 n)) ≤ {G | localClass A n G}.ncard) := by
  sorry

end OMA.S_mo_20135_c2
