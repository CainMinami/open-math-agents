-- corrects: oeis-a361047
import Mathlib

/-!
OEIS A361047（Paul D. Hanna，https://oeis.org/A361047 ，CC BY-SA 4.0）。
原条目从 n = 1 开始，A(x) = ∑_{n ≥ 1} a(n) x^(2n-1)。
这里检验原文印出的猜想。父题把序号改为从零开始，实际检验了另一命题。
若把父题的条件换回 OEIS 序号，应写成 n = (3^k + 1)/2。
下文保留印出的减号，因此 n = 2 给出反例。
-/

namespace OMA.S_oeis_a361047_c2

/-- Formal derivative of a power series `A(x) = ∑ c_m x^m`: `(derivPS A).coeff m = (m + 1) * A.coeff (m + 1)`. -/
noncomputable def derivPS (A : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => ((m + 1 : ℕ) : ℤ) * A.coeff (m + 1)

/-- Formal substitution `F(G(x))` for `G` with `G.coeff 0 = 0`, defined coefficientwise by
`[x^n] F(G(x)) = ∑_{m=0}^n F.coeff m * (G ^ m).coeff n`. -/
noncomputable def compPS (F G : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 1), F.coeff m * (G ^ m).coeff n

/-- Functional equation for OEIS A361047:
`A(0) = 0`, `A'(0) = 1`, and `A(x - x^3 * A'(x)^2) = x`. -/
def SatisfiesA361047 (A : PowerSeries ℤ) : Prop :=
  A.coeff 0 = 0 ∧
  A.coeff 1 = 1 ∧
  compPS A (PowerSeries.X - PowerSeries.X ^ 3 * (derivPS A) ^ 2) = PowerSeries.X

theorem main :
    (∃ A : PowerSeries ℤ, SatisfiesA361047 A) ∧
    (∀ A : PowerSeries ℤ, SatisfiesA361047 A →
      ∀ n : ℕ, 1 ≤ n →
        (A.coeff (2 * n - 1) % 3 = 1 ↔ ∃ k : ℕ, n = (3 ^ k - 1) / 2) ∧
        ((¬ ∃ k : ℕ, n = (3 ^ k - 1) / 2) → A.coeff (2 * n - 1) % 3 = 0)) := by
  sorry

end OMA.S_oeis_a361047_c2
