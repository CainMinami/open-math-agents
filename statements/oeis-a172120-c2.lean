-- corrects: oeis-a172120
import Mathlib

/-!
OEIS A172120（https://oeis.org/A172120），Artur Jasinski。
验证条目正文列出的全部 56 项（截至 364）及首项的最大值示例。
-/
namespace OMA.S_oeis_a172120_c2

def Admissible (k a : ℕ) : Prop :=
  0 < a ∧ a < k - a ∧ Nat.gcd (Nat.gcd a (k - a)) k = 1

def kernel (k a : ℕ) : ℕ :=
  ∏ p ∈ (a * (k - a) * k).primeFactors, p

noncomputable def quality (k a : ℕ) : ℝ :=
  Real.log k / Real.log (kernel k a)

def Maximizes (k a : ℕ) : Prop :=
  Admissible k a ∧ ∀ x, Admissible k x → quality k x ≤ quality k a

def published : List ℕ :=
  [7,11,13,15,19,21,25,35,40,47,61,63,73,79,95,97,107,115,121,133,143,
   145,149,151,156,166,167,169,181,184,187,191,203,205,207,211,215,221,
   223,227,235,241,255,259,271,273,293,295,301,302,323,329,331,333,355,364]

theorem main :
    (∀ k : ℕ, k ≤ 364 →
      ((∃ a b, a ≠ b ∧ Maximizes k a ∧ Maximizes k b) ↔ k ∈ published)) ∧
    (∀ a, Maximizes 7 a ↔ a = 1 ∨ a = 3) ∧
    quality 7 1 = Real.log 7 / Real.log 42 ∧ quality 7 3 = Real.log 7 / Real.log 42 := by
  sorry

end OMA.S_oeis_a172120_c2
