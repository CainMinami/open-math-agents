-- corrects: mo-439233
import Mathlib

/-!
# Approximate versions of Segre's theorem
https://mathoverflow.net/questions/439233

对每个素数 p ≥ 17，构造至少有 (p-1)/2 个点且不含于任何二次曲线的完备弧。
另对任意正实数 δ 和 c，在任意大的素数域上给出反例，否定原帖的正比例猜想。
射影点以首个非零坐标为 1 的向量表示。二次曲线允许退化，要求定义它的齐次二次型非零。
-/
namespace OMA.S_mo_439233_c2

abbrev Pt (p : ℕ) := ZMod p × ZMod p × ZMod p

def Arc {p : ℕ} (A : Finset (Pt p)) : Prop :=
  (∀ v ∈ A, v.1 = 1 ∨ (v.1 = 0 ∧ v.2.1 = 1) ∨ v = (0,0,1)) ∧
  ∀ a b c : ZMod p, (a,b,c) ≠ (0,0,0) →
    (A.filter fun v => a*v.1 + b*v.2.1 + c*v.2.2 = 0).card ≤ 2

def Complete {p : ℕ} (A : Finset (Pt p)) : Prop :=
  Arc A ∧ ∀ B : Finset (Pt p), Arc B → A ⊆ B → B = A

abbrev Form (p : ℕ) := Fin 6 → ZMod p

def quad {p : ℕ} (q : Form p) (v : Pt p) : ZMod p :=
  q 0*v.1^2 + q 1*v.1*v.2.1 + q 2*v.1*v.2.2 +
  q 3*v.2.1^2 + q 4*v.2.1*v.2.2 + q 5*v.2.2^2

def hits {p : ℕ} (A : Finset (Pt p)) (q : Form p) :=
  A.filter fun v => quad q v = 0

theorem main :
    (∀ p : ℕ, p.Prime → 17 ≤ p → ∃ A : Finset (Pt p),
      Complete A ∧ p ≤ 2*A.card + 1 ∧
      ∀ q : Form p, q ≠ 0 → ∃ v ∈ A, quad q v ≠ 0) ∧
    (∀ δ c : ℝ, 0 < δ → 0 < c → ∀ N : ℕ, ∃ p : ℕ,
      p.Prime ∧ Odd p ∧ N ≤ p ∧ ∃ A : Finset (Pt p), Arc A ∧
      (p : ℝ) ^ (1 - δ) < A.card ∧
      ∀ q : Form p, q ≠ 0 → ((hits A q).card : ℝ) < c * A.card) := by
  sorry

end OMA.S_mo_439233_c2
