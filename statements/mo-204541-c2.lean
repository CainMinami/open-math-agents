-- corrects: mo-204541
import Mathlib

/-!
用布尔向量参数化边长为 2|m| 的立方体。m ≠ 0 时每个顶点恰有一个编码。
任意二分由 f 给出，false 对应 S_F，true 对应 S_G，允许某一类为空。
两类局部敏感度的最大值等于所有顶点的最大值。邻点按翻转一个坐标计数。
-/
namespace OMA.S_mo_204541_c2

open MvPolynomial

variable {n : ℕ}

def vertex (m : ℝ) (x : Fin n → Bool) : Fin n → ℝ :=
  fun i => if x i then m else -m

def sensitivity (f : (Fin n → Bool) → Bool) : ℕ :=
  Finset.univ.sup fun x =>
    (Finset.univ.filter fun i => f (Function.update x i (!x i)) ≠ f x).card

def fits (m a b : ℝ) (f : (Fin n → Bool) → Bool) (F G : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ x, (eval (vertex m x) F = a ↔ f x = false) ∧
       (eval (vertex m x) G = b ↔ f x = true)

theorem main :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ (n : ℕ) (m a b : ℝ) (f : (Fin n → Bool) → Bool) (F G : MvPolynomial (Fin n) ℝ),
        m ≠ 0 → a ≠ b → fits m a b f F G →
        (∀ F' G', fits m a b f F' G' →
          F.totalDegree ≤ F'.totalDegree ∧ G.totalDegree ≤ G'.totalDegree) →
        (max F.totalDegree G.totalDegree : ℝ) ≤ (sensitivity f : ℝ) ^ c := by
  sorry

end OMA.S_mo_204541_c2
