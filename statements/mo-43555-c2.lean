-- corrects: mo-43555
import Mathlib

/-!
MathOverflow 43555，Optimization of relative entropy。
尺寸从 1 到 n。固定已发出的箱子，按加入当前箱子后的总数归一化。
在输入分布满支撑时，单步只需比较各候选尺寸自身的 KL 项增量。
Real.log 0 = 0 实现零质量项的约定。

按原帖回答，以观察箱子后产品尺寸的条件熵衡量保密程度。
具体历史记录的是 (产品尺寸, 箱子尺寸)，每次发货等权。
前三次为 (1,2), (2,2), (3,3)，当前产品尺寸 1，最大箱号 3。
时间为 1，预算为 21/2。比较所有合法选择，并检验原帖对 λ 的驻点要求。
-/
namespace OMA.S_mo_43555_c2

noncomputable section

def freq {n : ℕ} (xs : List (Fin n)) (j : Fin n) : ℝ :=
  (xs.count j : ℝ) / xs.length

def term (q p : ℝ) := q * Real.log (q / p)

def kl {n : ℕ} (p q : Fin n → ℝ) := ∑ j, term (q j) (p j)

def gain {n : ℕ} (p : Fin n → ℝ) (h : List (Fin n)) (b : Fin n) :=
  let m : ℝ := h.length + 1
  let k : ℝ := h.count b
  term ((k + 1) / m) (p b) - term (k / m) (p b)

def cost {n : ℕ} (h : List (Fin n)) (b : Fin n) (T : ℝ) :=
  (((h.map (fun j => (j.val + 1 : ℕ))).sum : ℝ) + (b.val + 1 : ℕ)) / T

def legal {n : ℕ} (h : List (Fin n)) (a : Fin n) (ms : ℕ) (T B : ℝ) (b : Fin n) :=
  a ≤ b ∧ b.val + 1 ≤ ms ∧ cost h b T ≤ B

def past : List (Fin 3 × Fin 3) := [(0,1), (1,1), (2,2)]
def sample (b : Fin 3) := ((0 : Fin 3), b) :: past
def input := freq ((sample 0).map Prod.fst)
def output (b : Fin 3) := freq ((sample b).map Prod.snd)
def joint (b x y : Fin 3) : ℝ :=
  ((sample b).count (x,y) : ℝ) / (sample b).length

/-- H(X | Y) = −∑ P(x,y) log (P(x,y) / P(y)). -/
def privacy (b : Fin 3) :=
  -(∑ x : Fin 3, ∑ y : Fin 3, term (joint b x y) (output b y))

def lagrangian (b : Fin 3) (l : ℝ) :=
  kl input (output b) + l * (cost (past.map Prod.snd) b 1 - 21/2)

theorem main :
    (∀ (n : ℕ) (p : Fin n → ℝ) (h : List (Fin n)) (a : Fin n)
        (ms : ℕ) (T B : ℝ), 0 < T → 0 < B →
      (∀ j, 0 < p j) → (∑ j, p j) = 1 →
      (∃ b, legal h a ms T B b) →
      ∃ b, legal h a ms T B b ∧
        (∀ c, legal h a ms T B c → gain p h c ≤ gain p h b) ∧
        (∀ c, legal h a ms T B c → kl p (freq (c :: h)) ≤ kl p (freq (b :: h))) ∧
        ∀ c, kl p (freq (b :: h)) - kl p (freq (c :: h)) =
          gain p h b - gain p h c) ∧
    (∀ j, 0 < input j) ∧ (∑ j, input j) = 1 ∧
    (∀ z ∈ past, z.1 ≤ z.2) ∧
    (∀ b : Fin 3, legal (past.map Prod.snd) 0 3 1 (21/2) b ∧
      (∑ j, output b j) = 1 ∧ ¬ (∀ j, output b j = 1/3)) ∧
    (∀ b : Fin 3, b ≠ 1 → kl input (output b) < kl input (output 1)) ∧
    privacy 1 < privacy 2 ∧
    (∀ l : ℝ, deriv (lagrangian 1) l ≠ 0) := by sorry

end
end OMA.S_mo_43555_c2
