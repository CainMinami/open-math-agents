-- corrects: mo-265111
import Mathlib

/-! https://mathoverflow.net/questions/265111
集合按下标区分，允许相同的集合出现在不同位置。Fin r 的 x 代表整数 x+1。
对每条禁止边，两端不能同时包含同一个整数。生成函数的指数记录各集合大小。
-/
namespace OMA.S_mo_265111_c2

abbrev Row (p : ℕ) := Fin p → ℕ
abbrev Edge (p : ℕ) := Fin p × Fin p

def edges (p : ℕ) : Finset (Edge p) :=
  Finset.univ.filter fun e => e.1 < e.2

def inc {p : ℕ} (s : Finset (Fin p)) : Row p :=
  fun i => if i ∈ s then 1 else 0

def weight {p : ℕ} (q r : ℕ) (E : Finset (Edge p)) (s : Finset (Fin p)) : ℤ :=
  if s.card * r = p * q ∧ (∀ e ∈ E, ¬ (e.1 ∈ s ∧ e.2 ∈ s)) then 1 else 0

noncomputable def count (p q r : ℕ) : ℤ :=
  ∑ E ∈ (edges p).powerset, (-1 : ℤ)^E.card *
    ((∑ s : Finset (Fin p), AddMonoidAlgebra.single (inc s) (weight q r E s) :
      AddMonoidAlgebra ℤ (Row p)) ^ r).coeff (fun _ => q)

def family (p q r : ℕ) : Prop :=
  ∃ A : Fin p → Finset (Fin r), (∀ i, (A i).card = q) ∧
    (∀ x, (Finset.univ.filter fun i => x ∈ A i).card * r = p * q) ∧
    ∀ i j, i ≠ j → ∃ x, x ∈ A i ∧ x ∈ A j

theorem main : ∀ p q r : ℕ, 0 < r → (family p q r ↔ 0 < count p q r) := by sorry

end OMA.S_mo_265111_c2
