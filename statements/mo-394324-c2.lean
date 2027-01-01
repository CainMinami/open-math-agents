-- corrects: mo-394324
import Mathlib

/-!
# 一元函数算术中第二类数的乘法可表示性

https://mathoverflow.net/questions/394324

采用原帖附录的逐个标准数三元组的可证性判据，在含 top 的理论中提问。
原附录只约束数码前缀。这里规定编码函数在最高书写位以后的每个位置
（包括模型中的非标准位置）都必须为零。这样 1 和 s + 1 不再共用编码。
-/
namespace OMA.S_mo_394324_c2

/-- 两个下标分别计数可用的数变量和函数变量，使用 de Bruijn 下标。 -/
inductive T (n f : ℕ) where
  | zero
  | var (i : Fin n)
  | app (j : Fin f) (t : T n f)

inductive P : ℕ → ℕ → Type where
  | eq {n f : ℕ} (t u : T n f) : P n f
  | lt {n f : ℕ} (t u : T n f) : P n f
  | neg {n f : ℕ} (p : P n f) : P n f
  | conj {n f : ℕ} (p q : P n f) : P n f
  | imp {n f : ℕ} (p q : P n f) : P n f
  | allN {n f : ℕ} (p : P (n + 1) f) : P n f
  | exN {n f : ℕ} (p : P (n + 1) f) : P n f
  | allF {n f : ℕ} (p : P n (f + 1)) : P n f
  | exF {n f : ℕ} (p : P n (f + 1)) : P n f

structure M where
  N : Type
  F : Type
  z : N
  f0 : F
  lt : N → N → Prop
  ap : F → N → N

def term (m : M) {n f : ℕ} (v : Fin n → m.N) (w : Fin f → m.F) : T n f → m.N
  | .zero => m.z
  | .var i => v i
  | .app j t => m.ap (w j) (term m v w t)

def sat (m : M) {n f : ℕ} (v : Fin n → m.N) (w : Fin f → m.F) : P n f → Prop
  | .eq t u => term m v w t = term m v w u
  | .lt t u => m.lt (term m v w t) (term m v w u)
  | .neg p => ¬ sat m v w p
  | .conj p q => sat m v w p ∧ sat m v w q
  | .imp p q => sat m v w p → sat m v w q
  | .allN p => ∀ x, sat m (Fin.cons x v) w p
  | .exN p => ∃ x, sat m (Fin.cons x v) w p
  | .allF p => ∀ g, sat m v (Fin.cons g w) p
  | .exF p => ∃ g, sat m v (Fin.cons g w) p

def succR (m : M) (x y : m.N) : Prop :=
  m.lt x y ∧ ¬ ∃ z, m.lt x z ∧ m.lt z y

/-- 归纳遍及带任意两类参数的语言公式。函数域只要求满足替换公理。 -/
def theory (m : M) : Prop :=
  (∀ x, ¬ m.lt x m.z) ∧
  (∀ x y, x = y ∨ m.lt x y ∨ m.lt y x) ∧
  (∀ x y z, m.lt x y → m.lt y z → m.lt x z) ∧
  (∀ n f (p : P (n + 1) f) v w, sat m (Fin.cons m.z v) w p →
    (∀ x y, sat m (Fin.cons x v) w p → succR m x y → sat m (Fin.cons y v) w p) →
    ∀ x, sat m (Fin.cons x v) w p) ∧
  (∀ g c i, ∃ h, m.ap h i = c ∧ ∀ x, x ≠ i → m.ap g x = m.ap h x) ∧
  (∃ x, ∀ y, x = y ∨ m.lt y x)

def num (m : M) : ℕ → m.N → Prop
  | 0, x => x = m.z
  | n+1, x => ∃ y, num m n y ∧ succR m y x

/-- 对固定 s 和 n，pos 仅使用到第 k 项，缩写有限个存在量词及后继条件。
最后一个全称量词规定整段零尾，n = 0 时也检查第 0 位。 -/
def digits (m : M) (s n : ℕ) (g : m.F) : Prop :=
  let k := Nat.log s n
  ∃ pos : ℕ → m.N, pos 0 = m.z ∧
    (∀ i < k, succR m (pos i) (pos (i+1))) ∧
    (∀ i ≤ k, num m ((n / s^i) % s) (m.ap g (pos i))) ∧
    (∀ y, m.lt (pos k) y → m.ap g y = m.z)

/-- 由多类一阶逻辑完备性，用在所有模型中有效表达可证性。 -/
def prov (s a b c : ℕ) (p : P 0 3) : Prop :=
  ∀ m, theory m → ∀ w : Fin 3 → m.F,
    digits m s a (w 0) → digits m s b (w 1) → digits m s c (w 2) →
    sat m Fin.elim0 w p

theorem main : ∀ s : ℕ, 1 < s → ∃ p : P 0 3,
    ∀ a b c : ℕ, a * b = c ↔ prov s a b c p := by sorry

end OMA.S_mo_394324_c2
