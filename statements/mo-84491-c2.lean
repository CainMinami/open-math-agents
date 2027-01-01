-- corrects: mo-84491
import Mathlib

/-!
# Zhegalkin 多项式的快速加法和乘法
https://mathoverflow.net/questions/84491

深度 n 的满二叉树有 2^n 个布尔系数。左右子树分别表示 A 和 B，
整个多项式为 A + x₀ B，子树使用剩余变量。真值表按同样顺序分支。
每个算法同时返回结果和实际执行的二元布尔运算数，按严格求值共享 let 绑定。
-/
namespace OMA.S_mo_84491_c2

def Table : ℕ → Type
  | 0 => Bool
  | n+1 => Table n × Table n

def eval : (n : ℕ) → Table n → (ℕ → Bool) → Bool
  | 0, p, _ => p
  | n+1, p, x =>
    let y := fun i => x (i+1)
    eval n p.1 y ^^ (x 0 && eval n p.2 y)

def zipBits (op : Bool → Bool → Bool) : (n : ℕ) → Table n → Table n → Table n × ℕ
  | 0, p, q => (op p q, 1)
  | n+1, p, q =>
    let a := zipBits op n p.1 q.1
    let b := zipBits op n p.2 q.2
    ((a.1, b.1), a.2 + b.2)

def forward : (n : ℕ) → Table n → Table n × ℕ
  | 0, p => (p, 0)
  | n+1, p =>
    let a := forward n p.1
    let b := forward n p.2
    let c := zipBits Bool.xor n a.1 b.1
    ((a.1, c.1), a.2 + b.2 + c.2)

def inverse : (n : ℕ) → Table n → Table n × ℕ
  | 0, p => (p, 0)
  | n+1, p =>
    let c := zipBits Bool.xor n p.1 p.2
    let a := inverse n p.1
    let b := inverse n c.1
    ((a.1, b.1), a.2 + b.2 + c.2)

def multiply (n : ℕ) (p q : Table n) : Table n × ℕ :=
  let a := forward n p
  let b := forward n q
  let c := zipBits Bool.and n a.1 b.1
  let d := inverse n c.1
  (d.1, a.2 + b.2 + c.2 + d.2)

theorem main :
    ∀ (n : ℕ) (p q : Table n),
      (zipBits Bool.xor n p q).2 = 2^n ∧
      2 * (multiply n p q).2 = (3*n + 2) * 2^n ∧
      ∀ x : ℕ → Bool,
        eval n (zipBits Bool.xor n p q).1 x = (eval n p x ^^ eval n q x) ∧
        eval n (multiply n p q).1 x = (eval n p x && eval n q x) := by sorry

end OMA.S_mo_84491_c2
