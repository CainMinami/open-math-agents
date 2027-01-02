-- corrects: mo-233632
import Mathlib
namespace OMA.S_mo_233632_c2
def IsTile {n : ℕ} (T : Finset (Fin n → ℤ)) (L : AddSubgroup (Fin n → ℤ)) : Prop :=
  L.FiniteIndex ∧
  (∀ a b : L, ∀ x y : T, x.val + a.val = y.val + b.val → a = b) ∧
  ∀ z, ∃ x : T, ∃ a : L, z = x.val + a.val

/-!
MathOverflow 233632. 给出存在性判定的 NP 上界。满秩用有限指数表示。
输入为逐点列出的互异整数向量，坐标按二进制给出。以行号表示 T 的元素。
证书依次存零元、加法表、取负表、标准基的像，每项为一个行号。
每个等式两侧都是显式的表达式树，每个节点只读一个常量或表项。
验证成本按树节点和比较次数计，另需对每个坐标取一次模。
对于非空输入，n 和点数均不超过显式输入长度加一，取模也只需多项式位运算。
空集没有零元可选，直接拒绝。此上界不主张 NP 困难性。
-/

abbrev Cert (X : Type) (n : ℕ) := X × (X → X → X) × (X → X) × (Fin n → X)

inductive Term (X : Type) (n : ℕ) where
  | row (x : X)
  | origin
  | gen (i : Fin n)
  | plus (a b : Term X n)
  | inv (a : Term X n)

variable {X : Type} {n : ℕ}

def eval (c : Cert X n) : Term X n → X
  | .row x => x
  | .origin => c.1
  | .gen i => c.2.2.2 i
  | .plus a b => c.2.1 (eval c a) (eval c b)
  | .inv a => c.2.2.1 (eval c a)

def nodes : Term X n → ℕ
  | .plus a b => nodes a + nodes b + 1
  | .inv a => nodes a + 1
  | _ => 1

def copies (i : Fin n) : ℕ → Term X n
  | 0 => .origin
  | k+1 => .plus (copies i k) (.gen i)

def word (m : ℕ) (x : Fin n → ℤ) : List (Fin n) → Term X n
  | [] => .origin
  | i :: is => .plus (copies i (x i % (m : ℤ)).toNat) (word m x is)

abbrev Checks (X : Type) := (X × X × X) ⊕ (X × X) ⊕ X ⊕ X ⊕ X ⊕ X

open Term in
def equation (T : Finset (Fin n → ℤ)) : Checks T → Term T n × Term T n
  | .inl (a,b,c) => (plus (plus (row a) (row b)) (row c), plus (row a) (plus (row b) (row c)))
  | .inr (.inl (a,b)) => (plus (row a) (row b), plus (row b) (row a))
  | .inr (.inr (.inl a)) => (plus origin (row a), row a)
  | .inr (.inr (.inr (.inl a))) => (plus (row a) origin, row a)
  | .inr (.inr (.inr (.inr (.inl a)))) => (plus (inv (row a)) (row a), origin)
  | .inr (.inr (.inr (.inr (.inr a)))) => (word T.card a.val (List.finRange n), row a)

def accepts (T : Finset (Fin n → ℤ)) (c : Cert T n) : Prop :=
  ∀ j : Checks T, eval c (equation T j).1 = eval c (equation T j).2

def search (T : Finset (Fin n → ℤ)) : Bool :=
  decide (∃ c : Cert T n, ∀ j : Checks T,
    eval c (equation T j).1 = eval c (equation T j).2)

def work (T : Finset (Fin n → ℤ)) : ℕ :=
  ∑ j : Checks T, (nodes (equation T j).1 + nodes (equation T j).2 + 1)

theorem main : ∀ (n : ℕ) (T : Finset (Fin n → ℤ)),
    (search T = true ↔ ∃ L, IsTile T L) ∧
    Fintype.card (Cert T n) = T.card ^ (1 + T.card^2 + T.card + n) ∧
    work T ≤ (T.card^3 + T.card^2 + 4*T.card) * (11 + n*(2*T.card+2)) := by
  sorry

end OMA.S_mo_233632_c2
