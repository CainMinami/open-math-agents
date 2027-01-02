-- corrects: mo-460203
import Mathlib

/-!
MathOverflow 460203 (https://mathoverflow.net/questions/460203) 的一般逆命题。
对任意共同具有一致变元极性的公式 ψ 和 φ，若其有限集解释之间有自然变换
ψ̂ ⟶ φ̂，是否必有直觉主义证明 ⊢ ψ ⇒ φ？

这里采用有限集范畴的骨架，允许所有函数。原帖补充说明中提到的
Medvedev 逻辑只要求改变解集时的一致性，本题要求对每个变元的所有映射满足自然性。
-/

namespace OMA.S_mo_460203_c2

inductive Formula (n : ℕ) where
  | atom (i : Fin n)
  | top
  | bot
  | conj (a b : Formula n)
  | disj (a b : Formula n)
  | imp (a b : Formula n)

variable {n : ℕ}

/-- 单后件直觉主义自然演绎。中间公式不受极性限制。 -/
inductive Derives : List (Formula n) → Formula n → Prop where
  | hyp {Γ a} : a ∈ Γ → Derives Γ a
  | topI {Γ} : Derives Γ .top
  | botE {Γ a} : Derives Γ .bot → Derives Γ a
  | conjI {Γ a b} : Derives Γ a → Derives Γ b → Derives Γ (.conj a b)
  | conjL {Γ a b} : Derives Γ (.conj a b) → Derives Γ a
  | conjR {Γ a b} : Derives Γ (.conj a b) → Derives Γ b
  | disjL {Γ a b} : Derives Γ a → Derives Γ (.disj a b)
  | disjR {Γ a b} : Derives Γ b → Derives Γ (.disj a b)
  | disjE {Γ a b c} : Derives Γ (.disj a b) → Derives (a :: Γ) c →
      Derives (b :: Γ) c → Derives Γ c
  | impI {Γ a b} : Derives (a :: Γ) b → Derives Γ (.imp a b)
  | impE {Γ a b} : Derives Γ (.imp a b) → Derives Γ a → Derives Γ b

/-- P、N 分别指定允许正出现和负出现的变元，进入前件时互换。 -/
def Fits (a : Formula n) (P N : Fin n → Prop) : Prop :=
  match a with
  | .atom i => P i
  | .top | .bot => True
  | .conj b c | .disj b c => Fits b P N ∧ Fits c P N
  | .imp b c => Fits b N P ∧ Fits c P N

/-- 赋值 X 在第 i 个变元处代表有限集 Fin (X i)。 -/
def Eval (a : Formula n) (X : Fin n → ℕ) : Type :=
  match a with
  | .atom i => Fin (X i)
  | .top => Unit
  | .bot => Empty
  | .conj b c => Eval b X × Eval c X
  | .disj b c => Eval b X ⊕ Eval c X
  | .imp b c => Eval b X → Eval c X

/-- 公式的函子作用。函数空间在定义域上前复合，在值域上后复合。 -/
def act (a : Formula n) (P N : Fin n → Prop) (X Y : Fin n → ℕ)
    (f : ∀ i, P i → Fin (X i) → Fin (Y i))
    (g : ∀ i, N i → Fin (Y i) → Fin (X i)) :
    Fits a P N → Eval a X → Eval a Y :=
  match a with
  | .atom i => fun h => f i h
  | .top => fun _ => id
  | .bot => fun _ => id
  | .conj b c => fun h => Prod.map (act b P N X Y f g h.1) (act c P N X Y f g h.2)
  | .disj b c => fun h => Sum.map (act b P N X Y f g h.1) (act c P N X Y f g h.2)
  | .imp b c => fun h k x => act c P N X Y f g h.2 (k (act b N P Y X g f h.1 x))

/-- 一个共同的极性赋值 P 决定各坐标的方向。自然性对所有赋值和映射同时成立。 -/
def HasNat (ψ φ : Formula n) (P : Fin n → Prop)
    (hψ : Fits ψ P (fun i => ¬ P i)) (hφ : Fits φ P (fun i => ¬ P i)) : Prop :=
  ∃ η : ∀ X, Eval ψ X → Eval φ X,
    ∀ (X Y : Fin n → ℕ) (f : ∀ i, P i → Fin (X i) → Fin (Y i))
      (g : ∀ i, (¬ P i) → Fin (Y i) → Fin (X i)) (x : Eval ψ X),
      act φ P (fun i => ¬ P i) X Y f g hφ (η X x) =
        η Y (act ψ P (fun i => ¬ P i) X Y f g hψ x)

theorem main : ∀ (n : ℕ) (ψ φ : Formula n) (P : Fin n → Prop)
    (hψ : Fits ψ P (fun i => ¬ P i)) (hφ : Fits φ P (fun i => ¬ P i)),
    HasNat ψ φ P hψ hφ → Derives [] (.imp ψ φ) := by sorry

end OMA.S_mo_460203_c2
