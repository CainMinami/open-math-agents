-- corrects: mo-410420
import Mathlib

/-!
原题 https://mathoverflow.net/questions/410420
可参看 The Univalent Foundations Program, Homotopy Type Theory (2013),
Appendix A.2，尤其 A.2.4 与 A.2.5 的 Π、Σ 规则。

这里采用带 Russell 宇宙的现代写法，考察原帖指定的取值于 V = U 0 的族。
语法用 de Bruijn 下标，最新变量为 0，列表头部的类型写在其引入之前的上下文中。
pi、sg 的第二个参数和 lam 的参数各绑定一个变量。E 的第二参数显式带两个 λ。
Has 是推导树，只列出所需片段，弱化作为结构规则。最后一条是有类型的
β 反向换型。原始消去规则只接受开放的动机与分支，不预设帖子提出的规则。

第一部分从显式的 C 和 d 推导全部局部前提和消去结论。第二部分把任意开放
小类型族和分支封装为帖子中的两个函数。x 和 y 是局部假设，不能要求在 Γ
中先找到两个元素。这个结论没有把任意大小的类型族都假设成小类型族。
-/
namespace OMA.S_mo_410420_c2

inductive T where
  | v : Nat → T
  | U : Nat → T
  | pi : T → T → T
  | sg : T → T → T
  | lam : T → T
  | ap : T → T → T
  | pair : T → T → T
  | elim : T → T → T

open T

def up (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ρ n + 1

def ren (ρ : Nat → Nat) : T → T
  | v n => v (ρ n)
  | U i => U i
  | pi A B => pi (ren ρ A) (ren (up ρ) B)
  | sg A B => sg (ren ρ A) (ren (up ρ) B)
  | lam b => lam (ren (up ρ) b)
  | ap f a => ap (ren ρ f) (ren ρ a)
  | pair a b => pair (ren ρ a) (ren ρ b)
  | elim c f => elim (ren ρ c) (ren ρ f)

def wk := ren Nat.succ

def liftSub (σ : Nat → T) : Nat → T
  | 0 => v 0
  | n+1 => wk (σ n)

def sub (σ : Nat → T) : T → T
  | v n => σ n
  | U i => U i
  | pi A B => pi (sub σ A) (sub (liftSub σ) B)
  | sg A B => sg (sub σ A) (sub (liftSub σ) B)
  | lam b => lam (sub (liftSub σ) b)
  | ap f a => ap (sub σ f) (sub σ a)
  | pair a b => pair (sub σ a) (sub σ b)
  | elim c f => elim (sub σ c) (sub σ f)

def topSub (a : T) : Nat → T
  | 0 => a
  | n+1 => v n

def inst (B a : T) := sub (topSub a) B
def under := ren (up Nat.succ)
def xy := pair (v 1) (v 0)
def atPair (M : T) := inst (under (under M)) xy

inductive Has : List T → T → T → Prop where
  | univ {Γ i} : Has Γ (U i) (U (i+1))
  | var {Γ A i} : Has Γ A (U i) → Has (A :: Γ) (v 0) (wk A)
  | weak {Γ A i t D} : Has Γ A (U i) → Has Γ t D → Has (A :: Γ) (wk t) (wk D)
  | weakUnder {Γ A D i j t R} : Has Γ A (U i) → Has Γ D (U j) →
      Has (A :: Γ) t R → Has (wk A :: D :: Γ) (under t) (under R)
  | piForm {Γ A B i j} : Has Γ A (U i) → Has (A :: Γ) B (U j) →
      Has Γ (pi A B) (U (max i j))
  | sgForm {Γ A B i j} : Has Γ A (U i) → Has (A :: Γ) B (U j) →
      Has Γ (sg A B) (U (max i j))
  | abs {Γ A b B i} : Has Γ A (U i) → Has (A :: Γ) b B → Has Γ (lam b) (pi A B)
  | app {Γ A B f a} : Has Γ f (pi A B) → Has Γ a A → Has Γ (ap f a) (inst B a)
  | pack {Γ A B a b j} : Has (A :: Γ) B (U j) → Has Γ a A → Has Γ b (inst B a) →
      Has Γ (pair a b) (sg A B)
  | split {Γ A B M c b i j k} : Has Γ A (U i) → Has (A :: Γ) B (U j) →
      Has (sg A B :: Γ) M (U k) → Has Γ c (sg A B) →
      Has (B :: A :: Γ) b (atPair M) → Has Γ (elim c (lam (lam b))) (inst M c)
  | betaExpand {Γ M a b k} : Has Γ (ap (lam M) a) (U k) → Has Γ b (inst M a) →
      Has Γ b (ap (lam M) a)

def familyTy (A B : T) := pi (sg A B) (U 0)
def branchTy (A B C : T) := pi A (pi B (ap (wk (wk C)) xy))
def body (d : T) := ap (ap (wk (wk d)) (v 1)) (v 0)

theorem main :
    ∀ (Γ : List T) (A B : T) (i j : Nat), Has Γ A (U i) → Has (A :: Γ) B (U j) →
    (∀ C d c, Has Γ C (familyTy A B) → Has Γ d (branchTy A B C) → Has Γ c (sg A B) →
      Has (B :: A :: Γ) (v 1) (wk (wk A)) ∧
      Has (B :: A :: Γ) (v 0) (wk B) ∧
      Has (B :: A :: Γ) (body d) (ap (wk (wk C)) xy) ∧
      Has Γ (elim c (lam (lam (body d)))) (ap C c)) ∧
    (∀ M b, Has (sg A B :: Γ) M (U 0) → Has (B :: A :: Γ) b (atPair M) →
      Has Γ (lam M) (familyTy A B) ∧ Has Γ (lam (lam b)) (branchTy A B (lam M))) := by
  sorry

end OMA.S_mo_410420_c2
