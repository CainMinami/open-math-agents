-- corrects: mo-515635
import Mathlib

/-!
原题 https://mathoverflow.net/questions/515635
每个块同时定义 k 个 n+1 元关系。末坐标单列，便于表示按序递归。
X 是自由变量名，新增变量用不交和与 Option 绑定。外层关系用 outer 访问。
基础语言允许任意函数和关系，复杂项可先用等式绑定到新变量。
rank 是 RPR 使用的内置阶段编号，在有限线序上取元素的序号。
允许读取严格较早的所有阶段，通常的前驱递归可用前驱关系限制。
TC 是非自反的传递闭包。LFP 用语义单调性作为合法性条件，
非单调时约定返回空关系。PFP 在有限次迭代未能稳定时返回空关系。
-/
namespace OMA.S_mo_515635_c2
open FirstOrder
noncomputable section

abbrev Sig := List (ℕ × ℕ)
abbrev State (M : Type) (k n : ℕ) := Fin k → (Fin n → M) → M → Prop
abbrev Env (M : Type) : Sig → Type
  | [] => Unit
  | (k,n) :: p => State M k n × Env M p

abbrev Args (n : ℕ) (X : Type) := Option (Fin n ⊕ X)
def bindArgs {n : ℕ} {X M : Type} (v : X → M) (a : Fin n → M) (t : M) :
    Args n X → M := fun x => Option.elim x t (Sum.elim a v)

inductive Policy where
  | least | orbit | unique

variable {M : Type} {L : FirstOrder.Language.{0,0}}

def cutAt {k n : ℕ} (rank : M → ℕ) (t : M) (s : State M k n) : State M k n :=
  fun i a u => rank u < rank t ∧ s i a u

open Classical in
def solve {A : Type} [CompleteLattice A] (d : Policy) (F : A → A) : A :=
  match d with
  | .least => if Monotone F then sInf {s | F s ≤ s} else ⊥
  | .orbit => if h : ∃ j : ℕ, F (F^[j] ⊥) = F^[j] ⊥ then F^[h.choose] ⊥ else ⊥
  | .unique => if h : ∃! s, F s = s then h.exists.choose else ⊥

/-! 目标语法只有一个递归绑定构造 block。cut 是一阶缩写，
把当前块的每个原子 R(a,u) 限制为 rank(u) < rank(t) ∧ R(a,u)。 -/
inductive Core (L : FirstOrder.Language.{0,0}) : Sig → Type → Type 1 where
  | base {p : Sig} {X : Type} : L.Formula X → Core L p X
  | neg {p : Sig} {X : Type} : Core L p X → Core L p X
  | disj {p : Sig} {X : Type} : Core L p X → Core L p X → Core L p X
  | ex {p : Sig} {X : Type} : Core L p (Option X) → Core L p X
  | call {p : Sig} {X : Type} {k n : ℕ} : Fin k → (Fin n → X) → X → Core L ((k,n)::p) X
  | outer {p : Sig} {X : Type} {k n : ℕ} : Core L p X → Core L ((k,n)::p) X
  | rename {p : Sig} {X : Type} {Y : Type} : (Y → X) → Core L p Y → Core L p X
  | cut {p : Sig} {X : Type} {k n : ℕ} : X → Core L ((k,n)::p) X → Core L ((k,n)::p) X
  | block {p : Sig} {X : Type} {k n : ℕ} : Policy → (Fin k → Core L ((k,n)::p) (Args n X)) →
      Core L ((k,n)::p) X → Core L p X

inductive Src (L : FirstOrder.Language.{0,0}) : Sig → Type → Type 1 where
  | base {p : Sig} {X : Type} : L.Formula X → Src L p X
  | neg {p : Sig} {X : Type} : Src L p X → Src L p X
  | disj {p : Sig} {X : Type} : Src L p X → Src L p X → Src L p X
  | ex {p : Sig} {X : Type} : Src L p (Option X) → Src L p X
  | call {p : Sig} {X : Type} {k n : ℕ} : Fin k → (Fin n → X) → X → Src L ((k,n)::p) X
  | outer {p : Sig} {X : Type} {k n : ℕ} : Src L p X → Src L ((k,n)::p) X
  | tc {p : Sig} {X : Type} : Src L p (Option (Option X)) → X → X → Src L p X
  | rpr {p : Sig} {X : Type} {k n : ℕ} : (Fin k → Src L ((k,n)::p) (Args n X)) → Src L ((k,n)::p) X → Src L p X
  | lfp {p : Sig} {X : Type} {k n : ℕ} : (Fin k → Src L ((k,n)::p) (Args n X)) → Src L ((k,n)::p) X → Src L p X
  | pfp {p : Sig} {X : Type} {k n : ℕ} : (Fin k → Src L ((k,n)::p) (Args n X)) → Src L ((k,n)::p) X → Src L p X

variable {k n : ℕ}
def stages (rank : M → ℕ) (B : State M k n → State M k n) : ℕ → State M k n
  | 0 => ⊥
  | j+1 => fun i a t => B (cutAt rank t (stages rank B j)) i a t

def byRank (rank : M → ℕ) (B : State M k n → State M k n) : State M k n :=
  fun i a t => stages rank B (rank t + 1) i a t

def stable (F : State M k n → State M k n) : State M k n :=
  fun i a t => ∃ j : ℕ, F (F^[j] ⊥) = F^[j] ⊥ ∧ (F^[j] ⊥) i a t

variable [L.Structure M]

def Core.eval (rank : M → ℕ) : {p : Sig} → {X : Type} → Core L p X → Env M p → (X → M) → Prop
  | _, _, .base f, _, v => f.Realize v
  | _, _, .neg f, e, v => ¬ f.eval rank e v
  | _, _, .disj f g, e, v => f.eval rank e v ∨ g.eval rank e v
  | _, _, .ex f, e, v => ∃ t, f.eval rank e (fun x => Option.elim x t v)
  | _, _, .call i a t, e, v => e.1 i (v ∘ a) (v t)
  | _, _, .outer f, e, v => f.eval rank e.2 v
  | _, _, .rename r f, e, v => f.eval rank e (v ∘ r)
  | _, _, .cut t f, e, v => f.eval rank (cutAt rank (v t) e.1, e.2) v
  | _, _, .block d fs g, e, v =>
    g.eval rank (solve d (fun s i a t => (fs i).eval rank (s,e) (bindArgs v a t)), e) v

open Classical in
def Src.eval (rank : M → ℕ) : {p : Sig} → {X : Type} → Src L p X → Env M p → (X → M) → Prop
  | _, _, .base f, _, v => f.Realize v
  | _, _, .neg f, e, v => ¬ f.eval rank e v
  | _, _, .disj f g, e, v => f.eval rank e v ∨ g.eval rank e v
  | _, _, .ex f, e, v => ∃ t, f.eval rank e (fun x => Option.elim x t v)
  | _, _, .call i a t, e, v => e.1 i (v ∘ a) (v t)
  | _, _, .outer f, e, v => f.eval rank e.2 v
  | _, _, .tc f x y, e, v =>
    Relation.TransGen (fun u w => f.eval rank e
      (fun z => Option.elim z w (fun b => Option.elim b u v))) (v x) (v y)
  | _, _, .rpr fs g, e, v =>
    g.eval rank (byRank rank (fun s i a t => (fs i).eval rank (s,e) (bindArgs v a t)), e) v
  | _, _, .lfp fs g, e, v =>
    let F : State M _ _ → State M _ _ := fun s i a t => (fs i).eval rank (s,e) (bindArgs v a t)
    g.eval rank ((if Monotone F then sInf {s | F s = s} else ⊥), e) v
  | _, _, .pfp fs g, e, v =>
    g.eval rank (stable (fun s i a t => (fs i).eval rank (s,e) (bindArgs v a t)), e) v

theorem main :
    ∃ tr : ∀ {L : FirstOrder.Language.{0,0}} {p : Sig} {X : Type}, Src L p X → Core L p X,
      ∀ (L : FirstOrder.Language.{0,0}) (p : Sig) (X : Type) (f : Src L p X)
        (M : Type) [L.Structure M] (rank : M → ℕ) (e : Env M p) (v : X → M),
        (tr f).eval rank e v ↔ f.eval rank e v := by sorry

end
end OMA.S_mo_515635_c2
