-- corrects: mo-392323
import Mathlib

namespace OMA.S_mo_392323_c2

/-!
原题 https://mathoverflow.net/questions/392323
把“同一种蕴涵”精确化为把上下两个相继式翻译成对象语言公式后，
用原来的多结论语义后承关系连接它们。横线另有保持可证性和有效性的读法。
以下在经典命题逻辑的模态扩张中比较这些读法。
-/

inductive Form where
  | atom (i : ℕ)
  | bot
  | neg (a : Form)
  | disj (a b : Form)
  | box (a : Form)

structure Model where
  World : Type
  rel : World → World → Prop
  val : World → ℕ → Prop

def Sat (M : Model) (w : M.World) : Form → Prop
  | .atom i => M.val w i
  | .bot => False
  | .neg a => ¬ Sat M w a
  | .disj a b => Sat M w a ∨ Sat M w b
  | .box a => ∀ v, M.rel w v → Sat M v a

/-- 有限上下文按成员解释，交换和重复不改变语义。 -/
structure Seq where
  left : List Form
  right : List Form

def Holds (M : Model) (w : M.World) (s : Seq) : Prop :=
  (∀ a ∈ s.left, Sat M w a) → ∃ b ∈ s.right, Sat M w b

def Valid (s : Seq) : Prop := ∀ M w, Holds M w s

def encode (s : Seq) : Form :=
  s.left.foldr (fun a b => .disj (.neg a) b) (s.right.foldr Form.disj .bot)

def link (s t : Seq) : Seq := ⟨[encode s], [encode t]⟩

/-- 双边演算。H 是作为全局公理加入的相继式，必然化只能作用于空前件的单结论。 -/
inductive Deriv (H : Set Seq) : Seq → Prop where
  | hyp {s} : s ∈ H → Deriv H s
  | init (a) : Deriv H ⟨[a], [a]⟩
  | absurdL : Deriv H ⟨[.bot], []⟩
  | structural {Γ Δ Γ' Δ' : List Form} :
      Γ ⊆ Γ' → Δ ⊆ Δ' → Deriv H ⟨Γ, Δ⟩ → Deriv H ⟨Γ', Δ'⟩
  | cut {Γ Δ a} : Deriv H ⟨Γ, a :: Δ⟩ → Deriv H ⟨a :: Γ, Δ⟩ → Deriv H ⟨Γ, Δ⟩
  | negL {Γ Δ a} : Deriv H ⟨Γ, a :: Δ⟩ → Deriv H ⟨.neg a :: Γ, Δ⟩
  | negR {Γ Δ a} : Deriv H ⟨a :: Γ, Δ⟩ → Deriv H ⟨Γ, .neg a :: Δ⟩
  | orL {Γ Δ a b} : Deriv H ⟨a :: Γ, Δ⟩ → Deriv H ⟨b :: Γ, Δ⟩ →
      Deriv H ⟨.disj a b :: Γ, Δ⟩
  | orR {Γ Δ a b} : Deriv H ⟨Γ, a :: Δ⟩ → Deriv H ⟨Γ, .disj a b :: Δ⟩
  | orR' {Γ Δ a b} : Deriv H ⟨Γ, b :: Δ⟩ → Deriv H ⟨Γ, .disj a b :: Δ⟩
  | necessitate {a} : Deriv H ⟨[], [a]⟩ → Deriv H ⟨[], [.box a]⟩

def Bar (s t : Seq) : Prop :=
  Deriv {s} t ∧ (Deriv ∅ s → Deriv ∅ t) ∧ (Valid s → Valid t)

def assertion (a : Form) : Seq := ⟨[], [a]⟩

/-- 局部保真正好对应对象语言中的后承。原题的横线满足此条件。
必然化对任意公式都是可靠规则，也有可证的前提实例，但不能一般地内化。 -/
theorem main :
    (∀ (H : Set Seq) (s : Seq), Deriv H s → (∀ t ∈ H, Valid t) → Valid s) ∧
    (∀ s t, Valid (link s t) ↔ ∀ M w, Holds M w s → Holds M w t) ∧
    (∀ (Γ Δ : List Form) (a b : Form),
      let s : Seq := ⟨Γ, a :: Δ⟩
      let t : Seq := ⟨Γ, .disj a b :: Δ⟩
      Bar s t ∧ Valid (link s t)) ∧
    (∀ a, Bar (assertion a) (assertion (.box a))) ∧
    (∃ a, Deriv ∅ (assertion a) ∧ Deriv ∅ (assertion (.box a))) ∧
    (¬ Valid ⟨[.atom 0], [.box (.atom 0)]⟩ ∧
      ¬ Valid (link (assertion (.atom 0)) (assertion (.box (.atom 0)))) ∧
      ¬ Deriv ∅ ⟨[.atom 0], [.box (.atom 0)]⟩) := by sorry

end OMA.S_mo_392323_c2
