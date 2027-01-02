-- corrects: mo-58682
import Mathlib

/-!
# MathOverflow 58682  经典逻辑与 Heyting 值逻辑之间的伴随

原题见 https://mathoverflow.net/questions/58682 。这里检验一般存在性，允许任意满足
原题定义的态射以及任一伴随方向。若连这样的伴随都不存在，便无需另行界定“有趣”。
原帖附录要求在同一签名范畴上逐纤维比较两种逻辑。这样的机构伴随限制到每个签名
都给出下述伴随，故单个纤维的反例也排除满足换签名相容条件的整族伴随。

使用 Mathlib 的 Order.Frame 表示完备 Heyting 代数，Prop 表示二值布尔代数。
模型按原作者的评论取普通代数同态，要求每个关系的真值沿同态不减。
-/

namespace OMA.S_mo_58682_c2

open FirstOrder CategoryTheory

abbrev Signature := FirstOrder.Language.{0, 0}

/-- 带非空论域的单类一阶模型。函数取普通值，关系取 H 中的值。 -/
structure Model (L : Signature) (H : Type) where
  Dom : Type
  inhabited : Nonempty Dom
  fn : ∀ {n}, L.Functions n → (Fin n → Dom) → Dom
  rel : ∀ {n}, L.Relations n → (Fin n → Dom) → H

variable {L : Signature} {H K : Type}

structure ModelHom [Order.Frame H] (M N : Model L H) where
  act : M.Dom → N.Dom
  funcs : ∀ {n} (f : L.Functions n) (a : Fin n → M.Dom),
    act (M.fn f a) = N.fn f (act ∘ a)
  rels : ∀ {n} (r : L.Relations n) (a : Fin n → M.Dom),
    M.rel r a ≤ N.rel r (act ∘ a)

instance modelCategory [Order.Frame H] : Category.{0} (Model L H) where
  Hom := ModelHom
  id _ := ⟨id, fun _ _ => rfl, fun _ _ => le_rfl⟩
  comp f g :=
    ⟨g.act ∘ f.act, fun s a => (congrArg g.act (f.funcs s a)).trans (g.funcs s _),
      fun r a => (f.rels r a).trans (g.rels r _)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- n 个可用变量。两个量词都把新变量放在第 0 位。 -/
inductive Formula (L : Signature) : ℕ → Type
  | falsum {n} : Formula L n
  | equal {n} : L.Term (Fin n) → L.Term (Fin n) → Formula L n
  | atom {n k} : L.Relations k → (Fin k → L.Term (Fin n)) → Formula L n
  | conj {n} : Formula L n → Formula L n → Formula L n
  | disj {n} : Formula L n → Formula L n → Formula L n
  | impl {n} : Formula L n → Formula L n → Formula L n
  | all {n} : Formula L (n+1) → Formula L n
  | ex {n} : Formula L (n+1) → Formula L n

abbrev Sentence (L : Signature) := Formula L 0

def termVal (M : Model L H) {n : ℕ} (a : Fin n → M.Dom) :
    L.Term (Fin n) → M.Dom
  | .var i => a i
  | .func f t => M.fn f (fun i => termVal M a (t i))

open scoped Classical in
noncomputable def eval [Order.Frame H] (M : Model L H) :
    {n : ℕ} → Formula L n → (Fin n → M.Dom) → H
  | _, .falsum, _ => ⊥
  | _, .equal s t, a => if termVal M a s = termVal M a t then ⊤ else ⊥
  | _, .atom r t, a => M.rel r (fun i => termVal M a (t i))
  | _, .conj p q, a => eval M p a ⊓ eval M q a
  | _, .disj p q, a => eval M p a ⊔ eval M q a
  | _, .impl p q, a => eval M p a ⇨ eval M q a
  | _, .all p, a => ⨅ x : M.Dom, eval M p (Fin.cases x a)
  | _, .ex p, a => ⨆ x : M.Dom, eval M p (Fin.cases x a)

def Sat [Order.Frame H] (M : Model L H) (p : Sentence L) : Prop :=
  eval M p Fin.elim0 = ⊤

/-- 语句范畴是薄范畴，箭头即保顶的语义蕴涵。 -/
def Entails (H : Type) [Order.Frame H] (p q : Sentence L) : Prop :=
  ∀ M : Model L H, Sat M p → Sat M q

/-- 语句侧的函子性正是保序性。翻译不预设保持任何逻辑联结词。 -/
structure Morphism (L : Signature) (H K : Type) [Order.Frame H] [Order.Frame K] where
  models : Model L K ⥤ Model L H
  tr : Sentence L → Sentence L
  mono : ∀ p q, Entails H p q → Entails K (tr p) (tr q)
  sat : ∀ M p, Sat M (tr p) ↔ Sat (models.obj M) p

/-- 两个分量的单位与余单位。模型函子逆向，所以模型侧是 G.models 左伴随于
F.models。语句侧的自然性和三角恒等式由薄性自动成立。 -/
def HasAdjunction (L : Signature) (H K : Type) [Order.Frame H] [Order.Frame K] : Prop :=
  ∃ (F : Morphism L H K) (G : Morphism L K H),
    Nonempty (G.models ⊣ F.models) ∧
    (∀ p, Entails H p (G.tr (F.tr p))) ∧
    (∀ q, Entails K (F.tr (G.tr q)) q)

/-- 任意非平凡完备 Heyting 代数和任意签名上，是否总有某一方向的伴随？ -/
theorem main : ∀ (H : Type) [Order.Frame H] [Nontrivial H] (L : Signature),
    HasAdjunction L H Prop ∨ HasAdjunction L Prop H := by sorry

end OMA.S_mo_58682_c2
