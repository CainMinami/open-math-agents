-- corrects: mo-422159
import Mathlib

/-!
MathOverflow 422159, Construction of models for true but unprovable formulas
https://mathoverflow.net/questions/422159/construction-of-models-for-true-but-unprovable-formulas

对带等号的一阶逻辑用 Skolem 项和有限分支反驳演算，
从没有反驳树得到一个具体的商模型。再取任意自然数上自由超滤的超幂，
得到能同时实现可数相容要求的反模型。

另给出从预期模型 I 出发的超幂子结构法的充要条件。若加入 I 的全称真句后
仍不可证，可把 I 值函数按一个超滤取商，只保留坐标投影的等价类。
这里不要求函数可定义，也不假定 I 是算术结构。构造使用经典选择和可证性判断，
不主张可计算。无需对理论、语言的可数性或有限片段的模型作假设。
-/

namespace OMA.S_mo_422159_c2
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter

/-- 种子常元确保非空。wit ψ x 是全称公式在参数 x 处失败时所用的反例项。 -/
inductive Ground (L : FirstOrder.Language.{0,0}) where
  | seed
  | app {n : ℕ} (f : L.Functions n) (x : Fin n → Ground L)
  | wit {n : ℕ} (ψ : L.BoundedFormula Empty (n + 1)) (x : Fin n → Ground L)

variable {L : FirstOrder.Language.{0,0}} {n : ℕ}

def ground (x : Fin n → Ground L) : L.Term (Empty ⊕ Fin n) → Ground L
  | .var i => Sum.elim Empty.elim x i
  | .func f ts => .app f (fun i => ground x (ts i))

/-- 等式、关系及带代入环境的子公式都是命题分支的记号。 -/
inductive Atom (L : FirstOrder.Language.{0,0}) where
  | eq (s t : Ground L)
  | rel {k : ℕ} (r : L.Relations k) (x : Fin k → Ground L)
  | atF {k : ℕ} (ψ : L.BoundedFormula Empty k) (x : Fin k → Ground L)

open Atom

def tag (ψ : L.Sentence) : Atom L := atF ψ Fin.elim0

/-- 基本相继式 p ⊢ q。左右两侧均为有限列表。全称消去允许任意项，
全称引入的反证方向只使用指定的 Skolem 反例项。 -/
inductive Initial (T : L.Theory) (φ : L.Sentence) : List (Atom L) → List (Atom L) → Prop
  | ident (a) : Initial T φ [a] [a]
  | given {ψ} (h : ψ ∈ T) : Initial T φ [] [tag ψ]
  | deny : Initial T φ [tag φ] []
  | refl (s) : Initial T φ [] [eq s s]
  | sym (s t) : Initial T φ [eq s t] [eq t s]
  | trans (s t u) : Initial T φ [eq s t, eq t u] [eq s u]
  | fn {k} (f : L.Functions k) (x y : Fin k → Ground L) :
      Initial T φ (List.ofFn fun i => eq (x i) (y i)) [eq (.app f x) (.app f y)]
  | pred {k} (r : L.Relations k) (x y : Fin k → Ground L) :
      Initial T φ (rel r x :: List.ofFn fun i => eq (x i) (y i)) [rel r y]
  | bot {k} (x : Fin k → Ground L) : Initial T φ [atF .falsum x] []
  | eqL {k} (x : Fin k → Ground L) (s t) :
      Initial T φ [atF (.equal s t) x] [eq (ground x s) (ground x t)]
  | eqR {k} (x : Fin k → Ground L) (s t) :
      Initial T φ [eq (ground x s) (ground x t)] [atF (.equal s t) x]
  | relL {k l} (x : Fin k → Ground L) (r : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin k)) :
      Initial T φ [atF (.rel r ts) x] [rel r (fun i => ground x (ts i))]
  | relR {k l} (x : Fin k → Ground L) (r : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin k)) :
      Initial T φ [rel r (fun i => ground x (ts i))] [atF (.rel r ts) x]
  | mp {k} (x : Fin k → Ground L) (p q) :
      Initial T φ [atF (.imp p q) x, atF p x] [atF q x]
  | vac {k} (x : Fin k → Ground L) (p q) :
      Initial T φ [] [atF p x, atF (.imp p q) x]
  | cons {k} (x : Fin k → Ground L) (p q) :
      Initial T φ [atF q x] [atF (.imp p q) x]
  | inst {k} (x : Fin k → Ground L) (p) (s : Ground L) :
      Initial T φ [atF (.all p) x] [atF p (Fin.snoc x s)]
  | witness {k} (x : Fin k → Ground L) (p) :
      Initial T φ [atF p (Fin.snoc x (.wit p x))] [atF (.all p) x]

/-- 枝上 Γ 记真，Δ 记假。从空枝出发，每次只增加一个记号，证明树有限。 -/
inductive Closed (T : L.Theory) (φ : L.Sentence) : Set (Atom L) → Set (Atom L) → Prop
  | leaf {Γ Δ p q} (r : Initial T φ p q) (left : ∀ a ∈ p, a ∈ Γ)
      (right : ∀ a ∈ q, a ∈ Δ) : Closed T φ Γ Δ
  | split {Γ Δ} (a : Atom L) (yes : Closed T φ (insert a Γ) Δ)
      (no : Closed T φ Γ (insert a Δ)) : Closed T φ Γ Δ

def Provable (T : L.Theory) (φ : L.Sentence) : Prop := Closed T φ ∅ ∅

open scoped Classical in
noncomputable def walk (T : L.Theory) (φ : L.Sentence) :
    List (Atom L) → Set (Atom L) × Set (Atom L)
  | [] => (∅, ∅)
  | a :: l =>
      let b := walk T φ l
      if Closed T φ (insert a b.1) b.2 then (b.1, insert a b.2)
      else (insert a b.1, b.2)

/-- 沿包含每个指定记号的有限集取超滤极限。只用有限枝上的句法判断。 -/
def diagram (T : L.Theory) (φ : L.Sentence) (a : Atom L) : Prop :=
  ∀ᶠ s : Finset (Atom L) in Ultrafilter.of (atTop : Filter (Finset (Atom L))),
    a ∈ (walk T φ s.toList).1

abbrev Power (D : Ultrafilter ℕ) (M : Type) := D.toFilter.Product (fun _ => M)

/-- 单变元可数饱和性。none 是待实现的变量，some i 表示第 i 个参数。 -/
def CountablySaturated (L : FirstOrder.Language.{0,0}) (M : Type) [L.Structure M] : Prop :=
  ∀ (p : ℕ → L.Formula (Option ℕ)) (b : ℕ → M),
    (∀ k : ℕ, ∃ x : M, ∀ i < k, (p i).Realize (fun j => j.elim x b)) →
      ∃ x : M, ∀ i, (p i).Realize (fun j => j.elim x b)

/-- 预期模型的全称理论。 -/
def universalPart (L : FirstOrder.Language.{0,0}) (I : Type) [L.Structure I] : L.Theory :=
  {ψ | ψ.IsUniversal ∧ I ⊨ ψ}

abbrev Ambient {I : Type} (U : Ultrafilter (Ground L → I)) :=
  U.toFilter.Product (fun _ => I)

def coord {I : Type} (U : Ultrafilter (Ground L → I)) (t : Ground L) : Ambient U :=
  (fun f : Ground L → I => f t : Ambient U)

/-- 在 I 的超幂中，仅由各坐标投影的等价类构成一个反模型。 -/
def InsidePower (T : L.Theory) (φ : L.Sentence) (I : Type) [L.Structure I] : Prop :=
  ∃ (U : Ultrafilter (Ground L → I)) (S : L.Substructure (Ambient U)),
    (S : Set (Ambient U)) = Set.range (coord U) ∧ Nonempty S ∧ (S ⊨ T) ∧ ¬ S ⊨ φ

/-- 在预期模型中为真排除了否定的证明。只需原句不可证即可按给定的
等号、函数和关系表构造反模型，并得到可数饱和的反模型。逆向保证演算可靠。 -/
theorem main : ∀ (L : FirstOrder.Language.{0,0}) (T : L.Theory) (φ : L.Sentence),
    (∀ (I : Type) [Nonempty I] [L.Structure I], I ⊨ T → I ⊨ φ →
      ¬ Provable T φ.not ∧
      (¬ Provable (T ∪ universalPart L I) φ ↔ InsidePower T φ I)) ∧
    (¬ Provable T φ ↔
      ∃ (s : Setoid (Ground L)) (_ : L.Structure (Quotient s)),
        (∀ t u, s.r t u ↔ diagram T φ (.eq t u)) ∧
        (∀ {k} (f : L.Functions k) (x : Fin k → Ground L),
          funMap f (fun i => (⟦x i⟧ : Quotient s)) = ⟦Ground.app f x⟧) ∧
        (∀ {k} (r : L.Relations k) (x : Fin k → Ground L),
          RelMap r (fun i => (⟦x i⟧ : Quotient s)) ↔ diagram T φ (.rel r x)) ∧
        (Quotient s ⊨ T) ∧ ¬ (Quotient s ⊨ φ) ∧
        ∀ D : Ultrafilter ℕ, D.toFilter ≤ atTop →
          (Power D (Quotient s) ⊨ T) ∧ ¬ (Power D (Quotient s) ⊨ φ) ∧
          CountablySaturated L (Power D (Quotient s))) := by sorry

end OMA.S_mo_422159_c2
