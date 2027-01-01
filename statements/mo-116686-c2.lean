-- corrects: mo-116686
import Mathlib

/-!
# 通过 Henkin 强迫证明一阶逻辑完备性
https://mathoverflow.net/questions/116686

使用带等号的经典一阶逻辑。句法证明是封闭的有限二分树，叶子由等号公理、
联结词或量词的局部规则封闭。每个全称式的反例项只依赖先前构造的有限元组。
这样，强迫中对所有带参数公式的判定也包括对反例实例的判定。
-/

namespace OMA.S_mo_116686_c2
open FirstOrder FirstOrder.Language

/-- 加入一个初始常元和按公式及参数索引的 Henkin 反例项。 -/
inductive Ground (L : FirstOrder.Language.{0,0}) where
  | seed
  | app {k : ℕ} (f : L.Functions k) (v : Fin k → Ground L)
  | wit {n : ℕ} (b : L.BoundedFormula Empty (n+1)) (v : Fin n → Ground L)

variable {L : FirstOrder.Language.{0,0}} {n k : ℕ}

def inst (v : Fin n → Ground L) : L.Term (Empty ⊕ Fin n) → Ground L
  | .var i => Sum.elim Empty.elim v i
  | .func f ts => .app f (fun i => inst v (ts i))

/-- 分支判定的对象包括原子断言和带有基项赋值的任意公式。 -/
inductive Atom (L : FirstOrder.Language.{0,0}) where
  | eq (x y : Ground L)
  | rel {k : ℕ} (R : L.Relations k) (v : Fin k → Ground L)
  | atF {n : ℕ} (b : L.BoundedFormula Empty n) (v : Fin n → Ground L)

open Atom

open Classical in
noncomputable def eqs (v w : Fin k → Ground L) : Finset (Atom L) :=
  Finset.univ.image (fun i => eq (v i) (w i))

open Classical in
/-- 局部相继式 A ⇒ B，左侧合取，右侧析取。 -/
inductive Rule : Finset (Atom L) → Finset (Atom L) → Prop where
  | id (a : Atom L) : Rule {a} {a}
  | refl (x : Ground L) : Rule ∅ {eq x x}
  | sym (x y : Ground L) : Rule {eq x y} {eq y x}
  | trans (x y z : Ground L) : Rule {eq x y, eq y z} {eq x z}
  | funCong {k : ℕ} (f : L.Functions k) (v w : Fin k → Ground L) :
      Rule (eqs v w) {eq (.app f v) (.app f w)}
  | relCong {k : ℕ} (R : L.Relations k) (v w : Fin k → Ground L) :
      Rule (insert (rel R v) (eqs v w)) {rel R w}
  | bot {n : ℕ} (v : Fin n → Ground L) : Rule {atF .falsum v} ∅
  | eqL {n : ℕ} (t u : L.Term (Empty ⊕ Fin n)) (v : Fin n → Ground L) :
      Rule {atF (.equal t u) v} {eq (inst v t) (inst v u)}
  | eqR {n : ℕ} (t u : L.Term (Empty ⊕ Fin n)) (v : Fin n → Ground L) :
      Rule {eq (inst v t) (inst v u)} {atF (.equal t u) v}
  | relL {n k : ℕ} (R : L.Relations k) (ts : Fin k → L.Term (Empty ⊕ Fin n)) (v : Fin n → Ground L) :
      Rule {atF (.rel R ts) v} {rel R (inst v ∘ ts)}
  | relR {n k : ℕ} (R : L.Relations k) (ts : Fin k → L.Term (Empty ⊕ Fin n)) (v : Fin n → Ground L) :
      Rule {rel R (inst v ∘ ts)} {atF (.rel R ts) v}
  | mp {n : ℕ} (b c : L.BoundedFormula Empty n) (v : Fin n → Ground L) :
      Rule {atF (.imp b c) v, atF b v} {atF c v}
  | imp₁ {n : ℕ} (b c : L.BoundedFormula Empty n) (v : Fin n → Ground L) :
      Rule ∅ {atF b v, atF (.imp b c) v}
  | imp₂ {n : ℕ} (b c : L.BoundedFormula Empty n) (v : Fin n → Ground L) :
      Rule {atF c v} {atF (.imp b c) v}
  | spec {n : ℕ} (b : L.BoundedFormula Empty (n+1)) (v : Fin n → Ground L) (x : Ground L) :
      Rule {atF (.all b) v} {atF b (Fin.snoc v x)}
  | henkin {n : ℕ} (b : L.BoundedFormula Empty (n+1)) (v : Fin n → Ground L) :
      Rule {atF b (Fin.snoc v (.wit b v))} {atF (.all b) v}

/-- 分支中 Γ 被断言，Δ 被否定。每个叶子只读取有限多个假设。 -/
inductive Closed : Set (Atom L) → Set (Atom L) → Prop where
  | leaf {Γ Δ : Set (Atom L)} {A B : Finset (Atom L)} :
      Rule A B → (↑A : Set _) ⊆ Γ → (↑B : Set _) ⊆ Δ → Closed Γ Δ
  | split {Γ Δ : Set (Atom L)} (a : Atom L) :
      Closed (insert a Γ) Δ → Closed Γ (insert a Δ) → Closed Γ Δ

def sent (b : L.Sentence) : Atom L := atF b Fin.elim0

def Provable (T : L.Theory) (φ : L.Sentence) : Prop :=
  Closed (sent '' T) {sent φ}

abbrev Cond (L : FirstOrder.Language.{0,0}) := Finset (Atom L) × Finset (Atom L)

/-- 在 T 与目标的否定之上增加有限个正负断言后，分支仍不可封闭。 -/
def Allowed (T : L.Theory) (φ : L.Sentence) (p : Cond L) : Prop :=
  ¬ Closed ((sent '' T) ∪ ↑p.1) ({sent φ} ∪ ↑p.2)

def Decides (p : Cond L) (a : Atom L) : Prop := a ∈ p.1 ∨ a ∈ p.2

/-- 有限条件按分量包含排序，较大者更强。滤子须遇到每个判定稠密集。 -/
structure Generic (T : L.Theory) (φ : L.Sentence) (G : Set (Cond L)) : Prop where
  valid : ∀ p ∈ G, Allowed T φ p
  lower : ∀ p q, p ≤ q → q ∈ G → p ∈ G
  directed : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, p ≤ r ∧ q ≤ r
  meets : ∀ a, ∃ p ∈ G, Decides p a

def Positive (G : Set (Cond L)) (a : Atom L) : Prop := ∃ p ∈ G, a ∈ p.1

/-- 可靠性与完备性、判定稠密性，以及不可证时的泛型反模型和真值引理。 -/
theorem main : ∀ (L : FirstOrder.Language.{0,0}) (T : L.Theory) (φ : L.Sentence),
    (T ⊨ᵇ φ ↔ Provable T φ) ∧
    (∀ p, Allowed T φ p → ∀ a, ∃ q ≥ p, Allowed T φ q ∧ Decides q a) ∧
    (¬ Provable T φ → ∃ G, Generic T φ G ∧
      ∃ (M : T.ModelType.{0,0,0}) (e : Ground L → M), Function.Surjective e ∧ ¬ M ⊨ φ ∧
        ∀ {n} (b : L.BoundedFormula Empty n) (v : Fin n → Ground L),
          Positive G (atF b v) ↔ b.Realize Empty.elim (e ∘ v)) := by
  sorry

end OMA.S_mo_116686_c2
