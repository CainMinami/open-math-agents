-- corrects: mo-108588
import Mathlib

/-!
# 欧氏平面的纯关联公理化
原题 https://mathoverflow.net/questions/108588

第一问依赖起始公理的选取。这里取 Hilbert 平面关联公理并加上 Playfair，
再比较加入中间关系的共线性和内分公理后的推论。用反模型表达不可导性。
第二问沿用原题给定的任一可靠、完备的欧氏公理系。要求给出固定的两个
纯关联公式（带四个直线参数），以及将任意有限公理组编成单个纯关联句
的统一方法。编译规格对所有结构和所有输入成立，每组只量化一次共同参数。
由此可直接对原公理的有限列表枚举输出，无需判定或枚举欧氏定理。

采用两类变量的一阶逻辑，Option 的 none 表示新绑定变量。
后承采用有限前提的语义后承，与通常一阶可证性对应。
-/

namespace OMA.S_mo_108588_c2

structure Plane where
  P : Type
  L : Type
  inc : P → L → Prop
  points : Nonempty P
  lines : Nonempty L

structure Extra (M : Plane) where
  bet : M.P → M.P → M.P → Prop
  cong : M.P → M.P → M.P → M.P → Prop

def parallel (M : Plane) (l m : M.L) : Prop :=
  l = m ∨ ¬ ∃ p, M.inc p l ∧ M.inc p m

def Affine (M : Plane) : Prop :=
  (∀ p q : M.P, p ≠ q → ∃! l, M.inc p l ∧ M.inc q l) ∧
  (∀ l : M.L, ∃ p q, M.inc p l ∧ M.inc q l ∧ p ≠ q) ∧
  (∃ l : M.L, ∃ p, ¬ M.inc p l) ∧
  (∀ (l : M.L) (p : M.P), ∃! m, M.inc p m ∧ parallel M l m)

def OrderPart (M : Plane) (D : Extra M) : Prop :=
  (∀ a c : M.P, a ≠ c → ∃ b, D.bet a b c ∧ b ≠ a ∧ b ≠ c) ∧
  (∀ a b c : M.P, ∀ l, D.bet a b c → M.inc a l → M.inc c l → M.inc b l)

inductive Line (K : Type) where
  | vert (x : K)
  | graph (m b : K)

def cart (K : Type) [Field K] : Plane where
  P := K × K
  L := Line K
  points := ⟨(0,0)⟩
  lines := ⟨.vert 0⟩
  inc p l := match l with
    | .vert x => p.1 = x
    | .graph m b => p.2 = m * p.1 + b

noncomputable abbrev E := cart ℝ

def sqDist (a b : ℝ × ℝ) : ℝ := (a.1 - b.1)^2 + (a.2 - b.2)^2

def euclid : Extra E where
  bet a b c := ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    b.1 = a.1 + t * (c.1 - a.1) ∧ b.2 = a.2 + t * (c.2 - a.2)
  cong a b c d := sqDist a b = sqDist c d

inductive Form (rich : Bool) : Type → Type → Type 1 where
  | eqP {X Y} : X → X → Form rich X Y
  | eqL {X Y} : Y → Y → Form rich X Y
  | onLine {X Y} : X → Y → Form rich X Y
  | between {X Y} : rich = true → X → X → X → Form rich X Y
  | congruent {X Y} : rich = true → X → X → X → X → Form rich X Y
  | neg {X Y} : Form rich X Y → Form rich X Y
  | both {X Y} : Form rich X Y → Form rich X Y → Form rich X Y
  | exP {X Y} : Form rich (Option X) Y → Form rich X Y
  | exL {X Y} : Form rich X (Option Y) → Form rich X Y

def push {X V : Type} (p : X → V) (v : V) : Option X → V
  | none => v
  | some i => p i

def eval {M : Plane} (D : Extra M) {r : Bool} {X Y : Type}
    (p : X → M.P) (l : Y → M.L) : Form r X Y → Prop
  | .eqP a b => p a = p b
  | .eqL a b => l a = l b
  | .onLine a b => M.inc (p a) (l b)
  | .between _ a b c => D.bet (p a) (p b) (p c)
  | .congruent _ a b c d => D.cong (p a) (p b) (p c) (p d)
  | .neg f => ¬ eval D p l f
  | .both f g => eval D p l f ∧ eval D p l g
  | .exP f => ∃ x, eval D (push p x) l f
  | .exL f => ∃ y, eval D p (push l y) f

abbrev Sentence (r : Bool) := Form r Empty Empty

def holds {M : Plane} (D : Extra M) {r : Bool} (s : Sentence r) : Prop :=
  eval D Empty.elim Empty.elim s

def blank (M : Plane) : Extra M := ⟨fun _ _ _ => False, fun _ _ _ _ => False⟩

def models (M : Plane) (s : Sentence false) : Prop := holds (blank M) s

def PresentsEuclid (A : Set (Sentence true)) : Prop :=
  (∀ s ∈ A, holds euclid s) ∧
  ∀ s : Sentence true, holds euclid s →
    ∃ Γ : List (Sentence true), (∀ a ∈ Γ, a ∈ A) ∧
      ∀ (M : Plane) (D : Extra M), (∀ a ∈ Γ, holds D a) → holds D s

inductive Arg where
  | a | b | c | d

def args {X : Type} (a b c d : X) : Arg → X
  | .a => a
  | .b => b
  | .c => c
  | .d => d

structure Templates where
  bet : Form false Arg Arg
  cong : Form false Arg Arg

def interpret (T : Templates) (M : Plane) (f : Arg → M.L) : Extra M where
  bet a b c := eval (blank M) (args a b c c) f T.bet
  cong a b c d := eval (blank M) (args a b c d) f T.cong

/- 逐原子替换。每进入一个量词都提升相应的变量映射。 -/
def renamePure {r : Bool} {X Y U V : Type} (u : X → U) (v : Y → V) : Form false X Y → Form r U V
  | .eqP a b => .eqP (u a) (u b)
  | .eqL a b => .eqL (v a) (v b)
  | .onLine a b => .onLine (u a) (v b)
  | .between h .. => nomatch h
  | .congruent h .. => nomatch h
  | .neg f => .neg (renamePure u v f)
  | .both f g => .both (renamePure u v f) (renamePure u v g)
  | .exP f => .exP (renamePure (Option.map u) v f)
  | .exL f => .exL (renamePure u (Option.map v) f)

def translate (T : Templates) {X Y U V : Type} (u : X → U) (v : Y → V) (f : Arg → V) :
    Form true X Y → Form false U V
  | .eqP a b => .eqP (u a) (u b)
  | .eqL a b => .eqL (v a) (v b)
  | .onLine a b => .onLine (u a) (v b)
  | .between _ a b c => renamePure (args (u a) (u b) (u c) (u c)) f T.bet
  | .congruent _ a b c d => renamePure (args (u a) (u b) (u c) (u d)) f T.cong
  | .neg s => .neg (translate T u v f s)
  | .both s t => .both (translate T u v f s) (translate T u v f t)
  | .exP s => .exP (translate T (Option.map u) v f s)
  | .exL s => .exL (translate T u (Option.map v) (fun i => some (f i)) s)

abbrev Four := Option (Option (Option (Option Empty)))
def names : Arg → Four := args none (some none) (some (some none)) (some (some (some none)))

def bundle (T : Templates) : List (Sentence true) → Form false Empty Four
  | [] => .eqL none none
  | s :: Γ => .both (translate T id Empty.elim names s) (bundle T Γ)

def compileList (T : Templates) (Γ : List (Sentence true)) : Sentence false :=
  .exL (.exL (.exL (.exL (bundle T Γ))))

def scheme (T : Templates)
    (A : Set (Sentence true)) : Set (Sentence false) :=
  {s | ∃ Γ, (∀ a ∈ Γ, a ∈ A) ∧ compileList T Γ = s}

def entails (I : Set (Sentence false)) (s : Sentence false) : Prop :=
  ∃ Δ : List (Sentence false), (∀ a ∈ Δ, a ∈ I) ∧
    ∀ M : Plane, (∀ a ∈ Δ, models M a) → models M s

theorem main :
    (Affine E ∧ OrderPart E euclid ∧
      ∃ (I : Sentence false) (O : Sentence true) (s : Sentence false),
        (∀ M, models M I ↔ Affine M) ∧
        (∀ (M : Plane) (D : Extra M), holds D O ↔ OrderPart M D) ∧
        models E s ∧
        (∀ (M : Plane) (D : Extra M), models M I → holds D O → models M s) ∧
        ¬ entails {I} s) ∧
    (∃ T : Templates,
      (∃ f : Arg → E.L, interpret T E f = euclid) ∧
      (∀ (M : Plane) (Γ : List (Sentence true)), models M (compileList T Γ) ↔
        ∃ f : Arg → M.L, ∀ s ∈ Γ, holds (interpret T M f) s) ∧
      ∀ A : Set (Sentence true), PresentsEuclid A →
        ∀ s : Sentence false, entails (scheme T A) s ↔ models E s) := by sorry

end OMA.S_mo_108588_c2
