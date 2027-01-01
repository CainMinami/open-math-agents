-- corrects: mo-515558
import Mathlib

/-!
对 https://mathoverflow.net/questions/515558 的构造性回答。以下 Lean 程序本身
是一套可执行的等式证明系统。签名含可数多个二元运算，公理表只读。
容量按同时驻留的引理条数计算，另有一个当前项。输入指令流不作知识库。
栈顶引理出栈时必须在剩余栈上重新推导，不能引用自身。完整证明两端均为空栈。
-/
namespace OMA.S_mo_515558_c2

inductive Term where
  | var (i : Nat)
  | op (f : Nat) (a b : Term)
  deriving DecidableEq

abbrev Identity := Term × Term
abbrev Bank := List Identity
abbrev State := Term × Bank

def sub (σ : List Term) : Term → Term
  | .var i => σ[i]?.getD (.var i)
  | .op f a b => .op f (sub σ a) (sub σ b)

inductive Rule where
  | refl (t : Term)
  | sym (e : Identity)
  | trans (a b c : Term)
  | left (f : Nat) (e : Identity) (b : Term)
  | right (f : Nat) (a : Term) (e : Identity)
  | inst (e : Identity) (σ : List Term)

def result : Rule → Identity
  | .refl t => (t,t)
  | .sym e => (e.2,e.1)
  | .trans a _ c => (a,c)
  | .left f e b => (.op f e.1 b, .op f e.2 b)
  | .right f a e => (.op f a e.1, .op f a e.2)
  | .inst e σ => (sub σ e.1, sub σ e.2)

def ready (D : Bank) : Rule → Bool
  | .refl _ => true
  | .sym e | .left _ e _ | .right _ _ e | .inst e _ => decide (e ∈ D)
  | .trans a b c => decide ((a,b) ∈ D ∧ (b,c) ∈ D)

inductive Cmd where
  | prove (r : Rule)
  | unprove (r : Rule)
  | move (a b : Term)

def undo : Cmd → Cmd
  | .prove r => .unprove r
  | .unprove r => .prove r
  | .move a b => .move b a

def step (A : Bank) (k : Nat) : Cmd → State → Option State
  | .prove r, (t,M) =>
    if M.length < k ∧ ready (A ++ M) r = true then some (t,result r :: M) else none
  | .unprove _, (_,[]) => none
  | .unprove r, (t,e :: M) =>
    if M.length < k ∧ ready (A ++ M) r = true ∧ e = result r then some (t,M) else none
  | .move a b, (t,M) =>
    if t = a ∧ ((a,b) ∈ A ++ M ∨ (b,a) ∈ A ++ M) then some (b,M) else none

def run (A : Bank) (k : Nat) : List Cmd → State → Option State
  | [], s => some s
  | c :: p, s => (step A k c s).bind (run A k p)

def backward (p : List Cmd) := p.reverse.map undo

def eval {X : Type} (F : Nat → X → X → X) (v : Nat → X) : Term → X
  | .var i => v i
  | .op f a b => F f (eval F v a) (eval F v b)

def Holds {X : Type} (F : Nat → X → X → X) (e : Identity) :=
  ∀ v, eval F v e.1 = eval F v e.2

def Models {X : Type} (F : Nat → X → X → X) (D : Bank) :=
  ∀ e ∈ D, Holds F e

/-! 原帖的两个运算和三步计算。先取第二条公理的对称式，再将其提升到
右乘 z 的上下文中。清空这两条引理后复用空间，实例化第一条公理。 -/
def x := Term.var 0
def y := Term.var 1
def z := Term.var 2
def mul := Term.op 0
def circ := Term.op 1
def start := mul x (mul y z)
def finish := mul (mul x y) (mul x z)
def mid := mul (circ x y) z
def aux := circ (mul x y) x
def laws : Bank := [(start,mid), (aux,circ x y)]
def flipLaw := Rule.sym (aux,circ x y)
def liftLaw := Rule.left 0 (circ x y,aux) z
def specialize := Rule.inst (start,mid) [mul x y,x,z]
def demo : List Cmd :=
  [.move start mid, .prove flipLaw, .prove liftLaw, .move mid (mul aux z),
   .unprove liftLaw, .unprove flipLaw, .prove specialize,
   .move (mul aux z) finish, .unprove specialize]

/-- 反向执行保留长度、容量和全部中间状态的可达性。每个成功前缀都满足
容量限制，所有已存引理及当前等式在任意公理模型中成立。最后检验实例，
包括容量不足和试图用待删除引理自身作前提的失败情形。 -/
theorem main :
    (∀ (A : Bank) (k : Nat) (p : List Cmd) (s t : State),
      backward (backward p) = p ∧ (backward p).length = p.length ∧
      (run A k p s = some t ↔ run A k (backward p) t = some s)) ∧
    (∀ (A : Bank) (k : Nat) (p : List Cmd) (a b : Term) (M : Bank),
      run A k p (a,[]) = some (b,M) →
      M.length ≤ k ∧ ∀ (X : Type) (F : Nat → X → X → X),
        Models F A → Models F M ∧ Holds F (a,b)) ∧
    (∀ (A M : Bank) (k : Nat) (t : Term) (e : Identity) (r : Rule),
      step A k (.unprove r) (t,e :: M) = some (t,M) ↔
      M.length < k ∧ ready (A ++ M) r = true ∧ e = result r) ∧
    (2 < demo.length ∧ run laws 2 demo (start,[]) = some (finish,[]) ∧
      run laws 2 (backward demo) (finish,[]) = some (start,[]) ∧
      run laws 1 demo (start,[]) = none ∧
      step laws 2 (.unprove (.inst (result liftLaw) []))
        (mid,[result liftLaw,result flipLaw]) = none) := by sorry

end OMA.S_mo_515558_c2
