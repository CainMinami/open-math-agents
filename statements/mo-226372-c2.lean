-- corrects: mo-226372
import Mathlib

/-!
MathOverflow 226372. 用局部覆盖给出普遍抽象 σ-代数的生成元与关系。
生成元为原 σ-frame 的元素。若 x ≤ ⋁ f，则 x 被各 x ∧ f n 覆盖。
商关系仅由下列推导规则生成，不涉及任何目标代数。
-/
namespace OMA.S_mo_226372_c2
structure Ops (A : Type) where
  bot : A
  top : A
  m : A → A → A
  j : A → A → A
  s : (ℕ → A) → A

-- The meet-semilattice order is x ≤ y iff m x y = x.
structure Frame {A : Type} (o : Ops A) : Prop where
  idem : ∀ x, o.m x x = x
  comm : ∀ x y, o.m x y = o.m y x
  assoc : ∀ x y z, o.m (o.m x y) z = o.m x (o.m y z)
  low : ∀ x, o.m o.bot x = o.bot
  high : ∀ x, o.m x o.top = x
  left : ∀ x y, o.m x (o.j x y) = x
  right : ∀ x y, o.m y (o.j x y) = y
  least : ∀ x y z, o.m x z = x → o.m y z = y → o.m (o.j x y) z = o.j x y
  upper : ∀ f n, o.m (f n) (o.s f) = f n
  lub : ∀ f z, (∀ n, o.m (f n) z = f n) → o.m (o.s f) z = o.s f
  dist : ∀ x f, o.m x (o.s f) = o.s (fun n => o.m x (f n))

structure Alg (A : Type) extends Ops A where
  neg : A → A

structure Boolean {A : Type} (b : Alg A) : Prop extends Frame b.toOps where
  disj : ∀ x, b.m x (b.neg x) = b.bot
  cover : ∀ x, b.j x (b.neg x) = b.top

structure Hom {A B : Type} (a : Ops A) (b : Ops B) (f : A → B) : Prop where
  bot : f a.bot = b.bot
  top : f a.top = b.top
  m : ∀ x y, f (a.m x y) = b.m (f x) (f y)
  j : ∀ x y, f (a.j x y) = b.j (f x) (f y)
  s : ∀ t, f (a.s t) = b.s (fun n => f (t n))

inductive Term (A : Type) : Type where
  | gen : A → Term A
  | bot | top
  | m : Term A → Term A → Term A
  | j : Term A → Term A → Term A
  | neg : Term A → Term A
  | s : (ℕ → Term A) → Term A

def eval {A B : Type} (b : Alg B) (f : A → B) : Term A → B
  | .gen x => f x
  | .bot => b.bot
  | .top => b.top
  | .m x y => b.m (eval b f x) (eval b f y)
  | .j x y => b.j (eval b f x) (eval b f y)
  | .neg t => b.neg (eval b f t)
  | .s s => b.s (fun n => eval b f (s n))

open Term

inductive Deriv {A : Type} (a : Ops A) : Term A → Term A → Prop where
  | refl (x) : Deriv a x x
  | sym {x y} : Deriv a x y → Deriv a y x
  | trans {x y z} : Deriv a x y → Deriv a y z → Deriv a x z
  | meet {x y z w} : Deriv a x y → Deriv a z w → Deriv a (m x z) (m y w)
  | join {x y z w} : Deriv a x y → Deriv a z w → Deriv a (j x z) (j y w)
  | comp {x y} : Deriv a x y → Deriv a (neg x) (neg y)
  | seq {f g} : (∀ n, Deriv a (f n) (g n)) → Deriv a (s f) (s g)
  | idem (x) : Deriv a (m x x) x
  | comm (x y) : Deriv a (m x y) (m y x)
  | assoc (x y z) : Deriv a (m (m x y) z) (m x (m y z))
  | low (x) : Deriv a (m bot x) bot
  | high (x) : Deriv a (m x top) x
  | left (x y) : Deriv a (m x (j x y)) x
  | right (x y) : Deriv a (m y (j x y)) y
  | least (x y z) : Deriv a (m x z) x → Deriv a (m y z) y →
      Deriv a (m (j x y) z) (j x y)
  | upper (f n) : Deriv a (m (f n) (s f)) (f n)
  | lub (f z) : (∀ n, Deriv a (m (f n) z) (f n)) → Deriv a (m (s f) z) (s f)
  | dist (x f) : Deriv a (m x (s f)) (s (fun n => m x (f n)))
  | disj (x) : Deriv a (m x (neg x)) bot
  | cover (x) : Deriv a (j x (neg x)) top
  | zero : Deriv a (gen a.bot) bot
  | one : Deriv a (gen a.top) top
  | inter (x y) : Deriv a (gen (a.m x y)) (m (gen x) (gen y))
  | localCover (x f) : a.m x (a.s f) = x →
      Deriv a (gen x) (s (fun n => gen (a.m x (f n))))

def congruence {A : Type} (a : Ops A) : Setoid (Term A) where
  r := Deriv a
  iseqv := ⟨Deriv.refl, Deriv.sym, Deriv.trans⟩

abbrev Free {A : Type} (a : Ops A) := Quotient (congruence a)

def cls {A : Type} (a : Ops A) : Term A → Free a := Quotient.mk (congruence a)

def unitMap {A : Type} (a : Ops A) (x : A) : Free a := cls a (gen x)

noncomputable def freeAlg {A : Type} (a : Ops A) : Alg (Free a) where
  bot := cls a bot
  top := cls a top
  m x y := cls a (m x.out y.out)
  j x y := cls a (j x.out y.out)
  neg x := cls a (neg x.out)
  s f := cls a (s (fun n => (f n).out))

theorem main : ∀ (A : Type) (a : Ops A), Frame a →
    Boolean (freeAlg a) ∧ Hom a (freeAlg a).toOps (unitMap a) ∧
    ∀ (B : Type) (b : Alg B), Boolean b → ∀ f : A → B, Hom a b.toOps f →
      ∃! g : Free a → B, (Hom (freeAlg a).toOps b.toOps g ∧
        ∀ x, g ((freeAlg a).neg x) = b.neg (g x)) ∧
        ∀ x, g (unitMap a x) = f x := by sorry
end OMA.S_mo_226372_c2
