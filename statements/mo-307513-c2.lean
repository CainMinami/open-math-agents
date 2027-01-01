-- corrects: mo-307513
import Mathlib

/-!
A relative presentation of a many-sorted cartesian operad by generators
and equations. The fixed signature has unary and binary operations.
Only the interpretations of the new binary symbols vary. Variables may
be repeated, permuted or omitted. Equations are tested at every valuation.
The first conjunct gives the action of simultaneous substitution for
arbitrary signatures. The second identifies the fibre for Lie–Rinehart
structures, with scalars on V restricted along K → A.
-/
namespace OMA.S_mo_307513_c2

section General
variable {C : Type} (U : C → C → Type) (B F : C → C → C → Type)
inductive Term (X : C → Type) : C → Type
  | var {i} : X i → Term X i
  | unary {i j} : U i j → Term X i → Term X j
  | fixed {i j k} : B i j k → Term X i → Term X j → Term X k
  | gen {i j k} : F i j k → Term X i → Term X j → Term X k

abbrev Ops (D : C → Type) (G : C → C → C → Type) :=
  ∀ {i j k}, G i j k → D i → D j → D k

structure Background (D : C → Type) where
  unary : ∀ {i j}, U i j → D i → D j
  binary : Ops D B

variable {U B F} {D X Y : C → Type}
def subst (g : ∀ i, X i → Term U B F Y i) :
    ∀ {i}, Term U B F X i → Term U B F Y i
  | _, .var x => g _ x
  | _, .unary u t => .unary u (subst g t)
  | _, .fixed b t w => .fixed b (subst g t) (subst g w)
  | _, .gen o t w => .gen o (subst g t) (subst g w)

def eval (d : Background U B D) (p : Ops D F) (f : ∀ i, X i → D i) :
    ∀ {i}, Term U B F X i → D i
  | _, .var x => f _ x
  | _, .unary u t => d.unary u (eval d p f t)
  | _, .fixed b t w => d.binary b (eval d p f t) (eval d p f w)
  | _, .gen o t w => p o (eval d p f t) (eval d p f w)

def Model (d : Background U B D)
    (R : ∀ {i}, Term U B F X i → Term U B F X i → Prop) :=
  {p : Ops D F // ∀ (f : ∀ i, X i → D i) {i} {t w : Term U B F X i},
    R t w → eval d p f t = eval d p f w}
end General

inductive S | a | v
open S
inductive Unary (K : Type) : S → S → Type
  | scale (s) (k : K) : Unary K s s
  | zero : Unary K v v
inductive Bin : S → S → S → Type
  | add (s) : Bin s s s
  | mul : Bin a a a
  | act : Bin a v v
inductive NewOp : S → S → S → Type
  | br : NewOp v v v
  | anc : NewOp v a a
inductive Var : S → Type
  | x : Var v
  | y : Var v
  | z : Var v
  | r : Var a
  | t : Var a

abbrev T (K : Type) := Term (Unary K) Bin NewOp Var
variable {K : Type}
def x : T K v := .var .x
def y : T K v := .var .y
def z : T K v := .var .z
def r : T K a := .var .r
def t : T K a := .var .t
def plus {i} (u w : T K i) : T K i := .fixed (.add i) u w
def sc {i} (k : K) (u : T K i) : T K i := .unary (.scale i k) u
def mul (u w : T K a) : T K a := .fixed .mul u w
def act (u : T K a) (w : T K v) : T K v := .fixed .act u w
def b (u w : T K v) : T K v := .gen .br u w
def h (u : T K v) (w : T K a) : T K a := .gen .anc u w

inductive Rel (K : Type) : ∀ {i}, T K i → T K i → Prop
  | badd₁ : Rel K (b (plus x y) z) (plus (b x z) (b y z))
  | bsmul₁ (k : K) : Rel K (b (sc k x) y) (sc k (b x y))
  | badd₂ : Rel K (b x (plus y z)) (plus (b x y) (b x z))
  | bsmul₂ (k : K) : Rel K (b x (sc k y)) (sc k (b x y))
  | hadd₁ : Rel K (h (plus x y) r) (plus (h x r) (h y r))
  | hsmul₁ (k : K) : Rel K (h (sc k x) r) (sc k (h x r))
  | hadd₂ : Rel K (h x (plus r t)) (plus (h x r) (h x t))
  | hsmul₂ (k : K) : Rel K (h x (sc k r)) (sc k (h x r))
  | alt : Rel K (b x x) (.unary .zero x)
  | jac : Rel K (b x (b y z)) (plus (b (b x y) z) (b y (b x z)))
  | deriv : Rel K (h x (mul r t)) (plus (mul r (h x t)) (mul t (h x r)))
  | alin : Rel K (h (act r x) t) (mul r (h x t))
  | morph : Rel K (plus (h (b x y) r) (h y (h x r))) (h x (h y r))
  | leib : Rel K (b x (act r y)) (plus (act r (b x y)) (act (h x r) y))

abbrev D (A V : Type) : S → Type | a => A | v => V
variable (K A V : Type) [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module A V]

def base : Background (Unary K) Bin (D A V) where
  unary := fun {_ _} op => match op with
    | .scale .a k => fun u => k • (u : A)
    | .scale .v k => fun u => (algebraMap K A k) • (u : V)
    | .zero => fun _ => (0 : V)
  binary := fun {_ _ _} op => match op with
    | .add .a => fun u w => (u : A) + w
    | .add .v => fun u w => (u : V) + w
    | .mul => fun u w => (u : A) * w
    | .act => fun u w => (u : A) • (w : V)

abbrev Models := Model (base K A V) (F := NewOp) (X := Var) (@Rel K)

structure LR where
  bracket : V → V → V
  anchor : V → A → A
  bilB : letI : Module K V := Module.compHom V (algebraMap K A)
         IsBilinearMap K bracket
  bilH : letI : Module K V := Module.compHom V (algebraMap K A)
         IsBilinearMap K anchor
  alt : ∀ u, bracket u u = 0
  jac : ∀ u w q, bracket u (bracket w q) = bracket (bracket u w) q + bracket w (bracket u q)
  deriv : ∀ u c d, anchor u (c*d) = c * anchor u d + d * anchor u c
  alin : ∀ c u d, anchor (c • u) d = c * anchor u d
  morph : ∀ u w c, anchor (bracket u w) c = anchor u (anchor w c) - anchor w (anchor u c)
  leib : ∀ u c w, bracket u (c • w) = c • bracket u w + anchor u c • w

theorem main :
    (∀ {C : Type} {U : C → C → Type} {B F : C → C → C → Type}
      {D X Y : C → Type} (d : Background U B D) (p : Ops D F)
      (g : ∀ i, X i → Term U B F Y i) (f : ∀ i, Y i → D i)
      {i} (u : Term U B F X i),
      eval d p f (subst g u) = eval d p (fun j w => eval d p f (g j w)) u) ∧
    ∃ e : Models K A V ≃ LR K A V, ∀ m,
      (e m).bracket = m.val .br ∧ (e m).anchor = m.val .anc := by sorry
end OMA.S_mo_307513_c2
