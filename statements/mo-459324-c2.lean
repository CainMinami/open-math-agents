-- corrects: mo-459324
import Mathlib

/-!
MathOverflow 459324. Use the category of sets on objects of efficiently
sampled ensembles modulo negligible disagreement on shared coins. Arrows
induced by deterministic efficient maps act on these objects. A pair of
samplers on the same tape represents a joint adversary, not independent draws.

The machine has finite control, binary stacks and read-only random bits
addressed by the height of a stack. Initial stacks contain unary security
parameter and input. Idle steps allow padding to a polynomial clock.
-/
namespace OMA.S_mo_459324_c2
open Filter CategoryTheory

abbrev Bits := List Bool
abbrev Tape := ℕ → Bool
abbrev Process := ℕ → Tape → Bits
abbrev Space := ℕ → Bits → Prop

inductive Op where
  | idle
  | pop
  | push (b : Bool)

def Op.act : Op → Bits → Bits
  | .idle, x => x
  | .pop, x => x.tail
  | .push b, x => b :: x

structure Machine where
  states : ℕ
  stackCount : ℕ
  coeff : ℕ
  degree : ℕ
  step : Fin (states + 1) → (Fin (stackCount + 3) → Option Bool) → Bool →
    Fin (states + 1) × (Fin (stackCount + 3) → Op)

def Machine.run (a : Machine) (n : ℕ) (r : Tape) (x : Bits) : Bits :=
  let init : Fin (a.stackCount + 3) → Bits := fun i =>
    if i.val = 0 then List.replicate n true else if i.val = 1 then x else []
  let tick := fun s : Fin (a.states + 1) × (Fin (a.stackCount + 3) → Bits) =>
    let t := a.step s.1 (fun i => (s.2 i).head?) (r (s.2 2).length)
    (t.1, fun i => (t.2 i).act (s.2 i))
  (tick^[a.coeff * (n + x.length + 1) ^ a.degree] (0, init)).2 0

/-- Finite programs with polynomially clocked calls and word comparisons. -/
inductive PPT : Process → Prop where
  | empty : PPT (fun _ _ => [])
  | call {x : Process} (a : Machine) (h : PPT x) :
      PPT (fun n r => a.run n r (x n r))
  | det {x : Process} (a : Machine) (h : PPT x) :
      PPT (fun n r => a.run n (fun _ => false) (x n r))
  | branch {u v x y : Process} (hu : PPT u) (hv : PPT v) (hx : PPT x) (hy : PPT y) :
      PPT (fun n r => if u n r = v n r then x n r else y n r)

structure Sample (X : Space) where
  val : Process
  time : PPT val
  valid : ∀ n r, X n (val n r)

abbrev Event := ℕ → Tape → Prop

noncomputable def hits (E : Event) (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun b : Fin k → Bool =>
    E n (fun i => if h : i < k then b ⟨i,h⟩ else false))).card

/-- For fixed n a PPT experiment reads a bounded prefix, so the fractions
of accepting k-bit tapes stabilize. Use all sufficiently large k. -/
def Negligible (E : Event) : Prop :=
  ∀ d c : ℕ, ∀ᶠ n in atTop, ∀ᶠ k in atTop, hits E n k * c * (n+1)^d ≤ 2^k

def Close {X : Space} (x y : Sample X) : Prop :=
  Negligible (fun n r => x.val n r ≠ y.val n r)

structure Efficient (X Y : Space) where
  code : Machine
  maps : ∀ n x, X n x → Y n (code.run n (fun _ => false) x)

def Efficient.eval {X Y : Space} (f : Efficient X Y) (n : ℕ) (x : Bits) :=
  f.code.run n (fun _ => false) x

def Efficient.onSample {X Y : Space} (f : Efficient X Y) (x : Sample X) : Sample Y :=
  ⟨fun n r => f.eval n (x.val n r), .det f.code x.time,
    fun n r => f.maps n _ (x.valid n r)⟩

/-- P consists of valid openings with both endpoints recoverable. -/
structure Scheme (M C P : Space) where
  msg : Efficient P M
  dst : Efficient P C
  verify : Machine
  accepts : ∀ n p, P n p ↔ verify.run n (fun _ => false) p = [true]
  commit : Machine
  correct : ∀ n r m, M n m → P n (commit.run n r m) ∧ msg.eval n (commit.run n r m) = m

def Binding {M C P : Space} (s : Scheme M C P) : Prop :=
  ∀ x y : Sample P, Negligible (fun n r =>
    s.dst.eval n (x.val n r) = s.dst.eval n (y.val n r) ∧
    s.msg.eval n (x.val n r) ≠ s.msg.eval n (y.val n r))

def CollisionResistant {X Y : Space} (h : Efficient X Y) : Prop :=
  ∀ x y : Sample X, Negligible (fun n r =>
    h.eval n (x.val n r) = h.eval n (y.val n r) ∧ x.val n r ≠ y.val n r)

structure Model where
  obj : Space → Type
  q : ∀ X, Sample X → obj X
  onto : ∀ X, Function.Surjective (q X)
  eq_iff : ∀ X x y, q X x = q X y ↔ Close x y
  arrow : ∀ {X Y}, Efficient X Y → (obj X ⟶ obj Y)
  action : ∀ {X Y} (f : Efficient X Y) x, arrow f (q X x) = q Y (f.onSample x)

theorem main :
    ∃ D : Model,
      (∀ {M C P} (s : Scheme M C P), Binding s ↔
        ∀ (Z : Type) (u v : Z ⟶ D.obj P),
          u ≫ D.arrow s.dst = v ≫ D.arrow s.dst →
          u ≫ D.arrow s.msg = v ≫ D.arrow s.msg) ∧
      (∀ {X Y} (h : Efficient X Y), CollisionResistant h ↔ Mono (D.arrow h)) := by sorry

end OMA.S_mo_459324_c2
