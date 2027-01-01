-- corrects: mo-275098
import Mathlib

/-!
MathOverflow 275098. We distinguish logic from choice of domain. Over the
given reals, translate full quantification over unary functions and sets,
including arbitrarily nested quantifiers, into many-sorted first-order
logic with application and membership. Fullness is a semantic condition
on the structure, with no claim of first-order categoricity. The target
has only ordered field operations, application, membership and finite
tagged partition operations. Even limits are eliminated. A diagonal
obstruction explains why the extra domains cannot simply be indexed by
individual reals. This concerns expressibility, not axiomatization of truth.
-/
namespace OMA.S_mo_275098_c2
open Filter
open scoped Topology

structure Partition where
  n : ℕ
  point : Fin (n+1) → ℝ
  tag : Fin n → ℝ

def Partition.fine (p : Partition) (a b δ : ℝ) : Prop :=
  p.point 0 = a ∧ p.point (Fin.last p.n) = b ∧
  ∀ i : Fin p.n, p.point i.castSucc ≤ p.tag i ∧ p.tag i ≤ p.point i.succ ∧
    p.point i.succ - p.point i.castSucc < δ

def Partition.total (p : Partition) (f : ℝ → ℝ) : ℝ :=
  ∑ i : Fin p.n, f (p.tag i) * (p.point i.succ - p.point i.castSucc)

/-- Tagged Riemann integral on an ordered closed interval. -/
def Riemann (f : ℝ → ℝ) (a b v : ℝ) : Prop :=
  a ≤ b ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ p : Partition, p.fine a b δ → |p.total f - v| < ε

inductive Term where
  | var (i : ℕ)
  | zero | one
  | add (u v : Term)
  | mul (u v : Term)
  | neg (u : Term)
  | inv (u : Term)
  | app (i : ℕ) (u : Term)

structure Env (F S : Type) where
  r : ℕ → ℝ
  f : ℕ → F
  s : ℕ → S

abbrev Full := Env (ℝ → ℝ) (Set ℝ)

noncomputable def Term.val (ρ : Full) : Term → ℝ
  | var i => ρ.r i
  | zero => 0
  | one => 1
  | add u v => u.val ρ + v.val ρ
  | mul u v => u.val ρ * v.val ρ
  | neg u => -u.val ρ
  | inv u => (u.val ρ)⁻¹
  | app i u => ρ.f i (u.val ρ)

inductive Atom where
  | lt (u v : Term)
  | mem (u : Term) (i : ℕ)
  | lim (i : ℕ) (a b : Term)
  | deriv (i : ℕ) (a b : Term)
  | integral (i : ℕ) (a b v : Term)

def Atom.holds (ρ : Full) : Atom → Prop
  | lt u v => u.val ρ < v.val ρ
  | mem u i => u.val ρ ∈ ρ.s i
  | lim i a b => Tendsto (ρ.f i) (𝓝[≠] (a.val ρ)) (𝓝 (b.val ρ))
  | deriv i a b => HasDerivAt (ρ.f i) (b.val ρ) (a.val ρ)
  | integral i a b v => Riemann (ρ.f i) (a.val ρ) (b.val ρ) (v.val ρ)

/-- Named variables in three sorts. Negation, conjunction and universal
quantification suffice for all classical connectives and quantifiers. -/
inductive Formula (A : Type) where
  | atom (a : A)
  | neg (p : Formula A)
  | conj (p q : Formula A)
  | realQ (i : ℕ) (p : Formula A)
  | funQ (i : ℕ) (p : Formula A)
  | setQ (i : ℕ) (p : Formula A)

variable {F S A : Type}

def Formula.holds (h : Env F S → A → Prop) (ρ : Env F S) : Formula A → Prop
  | atom a => h ρ a
  | neg p => ¬ p.holds h ρ
  | conj p q => p.holds h ρ ∧ q.holds h ρ
  | realQ i p => ∀ x : ℝ, p.holds h {ρ with r := Function.update ρ.r i x}
  | funQ i p => ∀ x : F, p.holds h {ρ with f := Function.update ρ.f i x}
  | setQ i p => ∀ x : S, p.holds h {ρ with s := Function.update ρ.s i x}

/-- Auxiliary first-order variables are disjoint from source variables.
The partition variable ranges over finite data only. -/
inductive Expr where
  | base (u : Term)
  | eps | delta | x
  | sub (u v : Expr)
  | div (u v : Expr)
  | abs (u : Expr)
  | app (i : ℕ) (u : Expr)
  | total (i : ℕ)

structure LocalVars where
  e : ℝ
  d : ℝ
  x : ℝ
  p : Partition

noncomputable def Expr.val (ρ : Full) (w : LocalVars) : Expr → ℝ
  | base u => u.val ρ
  | eps => w.e
  | delta => w.d
  | x => w.x
  | sub u v => u.val ρ w - v.val ρ w
  | div u v => u.val ρ w / v.val ρ w
  | abs u => |u.val ρ w|
  | app i u => ρ.f i (u.val ρ w)
  | total i => w.p.total (ρ.f i)

inductive Test where
  | lt (u v : Expr)
  | le (u v : Expr)
  | mem (u : Term) (i : ℕ)
  | fine (a b : Term)
  | imp (p q : Test)
  | conj (p q : Test)
  | allE (p : Test)
  | exD (p : Test)
  | allX (p : Test)
  | allP (p : Test)

def Test.holds (ρ : Full) (w : LocalVars) : Test → Prop
  | lt u v => u.val ρ w < v.val ρ w
  | le u v => u.val ρ w ≤ v.val ρ w
  | mem u i => u.val ρ ∈ ρ.s i
  | fine a b => w.p.fine (a.val ρ) (b.val ρ) w.d
  | imp p q => p.holds ρ w → q.holds ρ w
  | conj p q => p.holds ρ w ∧ q.holds ρ w
  | allE p => ∀ e : ℝ, p.holds ρ {w with e := e}
  | exD p => ∃ d : ℝ, p.holds ρ {w with d := d}
  | allX p => ∀ x : ℝ, p.holds ρ {w with x := x}
  | allP p => ∀ t : Partition, p.holds ρ {w with p := t}

def Env.read (ρ : Env F S) (ev : F → ℝ → ℝ) (belongs : S → ℝ → Prop) : Full :=
  ⟨ρ.r, ev ∘ ρ.f, fun i => {x | belongs (ρ.s i) x}⟩

/-- The same syntactic translation works in every full representation,
even with duplicate codes, for all assignments of free variables. -/
theorem main :
    (∃ tr : Formula Atom → Formula Test,
      ∀ (F S : Type) (ev : F → ℝ → ℝ) (belongs : S → ℝ → Prop),
      Function.Surjective ev → Function.Surjective belongs →
      ∀ (φ : Formula Atom) (ρ : Env F S) (w : LocalVars),
        (tr φ).holds (fun σ => Test.holds (σ.read ev belongs) w) ρ ↔
          φ.holds Atom.holds (ρ.read ev belongs)) ∧
    (∀ ev : ℝ → ℝ → ℝ, ¬ Function.Surjective ev) ∧
    (∀ belongs : ℝ → ℝ → Prop, ¬ Function.Surjective belongs) := by sorry

end OMA.S_mo_275098_c2
