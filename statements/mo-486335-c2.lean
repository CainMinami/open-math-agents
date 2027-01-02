-- corrects: mo-486335
import Mathlib

/-!
Diaconescu's theorem in type theory without propositional extensionality,
https://mathoverflow.net/questions/486335
Credit: @Harry-Jing

What the source asks: the axiom of choice, in the form
`∏ (I : Type) (X : I → Type), (∏ i, ‖X i‖) → ‖∏ i, X i‖`, implies excluded middle if propositional
extensionality is available; is this (Diaconescu's theorem) still provable in the calculus of inductive
constructions, where `‖ ‖` is `inhabited` and propositional extensionality is not provable?

What this edition states (the question itself, with the answer NO): the calculus of inductive constructions is defined
below as a formal system (terms with de Bruijn indices, and one inductively defined judgement
`Γ ⊢ t ≡ u : A`, where `Γ ⊢ t : A` means `Γ ⊢ t ≡ t : A`), and the theorem says that no closed term has type
`AC → LEM`. So excluded middle is not derivable from choice without adding an axiom such as propositional
extensionality to the system. Nothing in the statement depends on the classical logic of Lean: `AC` and `LEM` are
terms of the formal system, not propositions of Lean.

The system: an impredicative sort `Prop`, predicative cumulative universes `Type_0, Type_1, ...` with
`Prop : Type_0 : Type_1 : ...`, dependent products, conversion with beta, eta and iota, and the following inductive
types, each with its constructors, its dependent recursor and its computation rules: in `Prop` the types `False`,
`or`, `inhabited` (elimination into `Prop`; `False` into every sort) and the equality `eq` (elimination into every
sort); in the universes `bool`, `nat`, the dependent sums `sig` and the well-founded trees `W` (elimination into every
sort). Conventions: `sort 0` is `Prop` and `sort (i + 1)` is `Type_i`; `N` is the number of universes `Type_i`
available, so that a derivation of the full calculus is a derivation for some finite `N`; `AC l` is the axiom of
choice for `I : Type_l` and `X : I → Type_l`.

The theorem has two parts. First, for every `N` such that there are `N` inaccessible cardinals in some universe of
Lean, `AC l → LEM` has no proof in the system with `N` universes, for every `l < N`. This is the usual hypothesis for
models of the calculus in set theory, and Lean proves it for each given `N` in a large enough universe. Second, as an
instance without any hypothesis, the same for the system with three universes `Type_0 : Type_1 : Type_2`, which is
more than what is needed to write the statement.

Whose result: the page has no answer. That choice does not give excluded middle in a dependent type theory without
propositional extensionality is the result of Sewon Park, Global Choice without Excluded Middle in Dependent Type
Theory, https://arxiv.org/abs/2610.37498, shown there with a model of staged sets for an extensional type theory. The
formal system below and the proof given with this edition are separate from that paper: the proof uses a realizability
model in which every element of a type has one realizer and a function carries its realizer, in the spirit of the
realizability models that are suggested in the comments of the page.

What the earlier statement got wrong: it stated implications between propositions of Lean, where excluded middle holds
outright, and so said nothing about provability in a weaker type theory.

What is NOT covered: the general scheme for inductive definitions is replaced by the list above (no mutual, nested or
indexed families other than `eq`, no coinductive types); function extensionality is not in the system either, and the
variant of the question where it is added is not claimed; the (known) positive direction, that choice with
propositional extensionality gives excluded middle, is not restated.
-/

namespace OMA.S_mo_486335_c2

universe u

/-- The constants of the calculus. `i` is the universe `Type_i` of the parameters, `j` the sort into which a recursor
eliminates. -/
inductive Const : Type
  | false | falseRec (j : ℕ)
  | or | inl | inr | orRec
  | inh (i : ℕ) | inhIntro (i : ℕ) | inhRec (i : ℕ)
  | eq (i : ℕ) | refl (i : ℕ) | eqRec (i j : ℕ)
  | bool | tt | ff | boolRec (j : ℕ)
  | nat | zero | succ | natRec (j : ℕ)
  | sig (i : ℕ) | pair (i : ℕ) | sigRec (i j : ℕ)
  | W (i : ℕ) | sup (i : ℕ) | wRec (i j : ℕ)

/-- Raw terms with de Bruijn indices. `sort 0` is `Prop`, `sort (i + 1)` is `Type_i`; `pi A B` is the product of `B`
over `A` and `lam A t` the abstraction with domain `A`; both bind the variable `0` in their second argument. -/
inductive Tm : Type
  | var (n : ℕ)
  | sort (i : ℕ)
  | pi (A B : Tm)
  | lam (A t : Tm)
  | app (f a : Tm)
  | const (c : Const)

/-- Application of terms is written as application of functions: `f a b` is `app (app f a) b`. -/
instance : CoeFun Tm (fun _ => Tm → Tm) := ⟨Tm.app⟩

/-- Extend an environment: index `0` is sent to `a`, index `n + 1` to `ρ n`. -/
def scons {α : Type*} (a : α) (ρ : ℕ → α) : ℕ → α
  | 0 => a
  | n + 1 => ρ n

/-- Renaming of the free variables of a term. -/
def Tm.ren : Tm → (ℕ → ℕ) → Tm
  | .var n, ξ => .var (ξ n)
  | .sort i, _ => .sort i
  | .pi A B, ξ => .pi (A.ren ξ) (B.ren (scons 0 fun n => ξ n + 1))
  | .lam A t, ξ => .lam (A.ren ξ) (t.ren (scons 0 fun n => ξ n + 1))
  | .app f a, ξ => .app (f.ren ξ) (a.ren ξ)
  | .const c, _ => .const c

/-- Simultaneous capture-avoiding substitution. -/
def Tm.subst : Tm → (ℕ → Tm) → Tm
  | .var n, σ => σ n
  | .sort i, _ => .sort i
  | .pi A B, σ => .pi (A.subst σ) (B.subst (scons (.var 0) fun n => (σ n).ren (· + 1)))
  | .lam A t, σ => .lam (A.subst σ) (t.subst (scons (.var 0) fun n => (σ n).ren (· + 1)))
  | .app f a, σ => .app (f.subst σ) (a.subst σ)
  | .const c, _ => .const c

/-- Substitution of `a` for the variable `0`. -/
def Tm.inst (t a : Tm) : Tm := t.subst (scons a Tm.var)

/-- Iterated product over a telescope, outermost type first. -/
def pis (Δ : List Tm) (T : Tm) : Tm := Δ.foldr Tm.pi T

/-- Iterated abstraction over a telescope, outermost type first. -/
def lams (Δ : List Tm) (t : Tm) : Tm := Δ.foldr Tm.lam t

/-- Variables, short form. -/
abbrev v (n : ℕ) : Tm := .var n

/-- Constants, short form. -/
abbrev c (k : Const) : Tm := .const k

/-- The impredicative sort of propositions. -/
abbrev prop : Tm := .sort 0

/-- The universe `Type_i`. -/
abbrev type (i : ℕ) : Tm := .sort (i + 1)

/-- Arguments of the recursor of `or`:
`A B : Prop`, `P : or A B → Prop`, `f : ∏ a, P (inl a)`, `g : ∏ b, P (inr b)`. -/
def orTel : List Tm :=
  [prop, prop, .pi (c .or (v 1) (v 0)) prop,
    .pi (v 2) (v 1 (c .inl (v 3) (v 2) (v 0))),
    .pi (v 2) (v 2 (c .inr (v 4) (v 3) (v 0)))]

/-- Arguments of the recursor of `inhabited`:
`A : Type_i`, `P : inhabited A → Prop`, `f : ∏ a, P (intro a)`. -/
def inhTel (i : ℕ) : List Tm :=
  [type i, .pi (c (.inh i) (v 0)) prop, .pi (v 1) (v 1 (c (.inhIntro i) (v 2) (v 0)))]

/-- Arguments of the recursor of `eq`:
`A : Type_i`, `a : A`, `C : ∏ y, eq A a y → sort j`, `d : C a (refl A a)`. -/
def eqTel (i j : ℕ) : List Tm :=
  [type i, v 0, .pi (v 1) (.pi (c (.eq i) (v 2) (v 1) (v 0)) (.sort j)),
    v 0 (v 1) (c (.refl i) (v 2) (v 1))]

/-- Arguments of the recursor of `bool`: `P : bool → sort j`, `a : P tt`, `b : P ff`. -/
def boolTel (j : ℕ) : List Tm :=
  [.pi (c .bool) (.sort j), v 0 (c .tt), v 1 (c .ff)]

/-- Arguments of the recursor of `nat`:
`P : nat → sort j`, `z : P zero`, `s : ∏ n, P n → P (succ n)`. -/
def natTel (j : ℕ) : List Tm :=
  [.pi (c .nat) (.sort j), v 0 (c .zero),
    .pi (c .nat) (.pi (v 2 (v 0)) (v 3 (c .succ (v 1))))]

/-- Arguments of the recursor of `sig`:
`A : Type_i`, `B : A → Type_i`, `C : sig A B → sort j`, `f : ∏ a b, C (pair a b)`. -/
def sigTel (i j : ℕ) : List Tm :=
  [type i, .pi (v 0) (type i), .pi (c (.sig i) (v 1) (v 0)) (.sort j),
    .pi (v 2) (.pi (v 2 (v 0)) (v 2 (c (.pair i) (v 4) (v 3) (v 1) (v 0))))]

/-- Arguments of the recursor of `W`: `A : Type_i`, `B : A → Type_i`, `C : W A B → sort j`,
`s : ∏ (a : A) (f : B a → W A B), (∏ y, C (f y)) → C (sup a f)`. -/
def wTel (i j : ℕ) : List Tm :=
  [type i, .pi (v 0) (type i), .pi (c (.W i) (v 1) (v 0)) (.sort j),
    .pi (v 2) (.pi (.pi (v 2 (v 0)) (c (.W i) (v 4) (v 3)))
      (.pi (.pi (v 3 (v 1)) (v 3 (v 1 (v 0)))) (v 3 (c (.sup i) (v 5) (v 4) (v 2) (v 1)))))]

/-- The (closed) type of each constant. -/
def Const.ty : Const → Tm
  | .false => prop
  | .falseRec j => pis [.sort j, c .false] (v 1)
  | .or => pis [prop, prop] prop
  | .inl => pis [prop, prop, v 1] (c .or (v 2) (v 1))
  | .inr => pis [prop, prop, v 0] (c .or (v 2) (v 1))
  | .orRec => pis (orTel ++ [c .or (v 4) (v 3)]) (v 3 (v 0))
  | .inh i => pis [type i] prop
  | .inhIntro i => pis [type i, v 0] (c (.inh i) (v 1))
  | .inhRec i => pis (inhTel i ++ [c (.inh i) (v 2)]) (v 2 (v 0))
  | .eq i => pis [type i, v 0, v 1] prop
  | .refl i => pis [type i, v 0] (c (.eq i) (v 1) (v 0) (v 0))
  | .eqRec i j => pis (eqTel i j ++ [v 3, c (.eq i) (v 4) (v 3) (v 0)]) (v 3 (v 1) (v 0))
  | .bool => type 0
  | .tt => c .bool
  | .ff => c .bool
  | .boolRec j => pis (boolTel j ++ [c .bool]) (v 3 (v 0))
  | .nat => type 0
  | .zero => c .nat
  | .succ => pis [c .nat] (c .nat)
  | .natRec j => pis (natTel j ++ [c .nat]) (v 3 (v 0))
  | .sig i => pis [type i, .pi (v 0) (type i)] (type i)
  | .pair i => pis [type i, .pi (v 0) (type i), v 1, v 1 (v 0)] (c (.sig i) (v 3) (v 2))
  | .sigRec i j => pis (sigTel i j ++ [c (.sig i) (v 3) (v 2)]) (v 2 (v 0))
  | .W i => pis [type i, .pi (v 0) (type i)] (type i)
  | .sup i => pis [type i, .pi (v 0) (type i), v 1, .pi (v 1 (v 0)) (c (.W i) (v 3) (v 2))]
      (c (.W i) (v 3) (v 2))
  | .wRec i j => pis (wTel i j ++ [c (.W i) (v 3) (v 2)]) (v 2 (v 0))

/-- The largest sort that is mentioned by a constant; the constant belongs to the system with `N` universes when this
is at most `N`. -/
def Const.lvl : Const → ℕ
  | .false | .or | .inl | .inr | .orRec => 0
  | .falseRec j => j
  | .inh i | .inhIntro i | .inhRec i | .eq i | .refl i | .sig i | .pair i | .W i | .sup i => i + 1
  | .bool | .tt | .ff | .nat | .zero | .succ => 1
  | .boolRec j | .natRec j => max 1 j
  | .eqRec i j | .sigRec i j | .wRec i j => max (i + 1) j

/-- The computation rules (iota). `Iota k Δ l r`: in the telescope `Δ` the recursor `k`, applied to a constructor as
in `l`, computes to `r`. -/
inductive Iota : Const → List Tm → Tm → Tm → Prop
  | orInl : Iota .orRec (orTel ++ [v 4])
      (c .orRec (v 5) (v 4) (v 3) (v 2) (v 1) (c .inl (v 5) (v 4) (v 0))) (v 2 (v 0))
  | orInr : Iota .orRec (orTel ++ [v 3])
      (c .orRec (v 5) (v 4) (v 3) (v 2) (v 1) (c .inr (v 5) (v 4) (v 0))) (v 1 (v 0))
  | inh (i : ℕ) : Iota (.inhRec i) (inhTel i ++ [v 2])
      (c (.inhRec i) (v 3) (v 2) (v 1) (c (.inhIntro i) (v 3) (v 0))) (v 1 (v 0))
  | eq (i j : ℕ) : Iota (.eqRec i j) (eqTel i j)
      (c (.eqRec i j) (v 3) (v 2) (v 1) (v 0) (v 2) (c (.refl i) (v 3) (v 2))) (v 0)
  | tt (j : ℕ) : Iota (.boolRec j) (boolTel j) (c (.boolRec j) (v 2) (v 1) (v 0) (c .tt)) (v 1)
  | ff (j : ℕ) : Iota (.boolRec j) (boolTel j) (c (.boolRec j) (v 2) (v 1) (v 0) (c .ff)) (v 0)
  | zero (j : ℕ) : Iota (.natRec j) (natTel j) (c (.natRec j) (v 2) (v 1) (v 0) (c .zero)) (v 1)
  | succ (j : ℕ) : Iota (.natRec j) (natTel j ++ [c .nat])
      (c (.natRec j) (v 3) (v 2) (v 1) (c .succ (v 0)))
      (v 1 (v 0) (c (.natRec j) (v 3) (v 2) (v 1) (v 0)))
  | sig (i j : ℕ) : Iota (.sigRec i j) (sigTel i j ++ [v 3, v 3 (v 0)])
      (c (.sigRec i j) (v 5) (v 4) (v 3) (v 2) (c (.pair i) (v 5) (v 4) (v 1) (v 0)))
      (v 2 (v 1) (v 0))
  | w (i j : ℕ) : Iota (.wRec i j) (wTel i j ++ [v 3, .pi (v 3 (v 0)) (c (.W i) (v 5) (v 4))])
      (c (.wRec i j) (v 5) (v 4) (v 3) (v 2) (c (.sup i) (v 5) (v 4) (v 1) (v 0)))
      (v 2 (v 1) (v 0)
        (.lam (v 4 (v 1)) (c (.wRec i j) (v 6) (v 5) (v 4) (v 3) (v 1 (v 0)))))

/-- The judgement `Γ ⊢ t ≡ u : A` of the calculus of inductive constructions with the universes `Type_i`, `i < N`.
The first type of `Γ` is the type of the variable `0`. The typing judgement `Γ ⊢ t : A` is `Der N Γ t t A`. -/
inductive Der (N : ℕ) : List Tm → Tm → Tm → Tm → Prop
  | var {Γ n A} : Γ[n]? = some A → Der N Γ (.var n) (.var n) (A.ren (· + (n + 1)))
  | sort {Γ i} : i < N → Der N Γ (.sort i) (.sort i) (.sort (i + 1))
  | const {Γ} (k : Const) : k.lvl ≤ N → Der N Γ (.const k) (.const k) k.ty
  | pi {Γ A A' B B' i} : i ≤ N → Der N Γ A A' (.sort i) → Der N (A :: Γ) B B' (.sort i) →
      Der N Γ (.pi A B) (.pi A' B') (.sort i)
  | piProp {Γ A A' B B' i} : Der N Γ A A' (.sort i) → Der N (A :: Γ) B B' prop →
      Der N Γ (.pi A B) (.pi A' B') prop
  | lam {Γ A A' t t' B i} : Der N Γ A A' (.sort i) → Der N (A :: Γ) t t' B →
      Der N Γ (.lam A t) (.lam A' t') (.pi A B)
  | app {Γ A B f f' a a'} : Der N Γ f f' (.pi A B) → Der N Γ a a' A →
      Der N Γ (.app f a) (.app f' a') (B.inst a)
  | beta {Γ A B t a i} : Der N Γ A A (.sort i) → Der N (A :: Γ) t t B → Der N Γ a a A →
      Der N Γ (.app (.lam A t) a) (t.inst a) (B.inst a)
  | eta {Γ A B f} : Der N Γ f f (.pi A B) →
      Der N Γ f (.lam A (.app (f.ren (· + 1)) (.var 0))) (.pi A B)
  | iota {Γ k Δ l r T} : Iota k Δ l r → k.lvl ≤ N → Der N Γ (lams Δ l) (lams Δ l) T →
      Der N Γ (lams Δ l) (lams Δ r) T
  | symm {Γ t u A} : Der N Γ t u A → Der N Γ u t A
  | trans {Γ t u w A} : Der N Γ t u A → Der N Γ u w A → Der N Γ t w A
  | conv {Γ t u A B i} : Der N Γ t u A → Der N Γ A B (.sort i) → Der N Γ t u B
  | cumul {Γ t u i} : i < N → Der N Γ t u (.sort i) → Der N Γ t u (.sort (i + 1))

/-- `A` has a closed proof in the calculus with `N` universes. -/
def Provable (N : ℕ) (A : Tm) : Prop := ∃ t : Tm, Der N [] t t A

/-- The non-dependent product `A → B`. -/
def imp (A B : Tm) : Tm := .pi A (B.ren (· + 1))

/-- The axiom of choice of the question, for the universe `Type_l`:
`∏ (I : Type_l) (X : I → Type_l), (∏ i : I, inhabited (X i)) → inhabited (∏ i : I, X i)`. -/
def AC (l : ℕ) : Tm :=
  .pi (type l) (.pi (.pi (v 0) (type l))
    (imp (.pi (v 1) (c (.inh l) (v 1 (v 0)))) (c (.inh l) (.pi (v 1) (v 1 (v 0))))))

/-- Excluded middle: `∏ P : Prop, or P (P → False)`. -/
def LEM : Tm := .pi prop (c .or (v 0) (imp (v 0) (c .false)))

/-- The axiom of choice does not imply excluded middle in the calculus of inductive constructions (without
propositional extensionality): for every number `N` of universes for which there are `N` inaccessible cardinals, and
unconditionally for three universes. -/
theorem main :
    (∀ (N : ℕ) (κ : ℕ → Cardinal.{u}), (∀ i < N, (κ i).IsInaccessible) →
      (∀ i j, i < j → j < N → κ i < κ j) → ∀ l < N, ¬ Provable N (imp (AC l) LEM)) ∧
    (∀ l < 3, ¬ Provable 3 (imp (AC l) LEM)) := by sorry

end OMA.S_mo_486335_c2
