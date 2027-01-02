-- corrects: arxiv-2404.05899
import Mathlib

/-!
Theories of Frege structure equivalent to Feferman's system T_0, https://arxiv.org/abs/2404.05899
Credit: @Harry-Jing

What the source asks. Kahle (Truth in applicative theories, 2001) asked for the proof-theoretic strength of
Cantini's supervaluation-style theory of Frege structure VF when it is extended by universes, and conjectured that it
is at least that of iterated inductive definitions. D. Hayashi answers this in Section 7 of the paper: the resulting
theory VFU is proof-theoretically equivalent to Feferman's system T_0 of explicit mathematics.

What is stated here. A PARTIAL answer: the lower-bound half of that equivalence, which is Hayashi's theorem of
Section 7.2 (Lower bound of VFU). Feferman's T_0, with inductive generation, is relatively interpretable in VFU:
there are closed terms of the truth language for the generators of T_0 such that, when `x is a set` is read as
`x is a class` (C(x)) and `x in y` is read as `T(yx)`, the translation A' of every theorem A of T_0 is a theorem of
VFU; in particular every theorem of T_0 in the common applicative language is a theorem of VFU.
NOT covered: the upper bound (the interpretation of VFU in the set theory KPi), hence the full equivalence, and the
companion theories KFUPI, PTUPI, KFLU, PTLU of the paper.

What was wrong before. The earlier statement was only Fact 2.2 of the paper (lambda abstraction and the fixed point
combinator), textbook combinatory logic that says nothing about the strength of a theory of truth.

Conventions.
* `A is a theorem of the theory` is rendered as `A is true in every model of the theory under every assignment`, which
  is the same by Goedel's completeness theorem (all languages are countable, so models whose carrier is in `Type`
  suffice). Axiom schemes with parameters are stated as the truth of their universal closures. Likewise `logical
  theorem` in (U-Log) is `true in every structure`.
* Formulas and terms are genuine syntax with named variables `0, 1, 2, ...`; the coded formula `A.dot` (the paper's
  dotted A) is a term of the language, with quantifiers coded through the usual combinatory lambda abstraction.
  As in the paper, (x, y) is `p x y` and the binary code constants and generators are applied to pairs.
* The paper defines the dotted formula only for formulas without the predicate U (there is no dotted U), so in
  the truth schemes (U-Out), (U-Imp), (U-Univ), (U-Log) the formula ranges over the U-free formulas.
* Both theories have the induction scheme of TON for all formulas of their own language (the paper says so explicitly
  for KF, and it is the usual form of T_0).
* The axioms listed in the paper's definition of VFU all have the form `if u is a universe ...` or `if f is a class
  ...`, so read literally they also hold when nothing is true and there are no universes; the paper's lemma that VF is
  a subtheory of VFU, and the theorem itself, exclude this. The only axiom added here is therefore `U_ex`: there is a
  universe (by (Lim) and (U-Class), the same as: there is a class). It is derivable as soon as the axioms of VF are
  added to the list: (T-Elem) gives T(0 = 0), so a constant function is a class, and (Lim) yields a universe.
-/

namespace OMA.S_arxiv_2404_05899_c2

/-- The individual constants of the language L of the total applicative theory TON: combinators, pairing and
projections, zero, successor, predecessor, definition by numerical cases. -/
inductive LConst | k | s | p | p0 | p1 | zero | sN | pN | dN

/-- The generators of explicit mathematics: intersection, join, natural numbers, identity, complement, domain,
inverse image, inductive generation. -/
inductive EMConst | int | j | nat | id | co | dom | inv | i

/-- The additional constants of the language of Frege structures: the dotted symbols for equality, negation,
conjunction, implication, universal quantification, N and T, and the universe generator `l`. -/
inductive FSConst | eq | neg | and | imp | all | N | T | l

/-- The unary predicate of explicit mathematics: `R x` says that `x` represents a set. -/
inductive EMPred1 | R

/-- The binary predicate of explicit mathematics: membership. -/
inductive EMPred2 | mem

/-- The unary predicates of the language of Frege structures: truth and being a universe. -/
inductive FSPred | T | U

/-- Truth alone: the unary predicate of the formulas that have a code. -/
inductive TPred | T

/-- Terms over the constants of L and extra constants `K`, with variables indexed by natural numbers. -/
inductive Tm (K : Type) where
  | var (x : ℕ)
  | base (c : LConst)
  | const (c : K)
  | app (s t : Tm K)

/-- First-order formulas over the language L (equality, N) extended by constants `K`, unary predicates `P` and
binary predicates `Q`. Negation, conjunction, implication and the universal quantifier are primitive. -/
inductive Fm (K P Q : Type) where
  | eq (s t : Tm K)
  | nat (t : Tm K)
  | rel₁ (r : P) (t : Tm K)
  | rel₂ (r : Q) (s t : Tm K)
  | neg (A : Fm K P Q)
  | and (A B : Fm K P Q)
  | imp (A B : Fm K P Q)
  | all (x : ℕ) (A : Fm K P Q)

/-- Disjunction, defined in the standard manner. -/
def Fm.or {K P Q : Type} (A B : Fm K P Q) : Fm K P Q := .neg (.and (.neg A) (.neg B))

/-- Formulas of the applicative language L. -/
abbrev FmL := Fm Empty Empty Empty

/-- Formulas of the language of explicit mathematics. -/
abbrev FmEM := Fm EMConst EMPred1 EMPred2

/-- Formulas of the language of Frege structures. -/
abbrev FmFS := Fm FSConst FSPred Empty

/-- The formulas of the language of Frege structures in which the predicate U does not occur. -/
abbrev FmT := Fm FSConst TPred Empty

/-- A structure for the language L extended by `K`, `P`, `Q`, with carrier `M`. -/
structure Str (K P Q M : Type) where
  /-- application -/
  app : M → M → M
  /-- the constants of L -/
  base : LConst → M
  /-- the extra constants -/
  con : K → M
  /-- the predicate N -/
  N : M → Prop
  /-- the extra unary predicates -/
  rel₁ : P → M → Prop
  /-- the extra binary predicates -/
  rel₂ : Q → M → M → Prop

/-- The pair (a, b), that is `p a b`. -/
def Str.pair {K P Q M : Type} (S : Str K P Q M) (a b : M) : M := S.app (S.app (S.base .p) a) b

/-- The value of a term under an assignment. -/
def Tm.eval {K P Q M : Type} (S : Str K P Q M) (e : ℕ → M) : Tm K → M
  | .var x => e x
  | .base c => S.base c
  | .const c => S.con c
  | .app s t => S.app (s.eval S e) (t.eval S e)

/-- Truth of a formula in a structure under an assignment (Tarski). -/
def Fm.Sat {K P Q M : Type} (S : Str K P Q M) : (ℕ → M) → Fm K P Q → Prop
  | e, .eq s t => s.eval S e = t.eval S e
  | e, .nat t => S.N (t.eval S e)
  | e, .rel₁ r t => S.rel₁ r (t.eval S e)
  | e, .rel₂ r s t => S.rel₂ r (s.eval S e) (t.eval S e)
  | e, .neg A => ¬ A.Sat S e
  | e, .and A B => A.Sat S e ∧ B.Sat S e
  | e, .imp A B => A.Sat S e → B.Sat S e
  | e, .all x A => ∀ a : M, A.Sat S (Function.update e x a)

/-- Logical theorems: formulas true in every structure under every assignment. -/
def Fm.Valid {K P Q : Type} (A : Fm K P Q) : Prop :=
  ∀ (M : Type) (S : Str K P Q M) (e : ℕ → M), A.Sat S e

/-- `S` is a model of the total applicative theory TON, with the induction scheme for all formulas of the
language of `S`. -/
structure IsTON {K P Q M : Type} (S : Str K P Q M) : Prop where
  k_ax : ∀ a b, S.app (S.app (S.base .k) a) b = a
  s_ax : ∀ a b c, S.app (S.app (S.app (S.base .s) a) b) c = S.app (S.app a c) (S.app b c)
  p0_ax : ∀ a b, S.app (S.base .p0) (S.pair a b) = a
  p1_ax : ∀ a b, S.app (S.base .p1) (S.pair a b) = b
  zero_N : S.N (S.base .zero)
  succ_N : ∀ x, S.N x → S.N (S.app (S.base .sN) x)
  succ_ne : ∀ x, S.N x → S.app (S.base .sN) x ≠ S.base .zero
  pred_succ : ∀ x, S.N x → S.app (S.base .pN) (S.app (S.base .sN) x) = x
  pred_N : ∀ x, S.N x → x ≠ S.base .zero → S.N (S.app (S.base .pN) x)
  succ_pred : ∀ x, S.N x → x ≠ S.base .zero → S.app (S.base .sN) (S.app (S.base .pN) x) = x
  dN_eq : ∀ u v a b, S.N a → S.N b → a = b →
    S.app (S.app (S.app (S.app (S.base .dN) u) v) a) b = u
  dN_ne : ∀ u v a b, S.N a → S.N b → a ≠ b →
    S.app (S.app (S.app (S.app (S.base .dN) u) v) a) b = v
  ind : ∀ (A : Fm K P Q) (x : ℕ) (e : ℕ → M),
    A.Sat S (Function.update e x (S.base .zero)) →
    (∀ a, S.N a → A.Sat S (Function.update e x a) →
      A.Sat S (Function.update e x (S.app (S.base .sN) a))) →
    ∀ a, S.N a → A.Sat S (Function.update e x a)

/-- `a` represents a set. -/
def Str.R {M : Type} (S : Str EMConst EMPred1 EMPred2 M) (a : M) : Prop := S.rel₁ .R a

/-- `a` is an element of `b`. -/
def Str.Mem {M : Type} (S : Str EMConst EMPred1 EMPred2 M) (a b : M) : Prop := S.rel₂ .mem a b

/-- `S` is a model of Feferman's system T_0: explicit mathematics EM together with both parts of the axiom of
inductive generation, (IG.1) and the scheme (IG.2) for all formulas of the language. -/
structure IsT0 {M : Type} (S : Str EMConst EMPred1 EMPred2 M) : Prop extends IsTON S where
  nat_ax : S.R (S.con .nat) ∧ ∀ x, S.Mem x (S.con .nat) ↔ S.N x
  id_ax : S.R (S.con .id) ∧ ∀ x, S.Mem x (S.con .id) ↔ ∃ y, x = S.pair y y
  co_ax : ∀ x, S.R x → S.R (S.app (S.con .co) x) ∧ ∀ y, S.Mem y (S.app (S.con .co) x) ↔ ¬ S.Mem y x
  int_ax : ∀ x y, S.R x → S.R y → S.R (S.app (S.con .int) (S.pair x y)) ∧
    ∀ z, S.Mem z (S.app (S.con .int) (S.pair x y)) ↔ S.Mem z x ∧ S.Mem z y
  dom_ax : ∀ a, S.R a → S.R (S.app (S.con .dom) a) ∧
    ∀ x, S.Mem x (S.app (S.con .dom) a) ↔ ∃ y, S.Mem (S.pair x y) a
  inv_ax : ∀ a f, S.R a → S.R (S.app (S.con .inv) (S.pair a f)) ∧
    ∀ x, S.Mem x (S.app (S.con .inv) (S.pair a f)) ↔ S.Mem (S.app f x) a
  join_ax : ∀ x f, S.R x → (∀ y, S.Mem y x → S.R (S.app f y)) →
    S.R (S.app (S.con .j) (S.pair x f)) ∧
    ∀ u, S.Mem u (S.app (S.con .j) (S.pair x f)) ↔
      ∃ v w, u = S.pair v w ∧ S.Mem v x ∧ S.Mem w (S.app f v)
  ig1 : ∀ a b, S.R a → S.R b → S.R (S.app (S.con .i) (S.pair a b)) ∧
    ∀ x, S.Mem x a →
      (∀ y, S.Mem y a → S.Mem (S.pair y x) b → S.Mem y (S.app (S.con .i) (S.pair a b))) →
      S.Mem x (S.app (S.con .i) (S.pair a b))
  ig2 : ∀ a b, S.R a → S.R b → ∀ (A : FmEM) (v : ℕ) (e : ℕ → M),
    (∀ x, S.Mem x a →
      (∀ y, S.Mem y a → S.Mem (S.pair y x) b → A.Sat S (Function.update e v y)) →
      A.Sat S (Function.update e v x)) →
    ∀ x, S.Mem x (S.app (S.con .i) (S.pair a b)) → A.Sat S (Function.update e v x)

/-- Lambda abstraction of the variable `x` from a term, by the combinators k and s. -/
def Tm.lam {K : Type} (x : ℕ) : Tm K → Tm K
  | .var y => if y = x then .app (.app (.base .s) (.base .k)) (.base .k) else .app (.base .k) (.var y)
  | .base c => .app (.base .k) (.base c)
  | .const c => .app (.base .k) (.const c)
  | .app s t => .app (.app (.base .s) (s.lam x)) (t.lam x)

/-- The term `(s, t)`. -/
def Tm.pair {K : Type} (s t : Tm K) : Tm K := .app (.app (.base .p) s) t

/-- The coded formula (the paper's dotted A): a term of the language of Frege structures with the same free
variables as `A`. -/
def Fm.dot : FmT → Tm FSConst
  | .eq s t => .app (.const .eq) (.pair s t)
  | .nat t => .app (.const .N) t
  | .rel₁ .T t => .app (.const .T) t
  | .rel₂ r _ _ => r.elim
  | .neg A => .app (.const .neg) A.dot
  | .and A B => .app (.const .and) (.pair A.dot B.dot)
  | .imp A B => .app (.const .imp) (.pair A.dot B.dot)
  | .all x A => .app (.const .all) (A.dot.lam x)

/-- The terms of L are terms of every extension of L. -/
def Tm.lift {K : Type} : Tm Empty → Tm K
  | .var x => .var x
  | .base c => .base c
  | .const c => c.elim
  | .app s t => .app s.lift t.lift

/-- The formulas of L are formulas of every extension of L. -/
def Fm.lift {K P Q : Type} : FmL → Fm K P Q
  | .eq s t => .eq s.lift t.lift
  | .nat t => .nat t.lift
  | .rel₁ r _ => r.elim
  | .rel₂ r _ _ => r.elim
  | .neg A => .neg A.lift
  | .and A B => .and A.lift B.lift
  | .imp A B => .imp A.lift B.lift
  | .all x A => .all x A.lift

/-- Literals: atomic formulas and their negations. -/
def Fm.IsLiteral {K P Q : Type} : Fm K P Q → Prop
  | .eq _ _ => True
  | .nat _ => True
  | .rel₁ _ _ => True
  | .rel₂ _ _ _ => True
  | .neg (.eq _ _) => True
  | .neg (.nat _) => True
  | .neg (.rel₁ _ _) => True
  | .neg (.rel₂ _ _ _) => True
  | _ => False

/-- The structure for the U-free language obtained by forgetting the predicate U. -/
def Str.dropU {M : Type} (S : Str FSConst FSPred Empty M) : Str FSConst TPred Empty M where
  app := S.app
  base := S.base
  con := S.con
  N := S.N
  rel₁ := fun _ => S.rel₁ .T
  rel₂ := S.rel₂

/-- `a` is true. -/
def Str.T {M : Type} (S : Str FSConst FSPred Empty M) (a : M) : Prop := S.rel₁ .T a

/-- `a` is a universe. -/
def Str.U {M : Type} (S : Str FSConst FSPred Empty M) (a : M) : Prop := S.rel₁ .U a

/-- The dotted negation of `a`. -/
def Str.ng {M : Type} (S : Str FSConst FSPred Empty M) (a : M) : M := S.app (S.con .neg) a

/-- `f` is a class: every `f x` is a proposition, that is, it or its dotted negation is true. -/
def Str.C {M : Type} (S : Str FSConst FSPred Empty M) (f : M) : Prop :=
  ∀ x, S.T (S.app f x) ∨ S.T (S.ng (S.app f x))

/-- The value under the assignment `e` of the coded formula of `A`. -/
def Str.code {M : Type} (S : Str FSConst FSPred Empty M) (e : ℕ → M) (A : FmT) : M := A.dot.eval S e

/-- `S` is a model of VFU, Cantini's supervaluation-style theory of truth over TON, relativised to universes, with
the limit axiom (Lim). In the comments u ranges over universes. -/
structure IsVFU {M : Type} (S : Str FSConst FSPred Empty M) : Prop extends IsTON S where
  /-- There is a universe (see the conventions in the header). -/
  U_ex : ∃ u, S.U u
  /-- (U-Out): if T(u A) then A. -/
  U_out : ∀ u, S.U u → ∀ (A : FmT) (e : ℕ → M), S.T (S.app u (S.code e A)) → A.Sat S.dropU e
  /-- (U-Elem): if P then T(u P), for every literal P of L. -/
  U_elem : ∀ u, S.U u → ∀ A : FmL, A.IsLiteral → ∀ e : ℕ → M,
    (A.lift : FmT).Sat S.dropU e → S.T (S.app u (S.code e A.lift))
  /-- (U-Imp): truth in u is closed under modus ponens. -/
  U_imp : ∀ u, S.U u → ∀ (A B : FmT) (e : ℕ → M), S.T (S.app u (S.code e (.imp A B))) →
    S.T (S.app u (S.code e A)) → S.T (S.app u (S.code e B))
  /-- (U-Univ): truth in u is closed under the omega rule over the whole domain. -/
  U_univ : ∀ u, S.U u → ∀ (A : FmT) (x : ℕ) (e : ℕ → M),
    (∀ a, S.T (S.app u (S.code (Function.update e x a) A))) → S.T (S.app u (S.code e (.all x A)))
  /-- (U-Log): logical theorems are true in u. -/
  U_log : ∀ u, S.U u → ∀ A : FmT, A.Valid → ∀ e : ℕ → M, S.T (S.app u (S.code e A))
  /-- (U-Cons): u is consistent. -/
  U_cons : ∀ u, S.U u → ∀ x, ¬ (S.T (S.app u x) ∧ S.T (S.app u (S.ng x)))
  /-- (U-Self): truth and falsity of T(x) in u are truth and falsity of x in u. -/
  U_self : ∀ u, S.U u → ∀ x, (S.T (S.app u x) ↔ S.T (S.app u (S.app (S.con .T) x))) ∧
    (S.T (S.app u (S.ng x)) ↔ S.T (S.app u (S.ng (S.app (S.con .T) x))))
  /-- (U-Class): universes are classes. -/
  U_class : ∀ u, S.U u → S.C u
  /-- (U-True): what is true in u is true. -/
  U_true : ∀ u, S.U u → ∀ x, S.T (S.app u x) → S.T x
  /-- (Lim): for every class f, `l f` is a universe that reflects on f. -/
  lim : ∀ f, S.C f → S.U (S.app (S.con .l) f) ∧
    (∀ x, S.T (S.app f x) → S.T (S.app (S.app (S.con .l) f) (S.app f x))) ∧
    (∀ x, S.T (S.ng (S.app f x)) → S.T (S.app (S.app (S.con .l) f) (S.ng (S.app f x))))

/-- `A` is a theorem of T_0 (true in all models). -/
def T0Proves (A : FmEM) : Prop :=
  ∀ (M : Type) (S : Str EMConst EMPred1 EMPred2 M), IsT0 S → ∀ e : ℕ → M, A.Sat S e

/-- The U-free formula `A` is a theorem of VFU (true in all models). -/
def VFUProves (A : FmT) : Prop :=
  ∀ (M : Type) (S : Str FSConst FSPred Empty M), IsVFU S → ∀ e : ℕ → M, A.Sat S.dropU e

/-- All variables of the term are smaller than this number; it is zero exactly for closed terms. -/
def Tm.bound {K : Type} : Tm K → ℕ
  | .var x => x + 1
  | .base _ => 0
  | .const _ => 0
  | .app s t => max s.bound t.bound

/-- The translation of terms of explicit mathematics that replaces each generator `g` by the term `τ g`. -/
def Tm.trans (τ : EMConst → Tm FSConst) : Tm EMConst → Tm FSConst
  | .var x => .var x
  | .base c => .base c
  | .const g => τ g
  | .app s t => .app (s.trans τ) (t.trans τ)

/-- The formula `C(t)`, that is: for all x, T(tx) or T(dotted negation of tx), with a variable x not in t. -/
def classFm (t : Tm FSConst) : FmT :=
  .all t.bound (.or (.rel₁ .T (.app t (.var t.bound)))
    (.rel₁ .T (.app (.const .neg) (.app t (.var t.bound)))))

/-- The translation A' of formulas of explicit mathematics: `R(t)` becomes `C(t)`, `s in t` becomes `T(ts)`, the
generators are replaced by the terms `τ`, and everything else is unchanged. -/
def Fm.trans (τ : EMConst → Tm FSConst) : FmEM → FmT
  | .eq s t => .eq (s.trans τ) (t.trans τ)
  | .nat t => .nat (t.trans τ)
  | .rel₁ .R t => classFm (t.trans τ)
  | .rel₂ .mem s t => .rel₁ .T (.app (t.trans τ) (s.trans τ))
  | .neg A => .neg (A.trans τ)
  | .and A B => .and (A.trans τ) (B.trans τ)
  | .imp A B => .imp (A.trans τ) (B.trans τ)
  | .all x A => .all x (A.trans τ)

/-- The lower bound for the strength of VFU (Hayashi): T_0 is relatively interpretable in VFU, by a translation that
reads sets as classes and membership as truth, and that leaves the applicative language L unchanged; so every
L-theorem of T_0 is a theorem of VFU. -/
theorem main :
    (∃ τ : EMConst → Tm FSConst, (∀ g, (τ g).bound = 0) ∧
      ∀ A : FmEM, T0Proves A → VFUProves (A.trans τ)) ∧
    (∀ A : FmL, T0Proves A.lift → VFUProves A.lift) := by sorry

end OMA.S_arxiv_2404_05899_c2
