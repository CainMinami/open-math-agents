-- corrects: arxiv-2108.03049
import Mathlib

/-!
The variety of rational Goedel algebras is Q-universal, https://arxiv.org/abs/2108.03049
Credit: @Harry-Jing

What the source asks: J. Gispert, Z. Hanikova, T. Moraschini and M. Stronkowski, Structural completeness in
many-valued logics with rational constants (arXiv 2108.03049), prove that the variety of rational product algebras
is Q-universal and leave open whether the variety RGA of rational Goedel algebras is Q-universal (last sentence of
the abstract, and the paragraph after the corollary on axiomatic extensions in the section on extensions of rational
Goedel logic).

What this edition states: the question itself, with a positive answer. The variety of rational Goedel algebras is
Q-universal in the sense of the paper: for every quasivariety M in a finite language, the lattice of
subquasivarieties of M is a homomorphic image of a sublattice of the lattice of subquasivarieties of RGA.

Whose result: the question is from the paper. The positive answer is not in the paper, and we found no answer to the
question in the literature. The argument was worked out for this submission by an AI model (claude-opus-5-6); it is
checked by the Lean kernel in the accompanying proof, and has not been refereed.

What the earlier statement got wrong: it stated the stacked bases theorem for subgroups of free abelian groups, a
textbook fact which the paper only cites, and did not mention Goedel algebras or Q-universality.

What is not covered: nothing of the question; no further description of the lattice is claimed.

Conventions. A language is a set of operation symbols with finite arities. Algebras are nonempty and have their
universe in Type; quasiequations use variables indexed by the natural numbers and finitely many premises (possibly
none, so equations are included). A quasivariety is a class of algebras axiomatized by a set of quasiequations, and
quasivarieties are ordered by inclusion. As in the paper, the language of the Q-universal quasivariety may be
infinite, while M ranges over quasivarieties in a finite language. Lattices are taken with the two operations
meet and join. Rational Goedel algebras are defined as in the paper: BL-algebras (bounded lattice, commutative monoid,
residuation, prelinearity, divisibility) which are Goedel algebras, that is, whose product is idempotent, with a
constant for each rational number of the unit interval, subject to the bookkeeping axioms. Residuation is written as
two quasiequations, where s is below t means that the meet of s and t is s.
-/

namespace OMA.S_arxiv_2108_03049_c2

/-- An algebraic language: a type of operation symbols, each with a finite arity. -/
structure Signature where
  /-- the operation symbols -/
  Op : Type
  /-- the arity of each symbol -/
  arity : Op → ℕ

/-- Terms over a language, with variables indexed by the natural numbers. -/
inductive Term (σ : Signature) : Type
  | var : ℕ → Term σ
  | app : (f : σ.Op) → (Fin (σ.arity f) → Term σ) → Term σ

/-- An algebra of the given language: a nonempty set with an operation for each symbol. -/
structure Alg (σ : Signature) where
  /-- the universe -/
  carrier : Type
  /-- the universe is nonempty -/
  nonempty : Nonempty carrier
  /-- the basic operations -/
  op : (f : σ.Op) → (Fin (σ.arity f) → carrier) → carrier

/-- The value of a term in an algebra under an assignment of the variables. -/
def Term.eval {σ : Signature} (A : Alg σ) (h : ℕ → A.carrier) : Term σ → A.carrier
  | .var n => h n
  | .app f ts => A.op f (fun i => (ts i).eval A h)

/-- A quasiequation: finitely many equations (the premises) imply an equation (the conclusion). -/
structure QuasiEq (σ : Signature) where
  /-- the premises -/
  prem : List (Term σ × Term σ)
  /-- the conclusion -/
  concl : Term σ × Term σ

/-- The algebra `A` satisfies the quasiequation `q`, for all assignments of the variables. -/
def Alg.Sat {σ : Signature} (A : Alg σ) (q : QuasiEq σ) : Prop :=
  ∀ h : ℕ → A.carrier, (∀ e ∈ q.prem, e.1.eval A h = e.2.eval A h) →
    q.concl.1.eval A h = q.concl.2.eval A h

/-- A quasivariety: a class of algebras axiomatized by a set of quasiequations. -/
structure Quasivar (σ : Signature) where
  /-- the members of the class -/
  carrier : Set (Alg σ)
  /-- the class is axiomatized by quasiequations -/
  axiomatized : ∃ Ax : Set (QuasiEq σ), carrier = {A | ∀ q ∈ Ax, A.Sat q}

/-- The quasivarieties of a language, ordered by inclusion, form a lattice: the meet is the intersection, and the
join is the class of all algebras that satisfy every quasiequation valid in both classes. -/
instance {σ : Signature} : Lattice (Quasivar σ) where
  le C D := C.carrier ⊆ D.carrier
  le_refl C := subset_rfl
  le_trans C D E h₁ h₂ := h₁.trans h₂
  le_antisymm C D h₁ h₂ := by
    obtain ⟨c, hc⟩ := C
    obtain ⟨d, hd⟩ := D
    obtain rfl : c = d := Set.Subset.antisymm h₁ h₂
    rfl
  inf C D := ⟨C.carrier ∩ D.carrier, by
    obtain ⟨S, hS⟩ := C.axiomatized
    obtain ⟨T, hT⟩ := D.axiomatized
    refine ⟨S ∪ T, ?_⟩
    ext A
    simp only [hS, hT, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
    exact ⟨fun h q hq => hq.elim (h.1 q) (h.2 q), fun h => ⟨fun q hq => h q (.inl hq), fun q hq => h q (.inr hq)⟩⟩⟩
  inf_le_left C D := Set.inter_subset_left
  inf_le_right C D := Set.inter_subset_right
  le_inf C D E h₁ h₂ := Set.subset_inter h₁ h₂
  sup C D := ⟨{A | ∀ q ∈ {q : QuasiEq σ | ∀ B ∈ C.carrier ∪ D.carrier, B.Sat q}, A.Sat q}, ⟨_, rfl⟩⟩
  le_sup_left C D := fun A hA q hq => hq A (.inl hA)
  le_sup_right C D := fun A hA q hq => hq A (.inr hA)
  sup_le C D E h₁ h₂ := by
    intro A hA
    obtain ⟨S, hS⟩ := E.axiomatized
    have h : A ∈ {A | ∀ q ∈ S, A.Sat q} := fun q hq => hA q fun B hB => by
      have hB' : B ∈ E.carrier := hB.elim (fun h => h₁ h) (fun h => h₂ h)
      rw [hS] at hB'
      exact hB' q hq
    rw [← hS] at h
    exact h

/-- The lattice of subquasivarieties of the quasivariety `K`. -/
abbrev SubQuasivar {σ : Signature} (K : Quasivar σ) : Type 1 := Set.Iic K

/-- `K` is Q-universal: for every quasivariety `M` in a finite language, the lattice of subquasivarieties of `M` is a
homomorphic image of a sublattice of the lattice of subquasivarieties of `K`. -/
def IsQUniversal {σ : Signature} (K : Quasivar σ) : Prop :=
  ∀ (τ : Signature) [Finite τ.Op] (M : Quasivar τ),
    ∃ (S : Sublattice (SubQuasivar K)) (f : LatticeHom S (SubQuasivar M)), Function.Surjective f

/-- The operation symbols of rational Goedel algebras: those of BL-algebras, and a constant for each rational number of
the unit interval. -/
inductive RGOp : Type
  | meet | join | mul | imp | zero | one
  | const (q : Set.Icc (0 : ℚ) 1)

/-- The language of rational Goedel algebras. -/
abbrev rgSig : Signature where
  Op := RGOp
  arity
    | .meet | .join | .mul | .imp => 2
    | .zero | .one | .const _ => 0

/-- The term `s` meet `t`. -/
def tmeet (s t : Term rgSig) : Term rgSig := .app RGOp.meet (![s, t] : Fin 2 → Term rgSig)
/-- The term `s` join `t`. -/
def tjoin (s t : Term rgSig) : Term rgSig := .app RGOp.join (![s, t] : Fin 2 → Term rgSig)
/-- The term `s` times `t`. -/
def tmul (s t : Term rgSig) : Term rgSig := .app RGOp.mul (![s, t] : Fin 2 → Term rgSig)
/-- The term `s` implies `t`. -/
def timp (s t : Term rgSig) : Term rgSig := .app RGOp.imp (![s, t] : Fin 2 → Term rgSig)
/-- The term zero. -/
def tzero : Term rgSig := .app RGOp.zero (![] : Fin 0 → Term rgSig)
/-- The term one. -/
def tone : Term rgSig := .app RGOp.one (![] : Fin 0 → Term rgSig)
/-- The constant of the rational number `q`. -/
def tconst (q : Set.Icc (0 : ℚ) 1) : Term rgSig := .app (RGOp.const q) (![] : Fin 0 → Term rgSig)

/-- The equation expressing that `s` is below `t`. -/
def tle (s t : Term rgSig) : Term rgSig × Term rgSig := (tmeet s t, s)

/-- The Goedel implication on the rational unit interval: 1 if `p` is at most `q`, and `q` otherwise. -/
def ratImp (p q : Set.Icc (0 : ℚ) 1) : Set.Icc (0 : ℚ) 1 := if p ≤ q then 1 else q

/-- The axioms of rational Goedel algebras, with the variables 0, 1, 2. -/
inductive RGAxiom : QuasiEq rgSig → Prop
  | meet_comm : RGAxiom ⟨[], (tmeet (.var 0) (.var 1), tmeet (.var 1) (.var 0))⟩
  | join_comm : RGAxiom ⟨[], (tjoin (.var 0) (.var 1), tjoin (.var 1) (.var 0))⟩
  | meet_assoc : RGAxiom ⟨[], (tmeet (tmeet (.var 0) (.var 1)) (.var 2), tmeet (.var 0) (tmeet (.var 1) (.var 2)))⟩
  | join_assoc : RGAxiom ⟨[], (tjoin (tjoin (.var 0) (.var 1)) (.var 2), tjoin (.var 0) (tjoin (.var 1) (.var 2)))⟩
  | meet_join : RGAxiom ⟨[], (tmeet (.var 0) (tjoin (.var 0) (.var 1)), .var 0)⟩
  | join_meet : RGAxiom ⟨[], (tjoin (.var 0) (tmeet (.var 0) (.var 1)), .var 0)⟩
  | zero_le : RGAxiom ⟨[], tle tzero (.var 0)⟩
  | le_one : RGAxiom ⟨[], tle (.var 0) tone⟩
  | mul_comm : RGAxiom ⟨[], (tmul (.var 0) (.var 1), tmul (.var 1) (.var 0))⟩
  | mul_assoc : RGAxiom ⟨[], (tmul (tmul (.var 0) (.var 1)) (.var 2), tmul (.var 0) (tmul (.var 1) (.var 2)))⟩
  | mul_one : RGAxiom ⟨[], (tmul (.var 0) tone, .var 0)⟩
  | residuation : RGAxiom ⟨[tle (tmul (.var 0) (.var 1)) (.var 2)], tle (.var 0) (timp (.var 1) (.var 2))⟩
  | residuation' : RGAxiom ⟨[tle (.var 0) (timp (.var 1) (.var 2))], tle (tmul (.var 0) (.var 1)) (.var 2)⟩
  | prelinear : RGAxiom ⟨[], (tjoin (timp (.var 0) (.var 1)) (timp (.var 1) (.var 0)), tone)⟩
  | divisible : RGAxiom ⟨[], (tmeet (.var 0) (.var 1), tmul (.var 0) (timp (.var 0) (.var 1)))⟩
  | idempotent : RGAxiom ⟨[], (tmul (.var 0) (.var 0), .var 0)⟩
  | const_mul (p q : Set.Icc (0 : ℚ) 1) : RGAxiom ⟨[], (tmul (tconst p) (tconst q), tconst (min p q))⟩
  | const_imp (p q : Set.Icc (0 : ℚ) 1) : RGAxiom ⟨[], (timp (tconst p) (tconst q), tconst (ratImp p q))⟩
  | const_zero : RGAxiom ⟨[], (tconst 0, tzero)⟩
  | const_one : RGAxiom ⟨[], (tconst 1, tone)⟩

/-- The variety of rational Goedel algebras. -/
def RGA : Quasivar rgSig := ⟨{A | ∀ q ∈ {q | RGAxiom q}, A.Sat q}, ⟨_, rfl⟩⟩

theorem main : IsQUniversal RGA := by sorry

end OMA.S_arxiv_2108_03049_c2
