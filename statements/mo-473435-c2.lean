-- corrects: mo-473435
import Mathlib

/-!
Which sentences are "strategically preserved"?, https://mathoverflow.net/questions/473435
Credit: @pankajarm

The game is modelled for a first-order language `L` with structures in `Type`: player 1 makes the moves `A 0, A 2, ...`,
player 2 the moves `A 1, A 3, ...`, each structure is embedded in the next, all satisfy `φ`, and the union is Mathlib's
direct limit. A strategy of player 2 sees all earlier structures (as subsets of the current one). Proved:
(1) the example of the question, `∃x∀y∃z (xRz ∧ zRy)`, is strategically preserved but not preserved under chains;
(2) the conjunction of two strategically preserved sentences need not be strategically preserved (bof's comment asks this):
`(∃x xRx) ∨ (∃x∀y ¬xRy)` and `∀x ¬xRx` are, their conjunction is not;
(3) a sufficient condition in the spirit of David Gao's comments: `φ` is strategically preserved if some chain-preserved
`ψ` implies `φ` and every model of `φ` embeds in a model of `ψ`.
This is a partial answer: it does not characterise the strategically preserved sentences, and the question about a
bound on quantifier alternations is not covered.
-/

namespace OMA.S_mo_473435_c2

open FirstOrder FirstOrder.Language

/-- A chain of structures, each embedded in the next. -/
structure Chain (L : FirstOrder.Language.{0, 0}) where
  A : ℕ → Type
  str : ∀ n, L.Structure (A n)
  f : ∀ n, A n ↪[L] A (n + 1)

instance {L : FirstOrder.Language.{0, 0}} (C : Chain L) (n : ℕ) : L.Structure (C.A n) := C.str n

/-- The embedding of an earlier structure of the chain in a later one. -/
abbrev Chain.map {L : FirstOrder.Language.{0, 0}} (C : Chain L) (m n : ℕ) (h : m ≤ n) : C.A m ↪[L] C.A n :=
  DirectedSystem.natLERec C.f m n h

/-- The union of a chain. -/
abbrev Chain.Union {L : FirstOrder.Language.{0, 0}} (C : Chain L) : Type := L.DirectLimit C.A C.map

/-- `C.past n k` is the `k`-th structure, seen as a subset of the `n`-th one (empty if `k > n`). -/
def Chain.past {L : FirstOrder.Language.{0, 0}} (C : Chain L) (n k : ℕ) : Set (C.A n) :=
  {x | ∃ (h : k ≤ n) (y : C.A k), C.map k n h y = x}

/-- A move: a structure together with an embedding of the current structure `M` in it. -/
structure Ext (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M] where
  N : Type
  str : L.Structure N
  emb : M ↪[L] N

instance {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M] (E : Ext L M) : L.Structure E.N := E.str

/-- A strategy of player 2: a move for each stage `n`, current structure `M` and sequence of earlier structures. -/
def Strategy (L : FirstOrder.Language.{0, 0}) : Type 1 :=
  ∀ (_ : ℕ) (M : Type) [L.Structure M] (_ : ℕ → Set M), Ext L M

/-- In the play `C` all moves of player 2 (the structures with odd index) are those of `σ`, up to isomorphism. -/
def Follows {L : FirstOrder.Language.{0, 0}} (C : Chain L) (σ : Strategy L) : Prop :=
  ∀ n, Even n → ∃ e : (σ n (C.A n) (C.past n)).N ≃[L] C.A (n + 1),
    ∀ x, e ((σ n (C.A n) (C.past n)).emb x) = C.f n x

/-- Player 2 has a strategy which always makes legal moves and wins every play that follows it. -/
def StrategicallyPreserved {L : FirstOrder.Language.{0, 0}} (φ : L.Sentence) : Prop :=
  ∃ σ : Strategy L,
    (∀ (n : ℕ) (M : Type) [L.Structure M] (past : ℕ → Set M), M ⊨ φ → (σ n M past).N ⊨ φ) ∧
    ∀ C : Chain L, (∀ n, C.A n ⊨ φ) → Follows C σ → C.Union ⊨ φ

/-- Preservation under arbitrary chains of models. -/
def ChainPreserved {L : FirstOrder.Language.{0, 0}} (φ : L.Sentence) : Prop :=
  ∀ C : Chain L, (∀ n, C.A n ⊨ φ) → C.Union ⊨ φ

/-- `xᵢ R xⱼ`, in the language with one binary relation symbol (arbitrary relations, not only graphs). -/
def R {n : ℕ} (i j : Fin n) : Language.graph.BoundedFormula Empty n := adj.boundedFormula₂ (&i) (&j)

/-- `∃x∀y∃z (xRz ∧ zRy)` -/
def hub : Language.graph.Sentence := ∃' ∀' ∃' (R 0 2 ⊓ R 2 1)

/-- `(∃x xRx) ∨ (∃x∀y ¬xRy)` -/
def loopOrSink : Language.graph.Sentence := (∃' R 0 0) ⊔ (∃' ∀' ∼(R 0 1))

/-- `∀x ¬xRx` -/
def loopless : Language.graph.Sentence := ∀' ∼(R 0 0)

theorem main :
    (StrategicallyPreserved hub ∧ ¬ ChainPreserved hub) ∧
    (StrategicallyPreserved loopOrSink ∧ StrategicallyPreserved loopless ∧
      ¬ StrategicallyPreserved (loopOrSink ⊓ loopless)) ∧
    (∀ (L : FirstOrder.Language.{0, 0}) (φ ψ : L.Sentence), ChainPreserved ψ →
      (∀ (M : Type) [L.Structure M], M ⊨ ψ → M ⊨ φ) →
      (∀ (M : Type) [L.Structure M], M ⊨ φ → ∃ E : Ext L M, E.N ⊨ ψ) →
      StrategicallyPreserved φ) := by sorry

end OMA.S_mo_473435_c2
