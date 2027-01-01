-- corrects: mo-464424
import Mathlib

/-!
# Are there Dedekind-infinite amorphous sets?
https://mathoverflow.net/questions/464424

We exhibit a model in the intuitionistic internal language of the presheaf
topos of covariant diagrams on the ordered natural numbers. At stage i,
functions and subsets are natural families and subobjects on the entire
cone j ≥ i. Existentials and disjunctions are local to the current stage,
and negation excludes witnesses at every later stage, including the current
one. The natural numbers and each Fin n are constant diagrams.

In particular a partition must cover, even constructively. We also ask
for a counterexample to a uniform construction of the proposed injection
into the subobject of elements whose equality with a given point is decidable.
-/

namespace OMA.S_mo_464424_c2

structure Diagram where
  obj : ℕ → Type
  push : ∀ {i j : ℕ}, i ≤ j → obj i → obj j
  ident : ∀ i (x : obj i), push (le_refl i) x = x
  comp : ∀ {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) (x : obj i),
    push g (push h x) = push (h.trans g) x

structure Part (A : Diagram) (i : ℕ) where
  mem : ∀ j, i ≤ j → A.obj j → Prop
  stable : ∀ {j k} (h : i ≤ j) (g : j ≤ k) (x : A.obj j),
    mem j h x → mem k (h.trans g) (A.push g x)

def whole (A : Diagram) (i : ℕ) : Part A i where
  mem _ _ _ := True
  stable _ _ _ _ := True.intro

/-- No future restriction is naturally bijective to a finite ordinal. -/
def InfPart {A : Diagram} {i : ℕ} (S : Part A i) : Prop :=
  ∀ j (h : i ≤ j) (n : ℕ),
    ¬ ∃ e : ∀ k (g : j ≤ k), {x : A.obj k // S.mem k (h.trans g) x} ≃ Fin n,
      ∀ k (g : j ≤ k) l (p : k ≤ l) (x : A.obj k) (hx : S.mem k (h.trans g) x),
        e l (g.trans p) ⟨A.push p x, S.stable (h.trans g) p x hx⟩ = e k g ⟨x, hx⟩

def Amorphous (A : Diagram) : Prop :=
  InfPart (whole A 0) ∧
  ∀ i, ¬ ∃ S T : Part A i,
    (∀ j (h : i ≤ j) x, S.mem j h x ∨ T.mem j h x) ∧
    (∀ j (h : i ≤ j) x, S.mem j h x → T.mem j h x → False) ∧
    InfPart S ∧ InfPart T

structure Injection (A : Diagram) (i : ℕ) where
  act : ∀ j, i ≤ j → A.obj j → A.obj j
  natural : ∀ {j k} (h : i ≤ j) (g : j ≤ k) x,
    A.push g (act j h x) = act k (h.trans g) (A.push g x)
  inj : ∀ j h, Function.Injective (act j h)

/-- Internal negation of surjectivity, without choosing a missing point. -/
def DedekindInfinite (A : Diagram) : Prop :=
  ∃ f : Injection A 0, ∀ i, ¬ (∀ j (h : i ≤ j),
    Function.Surjective (f.act j ((Nat.zero_le i).trans h)))

/-- Forcing of x = a ∨ x ≠ a at stage j. -/
def DecEqAt (A : Diagram) {j : ℕ} (x a : A.obj j) : Prop :=
  x = a ∨ ∀ k (g : j ≤ k), A.push g x ≠ A.push g a

def NoPhi (A : Diagram) (a : A.obj 0) : Prop :=
  ∀ i, ¬ ∃ f : Injection A i, ∀ j (h : i ≤ j) x,
    DecEqAt A (f.act j h x) (A.push (Nat.zero_le j) a)

theorem main : ∃ A : Diagram, DedekindInfinite A ∧ Amorphous A ∧
    ∃ a : A.obj 0, NoPhi A a := by
  sorry

end OMA.S_mo_464424_c2
