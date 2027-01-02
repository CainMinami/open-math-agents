-- corrects: mo-402136
import Mathlib

/-!
Infinitary Ruzsa triangle inequality without Choice, https://mathoverflow.net/questions/402136
Credit: @pankajarm

The parent states the finite inequality only, which the question already takes as known. Here is the combinatorial core
of a negative answer for infinite sets: a counterexample inside Fraenkel's second permutation model ("pairs of socks").
Atoms come in pairs {(n, false), (n, true)}; `V` is the free abelian group on the atoms; the permutations that preserve
every pair act on `V`. In the permutation model a function is available exactly when it has a finite support `E`, that
is, when it commutes with all such permutations fixing the pairs in `E`. We give non-empty invariant A, B, C ⊆ V such
that an injection A × (B - C) → (A - B) × (A - C) exists, but none has a finite support.
Partial answer: this is the failure of the inequality in a model of set theory with atoms (ZFA). The construction of the
model itself, and the transfer from ZFA to ZF (Jech-Sochor), are not formalized. That A can be a singleton is a remark
of Wojowu in the comments.
-/

namespace OMA.S_mo_402136_c2

open scoped Pointwise

/-- The free abelian group on countably many pairs of atoms. -/
abbrev V : Type := (ℕ × Bool) →₀ ℤ

/-- `π` maps every pair of atoms to itself and fixes the atoms of the pairs with index in `E`. -/
def Fixes (E : Finset ℕ) (π : Equiv.Perm (ℕ × Bool)) : Prop :=
  (∀ a, (π a).1 = a.1) ∧ ∀ a, a.1 ∈ E → π a = a

/-- The action of a permutation of the atoms on `V`, by group automorphisms. -/
noncomputable def act (π : Equiv.Perm (ℕ × Bool)) : V ≃+ V := Finsupp.domCongr π

/-- `f` restricts to an injection from `A × (B - C)` to `(A - B) × (A - C)`. -/
def IsRuzsaInjection (A B C : Set V) (f : V × V → V × V) : Prop :=
  Set.MapsTo f (A ×ˢ (B - C)) ((A - B) ×ˢ (A - C)) ∧ Set.InjOn f (A ×ˢ (B - C))

/-- `f`, as a function on `D`, is supported by the finite set `E` of pairs. -/
def SupportedBy (D : Set (V × V)) (f : V × V → V × V) (E : Finset ℕ) : Prop :=
  ∀ π, Fixes E π → ∀ p ∈ D, f (act π p.1, act π p.2) = (act π (f p).1, act π (f p).2)

theorem main :
    (∀ v : V, ∃ E : Finset ℕ, ∀ π, Fixes E π → act π v = v) ∧
    ∃ A B C : Set V, A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
      (∀ π, Fixes ∅ π → act π '' A = A ∧ act π '' B = B ∧ act π '' C = C) ∧
      (∃ f, IsRuzsaInjection A B C f) ∧
      ¬ ∃ f E, IsRuzsaInjection A B C f ∧ SupportedBy (A ×ˢ (B - C)) f E := by sorry

end OMA.S_mo_402136_c2
