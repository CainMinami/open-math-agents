-- corrects: mo-315529
import Mathlib

/-!
Action of infinite symmetric groups on iterated power sets, https://mathoverflow.net/questions/315529
Credit: @pankajarm
This is a partial answer, for every level `k ≥ 1`. Call an element of the iterated power set `𝒫^k(X)` finitely
supported if some finite set `F` of subsets of `X` exists such that every permutation of `𝒫(X)` fixing each member of
`F` fixes the element. `main` proves, for infinite `X`: (1) if `a ≠ b` in `𝒫^k(X)` are both finitely supported, then
some `σ` in `G₁ = Sym(𝒫(X))` puts `σ(a)` and `σ(b)` in different orbits of `G₀ = Sym(X)`; (2) every element of `𝒫(X)` is
finitely supported, and finite sets of finitely supported elements, and complements of finitely supported elements,
are again finitely supported, so (1) applies to all sets built up from subsets of `X` by these two operations.
Pairs in which an element has no finite support are not covered, and since Lean's logic has choice, nothing is claimed
about provability in ZF. Level `k` is written `k = n + 1` with `n : ℕ`.
-/

namespace OMA.S_mo_315529_c2

/-- Iterated power set: `IterPow X 0 = X`, `IterPow X (k + 1) = Set (IterPow X k)`. -/
abbrev IterPow (X : Type) : ℕ → Type
  | 0 => X
  | k + 1 => Set (IterPow X k)

/-- A permutation of a type acts on its subsets by taking images. -/
def imagePerm (Y : Type) : Equiv.Perm Y →* Equiv.Perm (Set Y) where
  toFun g :=
    { toFun := fun S => g '' S
      invFun := fun S => g.symm '' S
      left_inv := fun S => by ext x; simp
      right_inv := fun S => by ext x; simp }
  map_one' := by ext S x; simp
  map_mul' g h := by
    ext S x
    simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Set.mem_image, exists_exists_and_eq_and]

/-- The action of `G₁ = Sym(𝒫(X))` on `𝒫^(n+1)(X)`. -/
def act (X : Type) : (n : ℕ) → Equiv.Perm (Set X) →* Equiv.Perm (IterPow X (n + 1))
  | 0 => MonoidHom.id _
  | n + 1 => (imagePerm (IterPow X (n + 1))).comp (act X n)

/-- `a` and `b` lie in the same orbit of `G₀ = Sym(X)`, which sits in `G₁` through its action on `𝒫(X)`. -/
def SameG0Orbit {X : Type} (n : ℕ) (a b : IterPow X (n + 1)) : Prop :=
  ∃ g : Equiv.Perm X, act X n (imagePerm X g) a = b

/-- `a` is fixed by all permutations of `𝒫(X)` that fix each member of some finite set `F ⊆ 𝒫(X)`. -/
def FinitelySupported {X : Type} (n : ℕ) (a : IterPow X (n + 1)) : Prop :=
  ∃ F : Finset (Set X), ∀ σ : Equiv.Perm (Set X), (∀ S ∈ F, σ S = S) → act X n σ a = a

theorem main : ∀ (X : Type) [Infinite X],
    (∀ (n : ℕ) (a b : IterPow X (n + 1)), a ≠ b → FinitelySupported n a → FinitelySupported n b →
      ∃ σ : Equiv.Perm (Set X), ¬ SameG0Orbit n (act X n σ a) (act X n σ b)) ∧
    (∀ a : IterPow X 1, FinitelySupported 0 a) ∧
    (∀ (n : ℕ) (A : Set (IterPow X (n + 1))), A.Finite → (∀ a ∈ A, FinitelySupported n a) →
      FinitelySupported (n + 1) A) ∧
    (∀ (n : ℕ) (A : Set (IterPow X (n + 1))), FinitelySupported (n + 1) A →
      FinitelySupported (n + 1) Aᶜ) := by sorry

end OMA.S_mo_315529_c2
