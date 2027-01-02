-- corrects: mo-209806
import Mathlib

/-! # A discrete presentation for a free pro-p-group
Source: https://mathoverflow.net/questions/209806

We use the standard inverse-limit model of the free pro-p group: the
pro-p completion of the discrete free group on `Fin n`. The presentation
is of its underlying abstract group; no recursive enumerability is asserted.
-/

namespace OMA.S_mo_209806_c2

/-- The finite p-group quotients of the discrete free group of rank n. -/
structure Index (n p : ℕ) where
  N : Subgroup (FreeGroup (Fin n))
  [normal : N.Normal]
  finite : Finite (FreeGroup (Fin n) ⧸ N)
  pgroup : IsPGroup p (FreeGroup (Fin n) ⧸ N)

instance {n p : ℕ} (i : Index n p) : i.N.Normal := i.normal

abbrev Q {n p : ℕ} (i : Index n p) := FreeGroup (Fin n) ⧸ i.N

def transition {n p : ℕ} (i j : Index n p) (h : i.N ≤ j.N) : Q i →* Q j :=
  QuotientGroup.map i.N j.N (MonoidHom.id _) h

/-- The compatible tuples in the finite p-group quotients. -/
def tuples (n p : ℕ) : Subgroup (∀ i : Index n p, Q i) where
  carrier := {x | ∀ (i j : Index n p) (h : i.N ≤ j.N), transition i j h (x i) = x j}
  one_mem' := by intro i j h; exact map_one _
  mul_mem' := by
    intro x y hx hy i j h
    change transition i j h (x i * y i) = x j * y j
    rw [map_mul, hx i j h, hy i j h]
  inv_mem' := by
    intro x hx i j h
    change transition i j h (x i)⁻¹ = (x j)⁻¹
    rw [map_inv, hx i j h]

abbrev Word (n : ℕ) := FreeGroup (Fin n)

/-- At step k the word must already be correct for every quotient of
order p^k. This is a congruence condition on discrete words alone. -/
def Stable (n p : ℕ) (a : ℕ → Word n) : Prop :=
  ∀ (k : ℕ) (i : Index n p), i.N.index = p ^ k →
    ∀ m ≥ k, QuotientGroup.mk' i.N (a m) = QuotientGroup.mk' i.N (a k)

/-- A letter is a stream of finite words, changing only on alternate
steps. Either phase is allowed. No equivalence on streams is taken. -/
def Letter (n p : ℕ) :=
  {a : ℕ → Word n // Stable n p a ∧
    ∃ r : ℕ, r < 2 ∧ ∀ k : ℕ, k % 2 = r → a (k+1) = a k}

/-- Substitute the kth discrete word of each letter. -/
def substAt {n p : ℕ} (k : ℕ) : FreeGroup (Letter n p) →* Word n :=
  FreeGroup.lift (fun a : Letter n p => a.val k)

/-- At each level test the substituted word for membership in every
normal subgroup of index p^k. No operations in the limit are needed. -/
def relators (n p : ℕ) : Set (FreeGroup (Letter n p)) :=
  {w | ∀ (k : ℕ) (i : Index n p), i.N.index = p ^ k → substAt k w ∈ i.N}

theorem main : ∀ n p : ℕ, 1 ≤ n → Nat.Prime p →
    Nonempty (PresentedGroup (relators n p) ≃* tuples n p) := by sorry

end OMA.S_mo_209806_c2
