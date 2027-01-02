-- corrects: arxiv-1906.06174
import Mathlib

/-!
Morphisms generating antipalindromic words, https://arxiv.org/abs/1906.06174
(P. Ambrož, Z. Masáková, E. Pelantová)

Question (Conjecture 42 of the paper; A₁, A₂ are two explicit classes of binary morphisms): "Let ϕ be
a primitive binary morphism with an antipalindromic fixed point u. Then ϕ or ϕ² is conjugated to a
morphism in class A₁ ∪ A₂." Antipalindromic means: infinitely many factors w with E(w) = w.

Partial answer. `main` proves
1. the conjecture for all morphisms with |ϕ(0)| = |ϕ(1)| = 2; here ϕ or ϕ² is itself in A₁, no
   conjugation is needed;
2. the converse for the whole class A₁: every fixed point of a primitive morphism in A₁ is
   antipalindromic;
3. the converse for the whole class A₂: every fixed point of a morphism in A₂ is antipalindromic.
The conjecture for non-uniform morphisms is not covered. All three facts are known: for aperiodic u,
fact 1 is a case of Theorem 34 of the paper (uniform morphisms of any length), 2 and 3 are its Propositions 11
and 17; the proof of 1 here is a direct one.

Model. 0 is `false`, 1 is `true`, words are lists, an infinite word is a function on ℕ. Since the
alphabet is finite, "infinitely many antipalindromic factors" is stated as "antipalindromic factors
of length at least L for every L". The parent statement listed elementary identities for E and the
Thue-Morse morphism and said nothing about classes of morphisms.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1906_06174_c2

/-- A binary morphism, given by the images of the two letters. -/
abbrev Morphism := Bool → List Bool

/-- The image of a word under a morphism. -/
def app (φ : Morphism) (w : List Bool) : List Bool := w.flatMap φ

/-- The antimorphism `E`: reverse the word and exchange the letters. -/
def exch (w : List Bool) : List Bool := (w.map not).reverse

/-- The Thue-Morse morphism. -/
def thue : Morphism := fun a => [a, !a]

/-- The factor of length `k` of the infinite word `u` that starts at position `i`. -/
def factor (u : ℕ → Bool) (i k : ℕ) : List Bool := (List.range k).map fun j => u (i + j)

/-- `u` is fixed by `φ`: the image of every prefix of `u` is a prefix of `u`. -/
def IsFixedPoint (φ : Morphism) (u : ℕ → Bool) : Prop :=
  ∀ N, app φ (factor u 0 N) = factor u 0 (app φ (factor u 0 N)).length

/-- `u` has antipalindromic factors of arbitrarily large length. -/
def Antipalindromic (u : ℕ → Bool) : Prop :=
  ∀ L, ∃ i k, L ≤ k ∧ exch (factor u i k) = factor u i k

/-- Some power of `φ` maps each letter to a word containing both letters. -/
def Primitive (φ : Morphism) : Prop := ∃ k, ∀ a b : Bool, b ∈ (app φ)^[k] [a]

/-- Class A₁: `φ(0) = ps`, `φ(1) = E(p)s` with `p` nonempty and `s` an antipalindrome. -/
def ClassA1 (φ : Morphism) : Prop :=
  ∃ p s : List Bool, p ≠ [] ∧ exch s = s ∧ φ false = p ++ s ∧ φ true = exch p ++ s

/-- Class A₂: `φ(0) = Θ(w(R(w)w)^k)`, `φ(1) = Θ((R(w)w)^h R(w))` with `w` nonempty. -/
def ClassA2 (φ : Morphism) : Prop :=
  ∃ (w : List Bool) (k h : ℕ), w ≠ [] ∧
    φ false = app thue (w ++ (List.replicate k (w.reverse ++ w)).flatten) ∧
    φ true = app thue ((List.replicate h (w.reverse ++ w)).flatten ++ w.reverse)

theorem main :
    (∀ (φ : Morphism) (u : ℕ → Bool), (φ false).length = 2 → (φ true).length = 2 → Primitive φ →
      IsFixedPoint φ u → Antipalindromic u → ClassA1 φ ∨ ClassA1 fun a => app φ (φ a)) ∧
    (∀ (φ : Morphism) (u : ℕ → Bool), ClassA1 φ → Primitive φ → IsFixedPoint φ u →
      Antipalindromic u) ∧
    (∀ (φ : Morphism) (u : ℕ → Bool), ClassA2 φ → IsFixedPoint φ u → Antipalindromic u) := by sorry

end OMA.S_arxiv_1906_06174_c2
