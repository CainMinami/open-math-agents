-- corrects: mo-465848
import Mathlib

/-!
Problem 1.8 from Kirby's list, https://mathoverflow.net/questions/465848
Credit: @pankajarm
Partial answer to Stallings' conjecture, in its corrected form where the appended letter repeats the last letter
sigma_i^epsilon. `main` proves: (1) for every n >= 2, a word all of whose letters have the same sign is minimal, so the
conjecture holds for such words (the exponent sum, a homomorphism from B_n to Z, gives the lower bound); (2) for n = 2 the
conjecture holds for every word. Braids are words in the Artin presentation, generators indexed from 0. The case n >= 3
for words with letters of both signs remains open here.
-/

namespace OMA.S_mo_465848_c2

/-- Artin relators, with the indices of the standard generators starting at zero. -/
def rels (n : ℕ) : Set (FreeGroup (Fin (n-1))) :=
  {r | (∃ i j : Fin (n-1), i.val + 1 < j.val ∧
    r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹) ∨
    (∃ i j : Fin (n-1), j.val = i.val + 1 ∧
    r = (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹)}

/-- The braid group on `n` strands. -/
abbrev Braid (n : ℕ) := PresentedGroup (rels n)

/-- The standard generator `σ_{i+1}`. -/
def gen (n : ℕ) (i : Fin (n-1)) : Braid n := PresentedGroup.of i

/-- Evaluation of a signed word; `true` denotes a positive crossing. -/
def value {n : ℕ} (w : List (Fin (n-1) × Bool)) : Braid n :=
  (w.map fun a => if a.2 then gen n a.1 else (gen n a.1)⁻¹).prod

/-- A word is minimal if no shorter word represents the same braid. -/
def Minimal {n : ℕ} (w : List (Fin (n-1) × Bool)) : Prop :=
  ∀ v : List (Fin (n-1) × Bool), value v = value w → w.length ≤ v.length

theorem main :
    (∀ (n : ℕ) (w : List (Fin (n-1) × Bool)),
      ((∀ a ∈ w, a.2 = true) ∨ (∀ a ∈ w, a.2 = false)) → Minimal w) ∧
    (∀ (u : List (Fin (2-1) × Bool)) (i : Fin (2-1)) (ε : Bool),
      Minimal (u ++ [(i, ε)]) → Minimal ((u ++ [(i, ε)]) ++ [(i, ε)])) := by sorry

end OMA.S_mo_465848_c2
