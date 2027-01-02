-- corrects: mo-371353
import Mathlib

/-!
# Arrangement of subspaces over finite fields
https://mathoverflow.net/questions/371353

An algorithmic classification for both A and B. Work in coordinates over any
finite field F of order q. The output retains all labels and coordinates, so
it lists every representative, with no quotient by a choice of equivalence.
The numerical sieve uses only sizes of intersections. The dimension search
terminates by the factorial bound on the size of the ambient space.
-/

namespace OMA.S_mo_371353_c2

open Finset

abbrev Space (F : Type) (n : ℕ) := Fin n → F

variable {F : Type} [Field F] {n k : ℕ}

def Cover (W : Fin k → Submodule F (Space F n)) : Prop :=
  (∀ i, W i ≠ ⊤) ∧ (∀ x, ∃ i, x ∈ W i) ∧
  (∀ i, ∃ x ∈ W i, ∀ j, j ≠ i → x ∉ W j) ∧
  (∀ x, (∀ i, x ∈ W i) → x = 0)

variable (F) [Fintype F] [DecidableEq F]

/-- Generate the possible rows of an incidence table. -/
def rows (n : ℕ) : Finset (Finset (Space F n)) :=
  univ.powerset.filter fun s =>
    0 ∈ s ∧ s ≠ univ ∧ (∀ x ∈ s, ∀ y ∈ s, x + y ∈ s) ∧
      ∀ a : F, ∀ x ∈ s, a • x ∈ s

def alternating (T : Fin k → Finset (Space F n)) (I : Finset (Fin k)) : ℤ :=
  ∑ J ∈ I.powerset, (-1 : ℤ) ^ J.card * (J.inf T).card

def arrangements (n k : ℕ) : Finset (Fin k → Finset (Space F n)) :=
  (Fintype.piFinset fun _ : Fin k => rows F n).filter fun T =>
    (univ.inf T).card = 1 ∧ alternating F T univ = 0 ∧
    ∀ i, 0 < alternating F T (univ.erase i)

def sizes (n : ℕ) : Finset ℕ :=
  (range (Fintype.card F ^ n + 1)).filter fun k => (arrangements F n k).Nonempty

def dimensions (k : ℕ) : Finset ℕ :=
  (range (Nat.log (Fintype.card F) k.factorial + 1)).filter fun n =>
    (arrangements F n k).Nonempty

abbrev B := Space (ZMod 2) 3

/-- In a basis a,b,c the first two planes and last line are forced.
The third row is either the remaining coordinate plane or its diagonal. -/
def Normal (T : Fin 4 → Finset B) : Prop :=
  ∃ (a b c : B) (i j l m : Fin 4),
    [0, a, b, c, a+b, a+c, b+c, a+b+c].Nodup ∧
    [i,j,l,m].Nodup ∧
    T i = {0,a,b,a+b} ∧ T j = {0,a,c,a+c} ∧
    (T l = {0,b,c,b+c} ∨ T l = {0,b+c}) ∧ T m = {0,a+b+c}

theorem main :
    (∀ n k (T : Fin k → Finset (Space F n)), T ∈ arrangements F n k ↔
      ∃ W : Fin k → Submodule F (Space F n), Cover W ∧
        ∀ i x, x ∈ T i ↔ x ∈ W i) ∧
    (∀ n k, k ∈ sizes F n ↔ ∃ W : Fin k → Submodule F (Space F n), Cover W) ∧
    (∀ k n, n ∈ dimensions F k ↔ ∃ W : Fin k → Submodule F (Space F n), Cover W) ∧
    (∀ n k (W : Fin k → Submodule F (Space F n)), Cover W →
      Fintype.card F ^ n ≤ k.factorial) ∧
    (¬ ∃ W : Fin 4 → Submodule (ZMod 2) (Space (ZMod 2) 4), Cover W) ∧
    (∀ T, T ∈ arrangements (ZMod 2) 3 4 ↔ Normal T) := by sorry

end OMA.S_mo_371353_c2
