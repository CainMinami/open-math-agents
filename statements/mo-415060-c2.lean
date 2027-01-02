-- corrects: mo-415060
import Mathlib

/-!
# Shoenfield absoluteness and a nonconstructible Δ¹₃ real
https://mathoverflow.net/questions/415060

We work in Mathlib's ZFC universe ZFSet, identifying reals with subsets of ω.
As in the question we take Shoenfield absoluteness and comprehension as given.
The former is used at Σ¹₂ with a constructible real parameter. The latter is
the instance of separation in L for the displayed projective formulas.
The question asks for the error in the inference, not for a consistency proof
or the construction of zero sharp. The last clause treats the mechanism for
a nonconstructible Π¹₂ singleton, as in the example of zero sharp.
-/

namespace OMA.S_mo_415060_c2

abbrev VSet := ZFSet.{0}

/-- Pure membership language with de Bruijn indices. -/
inductive SetFm where
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | neg (p : SetFm)
  | conj (p q : SetFm)
  | ex (p : SetFm)

def SetFm.holds (D : Set VSet) (s : List VSet) : SetFm → Prop
  | .eq i j => s.getD i ∅ = s.getD j ∅
  | .mem i j => s.getD i ∅ ∈ s.getD j ∅
  | .neg p => ¬ p.holds D s
  | .conj p q => p.holds D s ∧ q.holds D s
  | .ex p => ∃ x ∈ D, p.holds D (x :: s)

/-- Definable subsets with finite parameters. Unused environment positions
are padded with ∅, present at every nonempty constructible level. -/
def definableSubsets (D : Set VSet) : Set VSet :=
  {a | ∃ (p : SetFm) (s : List VSet), (∀ t ∈ s, t ∈ D) ∧
    ∀ x : VSet, x ∈ a ↔ x ∈ D ∧ p.holds D (x :: s)}

/-- Gödel's L_α as the union of Def(L_β) for β < α. -/
def level (a : Ordinal.{0}) : Set VSet :=
  {x | ∃ b : Ordinal.{0}, ∃ _h : b < a, x ∈ definableSubsets (level b)}
termination_by a

abbrev RealCode := Set ℕ

noncomputable def encode (x : RealCode) : VSet :=
  ZFSet.range (fun i : x => (i.val : Ordinal.{0}).toZFSet)

def L : Set RealCode := {x | ∃ a, encode x ∈ level a}

/-- Number terms. The initial number variable is n. -/
inductive Term where
  | var (i : ℕ)
  | num (k : ℕ)
  | add (t u : Term)
  | mul (t u : Term)

def Term.val (s : List ℕ) : Term → ℕ
  | .var i => s.getD i 0
  | .num k => k
  | .add t u => t.val s + u.val s
  | .mul t u => t.val s * u.val s

/-- Lightface arithmetic matrices with three real variables, no real
constants, and unrestricted number quantification. -/
inductive MatrixFm where
  | eq (t u : Term)
  | bit (i : Fin 3) (t : Term)
  | neg (p : MatrixFm)
  | conj (p q : MatrixFm)
  | ex (p : MatrixFm)

def MatrixFm.eval (r : Fin 3 → RealCode) (s : List ℕ) : MatrixFm → Prop
  | .eq t u => t.val s = u.val s
  | .bit i t => t.val s ∈ r i
  | .neg p => ¬ p.eval r s
  | .conj p q => p.eval r s ∧ q.eval r s
  | .ex p => ∃ m, p.eval r (m :: s)

def arith (p : MatrixFm) (n : ℕ) (x y z : RealCode) : Prop :=
  p.eval ![x,y,z] [n]

def sigma2 (D : Set RealCode) (p : MatrixFm) (n : ℕ) (x : RealCode) : Prop :=
  ∃ y ∈ D, ∀ z ∈ D, arith p n x y z

def pi3 (D : Set RealCode) (p : MatrixFm) : RealCode :=
  {n | ∀ x ∈ D, sigma2 D p n x}

def Shoenfield : Prop :=
  ∀ p n, ∀ x ∈ L, sigma2 Set.univ p n x ↔ sigma2 L p n x

def ComprehensionInL : Prop :=
  (∀ p, pi3 L p ∈ L) ∧ (∀ x ∈ L, xᶜ ∈ L)

def Delta3By (A : RealCode) (p q : MatrixFm) : Prop :=
  pi3 Set.univ p = A ∧ pi3 Set.univ q = Aᶜ

/-- Negation of the Σ¹₂ formula with matrix p, at number parameter 0. -/
def singletonPredicate (D : Set RealCode) (p : MatrixFm) (x : RealCode) : Prop :=
  ∀ y ∈ D, ∃ z ∈ D, ¬ arith p 0 x y z

/-- Replace the initial number variable by zero, preserving bound indices. -/
def Term.zeroAt (k : ℕ) : Term → Term
  | .var i => if i = k then .num 0 else .var i
  | .num m => .num m
  | .add t u => .add (t.zeroAt k) (u.zeroAt k)
  | .mul t u => .mul (t.zeroAt k) (u.zeroAt k)

def MatrixFm.zeroAt (k : ℕ) : MatrixFm → MatrixFm
  | .eq t u => .eq (t.zeroAt k) (u.zeroAt k)
  | .bit i t => .bit i (t.zeroAt k)
  | .neg p => .neg (p.zeroAt k)
  | .conj p q => .conj (p.zeroAt k) (q.zeroAt k)
  | .ex p => .ex (p.zeroAt (k+1))

/-- Matrix for "if x satisfies the singleton predicate then b", where
b will test the nth bit of x or its negation. -/
def implication (p b : MatrixFm) : MatrixFm :=
  .neg (.conj (.neg (p.zeroAt 0)) (.neg b))

def yes (p : MatrixFm) := implication p (.bit 0 (.var 0))
def noBit (p : MatrixFm) := implication p (.neg (.bit 0 (.var 0)))

theorem main :
    Shoenfield → ComprehensionInL →
    (∀ p, pi3 Set.univ p ⊆ pi3 L p) ∧
    (∀ A, A ∉ L → ∀ p q, Delta3By A p q →
      pi3 L p ∈ L ∧ pi3 L q ∈ L ∧
      (∃ n, n ∈ pi3 L p ∧ n ∈ pi3 L q) ∧
      A ⊂ pi3 L p ∧ Aᶜ ⊂ pi3 L q) ∧
    (∀ A, A ∉ L → ∀ p, (∀ x, singletonPredicate Set.univ p x ↔ x = A) →
      (∀ x ∈ L, ¬ singletonPredicate L p x) ∧
      Delta3By A (yes p) (noBit p) ∧
      pi3 L (yes p) = Set.univ ∧ pi3 L (noBit p) = Set.univ) := by sorry

end OMA.S_mo_415060_c2
