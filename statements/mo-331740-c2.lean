-- corrects: mo-331740
import Mathlib

/-!
MathOverflow 331740. Separate two coordinates x,y from the remaining n.
The two Boolean indices record membership of x,y in a squarefree monomial.
For each specialization of the remaining coordinates the test is finite:
when the determinant is nonzero only signed factor pairs need be checked.
The outer search over n integers is unbounded. The first conjunct covers
the one-variable case.
-/
namespace OMA.S_mo_331740_c2

abbrev Coeff (n : ℕ) := Bool → Bool → Finset (Fin n) → ℤ

def Eligible {n : ℕ} (m : ℕ) (f : Coeff n) : Prop :=
  (∀ i j s, f i j s ≠ 0 → s.card + i.toNat + j.toNat = m) ∧
  (∃ j s, f true j s ≠ 0) ∧ (∃ i s, f i true s ≠ 0) ∧
  (∀ k : Fin n, ∃ i j s, k ∈ s ∧ f i j s ≠ 0) ∧
  (∀ g : ℤ, (∀ i j s, g ∣ f i j s) → g ∣ 1)

def part {n : ℕ} (f : Coeff n) (z : Fin n → ℤ) (i j : Bool) : ℤ :=
  ∑ s : Finset (Fin n), f i j s * ∏ k ∈ s, z k

def value {n : ℕ} (f : Coeff n) (z : Fin n → ℤ) (x y : ℤ) : ℤ :=
  part f z true true * x * y + part f z true false * x +
    part f z false true * y + part f z false false

def test (a b c d : ℤ) : Prop :=
  let D := b*c + a*(1-d)
  if a = 0 then (Int.gcd b c : ℤ) ∣ 1-d
  else if D = 0 then a ∣ c ∨ a ∣ b
  else ∃ u v : ℤ, u*v = D ∧ a ∣ u-c ∧ a ∣ v-b

theorem main :
    (∀ t : ℤ, IsUnit t → ∃ x : ℤ, t*x = 1) ∧
    ∀ (n m : ℕ) (f : Coeff n), Eligible m f →
      ((∃ z x y, value f z x y = 1) ↔
       ∃ z, test (part f z true true) (part f z true false)
         (part f z false true) (part f z false false)) := by sorry

end OMA.S_mo_331740_c2
