-- corrects: mo-324387
import Mathlib

/-!
MathOverflow 324387. Supply a finite field of size q with its enumeration.
Normalize c to 1 (divide both coordinates by c, replacing d by d*c^4).
The search uses s = (1-d)/4 and a translation t to remove the quadratic
term. Searching translations also works in characteristic three. In
characteristic two the requested short equation cannot be nonsingular.
Count on the smooth Weierstrass model including infinity, since the affine
Edwards chart can miss points. The algorithm is exhaustive for this
conversion and makes no promise of existence for arbitrary input data.
-/
namespace OMA.S_mo_324387_c2

variable {F : Type} [Field F]

def coeff (s t : F) : F × F × F × F :=
  (s^2 - 3*t^2, 2*t^3 - s^2*t, 1, 1 - 4*s)

def order [Fintype F] [DecidableEq F] (a b : F) : ℕ :=
  (Finset.univ.filter (fun p : F × F => p.2^2 = p.1^3 + a*p.1 + b)).card + 1

def search (F : Type) [Field F] [Fintype F] [DecidableEq F] (q r k : ℕ) :
    Finset (F × F × F × F) :=
  if Fintype.card F = q ∧ Nat.Prime r ∧ 0 < k ∧ r ∣ q^k - 1 ∧
      (∀ i ∈ Finset.Ico 1 k, ¬ r ∣ q^i - 1) ∧ (2 : F) ≠ 0 then
    (Finset.univ.filter (fun p : F × F =>
      p.1 ≠ 0 ∧ 1 - 4*p.1 ≠ 0 ∧ 3*p.2 = 1 - 2*p.1 ∧
      r ∣ order (p.1^2 - 3*p.2^2) (2*p.2^3 - p.1^2*p.2))).image
        (fun p => coeff p.1 p.2)
  else ∅

def chart (a b c d s t : F) : Prop :=
  (∀ u v : F, u ≠ 0 → v ≠ 1 → v ≠ -1 →
    u^2 + v^2 = c^2*(1 + d*u^2*v^2) →
    let x := s*(1+v)/(1-v) + t
    let y := (x-t)/u
    y^2 = x^3 + a*x + b ∧ (x-t)/y = u ∧ (x-t-s)/(x-t+s) = v) ∧
  (∀ x y : F, y ≠ 0 → x-t ≠ 0 → x-t+s ≠ 0 →
    y^2 = x^3 + a*x + b →
    let u := (x-t)/y
    let v := (x-t-s)/(x-t+s)
    u^2 + v^2 = c^2*(1 + d*u^2*v^2) ∧ s*(1+v)/(1-v) + t = x ∧ (x-t)/u = y)

theorem main : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (q r k : ℕ),
    (∀ a b c d : F, (a,b,c,d) ∈ search F q r k →
      Fintype.card F = q ∧ Nat.Prime r ∧ r ∣ order a b ∧
      IsLeast {i : ℕ | 0 < i ∧ r ∣ q^i - 1} k ∧
      (2 : F) ≠ 0 ∧ 4*a^3 + 27*b^2 ≠ 0 ∧ c = 1 ∧ d ≠ 0 ∧ d ≠ 1 ∧
      ∃ s t : F, ∀ (K : Type) [Field K] (f : F →+* K),
        chart (f a) (f b) (f c) (f d) (f s) (f t)) ∧
    (∀ s t : F, Fintype.card F = q → Nat.Prime r →
      IsLeast {i : ℕ | 0 < i ∧ r ∣ q^i - 1} k →
      (2 : F) ≠ 0 → s ≠ 0 → 1 - 4*s ≠ 0 → 3*t = 1 - 2*s →
      r ∣ order (s^2 - 3*t^2) (2*t^3 - s^2*t) →
      coeff s t ∈ search F q r k) := by sorry

end OMA.S_mo_324387_c2
