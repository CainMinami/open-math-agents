import OMAReductions.R_oeis_a281789_R1_H3_R1
import Mathlib

/-!
Fix the half-difference d. First enumerate h by a divisibility
condition depending on d alone. Then enumerate the midpoint m by
the constant term of a quartic. This leaves a finite test per d,
with t determined by a square root.
-/

namespace OMA.R_oeis_a281789_R1_H3_R1_H1_R1

open OMA.S_oeis_a281789

def H1 : Prop :=
  ∀ t h a b c : ℕ, 2 ≤ t → 0 < h → 0 < b → a+h=t^2 →
    a^3+b^3+1=(t^2)^3 → (t^2+h)^3+1=(t^2)^3+c^3 → 24*t < h^2 →
    ∃ d m : ℕ, 4 ≤ d ∧ d%3=1 ∧ d < m ∧ b+d=m ∧ c=m+d ∧
    d*(3*m^2+d^2) = 3*t^2*h^2+1 ∧ m*(m^2+3*d^2) = h*(3*(t^2)^2+h^2)

def H2 : Prop :=
  ∀ n h d m : ℕ, 4 ≤ d →
    d*(3*m^2+d^2) = 3*n*h^2+1 → m*(m^2+3*d^2) = h*(3*n^2+h^2) →
    h^2 ∣ (d^3-1)*(8*d^3+1)^2

def H3 : Prop :=
  ∀ n h d m : ℕ, 4 ≤ d →
    d*(3*m^2+d^2) = 3*n*h^2+1 → m*(m^2+3*d^2) = h*(3*n^2+h^2) →
    let A := d^3-1
    let X := A+3*d*m^2
    X=3*h^2*n ∧ m ∣ A^2+3*h^6 ∧ X^2+3*h^6=3*h^3*m*(m^2+3*d^2)

def H4 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d%3=1 →
    let A := d^3-1
    ∀ h : ℕ, 0 < h → h^2 ∣ A*(8*d^3+1)^2 →
    ∀ m : ℕ, d < m → m ∣ A^2+3*h^6 →
    let X := A+3*d*m^2
    let t := Nat.sqrt (X/(3*h^2))
    2 ≤ t → IsTerm (t^2) → X=3*h^2*t^2 → m+h ≤ t^2+d →
    24*t < h^2 → 3*t^4 < h^5 → t^24 < 23*h^28 →
    (∀ w : ℕ, w^3=3*t*h → 64*t^6 < h^5) →
    X^2+3*h^6 ≠ 3*h^3*m*(m^2+3*d^2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a281789_R1_H3_R1.H1 := by
  intro center first second sieve t h a b c ht term bp ba hp ha sm df big e f g
  obtain ⟨d,m,hd,rd,dm,bm,_,p,q⟩ := center t h a b c ht hp bp ha sm df big
  have dh := first (t^2) h d m hd p q
  obtain ⟨x,div,poly⟩ := second (t^2) h d m hd p q
  have root : Nat.sqrt ((d^3-1+3*d*m^2)/(3*h^2))=t := by
    rw [x,Nat.mul_div_cancel_left _ (by positivity),sq t,Nat.sqrt_eq]
  have test := sieve d hd rd h hp dh m dm div
  dsimp only at test
  rw [root] at test
  exact test ht term x (by omega) big e f g poly

end OMA.R_oeis_a281789_R1_H3_R1_H1_R1
