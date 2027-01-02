import OMAReductions.R_oeis_a114783_R1_H1_R1_H2_R1
import Mathlib

/-! The second factor is divisible by the element one plus the square
root of ten. Removing it yields two norms of the same sign with no
factor of nine. The new coordinates obey smaller square bounds. -/
namespace OMA.R_oeis_a114783_R1_H1_R1_H2_R1_H1_R1

open Int

def H1 : Prop :=
  ∀ (k : ℕ) (j r s t c q : ℤ), (|c| = 1 ∨ |c| = 2) →
    s^2 - 10*t^2 = -9*c*q → j*s + 10*r*t = c → j*t + r*s = c*10^k →
    ∃ u : ℤ, s = t + 9*u

def H2 : Prop :=
  ∀ q s t c : ℤ, s^2 < 40*q → t^2 < 4*q → s^2 - 10*t^2 = -9*c*q →
    (∃ u : ℤ, s = t+9*u) →
    ∃ u v : ℤ, s = v+10*u ∧ t = v+u ∧ 7*u^2 < 6*q ∧ v^2 < 9*q ∧
      v^2 - 10*u^2 = c*q

def H3 : Prop :=
  ∃ B : ℕ, ∀ k > B, (2*k+1).Prime →
    ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → q < 10*p →
    ∀ j r u v : ℤ, 0 < j → j^2 ≤ 3*(p:ℤ) → 3*r^2 < (p:ℤ) →
      7*u^2 < 6*(q:ℤ) → v^2 < 9*(q:ℤ) →
      j^2 - 10*r^2 = (p:ℤ) → v^2 - 10*u^2 = (q:ℤ) →
      (j+10*r)*v + 10*(j+r)*u = 1 → 9*(j*u+r*v) + (1)*10^k ≠ 1

def H4 : Prop :=
  ∃ B : ℕ, ∀ k > B, (2*k+1).Prime →
    ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → q < 10*p →
    ∀ j r u v : ℤ, 0 < j → j^2 ≤ 3*(p:ℤ) → 3*r^2 < (p:ℤ) →
      7*u^2 < 6*(q:ℤ) → v^2 < 9*(q:ℤ) →
      j^2 - 10*r^2 = -(p:ℤ) → v^2 - 10*u^2 = -(q:ℤ) →
      (j+10*r)*v + 10*(j+r)*u = -1 → 9*(j*u+r*v) + (-1)*10^k ≠ -1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a114783_R1_H1_R1_H2_R1.H1 := by
  rintro h₁ h₂ ⟨a,ha⟩ ⟨b,hb⟩
  refine ⟨max a b, ?_⟩
  intro k hk hpr p q hp hq hl hr j r s t c hc hj hjb hrb hsb htb hn hm hx hy
  obtain ⟨u,v,hs,ht,hu,hv,hv'⟩ :=
    h₂ q s t c hsb htb hm (h₁ k j r s t c q (Or.inl hc) hm hx hy)
  subst s t
  have e : (j+10*r)*v + 10*(j+r)*u = c := by linear_combination hx
  have f : 9*(j*u+r*v)+c*10^k = c := by linear_combination hx - hy
  rcases le_total 0 c with hc' | hc'
  · rw [abs_of_nonneg hc'] at hc
    subst c
    apply ha k (by omega) hpr p q hp hq hl hr j r u v hj hjb hrb hu hv
      (by simpa using hn) (by simpa using hv') e f
  · rw [abs_of_nonpos hc'] at hc
    have hc1 : c = -1 := by omega
    rw [hc1] at hn hv' e f
    apply hb k (by omega) hpr p q hp hq hl hr j r u v hj hjb hrb hu hv
      (by simpa using hn) (by simpa using hv') e f

end OMA.R_oeis_a114783_R1_H1_R1_H2_R1_H1_R1
