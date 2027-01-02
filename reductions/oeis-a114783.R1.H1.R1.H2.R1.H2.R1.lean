import OMAReductions.R_oeis_a114783_R1_H1_R1_H2_R1
import Mathlib

/-! Separate divisibility by the element one plus the square root of ten
from simultaneous integer divisibility by three. Both transformations remove
the factor nine from the second norm. A positive multiplier of three is
impossible beyond exponent one, and a negative one contracts the first box. -/
namespace OMA.R_oeis_a114783_R1_H1_R1_H2_R1_H2_R1

open Int

def H1 : Prop :=
  ∀ (k p : ℕ) (j r s t c q : ℤ), p.Prime → (|c| = 2 ∨ |c| = 3) →
    0 < j → j^2 ≤ 3*(p:ℤ) → 3*r^2 < (p:ℤ) →
    j^2 - 10*r^2 = c*p → s^2 - 10*t^2 = -9*c*q →
    j*s + 10*r*t = c → j*t + r*s = c*10^k →
    (∃ u : ℤ, s = t + 9*u) ∨ (|c| = 3 ∧ 3 ∣ s ∧ 3 ∣ t)

def H2 : Prop :=
  ∀ (k p q : ℕ) (j r s t c : ℤ), 2 ≤ k → q < 10*p → |c| = 3 →
    0 < j → j^2 ≤ 3*(p:ℤ) → 3*r^2 < (p:ℤ) → t^2 < 4*(q:ℤ) →
    j^2 - 10*r^2 = c*p → j*s + 10*r*t = c → j*t + r*s = c*10^k →
    c = -3 ∧ 3*j^2 < (p:ℤ)

def H3 : Prop :=
  ∃ B : ℕ, ∀ k > B, (2*k+1).Prime →
    ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → q < 10*p →
    ∀ j r u v c : ℤ, (|c| = 2 ∨ (c = -3 ∧ 3*j^2 < (p:ℤ))) →
      0 < j → j^2 ≤ 3*(p:ℤ) → 3*r^2 < (p:ℤ) →
      7*u^2 < 6*(q:ℤ) → v^2 < 9*(q:ℤ) →
      j^2 - 10*r^2 = c*p → v^2 - 10*u^2 = c*q →
      (j+10*r)*v + 10*(j+r)*u = c → 9*(j*u+r*v) + c*10^k ≠ c

def H4 : Prop :=
  ∃ B : ℕ, ∀ k > B, (2*k+1).Prime →
    ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → q < 10*p →
    ∀ j r u v : ℤ, 0 < j → 3*j^2 < (p:ℤ) → 3*r^2 < (p:ℤ) →
      9*u^2 < 40*(q:ℤ) → 9*v^2 < 4*(q:ℤ) →
      j^2 - 10*r^2 = -3*p → u^2 - 10*v^2 = 3*q →
      j*u + 10*r*v = -1 → j*v + r*u ≠ -(10^k)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a114783_R1_H1_R1_H2_R1.H2 := by
  rintro h₁ h₂ ⟨a,ha⟩ ⟨b,hb⟩
  refine ⟨max (max a b) 1, ?_⟩
  intro k hk hpr p q hp hq hl hr j r s t c hc hj hjb hrb hsb htb hn hm hx hy
  have ht := h₂ k p q j r s t c (by omega) hr
  have h₃ : |c| = 3 → c = -3 ∧ 3*j^2 < (p:ℤ) :=
    fun h => ht h hj hjb hrb htb hn hx hy
  rcases h₁ k p j r s t c q hp hc hj hjb hrb hn hm hx hy with ⟨u,hu⟩ | ⟨h,⟨u,hu⟩,⟨v,hv⟩⟩
  · subst s
    refine ha k (by omega) hpr p q hp hq hl hr j r u (t-u) c (hc.imp_right h₃)
      hj hjb hrb ?_ ?_ hn ?_ ?_ ?_
    · nlinarith only [hsb,htb,sq_nonneg (4*t+9*u),sq_nonneg t]
    · nlinarith only [hsb,htb,sq_nonneg (13*t+27*u),sq_nonneg t]
    · linarith only [hm]
    · linear_combination hx
    · linear_combination hx - hy
  · obtain ⟨he,hj'⟩ := h₃ h
    rw [he] at hn hm hx hy
    subst s t
    refine hb k (by omega) hpr p q hp hq hl hr j r u v hj hj' hrb
      (by linarith only [hsb]) (by linarith only [htb]) hn ?_ ?_ ?_
    · linarith only [hm]
    · linarith only [hx]
    · linarith only [hy]

end OMA.R_oeis_a114783_R1_H1_R1_H2_R1_H2_R1
