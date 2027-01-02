import OMAReductions.R_oeis_a281789_R1_H3_R1_H1_R1
import Mathlib

open OMA.S_oeis_a281789

-- Centering follows @AvPrince26 in the parent reduction.
theorem OMA.solution : OMA.R_oeis_a281789_R1_H3_R1_H1_R1.H1 := by
  intro t h a b c ht hp bp ha sm df large
  have hsum : c^3 = b^3+6*((t^2)*h^2)+2 := by
    rw [← ha] at sm df ⊢
    nlinarith only [sm, df]
  have hpair : b^3+c^3 = 2*h*(3*(t^2)^2+h^2) := by
    rw [← ha] at sm df ⊢
    nlinarith only [sm, df]
  have lt : b < c := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 3
    omega
  have par (x : ℕ) : x^3%2 = x%2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one x with he | he <;> rw [he]
  have pb := par b
  have pc := par c
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, c = b+2*d := ⟨(c-b)/2, by omega⟩
  let m := b+d
  have hd : 1 ≤ d := by omega
  have hm : d < m := by unfold m; omega
  have p : d*(3*m^2+d^2) = 3*(t^2)*h^2+1 := by
    unfold m
    nlinarith only [hsum]
  have q : m*(m^2+3*d^2) = h*(3*(t^2)^2+h^2) := by
    unfold m
    nlinarith only [hpair]
  have rd : d%3=1 := by
    have e : d^3+3*(d*m^2) = 3*(t^2*h^2)+1 := by nlinarith only [p]
    have x : d^3%3=1 := by omega
    rw [Nat.pow_mod] at x
    have z : d%3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases (d%3) <;> norm_num at *
  have ne : d ≠ 1 := by
    intro bad
    rw [bad] at p q
    have sq : m^2=(t*h)^2 := by nlinarith only [p]
    have me : m=t*h := by
      rcases lt_trichotomy m (t*h) with lt|eq|gt
      · exact False.elim ((Nat.pow_lt_pow_left lt two_ne_zero).ne sq)
      · exact eq
      · exact False.elim ((Nat.pow_lt_pow_left gt two_ne_zero).ne sq.symm)
    rw [me] at q
    zify at q large hp ht
    have u : 0 < (h:ℤ)*((h:ℤ)^2-3*t)*((t:ℤ)^3-1) := by
      have b : 1 < (t:ℤ)^3 := one_lt_pow₀ (by omega) (by decide)
      exact mul_pos (mul_pos hp (by linarith)) (by linarith)
    linarith only [q,u]
  exact ⟨d,m,by omega,rd,hm,rfl,by unfold m; omega,p,q⟩
