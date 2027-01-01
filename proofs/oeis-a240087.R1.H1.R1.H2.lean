import OMAReductions.R_oeis_a240087_R1_H1_R1

/-! The observation on composite predecessors comes from the checkpoint by worker w. -/

namespace Sieve240087

/-- A predecessor divisible by a prime ell and distinct from ell is composite. -/
theorem pred_composite {p d ell : ℕ} (hl : ell.Prime) (_hlt : d < p) (hdiv : ell ∣ p - d)
    (hne : p - d ≠ ell) : ¬ (p - d).Prime := by
  intro hq
  exact hne ((Nat.prime_dvd_prime_iff_eq hl hq).mp hdiv).symm

end Sieve240087

open Sieve240087

namespace OMA.P_oeis_a240087_local

lemma big_test {p l : ℕ} (hl : l.Prime) (hb : 5 < l) :
    ∃ t : ℕ, t ≤ 2 ∧ ¬ l ∣ (p+6*(p%5+5*t))*(p+12*(p%5+5*t)) := by
  have no : ¬ l ∣ 120 := by
    intro hd
    rw [show 120 = (2:ℕ)^3*3*5 by rfl] at hd
    rcases hl.dvd_mul.mp hd with hd | hd
    · rcases hl.dvd_mul.mp hd with hd | hd
      · have := Nat.le_of_dvd (by decide : 0 < 2) (hl.dvd_of_dvd_pow hd)
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 3) hd
        omega
    · have := Nat.le_of_dvd (by decide : 0 < 5) hd
      omega
  have clash {a b : ℕ} (ha : l ∣ a) (hb : l ∣ b)
      (e : b-a=30 ∨ b-a=60 ∨ b-a=120) : False := by
    apply no
    refine (Nat.dvd_sub hb ha).trans ?_
    rcases e with h|h|h <;> rw [h] <;> decide
  by_contra h
  have fail (t : ℕ) (ht : t ≤ 2) :
      l ∣ p+6*(p%5+5*t) ∨ l ∣ p+12*(p%5+5*t) := by
    apply hl.dvd_mul.mp
    exact Classical.byContradiction fun hh => h ⟨t,ht,hh⟩
  rcases fail 0 (by decide) with a|b
  · rcases fail 1 (by decide) with c|d
    · exact clash a c (by omega)
    rcases fail 2 (by decide) with e|f
    · exact clash a e (by omega)
    · exact clash d f (by omega)
  · rcases fail 1 (by decide) with c|d
    · rcases fail 2 (by decide) with e|f
      · exact clash c e (by omega)
      · exact clash b f (by omega)
    · exact clash b d (by omega)

end OMA.P_oeis_a240087_local

theorem OMA.solution : OMA.R_oeis_a240087_R1_H1_R1.H2 := by
  intro p hb hp hr
  have h5 : ¬ 5 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h
    omega
  constructor
  · intro l hl
    change ∃ t : ℕ, t ≤ 2 ∧ ¬ l ∣ (p+6*(p%5+5*t))*(p+12*(p%5+5*t))
    by_cases hg : 5 < l
    · exact OMA.P_oeis_a240087_local.big_test hl hg
    refine ⟨0,by decide,?_⟩
    intro hd
    have hcases : l=2 ∨ l=3 ∨ l=5 := by
      interval_cases l <;> first | omega | exact absurd hl (by decide)
    rcases hl.dvd_mul.mp hd with hh|hh <;>
      rcases hcases with rfl|rfl|rfl <;> omega
  · intro t
    change 0 < p%5+5*t ∧ ¬ (p - 6*(p%5+5*t)).Prime
    refine ⟨by omega,?_⟩
    by_cases h : 6*(p%5+5*t) < p
    · exact pred_composite (ell:=5) (by decide) h (by omega) (by omega)
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      exact Nat.not_prime_zero

