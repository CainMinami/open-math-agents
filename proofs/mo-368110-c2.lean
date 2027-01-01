import OMAStatements.S_mo_368110_c2
import Mathlib

namespace LehmerW3b

theorem odd_of (n : ℕ) (h1 : 1 < n) (hp : ¬ n.Prime) (hd : Nat.totient n ∣ n - 1) : Odd n := by
  by_contra ho
  rw [Nat.not_odd_iff_even] at ho
  have h2 : 2 < n := by
    rcases Nat.lt_or_ge 2 n with h | h
    · exact h
    · exfalso; have : n = 2 := by omega
      exact hp (this ▸ Nat.prime_two)
  have he : Even (Nat.totient n) := Nat.totient_even h2
  have : Even (n - 1) := he.two_dvd.trans hd |> even_iff_two_dvd.mpr
  obtain ⟨k, hk⟩ := ho
  obtain ⟨j, hj⟩ := this
  omega

theorem sqf_of (n : ℕ) (h1 : 1 < n) (hd : Nat.totient n ∣ n - 1) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have h1' : p ∣ Nat.totient (p ^ 2) := by
    rw [Nat.totient_prime_pow hp (by norm_num)]
    exact Dvd.dvd.mul_right (by simp) _
  have h2 : p ∣ n - 1 :=
    h1'.trans ((Nat.totient_dvd_of_dvd (by simpa [pow_two] using hpp)).trans hd)
  have h3 : p ∣ n := (Dvd.intro p rfl).trans hpp
  have h4 : p ∣ n - (n - 1) := Nat.dvd_sub h3 h2
  rw [show n - (n - 1) = 1 by omega] at h4
  exact hp.one_lt.ne' (Nat.dvd_one.mp h4)

theorem card_of (n : ℕ) (h1 : 1 < n) (hp : ¬ n.Prime) (hs : Squarefree n) :
    2 ≤ n.primeFactors.card := by
  set p := n.minFac
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hm1 : 1 < m := by
    rcases Nat.lt_or_ge 1 m with h | h
    · exact h
    · interval_cases m
      · omega
      · exact absurd (by rw [hm, mul_one]; exact hpp) hp
  set q := m.minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hne : p ≠ q := by
    intro h
    have : p * p ∣ n := by rw [hm]; exact Nat.mul_dvd_mul_left p (h ▸ hqm)
    exact hpp.one_lt.ne' (Nat.isUnit_iff.mp (hs p this))
  have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, Nat.minFac_dvd n, by omega⟩
  have hqn : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqp, hqm.trans ⟨p, by rw [hm, mul_comm]⟩, by omega⟩
  have : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have := Finset.card_le_card this
  rw [Finset.card_pair hne] at this
  exact this

end LehmerW3b

theorem OMA.solution : type_of% @OMA.S_mo_368110_c2.main := by
  intro n h1 hp hd
  have hs := LehmerW3b.sqf_of n h1 hd
  exact ⟨LehmerW3b.odd_of n h1 hp hd, hs, LehmerW3b.card_of n h1 hp hs⟩
