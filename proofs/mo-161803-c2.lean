import OMAStatements.S_mo_161803_c2
import Mathlib

namespace OPN161803

open ArithmeticFunction

theorem not_dvd_sigma_prime_pow (p e : ℕ) (hp : p.Prime) : ¬ p ∣ ArithmeticFunction.sigma 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ', pow_zero]
  intro h
  have h1 : p ∣ ∑ k ∈ Finset.range e, p ^ (k + 1) :=
    Finset.dvd_sum fun k _ => dvd_pow_self p (Nat.succ_ne_zero k)
  have := (Nat.dvd_add_right h1).mp h
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem sigma_dvd (n p : ℕ) (hn : Nat.Perfect n) (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p ^ n.factorization p) ∣ 2 * n := by
  have hn0 : 0 < n := hn.2
  have hcop : Nat.Coprime (p ^ n.factorization p) (n / p ^ n.factorization p) :=
    (Nat.coprime_ordCompl hp hn0.ne').pow_left _
  have h2n : ArithmeticFunction.sigma 1 n = 2 * n := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn0).1 hn
  have hmul : ArithmeticFunction.sigma 1 n = ArithmeticFunction.sigma 1 (p ^ n.factorization p) * ArithmeticFunction.sigma 1 (n / p ^ n.factorization p) := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop
  rw [← h2n, hmul]
  exact dvd_mul_right _ _

end OPN161803

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_161803_c2.main := by
  intro n hodd hn p hp _
  have hd := OPN161803.sigma_dvd n p hn hp
  refine ⟨hd, fun h4 => ?_, fun q hq hqd => ⟨?_, ?_⟩⟩
  · obtain ⟨k, hk⟩ := hodd
    obtain ⟨m, hm⟩ := dvd_trans h4 hd
    omega
  · rintro rfl
    exact OPN161803.not_dvd_sigma_prime_pow q _ hq hqd
  · rcases (Nat.Prime.dvd_mul hq).1 (dvd_trans hqd hd) with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h)
    · exact Or.inr h
