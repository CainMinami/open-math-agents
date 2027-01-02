import OMAStatements.S_mo_48669
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_48669.main := by
  intro f he p q hp hq h
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · right
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hdvd_p : (2 : ℤ) ∣ ((p : ℤ) - 1) := by
      rcases hp_odd with ⟨k, rfl⟩
      exact ⟨k, by push_cast; ring⟩
    have hsub : ((p : ℤ) - 1) ∣ (f.eval (p : ℤ) - f.eval 1) :=
      Polynomial.sub_dvd_eval_sub (p : ℤ) 1 f
    have hdvd_diff : (2 : ℤ) ∣ ((q : ℤ) - f.eval 1) := by
      rw [← h]
      exact dvd_trans hdvd_p hsub
    have hdvd_qZ : (2 : ℤ) ∣ (q : ℤ) := by
      have := dvd_add hdvd_diff he
      simpa using this
    have hdvd_q : 2 ∣ q := Int.ofNat_dvd.mp hdvd_qZ
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hdvd_q).symm
