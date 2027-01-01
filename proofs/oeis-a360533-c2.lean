import OMAStatements.S_oeis_a360533_c2

open OMA.S_oeis_a360533_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a360533_c2.main) := by
  intro h
  obtain ⟨p, hp, n, hn, he⟩ := (h 5 ⟨2, by norm_num⟩).nonempty
  change n + (n + (n + 5) - 2) * (n + (n + 5) - 1) / 2 = p at he
  have prod : (n + (n + 5) - 2) * (n + (n + 5) - 1) =
      2 * (2 * n ^ 2 + 7 * n + 6) := by
    rw [show n + (n + 5) - 2 = 2 * n + 3 by omega,
        show n + (n + 5) - 1 = 2 * n + 4 by omega]
    ring
  rw [prod, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at he
  have fac : p = 2 * ((n + 1) * (n + 3)) := by rw [← he]; ring
  have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (show 2 ∣ p from ⟨_, fac⟩)
  omega
