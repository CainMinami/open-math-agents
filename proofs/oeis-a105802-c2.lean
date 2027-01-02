import OMAStatements.S_oeis_a105802_c2

open OMA.S_oeis_a105802_c2

private theorem countOdd (m : ℕ) (hm : m ≠ 0) (ho : ¬ 2 ∣ m) :
    c m = m.divisors.card := by
  have he : {d : ℕ | d ∣ Nat.fib m ∧ ∃ j, Nat.fib j = d} =
      ↑(m.divisors.image Nat.fib) := by
    ext d
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, j, rfl⟩
      exact ⟨Nat.gcd j m, ⟨Nat.gcd_dvd_right _ _, hm⟩,
        (Nat.fib_gcd j m).trans (Nat.gcd_eq_left hd)⟩
    · rintro ⟨j, ⟨hj, _⟩, rfl⟩
      exact ⟨Nat.fib_dvd j m hj, j, rfl⟩
  have strict : StrictMonoOn Nat.fib (↑m.divisors : Set ℕ) := by
    intro i hi j hj hij
    have ne : j ≠ 2 := fun h => ho (h ▸ (Nat.mem_divisors.mp hj).1)
    by_cases h : 2 ≤ i
    · exact (Nat.fib_lt_fib h).mpr hij
    · have hi' : 0 < i := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hi).1 (Nat.pos_of_ne_zero hm)
      exact lt_of_le_of_lt (Nat.fib_mono (show i ≤ 2 by omega))
        ((Nat.fib_lt_fib (by decide : 2 ≤ 2)).mpr (by omega))
  unfold c
  rw [he, Set.ncard_coe_finset, Finset.card_image_of_injOn strict.injOn]

private theorem countExample : c 99225 = 45 := by
  rw [countOdd _ (by decide) (by decide)]
  change (Nat.divisors (3^4 * 5^2 * 7^2)).card = 45
  rw [Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime (3^4 * 5^2) (7^2)),
      Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime (3^4) (5^2)),
      Nat.divisors_prime_pow (by decide : Nat.Prime 3),
      Nat.divisors_prime_pow (by decide : Nat.Prime 5),
      Nat.divisors_prime_pow (by decide : Nat.Prime 7)]
  simp only [Finset.card_map, Finset.card_range]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a105802_c2.main) := by
  intro h
  have bound : a 45 ≤ 99225 :=
    Nat.sInf_le (s := {m : ℕ | 1 ≤ m ∧ c m = 45}) (m := 99225) ⟨by decide, countExample⟩
  have eq : a 45 = 3 * 2^22 := h 22 (by decide)
  rw [eq] at bound
  exact (by decide : ¬ 3 * 2^22 ≤ (99225 : ℕ)) bound
