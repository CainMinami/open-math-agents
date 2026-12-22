import OMAReductions.R_oeis_a369184_R1

open Classical
open OMA.S_oeis_a369184

private lemma ac1 : anagramCount 1 = 0 := by
  unfold anagramCount
  have hd1 : Nat.digits 10 1 = [1] := by decide
  rw [hd1, List.length_singleton, pow_one]
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun m _ => ?_))
  rintro ⟨han, hpf⟩
  unfold IsAnagram at han
  rw [hd1, List.perm_singleton] at han
  have hm1 : m = 1 := by
    calc m = Nat.ofDigits 10 (Nat.digits 10 m) := (Nat.ofDigits_digits 10 m).symm
      _ = Nat.ofDigits 10 [1] := by rw [han]
      _ = 1 := by decide
  subst hm1
  have h0 : (1 : ℕ).primeFactorsList = [] := Nat.primeFactorsList_one
  rw [h0] at hpf
  simp at hpf

private lemma ac8 : anagramCount 8 = 1 := by
  unfold anagramCount
  have hd8 : Nat.digits 10 8 = [8] := by decide
  rw [hd8, List.length_singleton, pow_one]
  have hpfl8 : (8 : ℕ).primeFactorsList.length = 3 := by
    change ArithmeticFunction.cardFactors 8 = 3
    rw [show (8 : ℕ) = 2 * (2 * 2) from rfl,
      ArithmeticFunction.cardFactors_mul (by omega) (by omega),
      ArithmeticFunction.cardFactors_mul (by omega) (by omega),
      ArithmeticFunction.cardFactors_apply_prime (by norm_num : Nat.Prime 2)]
  have hf : (Finset.range 10).filter (fun m => IsAnagram m 8 ∧ m.primeFactorsList.length = 3) = {8} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨_, han, _⟩
      unfold IsAnagram at han
      rw [hd8, List.perm_singleton] at han
      calc m = Nat.ofDigits 10 (Nat.digits 10 m) := (Nat.ofDigits_digits 10 m).symm
        _ = Nat.ofDigits 10 [8] := by rw [han]
        _ = 8 := by decide
    · rintro rfl
      exact ⟨by omega, List.Perm.refl _, hpfl8⟩
  rw [hf, Finset.card_singleton]

private lemma a_pos_of_witness {n k : ℕ} (hk : 0 < k) (hc : anagramCount k = n) : 0 < a n := by
  have hex : ∃ m : ℕ, 0 < m ∧ anagramCount m = n := ⟨k, hk, hc⟩
  unfold a
  rw [dif_pos hex]
  exact (Nat.find_spec hex).1

theorem OMA.solution : OMA.R_oeis_a369184_R1.H1 :=
  ⟨ac1, ac8, a_pos_of_witness (by omega) ac1, a_pos_of_witness (by omega) ac8⟩
