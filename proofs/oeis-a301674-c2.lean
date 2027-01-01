import OMAStatements.S_oeis_a301674_c2

open OMA.S_oeis_a301674_c2

namespace OMA.P_oeis_a301674_c2

def B (t : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), ((k : ℤ) + t) * (-1) ^ (n - k) * (Nat.choose k (n - k) : ℤ)

def U (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * (Nat.choose k (n - k) : ℤ)

lemma affine (t : ℤ) (n : ℕ) : B t n = A076118 n + t * U n := by
  unfold B A076118 U
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)

lemma Brec (t : ℤ) (n : ℕ) :
    B t (n + 2) = B (t + 1) (n + 1) - B (t + 1) n := by
  have h :
      (∑ k ∈ Finset.range (n + 1),
        (((k + 1 : ℕ) : ℤ) + t) * (-1) ^ (n + 2 - (k + 1)) *
          (Nat.choose (k + 1) (n + 2 - (k + 1)) : ℤ)) =
      ∑ k ∈ Finset.range (n + 1),
        (((k : ℤ) + (t + 1)) * (-1) ^ (n + 1 - k) * (Nat.choose k (n + 1 - k) : ℤ) -
          ((k : ℤ) + (t + 1)) * (-1) ^ (n - k) * (Nat.choose k (n - k) : ℤ)) := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    simp only [Finset.mem_range] at hk
    have h₁ : n + 2 - (k + 1) = n + 1 - k := by omega
    have h₂ : n + 1 - k = (n - k) + 1 := by omega
    simp only [h₁, Nat.choose_succ_succ', Nat.cast_add, h₂, pow_succ, Nat.cast_one]
    ring
  unfold B
  rw [Finset.sum_range_succ' _ (n + 2), Finset.sum_range_succ _ (n + 1), h]
  conv_rhs => lhs; rw [Finset.sum_range_succ]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  have hz : Nat.choose 0 (n + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [hz, Nat.add_assoc]
  <;> ring

lemma AUrec (n : ℕ) :
    A076118 (n + 2) = A076118 (n + 1) - A076118 n + U (n + 1) - U n := by
  have h := Brec 0 n
  simp only [affine, zero_add, zero_mul, add_zero, one_mul] at h
  linear_combination h

lemma Urec (n : ℕ) : U (n + 2) = U (n + 1) - U n := by
  have h₁ := Brec 0 n
  have h₂ := Brec 1 n
  simp only [affine, zero_add, zero_mul, add_zero, one_mul] at h₁ h₂
  linear_combination h₂ - h₁

lemma Arec (n : ℕ) :
    A076118 (n + 4) + A076118 n =
      2 * A076118 (n + 3) - 3 * A076118 (n + 2) + 2 * A076118 (n + 1) := by
  have h₁ := AUrec (n + 2)
  have h₂ := AUrec (n + 1)
  have h₃ := Urec (n + 1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h₁ h₂ h₃
  linear_combination h₁ - h₂ + AUrec n + h₃ - Urec n

def D (n : ℕ) : ℤ := (-1) ^ n * A076118 (n + 1)

lemma Drec (n : ℕ) :
    D (n + 4) + 2 * D (n + 3) + 3 * D (n + 2) + 2 * D (n + 1) + D n = 0 := by
  have h := Arec (n + 1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h
  simp only [D, Nat.add_assoc, Nat.reduceAdd, pow_add]
  linear_combination (-1 : ℤ)^n * h

def F (n : ℕ) : ℤ :=
  40 * ((n + 2 : ℕ) : ℤ) - 18 * (-1) ^ (n + 2) - 6 * D (n + 2) +
    6 * A049347 (n + 2) - 4 * A049347 (n + 1)

lemma Frec (n : ℕ) :
    F (n + 7) = -F (n + 6) + 2 * F (n + 4) + 2 * F (n + 3) - F (n + 1) - F n := by
  have h₁ := Drec (n + 5)
  have h₂ := Drec (n + 4)
  have h₃ := Drec (n + 3)
  have h₄ := Drec (n + 2)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h₁ h₂ h₃ h₄
  simp only [F, Nat.add_assoc, Nat.reduceAdd, Nat.cast_add, Nat.cast_ofNat, pow_add,
    A049347, Nat.add_mod n, Nat.reduceMod]
  linear_combination -6 * (h₁ - h₂ - h₃ + h₄)

lemma closed (n : ℕ) : 9 * a (n + 2) = F n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 7
    · interval_cases n <;> decide +kernel
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      have h₁ := ih (m + 6) (by omega)
      have h₂ := ih (m + 4) (by omega)
      have h₃ := ih (m + 3) (by omega)
      have h₄ := ih (m + 1) (by omega)
      have h₅ := ih m (by omega)
      have ha : a (m + 9) =
          -a (m + 8) + 2 * a (m + 6) + 2 * a (m + 5) - a (m + 3) - a (m + 2) := by
        rw [a]
      simp only [Nat.add_assoc, Nat.reduceAdd] at h₁ h₂ h₃ h₄ ⊢
      rw [ha, Frec]
      linear_combination -h₁ + 2 * h₂ + 2 * h₃ - h₄ - h₅

end OMA.P_oeis_a301674_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a301674_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  open OMA.P_oeis_a301674_c2 in
  simpa only [F, D, show m + 2 - 1 = m + 1 by omega, mul_assoc] using closed m
