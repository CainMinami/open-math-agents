import OMAStatements.S_oeis_a134546_c2
import Mathlib

/-
Part 1 is Bertrand's postulate: for n >= 3 the lower end T(n-1,2) is at least 1 and at most half
of T(n,1), so the prime that Bertrand gives above T(n-1,2) is still at most T(n,1). Part 2 is
Daniel Hoying's theorem in OEIS A134546 (Jul 08 2020): with q = n / k the closed form
2*T(n,k) = q*(2n+2-(q+1)k) gives a factorisation as soon as q >= 3. The faithful hypothesis
k + 2 <= n, which part 1 uses at k = 1, is chalu72's correction in upstream issue 116511.
-/

namespace OMA.P_oeis_a134546_c2

open OMA.S_oeis_a134546_c2

/-- The closed form of the triangle, written without subtraction. -/
lemma closed (k : ℕ) (hk : 1 ≤ k) :
    ∀ n : ℕ, 2 * T n k + (n / k) * (n / k + 1) * k = (n / k) * (2 * n + 2) := by
  intro n
  induction n with
  | zero => simp [T]
  | succ n ih =>
    have hstep : T (n + 1) k = T n k + (n + 1) / k := by
      unfold T
      rw [Finset.sum_range_succ]
    have hmono : n / k ≤ (n + 1) / k := Nat.div_le_div_right (by omega)
    have hup : (n + 1) / k ≤ n / k + 1 := by
      have h1 : (n + 1) / k ≤ (n + k) / k := Nat.div_le_div_right (by omega)
      have h2 : (n + k) / k = n / k + 1 := Nat.add_div_right n (by omega)
      omega
    rcases (by omega : (n + 1) / k = n / k ∨ (n + 1) / k = n / k + 1) with hq | hq
    · rw [hstep, hq]
      calc 2 * (T n k + n / k) + n / k * (n / k + 1) * k
          = (2 * T n k + n / k * (n / k + 1) * k) + 2 * (n / k) := by ring
        _ = n / k * (2 * n + 2) + 2 * (n / k) := by rw [ih]
        _ = n / k * (2 * (n + 1) + 2) := by ring
    · have hle : (n / k + 1) * k ≤ n + 1 := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp (by omega : n / k + 1 ≤ (n + 1) / k)
        omega
      have hlt : n < (n / k + 1) * k :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mp (by omega)
      have hnk : (n / k + 1) * k = n + 1 := by omega
      have h2 : 2 * n + 2 = 2 * ((n / k + 1) * k) := by omega
      have h3 : 2 * (n + 1) + 2 = 2 * ((n / k + 1) * k) + 2 := by omega
      rw [hstep, hq]
      refine Nat.add_right_cancel (m := n / k * (n / k + 1) * k) ?_
      calc 2 * (T n k + (n / k + 1)) + (n / k + 1) * (n / k + 1 + 1) * k
              + n / k * (n / k + 1) * k
          = (2 * T n k + n / k * (n / k + 1) * k)
              + (2 * (n / k + 1) + (n / k + 1) * (n / k + 2) * k) := by ring
        _ = n / k * (2 * n + 2) + (2 * (n / k + 1) + (n / k + 1) * (n / k + 2) * k) := by rw [ih]
        _ = n / k * (2 * ((n / k + 1) * k))
              + (2 * (n / k + 1) + (n / k + 1) * (n / k + 2) * k) := by rw [h2]
        _ = (n / k + 1) * (2 * ((n / k + 1) * k) + 2) + n / k * (n / k + 1) * k := by ring
        _ = (n / k + 1) * (2 * (n + 1) + 2) + n / k * (n / k + 1) * k := by rw [h3]

/-- Part 1: Selcoe's interval for the column `k = 1`. -/
lemma part_one : ∀ n : ℕ, 3 ≤ n → ∃ p : ℕ, p.Prime ∧ T (n - 1) 2 ≤ p ∧ p ≤ T n 1 := by
  intro n hn
  have hn1 : n - 1 + 1 = n := by omega
  have hlow : T (n - 1) 2 = ∑ j ∈ Finset.range n, j / 2 := by
    unfold T
    rw [hn1]
  have hpos : 1 ≤ T (n - 1) 2 := by
    rw [hlow]
    have hmem : (2 : ℕ) ∈ Finset.range n := Finset.mem_range.2 (by omega)
    have := Finset.single_le_sum (f := fun j : ℕ => j / 2) (fun i _ => Nat.zero_le _) hmem
    simpa using this
  have hhigh : T n 1 = ∑ j ∈ Finset.range (n + 1), j := by
    unfold T
    simp
  have hhalf : 2 * T (n - 1) 2 ≤ T n 1 := by
    have h1 : ∑ j ∈ Finset.range n, 2 * (j / 2) ≤ ∑ j ∈ Finset.range n, j :=
      Finset.sum_le_sum (fun i _ => by omega)
    have h2 : ∑ j ∈ Finset.range n, j ≤ ∑ j ∈ Finset.range (n + 1), j :=
      Finset.sum_le_sum_of_subset (by simp)
    rw [hlow, hhigh, Finset.mul_sum]
    exact le_trans h1 h2
  obtain ⟨p, hp, hp1, hp2⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (T (n - 1) 2) (Nat.one_le_iff_ne_zero.mp hpos)
  exact ⟨p, hp, le_of_lt hp1, le_trans hp2 hhalf⟩

/-- Part 2: Hoying's theorem. -/
lemma part_two :
    ∀ n k : ℕ, 1 ≤ k → 3 * k ≤ n → ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ T n k = u * v := by
  intro n k hk hn
  have hq3 : 3 ≤ n / k := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by omega)
  have hqk : n / k * k ≤ n := Nat.div_mul_le_self n k
  have hsplit : (n / k + 1) * k = n / k * k + k := by ring
  have hbound : (n / k + 1) * k ≤ 2 * n + 2 := by omega
  obtain ⟨S, hS⟩ : ∃ S : ℕ, (n / k + 1) * k + S = 2 * n + 2 := ⟨2 * n + 2 - (n / k + 1) * k, by omega⟩
  have hS4 : 4 ≤ S := by omega
  have hdist : n / k * (2 * n + 2) = n / k * ((n / k + 1) * k) + n / k * S := by
    rw [← hS]; ring
  have hassoc : n / k * (n / k + 1) * k = n / k * ((n / k + 1) * k) := by ring
  have hTS : 2 * T n k = n / k * S := by
    have hc := closed k hk n
    omega
  rcases Nat.even_or_odd S with ⟨s, hs⟩ | hSo
  · refine ⟨n / k, s, by omega, by omega, ?_⟩
    have hring : n / k * (s + s) = 2 * (n / k * s) := by ring
    rw [hs] at hTS
    omega
  · have hqe : Even (n / k) := by
      rcases Nat.even_or_odd (n / k) with h | h
      · exact h
      · exfalso
        obtain ⟨j, hj⟩ := h
        obtain ⟨i, hi⟩ := hSo
        have hodd : n / k * S = 2 * (2 * j * i + j + i) + 1 := by rw [hj, hi]; ring
        omega
    obtain ⟨m, hm⟩ := hqe
    refine ⟨m, S, by omega, by omega, ?_⟩
    have hring : (m + m) * S = 2 * (m * S) := by ring
    rw [hm] at hTS
    omega

end OMA.P_oeis_a134546_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a134546_c2.main :=
  ⟨OMA.P_oeis_a134546_c2.part_one, OMA.P_oeis_a134546_c2.part_two⟩
