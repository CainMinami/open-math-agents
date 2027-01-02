import OMAReductions.R_mo_315770_R1_H2_R3_H2_R1_H2_R1_H2_R1
open Finset
namespace ProperSum

def acc (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | k+1 => if n % k = 0 then acc n k + 1 / ((k : ℚ)+1) else acc n k

theorem acc_eq (n k : ℕ) :
    acc n k = ∑ e ∈ (range k).filter (· ∣ n), (1 : ℚ) / ((e : ℚ)+1) := by
  induction k with
  | zero => simp [acc]
  | succ k ih =>
    rw [acc, ih, sum_filter, sum_filter, sum_range_succ]
    by_cases h : k ∣ n <;> simp [← Nat.dvd_iff_mod_eq_zero, h]

-- The denominator test works for all 300 inputs, including primes.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem checked : ∀ i : Fin 300, (acc (301+i.val) (301+i.val)).den ≠ 301+i.val+1 := by
  decide +kernel

end ProperSum

open ProperSum in
theorem OMA.solution : OMA.R_mo_315770_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi h _ _
  have hn : ¬ n.Prime := fun p => h n 1 p (pow_one n).symm
  obtain ⟨x,y,hx,hy,e⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hn
  refine ⟨x,y,?_,?_,e.symm,n,by simp,?_⟩
  · by_contra! hle
    have := Nat.mul_le_mul_right y hle
    omega
  · by_contra! hle
    have := Nat.mul_le_mul_left x hle
    omega
  have he : n.divisors.erase n = (range n).filter (· ∣ n) := by
    ext d
    simp only [mem_erase, Nat.mem_divisors, mem_filter, mem_range]
    exact ⟨fun ⟨hne,hd,_⟩ => ⟨lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hne, hd⟩,
      fun ⟨hlt,hd⟩ => ⟨hlt.ne,hd,by omega⟩⟩
  rw [he, ← acc_eq]
  have hc := checked ⟨n-301, by omega⟩
  dsimp only at hc
  rwa [show 301+(n-301) = n by omega] at hc


