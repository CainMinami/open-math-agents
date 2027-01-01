import OMAStatements.S_oeis_a087554_c2
import Mathlib

namespace GapS
open OMA.S_oeis_a087554_c2

lemma first (n : ℕ) (hn : 1 ≤ n) : IsLeast {k : ℕ | n ≤ k ∧ (n * k + 1).Prime} (a n) := by
  have hne : {k : ℕ | n ≤ k ∧ (n * k + 1).Prime}.Nonempty := by
    obtain ⟨p, hp, hlt, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := n) (n * n + 1) (by omega)
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hp.one_lt.le).1 hmod.symm
    have e : n * k + 1 = p := by have := hp.one_lt; omega
    refine ⟨k, ?_, by rw [e]; exact hp⟩
    have : n * n < n * k := by omega
    exact (lt_of_mul_lt_mul_left this (by omega)).le
  exact ⟨Nat.sInf_mem hne, fun k hk => Nat.sInf_le hk⟩

lemma second (n : ℕ) (hn : 2 ≤ n) :
    {r : ℕ | 1 ≤ r ∧ ∀ S : ℕ, n * r < S → S < n * (r + 1) → ¬ (n * S + 1).Prime}.Infinite := by
  set M := ∏ i ∈ Finset.range n, (n * i + 1) with hM
  have hpos : 0 < M := Finset.prod_pos fun i _ => by omega
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => M * (t + 1)) ?_ ?_
  · intro x y h
    have := Nat.eq_of_mul_eq_mul_left hpos h
    omega
  · intro t
    have hr : 0 < M * (t + 1) := by positivity
    refine ⟨hr, fun S h1 h2 hp => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt h1
    have hi : i + 1 < n := by
      have e : n * (M * (t + 1) + 1) = n * (M * (t + 1)) + n := by ring
      simp only [e] at h2
      omega
    have hd : (n * (i + 1) + 1) ∣ M := Finset.dvd_prod_of_mem (fun i => n * i + 1) (Finset.mem_range.2 hi)
    have hd2 : (n * (i + 1) + 1) ∣ n * (n * (M * (t + 1)) + i + 1) + 1 := by
      have e : n * (n * (M * (t + 1)) + i + 1) + 1 = M * (n * n * (t + 1)) + (n * (i + 1) + 1) := by ring
      rw [e]
      exact Dvd.dvd.add (hd.mul_right _) (dvd_refl _)
    have hlt : 0 < n * (n * (M * (t + 1))) := by positivity
    rcases (Nat.dvd_prime hp).1 hd2 with h | h
    · have : 0 < n * (i + 1) := by positivity
      omega
    · have e : n * (n * (M * (t + 1)) + i + 1) + 1 = n * (n * (M * (t + 1))) + (n * (i + 1) + 1) := by ring
      omega

end GapS

theorem OMA.solution : type_of% @OMA.S_oeis_a087554_c2.main := ⟨GapS.first, GapS.second⟩
