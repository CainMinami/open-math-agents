import OMAStatements.S_arxiv_2201_10878_c2
import Mathlib

namespace W2GV

/-- Splitting off the `k = 1` term of the divisor sum. -/
lemma split (m : ℕ) (N : ℕ → ℚ) (d : ℕ) (hd : 1 ≤ d) :
    ∑ k ∈ d.divisors, (k : ℚ) ^ m * N (d / k) =
      N d + ∑ k ∈ d.divisors.erase 1, (k : ℚ) ^ m * N (d / k) := by
  rw [← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.mpr (by omega))]
  simp

lemma small {d k : ℕ} (hd : 1 ≤ d) (hk : k ∈ d.divisors.erase 1) : d / k < d ∧ 1 ≤ d / k := by
  have hk1 : k ≠ 1 := Finset.ne_of_mem_erase hk
  have hkd := Nat.mem_divisors.mp (Finset.mem_of_mem_erase hk)
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hkd.1 (by omega)
  exact ⟨Nat.div_lt_self (by omega) (by omega),
    (Nat.one_le_div_iff hk0).mpr (Nat.le_of_dvd (by omega) hkd.1)⟩

lemma intS {q : ℚ} : (∃ z : ℤ, (z : ℚ) = q) ↔ q ∈ (⊥ : Subring ℚ) := by
  rw [Subring.mem_bot]

end W2GV

open W2GV in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_10878_c2.main := by
  intro m GW N hN
  refine ⟨fun N' hN' d => ?_, ⟨fun h d hd => ?_, fun h d => ?_⟩⟩
  · induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      have e := (hN' d hd).symm.trans (hN d hd)
      rw [split m N' d hd, split m N d hd] at e
      have : ∑ k ∈ d.divisors.erase 1, (k : ℚ) ^ m * N' (d / k) =
          ∑ k ∈ d.divisors.erase 1, (k : ℚ) ^ m * N (d / k) :=
        Finset.sum_congr rfl fun k hk => by
          rw [ih _ (small hd hk).1 (small hd hk).2]
      linarith
  · rw [intS, hN d hd]
    refine Subring.sum_mem _ fun k hk => Subring.mul_mem _ ?_ ?_
    · exact intS.1 ⟨(k : ℤ) ^ m, by push_cast; try rfl⟩
    · have hk0 : 0 < k := Nat.pos_of_mem_divisors hk
      have hkd := Nat.mem_divisors.mp hk
      exact intS.1 (h _ ((Nat.one_le_div_iff hk0).mpr (Nat.le_of_dvd (by omega) hkd.1)))
  · induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro hd
      have e := hN d hd
      rw [split m N d hd] at e
      have hNd : N d = GW d - ∑ k ∈ d.divisors.erase 1, (k : ℚ) ^ m * N (d / k) := by linarith
      rw [intS, hNd]
      refine Subring.sub_mem _ (intS.1 (h d hd)) (Subring.sum_mem _ fun k hk => Subring.mul_mem _ ?_ ?_)
      · exact intS.1 ⟨(k : ℤ) ^ m, by push_cast; try rfl⟩
      · exact intS.1 (ih _ (small hd hk).1 (small hd hk).2)
