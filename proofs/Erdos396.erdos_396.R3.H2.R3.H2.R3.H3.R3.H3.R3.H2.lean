import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R3.H2 := by
  intro n p L hp hn hd
  have := Nat.le_of_dvd (by omega) hd
  have := Nat.lt_pow_self hp.one_lt (n := L)
  calc L = ∑ j ∈ Finset.Ico 1 (L + 1), 1 := by simp
    _ ≤ ∑ j ∈ Finset.Ico 1 (L + 1), (2 * n / p ^ j - 2 * (n / p ^ j)) :=
      Finset.sum_le_sum fun j hj => by
        have hj := Finset.mem_Ico.1 hj
        obtain ⟨c, hc⟩ := (pow_dvd_pow p (by omega : j ≤ L)).trans hd
        have hq := hp.two_le.trans (Nat.le_self_pow (by omega : j ≠ 0) p)
        obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by rcases c with _ | c <;> simp_all⟩
        generalize p ^ j = q at hq hc
        rw [Nat.div_eq_of_lt_le (k := 2 * d + 1) (by nlinarith) (by nlinarith),
          Nat.div_eq_of_lt_le (k := d) (by nlinarith) (by nlinarith)]
        omega
    _ ≤ _ := Finset.sum_le_sum_of_subset fun j hj => by simp only [Finset.mem_Ico] at *; omega
