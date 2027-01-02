import OMAReductions.R_oeis_a182145_c2_R1_H2_R1
import Mathlib

namespace A182145H2
open OMA.S_oeis_a182145_c2

theorem prime_eq_of_count {m k : ℕ} (hm : m.Prime) (hc : Nat.count Nat.Prime m = k) :
    prime k = m := by
  have h := Nat.nth_count hm
  rw [hc] at h
  exact h

theorem prime_one : prime 1 = 3 :=
  prime_eq_of_count (by norm_num) (by decide)

theorem prime_two : prime 2 = 5 :=
  prime_eq_of_count (by norm_num) (by decide)

theorem prime_three : prime 3 = 7 :=
  prime_eq_of_count (by norm_num) (by decide)

theorem gap_one : gap 1 = 2 := by
  unfold gap
  rw [prime_two, prime_one]

theorem gap_two : gap 2 = 2 := by
  unfold gap
  rw [prime_three, prime_two]

theorem a_one : a 1 = 0 := by
  unfold a
  rw [gap_one, gap_two]
  exact Nat.xor_self 2

end A182145H2

theorem OMA.solution : OMA.R_oeis_a182145_c2_R1_H2_R1.H2 := by
  intro N hN
  unfold OMA.S_oeis_a182145_c2.freq
  have h : 0 < ((Finset.range N).filter (fun n => OMA.S_oeis_a182145_c2.a n = 0)).card :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      A182145H2.a_one⟩⟩
  omega
