import OMAStatements.S_oeis_a181381_c2
import Mathlib

open OMA.S_oeis_a181381_c2

private theorem test_correct (m k n : Nat) (hn : n < m^3) :
    test m k n = true ↔ rep k n := by
  induction k generalizing n with
  | zero => simp [test, rep]
  | succ k ih =>
    simp only [test, rep, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨a, _, ha, ht⟩
      have hb : n - a^3 < m^3 := by omega
      exact ⟨a, n - a^3, by omega, (ih _ hb).mp ht⟩
    · rintro ⟨a, b, hab, hr⟩
      have ha : a^3 ≤ n := by omega
      have hb : b < m^3 := by omega
      have ham : a < m := by
        by_contra! h
        have hp : m^3 ≤ a^3 := by gcongr
        omega
      have he : n - a^3 = b := by omega
      exact ⟨a, ham, ha, he ▸ (ih _ hb).mpr hr⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a181381_c2.main := by
  refine ⟨test_correct, ?_, ?_, ?_⟩
  · intro m n hn
    simp [needsFive, Bool.and_eq_true, test_correct m 5 n hn, test_correct m 4 n hn]
    rw [← test_correct m 4 n hn]
    cases test m 4 n <;> simp
  · decide
  · decide
