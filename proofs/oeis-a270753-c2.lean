import OMAStatements.S_oeis_a270753_c2
import Mathlib
-- Upstream: lefttosolve statements/oeis-a270753-c2.lean (declaration OMA.S_oeis_a270753_c2.main)
-- Credit: @TataSatyaPratheek
-- Counterexample n = 90: p = 2 works (90 + 13 = 2 + 101) and 97 fails (r = 9), so a 90 = 101,
-- while totient 97 = 96 ≥ 89 gives inverseTotient 89 ≤ 97.

namespace OMA.A270753C2

theorem q_lower (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (h : 90 + r = 2 + q) : 98 ≤ q := by
  by_contra hc
  have h2 := hr.two_le
  have h97 : q ≠ 97 := by
    rintro rfl
    obtain rfl : r = 9 := by omega
    norm_num at hr
  have hq1 : 90 ≤ q := by omega
  have hq2 : q < 98 := by omega
  interval_cases q <;> first
    | exact absurd rfl h97
    | norm_num at hq

end OMA.A270753C2

open OMA.S_oeis_a270753_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270753_c2.main) := by
  intro h
  have hadm : admissible 90 2 101 :=
    ⟨by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  have h1 : firstPrime 90 = 2 := by
    have hne : ({p : ℕ | ∃ q : ℕ, admissible 90 p q}).Nonempty := ⟨2, 101, hadm⟩
    apply le_antisymm
    · exact Nat.sInf_le ⟨101, hadm⟩
    · obtain ⟨q, hp, -⟩ := Nat.sInf_mem hne
      exact hp.two_le
  have h2 : 98 ≤ a 90 := by
    have hne : ({q : ℕ | admissible 90 (firstPrime 90) q}).Nonempty := ⟨101, by rw [h1]; exact hadm⟩
    obtain ⟨-, hq, -, r, hr, hs⟩ := Nat.sInf_mem hne
    have hs' : 90 + r = 2 + a 90 := by rw [← h1]; exact hs
    exact OMA.A270753C2.q_lower _ r hq hr hs'
  have h3 : inverseTotient 89 ≤ 97 := by
    apply Nat.sInf_le
    show 89 ≤ Nat.totient 97
    rw [Nat.totient_prime (by norm_num)]
    norm_num
  have e : a 90 = inverseTotient 89 := h 90 (by norm_num)
  omega
