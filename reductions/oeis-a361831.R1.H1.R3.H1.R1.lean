import OMAReductions.R_oeis_a361831_R1_H1_R3
import Mathlib

/-!
# Splitting the digit-pattern prime step of A361831 at d = 8

For 3 ≤ d ≤ 8 and each admissible c a kernel table gives a ≤ b ≤ d such that
p = c·10^d - 1 - 10^a - 10^b is prime (certified by Nat.minFac). This range is H1_holds.
The tail d > 8 is H2.
-/

namespace OMA.R_oeis_a361831_R1_H1_R3_H1_R1

/-- Exponents (a, b) indexed by (d - 3) * 9 + (c - 2). -/
private def W : List (ℕ × ℕ) := [(1,1),(0,0),(1,2),(1,2),(0,0),(3,3),(2,3),(0,0),(0,0),(1,1),(0,0),(1,1),(1,3),(0,0),(2,3),(1,1),(0,0),(2,3),(1,2),(0,0),(1,1),(1,1),(0,0),(2,3),(1,1),(0,0),(1,1),(1,1),(0,0),(2,3),(1,2),(0,0),(2,2),(1,5),(0,0),(1,2),(1,3),(0,0),(1,1),(3,3),(0,0),(2,2),(3,6),(0,0),(0,0),(1,2),(0,0),(3,4),(1,4),(0,0),(1,2),(2,2),(0,0),(2,4)]

private def ok (d c : ℕ) (w : ℕ × ℕ) : Bool :=
  c % 3 == 0 || (c == 10 && (d == 3 || d == 7)) ||
    (1 ≤ w.1 && w.1 ≤ w.2 && w.2 ≤ d && 10 ^ w.1 + 10 ^ w.2 + 3 ≤ c * 10 ^ d &&
      (c * 10 ^ d - 1 - 10 ^ w.1 - 10 ^ w.2).minFac == c * 10 ^ d - 1 - 10 ^ w.1 - 10 ^ w.2)

set_option maxHeartbeats 8000000 in
private theorem table : ∀ d < 9, 3 ≤ d → ∀ c < 11, 2 ≤ c →
    ok d c (W.getD ((d - 3) * 9 + (c - 2)) (0, 0)) = true := by
  set_option maxRecDepth 100000 in decide +kernel

/-- The finite range 3 ≤ d ≤ 8. -/
def H1 : Prop :=
  ∀ d c : ℕ, 3 ≤ d → d ≤ 8 → 2 ≤ c → c ≤ 10 → ¬3 ∣ c →
    (c = 10 → d ≠ 3 ∧ d ≠ 7) →
    ∃ a b p : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ d ∧ p.Prime ∧
      p + 1 + 10^a + 10^b = c*10^d

/-- The tail d > 8. -/
def H2 : Prop :=
  ∀ d c : ℕ, 8 < d → 2 ≤ c → c ≤ 10 → ¬3 ∣ c →
    (c = 10 → d ≠ 3 ∧ d ≠ 7) →
    ∃ a b p : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ d ∧ p.Prime ∧
      p + 1 + 10^a + 10^b = c*10^d

theorem H1_holds : H1 := by
  intro d c hd3 hd8 hc2 hc10 h3 h10
  have t := table d (by omega) hd3 c (by omega) hc2
  generalize W.getD ((d - 3) * 9 + (c - 2)) (0, 0) = w at t
  obtain ⟨a, b⟩ := w
  simp only [ok, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc,
    and_assoc] at t
  rcases t with t | ⟨t1, t2⟩ | ⟨ha, hab, hbd, hle, hp⟩
  · exact absurd (Nat.dvd_of_mod_eq_zero t) h3
  · rcases t2 with rfl | rfl <;> simp_all
  · refine ⟨a, b, c * 10 ^ d - 1 - 10 ^ a - 10 ^ b, ha, hab, hbd,
      Nat.prime_def_minFac.mpr ⟨by omega, hp⟩, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a361831_R1_H1_R3.H1 := by
  intro h1 h2 d c hd hc2 hc10 h3 h10
  by_cases hb : d ≤ 8
  · exact h1 d c hd hb hc2 hc10 h3 h10
  · exact h2 d c (by omega) hc2 hc10 h3 h10

end OMA.R_oeis_a361831_R1_H1_R3_H1_R1
