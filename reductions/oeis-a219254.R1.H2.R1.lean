import OMAReductions.R_oeis_a219254_R1
import Mathlib

/-!
# Reduction oeis-a219254.R1.H2.R1

Split at `m = 40000`. `H1` is the finite range `m ≤ 40000`, proved below as `H1_holds`: for each
such `m ≠ 77` the kernel finds a prime `q < 240` with `m - 4 * q` prime, primality being checked
by trial division by odd `d ≤ √v` (sound by `Nat.minFac_sq_le_self`), or `v = 2`. `H2` is the
open tail `40000 < m`.
-/

namespace OMA.R_oeis_a219254_R1_H2_R1

/-- Odd trial division up to the square root. -/
private def tp (v : ℕ) : Bool :=
  v % 2 == 1 && decide (3 ≤ v) && (List.range (Nat.sqrt v / 2)).all (fun i => v % (2 * i + 3) != 0)

/-- Primality test: `2`, or odd trial division. -/
private def isP (v : ℕ) : Bool := v == 2 || tp v

/-- Some `q < 240` with `4 * q < m`, `q` and `m - 4 * q` passing the test. -/
private def good (m : ℕ) : Bool :=
  (List.range 240).any (fun q => decide (4 * q < m) && isP q && isP (m - 4 * q))

/-- The table entry: `m = 77`, or a representation exists. -/
private def ok (m : ℕ) : Bool := m == 77 || good m

/-- The finite range `m ≤ 40000`. -/
def H1 : Prop :=
  ∀ m : ℕ, 9 < m → m % 4 = 3 → m ≠ 77 → m ≤ 40000 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + 4 * q

/-- The open tail `40000 < m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 40000 < m → m % 4 = 3 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + 4 * q

theorem tp_sound {v : ℕ} (h : tp v = true) : v.Prime := by
  simp only [tp, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hodd, h3⟩, h⟩ := h
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < v) hn
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  have hd := Nat.minFac_dvd v
  have hle : v.minFac ≤ Nat.sqrt v := Nat.le_sqrt.mpr (by nlinarith [hs])
  have h2 : v.minFac ≠ 2 := by
    intro e; rw [e] at hd; omega
  have hge := hp.two_le
  have hpodd : v.minFac % 2 = 1 := by
    rcases hp.eq_two_or_odd with e | e
    · exact absurd e h2
    · exact e
  have key := h ((v.minFac - 3) / 2) (by omega)
  rw [show 2 * ((v.minFac - 3) / 2) + 3 = v.minFac by omega] at key
  exact key (Nat.mod_eq_zero_of_dvd hd)

theorem isP_sound {v : ℕ} (h : isP v = true) : v.Prime := by
  simp only [isP, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact Nat.prime_two
  · exact tp_sound h

set_option maxHeartbeats 4000000 in
theorem chunk0 : ∀ i < 1000, ok (4 * (i + 0) + 11) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk1 : ∀ i < 1000, ok (4 * (i + 1000) + 11) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk2 : ∀ i < 1000, ok (4 * (i + 2000) + 11) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk3 : ∀ i < 1000, ok (4 * (i + 3000) + 11) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk4 : ∀ i < 1000, ok (4 * (i + 4000) + 11) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk5 : ∀ i < 1000, ok (4 * (i + 5000) + 11) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk6 : ∀ i < 1000, ok (4 * (i + 6000) + 11) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk7 : ∀ i < 1000, ok (4 * (i + 7000) + 11) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk8 : ∀ i < 1000, ok (4 * (i + 8000) + 11) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk9 : ∀ i < 998, ok (4 * (i + 9000) + 11) = true := by
  decide +kernel

theorem table (i : ℕ) (hi : i < 9998) : ok (4 * i + 11) = true := by
  rcases Nat.lt_or_ge i 1000 with h0 | h0
  · have := chunk0 (i - 0) (by omega)
    rwa [show i - 0 + 0 = i by omega] at this
  rcases Nat.lt_or_ge i 2000 with h1 | h1
  · have := chunk1 (i - 1000) (by omega)
    rwa [show i - 1000 + 1000 = i by omega] at this
  rcases Nat.lt_or_ge i 3000 with h2 | h2
  · have := chunk2 (i - 2000) (by omega)
    rwa [show i - 2000 + 2000 = i by omega] at this
  rcases Nat.lt_or_ge i 4000 with h3 | h3
  · have := chunk3 (i - 3000) (by omega)
    rwa [show i - 3000 + 3000 = i by omega] at this
  rcases Nat.lt_or_ge i 5000 with h4 | h4
  · have := chunk4 (i - 4000) (by omega)
    rwa [show i - 4000 + 4000 = i by omega] at this
  rcases Nat.lt_or_ge i 6000 with h5 | h5
  · have := chunk5 (i - 5000) (by omega)
    rwa [show i - 5000 + 5000 = i by omega] at this
  rcases Nat.lt_or_ge i 7000 with h6 | h6
  · have := chunk6 (i - 6000) (by omega)
    rwa [show i - 6000 + 6000 = i by omega] at this
  rcases Nat.lt_or_ge i 8000 with h7 | h7
  · have := chunk7 (i - 7000) (by omega)
    rwa [show i - 7000 + 7000 = i by omega] at this
  rcases Nat.lt_or_ge i 9000 with h8 | h8
  · have := chunk8 (i - 8000) (by omega)
    rwa [show i - 8000 + 8000 = i by omega] at this
  have := chunk9 (i - 9000) (by omega)
  rwa [show i - 9000 + 9000 = i by omega] at this

theorem H1_holds : H1 := by
  intro m hlo hmod h77 hle
  have hg := table ((m - 11) / 4) (by omega)
  rw [show 4 * ((m - 11) / 4) + 11 = m by omega] at hg
  simp only [ok, Bool.or_eq_true, beq_iff_eq, h77, false_or, good, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨q, -, ⟨hq, h1⟩, h2⟩ := hg
  exact ⟨m - 4 * q, q, isP_sound h2, isP_sound h1, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a219254_R1.H2 := by
  intro h1 h2 m hm hmod h77
  by_cases hle : m ≤ 40000
  · exact h1 m hm hmod h77 hle
  · exact h2 m (by omega) hmod

end OMA.R_oeis_a219254_R1_H2_R1
