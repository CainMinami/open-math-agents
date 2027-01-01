import OMAReductions.R_oeis_a189025_R3
import Mathlib

/-!
# Reduction oeis-a189025.R3.H1.R1

Split at `m = 1000`. `H1` is the finite range `m ≤ 1000`, proved below as `H1_holds`: for every
`1 ≤ m ≤ 1000` the kernel finds `d < 128` with `m ^ 2 + d` prime and below `(m + 1) ^ 2`, primality
checked by odd trial division up to the square root (sound by `Nat.minFac_sq_le_self`). `H2` is the
open tail `1000 < m`.
-/

namespace OMA.R_oeis_a189025_R3_H1_R1

/-- Odd trial division up to the square root. -/
private def tp (v : ℕ) : Bool :=
  v % 2 == 1 && decide (3 ≤ v) && (List.range (Nat.sqrt v / 2)).all (fun i => v % (2 * i + 3) != 0)

/-- Primality test: `2`, or odd trial division. -/
private def isP (v : ℕ) : Bool := v == 2 || tp v

/-- Some `0 < d < 128` with `m * m + d` a prime below `(m + 1) * (m + 1)`. -/
private def good (m : ℕ) : Bool :=
  (List.range 128).any (fun d => decide (0 < d) && decide (m * m + d < (m + 1) * (m + 1)) &&
    isP (m * m + d))

private theorem tp_sound {v : ℕ} (h : tp v = true) : v.Prime := by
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

private theorem isP_sound {v : ℕ} (h : isP v = true) : v.Prime := by
  simp only [isP, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact Nat.prime_two
  · exact tp_sound h

private theorem good_sound {m : ℕ} (h : good m = true) :
    ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2 := by
  simp only [good, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, _, ⟨hd, hlt⟩, hp⟩ := h
  refine ⟨m * m + d, isP_sound hp, ?_, ?_⟩
  · rw [pow_two]; omega
  · rw [pow_two]; exact hlt

set_option maxHeartbeats 4000000 in
theorem chunk0 : ∀ i < 100, good (i + 0 + 1) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk1 : ∀ i < 100, good (i + 100 + 1) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk2 : ∀ i < 100, good (i + 200 + 1) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk3 : ∀ i < 100, good (i + 300 + 1) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk4 : ∀ i < 100, good (i + 400 + 1) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk5 : ∀ i < 100, good (i + 500 + 1) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk6 : ∀ i < 100, good (i + 600 + 1) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk7 : ∀ i < 100, good (i + 700 + 1) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk8 : ∀ i < 100, good (i + 800 + 1) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk9 : ∀ i < 100, good (i + 900 + 1) = true := by
  decide +kernel

private theorem all_good : ∀ i < 1000, good (i + 1) = true := by
  intro i hi
  if h0 : i < 100 then
    have := chunk0 (i - 0) (by omega)
    rwa [show i - 0 + 0 + 1 = i + 1 by omega] at this
  else if h1 : i < 200 then
    have := chunk1 (i - 100) (by omega)
    rwa [show i - 100 + 100 + 1 = i + 1 by omega] at this
  else if h2 : i < 300 then
    have := chunk2 (i - 200) (by omega)
    rwa [show i - 200 + 200 + 1 = i + 1 by omega] at this
  else if h3 : i < 400 then
    have := chunk3 (i - 300) (by omega)
    rwa [show i - 300 + 300 + 1 = i + 1 by omega] at this
  else if h4 : i < 500 then
    have := chunk4 (i - 400) (by omega)
    rwa [show i - 400 + 400 + 1 = i + 1 by omega] at this
  else if h5 : i < 600 then
    have := chunk5 (i - 500) (by omega)
    rwa [show i - 500 + 500 + 1 = i + 1 by omega] at this
  else if h6 : i < 700 then
    have := chunk6 (i - 600) (by omega)
    rwa [show i - 600 + 600 + 1 = i + 1 by omega] at this
  else if h7 : i < 800 then
    have := chunk7 (i - 700) (by omega)
    rwa [show i - 700 + 700 + 1 = i + 1 by omega] at this
  else if h8 : i < 900 then
    have := chunk8 (i - 800) (by omega)
    rwa [show i - 800 + 800 + 1 = i + 1 by omega] at this
  else if h9 : i < 1000 then
    have := chunk9 (i - 900) (by omega)
    rwa [show i - 900 + 900 + 1 = i + 1 by omega] at this
  else omega

/-- The finite range `m ≤ 1000`. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 1000 → ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2

/-- The open tail `1000 < m`. -/
def H2 : Prop := ∀ m : ℕ, 1000 < m → ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2

theorem H1_holds : H1 := by
  intro m h1 hle
  apply good_sound
  have := all_good (m - 1) (by omega)
  rwa [show m - 1 + 1 = m by omega] at this

theorem main : H1 → H2 → OMA.R_oeis_a189025_R3.H1 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 1000
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_oeis_a189025_R3_H1_R1
