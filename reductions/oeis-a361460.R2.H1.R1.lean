import OMAReductions.R_oeis_a361460_R2
import Mathlib

/-!
# Reduction oeis-a361460.R2.H1.R1

Split at `p = 10000`. `H1` is the finite range `p ≤ 10000`, proved below as `H1_holds`: for every
odd `n ≤ 10001` the kernel finds `k < 64` with `k * n - 1` prime and below `n ^ 2`, primality
checked by odd trial division up to the square root (sound by `Nat.minFac_sq_le_self`). `H2` is
the open tail `10000 < p`.
-/

namespace OMA.R_oeis_a361460_R2_H1_R1

/-- Odd trial division up to the square root. -/
private def tp (v : ℕ) : Bool :=
  v % 2 == 1 && decide (3 ≤ v) && (List.range (Nat.sqrt v / 2)).all (fun i => v % (2 * i + 3) != 0)

/-- Primality test: `2`, or odd trial division. -/
private def isP (v : ℕ) : Bool := v == 2 || tp v

/-- Some `k < 64` with `k * n - 1` a prime below `n * n`. -/
private def good (n : ℕ) : Bool :=
  (List.range 64).any (fun k => decide (1 ≤ k * n) && decide (k * n - 1 < n * n) && isP (k * n - 1))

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

private theorem good_sound {n : ℕ} (h : good n = true) :
    ∃ q : ℕ, q.Prime ∧ q < n ^ 2 ∧ n ∣ q + 1 := by
  simp only [good, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, ⟨hk, hlt⟩, hp⟩ := h
  refine ⟨k * n - 1, isP_sound hp, by rw [pow_two]; exact hlt, ⟨k, ?_⟩⟩
  rw [Nat.sub_add_cancel hk, Nat.mul_comm]

set_option maxHeartbeats 4000000 in
theorem chunk0 : ∀ i < 250, good (2 * (i + 0) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk1 : ∀ i < 250, good (2 * (i + 250) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk2 : ∀ i < 250, good (2 * (i + 500) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk3 : ∀ i < 250, good (2 * (i + 750) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk4 : ∀ i < 250, good (2 * (i + 1000) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk5 : ∀ i < 250, good (2 * (i + 1250) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk6 : ∀ i < 250, good (2 * (i + 1500) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk7 : ∀ i < 250, good (2 * (i + 1750) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk8 : ∀ i < 250, good (2 * (i + 2000) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk9 : ∀ i < 250, good (2 * (i + 2250) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk10 : ∀ i < 250, good (2 * (i + 2500) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk11 : ∀ i < 250, good (2 * (i + 2750) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk12 : ∀ i < 250, good (2 * (i + 3000) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk13 : ∀ i < 250, good (2 * (i + 3250) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk14 : ∀ i < 250, good (2 * (i + 3500) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk15 : ∀ i < 250, good (2 * (i + 3750) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk16 : ∀ i < 250, good (2 * (i + 4000) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk17 : ∀ i < 250, good (2 * (i + 4250) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk18 : ∀ i < 250, good (2 * (i + 4500) + 3) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk19 : ∀ i < 250, good (2 * (i + 4750) + 3) = true := by
  decide +kernel

private theorem all_good : ∀ i < 5000, good (2 * i + 3) = true := by
  intro i hi
  if h0 : i < 250 then
    have := chunk0 (i - 0) (by omega)
    rwa [show i - 0 + 0 = i by omega] at this
  else if h1 : i < 500 then
    have := chunk1 (i - 250) (by omega)
    rwa [show i - 250 + 250 = i by omega] at this
  else if h2 : i < 750 then
    have := chunk2 (i - 500) (by omega)
    rwa [show i - 500 + 500 = i by omega] at this
  else if h3 : i < 1000 then
    have := chunk3 (i - 750) (by omega)
    rwa [show i - 750 + 750 = i by omega] at this
  else if h4 : i < 1250 then
    have := chunk4 (i - 1000) (by omega)
    rwa [show i - 1000 + 1000 = i by omega] at this
  else if h5 : i < 1500 then
    have := chunk5 (i - 1250) (by omega)
    rwa [show i - 1250 + 1250 = i by omega] at this
  else if h6 : i < 1750 then
    have := chunk6 (i - 1500) (by omega)
    rwa [show i - 1500 + 1500 = i by omega] at this
  else if h7 : i < 2000 then
    have := chunk7 (i - 1750) (by omega)
    rwa [show i - 1750 + 1750 = i by omega] at this
  else if h8 : i < 2250 then
    have := chunk8 (i - 2000) (by omega)
    rwa [show i - 2000 + 2000 = i by omega] at this
  else if h9 : i < 2500 then
    have := chunk9 (i - 2250) (by omega)
    rwa [show i - 2250 + 2250 = i by omega] at this
  else if h10 : i < 2750 then
    have := chunk10 (i - 2500) (by omega)
    rwa [show i - 2500 + 2500 = i by omega] at this
  else if h11 : i < 3000 then
    have := chunk11 (i - 2750) (by omega)
    rwa [show i - 2750 + 2750 = i by omega] at this
  else if h12 : i < 3250 then
    have := chunk12 (i - 3000) (by omega)
    rwa [show i - 3000 + 3000 = i by omega] at this
  else if h13 : i < 3500 then
    have := chunk13 (i - 3250) (by omega)
    rwa [show i - 3250 + 3250 = i by omega] at this
  else if h14 : i < 3750 then
    have := chunk14 (i - 3500) (by omega)
    rwa [show i - 3500 + 3500 = i by omega] at this
  else if h15 : i < 4000 then
    have := chunk15 (i - 3750) (by omega)
    rwa [show i - 3750 + 3750 = i by omega] at this
  else if h16 : i < 4250 then
    have := chunk16 (i - 4000) (by omega)
    rwa [show i - 4000 + 4000 = i by omega] at this
  else if h17 : i < 4500 then
    have := chunk17 (i - 4250) (by omega)
    rwa [show i - 4250 + 4250 = i by omega] at this
  else if h18 : i < 4750 then
    have := chunk18 (i - 4500) (by omega)
    rwa [show i - 4500 + 4500 = i by omega] at this
  else if h19 : i < 5000 then
    have := chunk19 (i - 4750) (by omega)
    rwa [show i - 4750 + 4750 = i by omega] at this
  else omega

/-- The finite range `p ≤ 10000`. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ 10000 → ∃ q : ℕ, q.Prime ∧ q < p^2 ∧ p ∣ q+1

/-- The open tail `10000 < p`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 10000 < p → ∃ q : ℕ, q.Prime ∧ q < p^2 ∧ p ∣ q+1

theorem H1_holds : H1 := by
  intro p hp h3 hle
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with e | e
    · omega
    · exact e
  apply good_sound
  have := all_good ((p - 3) / 2) (by omega)
  rwa [show 2 * ((p - 3) / 2) + 3 = p by omega] at this

theorem main : H1 → H2 → OMA.R_oeis_a361460_R2.H1 := by
  intro h1 h2 p hp h3
  by_cases hle : p ≤ 10000
  · exact h1 p hp h3 hle
  · exact h2 p hp (by omega)

end OMA.R_oeis_a361460_R2_H1_R1
