import OMAReductions.R_OeisA237720_conjecture_2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Reduction OeisA237720.conjecture_2.R1.H2.R1.H2.R1.H1.R1

Split at `q = 8000`. `H1` is the finite range `q ≤ 8000`, proved below as `H1_holds`: for each
`11 ≤ q ≤ 8000` the kernel finds `0 < g < 100` with `2 * g ^ 3 ≤ q ^ 2` and `q + g` prime (odd
trial division up to the square root, sound by `Nat.minFac_sq_le_self`). The next prime `s`
after `q` is then at most `q + g`. `H2` is the open tail `8000 < q`.
-/

namespace OMA.R_OeisA237720_conjecture_2_R1_H2_R1_H2_R1_H1_R1

/-- Odd trial division up to the square root. -/
private def tp (v : ℕ) : Bool :=
  v % 2 == 1 && decide (3 ≤ v) && (List.range (Nat.sqrt v / 2)).all (fun i => v % (2 * i + 3) != 0)

/-- Some `0 < g < 100` with `2 * g ^ 3 ≤ q ^ 2` and `q + g` passing the test. -/
private def good (q : ℕ) : Bool :=
  (List.range 100).any (fun g => decide (0 < g) && decide (2 * g ^ 3 ≤ q ^ 2) && tp (q + g))

/-- The finite range `q ≤ 8000`. -/
def H1 : Prop :=
  ∀ q s : ℕ, q.Prime → 11 ≤ q → q ≤ 8000 → s.Prime → q < s →
    (∀ t : ℕ, q < t → t < s → ¬ t.Prime) → 2 * (s - q)^3 ≤ q^2

/-- The open tail `8000 < q`. -/
def H2 : Prop :=
  ∀ q s : ℕ, q.Prime → 8000 < q → s.Prime → q < s →
    (∀ t : ℕ, q < t → t < s → ¬ t.Prime) → 2 * (s - q)^3 ≤ q^2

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


set_option maxHeartbeats 4000000 in
theorem chunk0 : ∀ i < 1000, good (i + 0 + 11) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk1 : ∀ i < 1000, good (i + 1000 + 11) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk2 : ∀ i < 1000, good (i + 2000 + 11) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk3 : ∀ i < 1000, good (i + 3000 + 11) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk4 : ∀ i < 1000, good (i + 4000 + 11) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk5 : ∀ i < 1000, good (i + 5000 + 11) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk6 : ∀ i < 1000, good (i + 6000 + 11) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chunk7 : ∀ i < 990, good (i + 7000 + 11) = true := by
  decide +kernel

theorem table (i : ℕ) (hi : i < 7990) : good (i + 11) = true := by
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
  have := chunk7 (i - 7000) (by omega)
  rwa [show i - 7000 + 7000 = i by omega] at this

theorem H1_holds : H1 := by
  intro q s _ h11 hle hs hqs hnext
  have hg := table (q - 11) (by omega)
  rw [show q - 11 + 11 = q by omega] at hg
  simp only [good, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hg
  obtain ⟨g, -, ⟨hg0, hcube⟩, hp⟩ := hg
  have hle' : s - q ≤ g := by
    by_contra hc
    exact hnext (q + g) (by omega) (by omega) (tp_sound hp)
  calc 2 * (s - q) ^ 3 ≤ 2 * g ^ 3 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hle' 3)
    _ ≤ q ^ 2 := hcube

theorem main : H1 → H2 → OMA.R_OeisA237720_conjecture_2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 q s hq h11 hs hqs hnext
  by_cases hle : q ≤ 8000
  · exact h1 q s hq h11 hle hs hqs hnext
  · exact h2 q s hq (by omega) hs hqs hnext

end OMA.R_OeisA237720_conjecture_2_R1_H2_R1_H2_R1_H1_R1
