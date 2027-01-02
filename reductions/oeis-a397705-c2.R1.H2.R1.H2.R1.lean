import OMAReductions.R_oeis_a397705_c2_R1_H2_R1

/-!
# Reduction oeis-a397705-c2.R1.H2.R1.H2.R1

Threshold split of step `oeis-a397705-c2.R1.H2.R1.H2` (m ≢ 1 mod 4) at `m = 11000`.
`H1` is the finite range `1000 < m ≤ 11000`, proved below as `H1_holds`: for each such `m`
the kernel searches `q` upward from `m / 3` and certifies `q` and `m - 2 q` prime by
`Nat.minFac`, with `m - 2 q ≤ q`. `H2` is the open range `m > 11000`.
-/

namespace OMA.R_oeis_a397705_c2_R1_H2_R1_H2_R1

open OMA.S_oeis_a397705_c2

/-- A certified witness q for m. -/
private def check (m q : ℕ) : Bool :=
  2 ≤ q && 2 * q + 2 ≤ m && m - 2 * q ≤ q && q.minFac == q && (m - 2 * q).minFac == m - 2 * q

/-- Search q, q + 1, ... with fuel . -/
private def srch (m q : ℕ) : ℕ → Bool
  | 0 => false
  | f + 1 => check m q || srch m (q + 1) f

/-- Search upward from m / 3. -/
private def good (m : ℕ) : Bool := srch m (m / 3) (m / 6 + 2)

private theorem exists_of_srch (m : ℕ) : ∀ f q : ℕ, srch m q f = true → ∃ q', check m q' = true
  | 0, _, h => by simp [srch] at h
  | f + 1, q, h => by
    simp only [srch, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨q, h⟩
    · exact exists_of_srch m f (q + 1) h

private theorem not_exc_of_good (m : ℕ) (h : good m = true) : ¬ IsException m := by
  rintro ⟨-, -, hne⟩
  obtain ⟨q, hc⟩ := exists_of_srch m _ _ h
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨h2, hle⟩, hpq⟩, hq⟩, hp⟩ := hc
  exact hne ⟨q, Finset.mem_Icc.mpr ⟨h2, by omega⟩,
    ⟨Nat.prime_def_minFac.mpr ⟨h2, hq⟩, Nat.prime_def_minFac.mpr ⟨by omega, hp⟩⟩, hpq⟩

set_option maxHeartbeats 4000000 in
private theorem chunk0 : ∀ i < 500, good (1003 + 4 * i) = true := by
  set_option maxRecDepth 100000 in decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk1 : ∀ i < 500, good (3003 + 4 * i) = true := by
  set_option maxRecDepth 100000 in decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk2 : ∀ i < 500, good (5003 + 4 * i) = true := by
  set_option maxRecDepth 100000 in decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk3 : ∀ i < 500, good (7003 + 4 * i) = true := by
  set_option maxRecDepth 100000 in decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk4 : ∀ i < 500, good (9003 + 4 * i) = true := by
  set_option maxRecDepth 100000 in decide +kernel

private theorem good_res (m : ℕ) (h1 : 1003 ≤ m) (h2 : m ≤ 10999) (hr : m % 4 = 3) :
    good m = true := by
  rcases Nat.lt_or_ge m 3003 with g | g
  · have t := chunk0 ((m - 1003) / 4) (by omega)
    rwa [show 1003 + 4 * ((m - 1003) / 4) = m by omega] at t
  rcases Nat.lt_or_ge m 5003 with g | g
  · have t := chunk1 ((m - 3003) / 4) (by omega)
    rwa [show 3003 + 4 * ((m - 3003) / 4) = m by omega] at t
  rcases Nat.lt_or_ge m 7003 with g | g
  · have t := chunk2 ((m - 5003) / 4) (by omega)
    rwa [show 5003 + 4 * ((m - 5003) / 4) = m by omega] at t
  rcases Nat.lt_or_ge m 9003 with g | g
  · have t := chunk3 ((m - 7003) / 4) (by omega)
    rwa [show 7003 + 4 * ((m - 7003) / 4) = m by omega] at t
  have t := chunk4 ((m - 9003) / 4) (by omega)
  rwa [show 9003 + 4 * ((m - 9003) / 4) = m by omega] at t

/-- The finite range `1000 < m ≤ 11000`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1000 < m → m ≤ 11000 → m % 4 ≠ 1 → ¬ IsException m

/-- The open range `m > 11000`. -/
def H2 : Prop :=
  ∀ m : ℕ, 11000 < m → m % 4 ≠ 1 → ¬ IsException m

theorem H1_holds : H1 := by
  intro m hlo hhi hc
  by_cases he : m % 2 = 0
  · rintro ⟨-, hodd, -⟩
    omega
  exact not_exc_of_good m (good_res m (by omega) (by omega) (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a397705_c2_R1_H2_R1.H2 := by
  intro h1 h2 m hm hc
  by_cases hle : m ≤ 11000
  · exact h1 m hm hle hc
  · exact h2 m (by omega) hc

end OMA.R_oeis_a397705_c2_R1_H2_R1_H2_R1