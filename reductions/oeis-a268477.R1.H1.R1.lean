import OMAReductions.R_oeis_a268477_R1
import Mathlib

/-!
# Comparing prime counts before primes of even binary weight

A single pass counts both classes of primes at every endpoint through 20000.
For larger endpoints the difference of the counts can fall only at primes
with even binary weight. At such a prime the preceding difference must be
strictly positive. This removes the parity restriction on the endpoint.
-/

namespace OMA.R_oeis_a268477_R1_H1_R1

open OMA.S_oeis_a268477
open scoped Classical

private def onesB (p : ℕ) : ℕ :=
  Nat.count (fun i => (p / 2 ^ i) % 2 = 1) 16

private def updateB (p a b : ℕ) : ℕ × ℕ :=
  if 2 ≤ p ∧ p.gcd (Nat.factorial (min (p-1) 200)) = 1 then
    if onesB p % 2 = 0 then (a+1,b) else (a,b+1)
  else (a,b)

private def walkB : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel+1, p, a, b =>
    let v := updateB p a b
    decide (v.1 ≤ v.2 ∨ p = 5 ∨ p = 6) && walkB fuel (p+1) v.1 v.2

private theorem tallyB (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Nat.card {p : ℕ | Nat.Prime p ∧ p ≤ m ∧ P p} =
      Nat.count (fun p => p.Prime ∧ P p) (m+1) := by
  rw [Nat.count_eq_card_filter_range]
  let S := (Finset.range (m+1)).filter (fun p => p.Prime ∧ P p)
  have e : {p : ℕ | Nat.Prime p ∧ p ≤ m ∧ P p} = (S : Set ℕ) := by
    ext p
    simp [S, and_assoc, and_comm, and_left_comm]
  change Nat.card (↥{p : ℕ | Nat.Prime p ∧ p ≤ m ∧ P p}) = S.card
  rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private theorem smallPrimeB {p k : ℕ} (hb : p ≤ k^2) :
    (2 ≤ p ∧ p.gcd (Nat.factorial (min (p-1) k)) = 1) ↔ p.Prime := by
  constructor
  · rintro ⟨hp, hg⟩
    by_contra he
    have hlt := (Nat.not_prime_iff_minFac_lt hp).mp he
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) he
    have hle : p.minFac ≤ k := by nlinarith [Nat.zero_le k]
    have hq := Nat.minFac_prime (by omega : p ≠ 1)
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p)
      (Nat.dvd_factorial hq.pos (le_min (show p.minFac ≤ p-1 by omega) hle))
    rw [hg] at hd
    exact hq.not_dvd_one hd
  · intro hp
    refine ⟨hp.two_le, (hp.coprime_iff_not_dvd.mpr ?_).gcd_eq_one⟩
    rw [hp.dvd_factorial]
    have := hp.two_le
    omega

private theorem bitsB (p : ℕ) (hp : p ≤ 40000) : onesB p = popcount p := by
  unfold onesB popcount
  rw [Nat.count_eq_card_filter_range]
  let S := (Finset.range 16).filter (fun i => (p / 2 ^ i) % 2 = 1)
  have eq : {i : ℕ | i ≤ p ∧ (p / 2 ^ i) % 2 = 1} = (S : Set ℕ) := by
    ext i
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range, Set.mem_ofPred_eq]
    have hs (h : (p / 2 ^ i) % 2 = 1) : 2 ^ i ≤ p := by
      by_contra! bad
      rw [Nat.div_eq_of_lt bad] at h
      simp at h
    constructor
    · rintro ⟨_, h⟩
      refine ⟨?_, h⟩
      by_contra! bad
      have hbig : 2^16 ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) bad
      have := hs h
      omega
    · rintro ⟨_, h⟩
      exact ⟨(Nat.lt_two_pow_self.trans_le (hs h)).le, h⟩
  change S.card = Nat.card (↥{i : ℕ | i ≤ p ∧ (p / 2 ^ i) % 2 = 1})
  rw [eq, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private noncomputable def E (n : ℕ) := Nat.count (fun p => p.Prime ∧ evil p) n
private noncomputable def O (n : ℕ) := Nat.count (fun p => p.Prime ∧ odious p) n

private theorem atB (n : ℕ) : pi_1 n = E (n+1) ∧ pi_2 n = O (n+1) :=
  ⟨tallyB n evil, tallyB n odious⟩

private theorem stepB (p : ℕ) (hp : p ≤ 40000) :
    updateB p (E p) (O p) = (E (p+1), O (p+1)) := by
  unfold updateB E O
  rw [Nat.count_succ, Nat.count_succ]
  simp only [smallPrimeB (show p ≤ 200^2 by omega), bitsB p hp, evil, odious]
  by_cases h : p.Prime
  · rcases (by omega : popcount p % 2 = 0 ∨ popcount p % 2 = 1) with e|e <;> simp [h, e]
  · simp [h]

private theorem walkB_spec (k p : ℕ) (hp : p+k ≤ 40001)
    (hw : walkB k p (E p) (O p) = true) :
    ∀ m : ℕ, p ≤ m → m < p+k → m ≠ 5 → m ≠ 6 → pi_1 m ≤ pi_2 m := by
  induction k generalizing p with
  | zero => intro m h1 h2; omega
  | succ k ih =>
    rw [walkB, stepB p (by omega)] at hw
    obtain ⟨here, more⟩ := Bool.and_eq_true_iff.mp hw
    intro m hlow hhigh h5 h6
    rcases eq_or_lt_of_le hlow with rfl | lt
    · rw [(atB p).1, (atB p).2]
      exact (of_decide_eq_true here).resolve_right (not_or_intro h5 h6)
    · exact ih (p+1) (by omega) more m lt (by omega) h5 h6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem tableB : walkB 20001 0 0 0 = true := by
  decide +kernel

/-- All endpoints in the initial interval, including odd endpoints. -/
def H1 : Prop :=
  ∀ m : ℕ, m ≤ 20000 → m ≠ 5 → m ≠ 6 → pi_1 m ≤ pi_2 m

/-- Strict excess immediately before each remaining prime of even binary weight. -/
def H2 : Prop :=
  ∀ p : ℕ, 20000 < p → p.Prime → evil p → pi_1 (p-1) < pi_2 (p-1)

theorem H1_holds : H1 := by
  intro m hm
  exact walkB_spec 20001 0 (by decide) tableB m (Nat.zero_le _) (by omega)

private theorem tailB (h1 : H1) (h2 : H2) (m : ℕ) (hm : 20000 ≤ m) :
    pi_1 m ≤ pi_2 m := by
  induction m, hm using Nat.le_induction with
  | base => exact h1 _ le_rfl (by decide) (by decide)
  | succ m hm ih =>
    rw [(atB m).1, (atB m).2] at ih
    rw [(atB (m+1)).1, (atB (m+1)).2]
    unfold E O at ih ⊢
    rw [Nat.count_succ _ (m+1), Nat.count_succ _ (m+1)]
    by_cases h : (m+1).Prime ∧ evil (m+1)
    · have ht := h2 (m+1) (by omega) h.1 h.2
      rw [Nat.add_sub_cancel, (atB m).1, (atB m).2] at ht
      unfold E O at ht
      rw [if_pos h]
      exact le_trans ht (Nat.le_add_right _ _)
    · rw [if_neg h, Nat.add_zero]
      exact le_trans ih (Nat.le_add_right _ _)

theorem main : H1 → H2 → OMA.R_oeis_a268477_R1.H1 := by
  intro h1 h2 m _ he
  rcases le_total m 20000 with hm|hm
  · exact h1 m hm he.1 he.2
  · exact tailB h1 h2 m hm

end OMA.R_oeis_a268477_R1_H1_R1

