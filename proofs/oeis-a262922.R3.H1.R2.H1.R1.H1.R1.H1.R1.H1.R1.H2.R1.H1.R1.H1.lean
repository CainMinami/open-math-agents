import OMAReductions.R_oeis_a262922_R3_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open OMA.S_oeis_a262922

namespace SparseAdd

variable {R u N : ℕ}

def Sparse (R u N : ℕ) : Prop :=
  ∀ n ≥ N, (sequence R u n).gcd (n+2) ≠ 1 ∨ sequence R u (n+2) ≤ sequence R u (n+1)

def Adds (R u n : ℕ) : Prop := (sequence R u n).gcd (n+2) = 1

lemma grow {n : ℕ} (h : Adds R u n) :
    sequence R u (n+1) = sequence R u n + (n+2) + R := by
  unfold Adds at h
  rw [OMA.S_oeis_a262922.sequence.eq_2 R u n, if_pos h]

lemma apart (hs : Sparse R u N) {n : ℕ} (hn : N ≤ n) (ha : Adds R u n) :
    ¬ Adds R u (n+1) := by
  intro hb
  have h := (hs n hn).resolve_left (not_not.mpr ha)
  have hg := grow hb
  rw [show n+1+1=n+2 by omega] at hg
  omega

lemma pos (hu : 0 < u) (n : ℕ) : 0 < sequence R u n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [OMA.S_oeis_a262922.sequence.eq_2 R u n]
    split
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))

lemma advance (R u n : ℕ) :
    sequence R u (n+1) ≤ sequence R u n + (n+2) + R := by
  rw [OMA.S_oeis_a262922.sequence.eq_2 R u n]
  split
  · exact le_rfl
  · exact (Nat.div_le_self _ _).trans (by omega)

lemma halve {n : ℕ} (h : Nat.gcd (sequence R u n) (n+2) ≠ 1) :
    2 * sequence R u (n+1) ≤ sequence R u n := by
  have hpos := Nat.gcd_pos_of_pos_right (sequence R u n) (show 0 < n+2 by omega)
  rw [OMA.S_oeis_a262922.sequence.eq_2 R u n, if_neg h]
  exact (Nat.mul_le_mul_right _ (show 2 ≤ Nat.gcd (sequence R u n) (n+2) by omega)).trans
    (Nat.mul_div_le _ _)


lemma bounded (hs : Sparse R u N) :
    ∃ C : ℕ, R + 4 ≤ C ∧ ∀ n ≥ N, sequence R u n ≤ 2*n + 2*C ∧
      (Adds R u n → sequence R u n ≤ n+C) := by
  let C := sequence R u N + R + 4
  refine ⟨C, by unfold C; omega, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => unfold C; omega
  | succ n hn ih =>
    by_cases h : Adds R u n
    · have h1 := grow h
      have h2 := ih.2 h
      have h3 := apart hs hn h
      have : R + 4 ≤ C := by unfold C; omega
      exact ⟨by omega, fun hh => (h3 hh).elim⟩
    · have h1 := halve (n := n) h
      exact ⟨by omega,fun _ => by omega⟩

lemma largeOutput {n : ℕ} (h : ¬ Adds R u n)
    (hb : sequence R u n < 3 * sequence R u (n+1)) :
    sequence R u n = 2 * sequence R u (n+1) := by
  let d := (sequence R u n).gcd (n+2)
  have hv : d * sequence R u (n+1) = sequence R u n := by
    unfold Adds at h
    rw [OMA.S_oeis_a262922.sequence.eq_2 R u n, if_neg h]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hp : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  change d ≠ 1 at h
  by_cases he : d = 2
  · rw [he] at hv
    exact hv.symm
  · have := Nat.mul_le_mul_right (sequence R u (n+1)) (show 3 ≤ d by omega)
    omega

lemma forceAdd {n C : ℕ} (hb : sequence R u n ≤ 2*n + 2*C)
    (ha : n + C < sequence R u (n+1)) : Adds R u n := by
  by_contra h
  have := halve (n := n) h
  omega

lemma block {n t : ℕ} (ht : 1 < t) (ha : Adds R u n)
    (h₁ : t ∣ n+2) (h₂ : t ∣ sequence R u n) : False := by
  have h := Nat.dvd_gcd h₂ h₁
  unfold Adds at ha
  rw [ha] at h
  have := Nat.le_of_dvd (show 0 < 1 by decide) h
  omega

lemma multiples {p x : ℕ} (hp : 0 < x) (hd : p ∣ x) (hx : x < 3*p) :
    x = p ∨ x = 2*p := by
  obtain ⟨c,rfl⟩ := hd
  by_cases hl : 3 ≤ c
  · have := Nat.mul_le_mul_left p hl
    omega
  interval_cases c <;> simp_all [mul_comm]

lemma primeStep {n C : ℕ} (hs : Sparse R u N) (hu : 0 < u) (hR : 4 ≤ R)
    (hc : R + 4 ≤ C)
    (hb : ∀ m ≥ N, sequence R u m ≤ 2*m + 2*C ∧
      (Adds R u m → sequence R u m ≤ m+C))
    (hn : n ≥ N + 10*C) (hp : Nat.Prime (n+6))
    (hr : R-2 ∣ n+5) (ht : 3 ∣ n+5) : Adds R u (n+1+1+1+1) := by
  have b0 := (hb n (by omega)).1
  have b1 := (hb (n+1) (by omega)).1
  have b2 := (hb (n+1+1) (by omega)).1
  have b3 := (hb (n+1+1+1) (by omega)).1
  have b4 := (hb (n+1+1+1+1) (by omega)).1
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right (sequence R u (n+1+1+1+1)) _) with h|h
  · exact h
  have hd := Nat.gcd_dvd_left (sequence R u (n+1+1+1+1)) (n+6)
  rw [h] at hd
  exfalso
  rcases multiples (pos hu (n+1+1+1+1)) hd (by omega) with he|he
  · have d3 : ¬ Adds R u (n+1+1+1) := by
      intro h3
      have := grow h3
      omega
    have e3 := largeOutput d3 (by omega)
    have h2 := forceAdd b2 (by omega)
    have e2 := grow h2
    have d1 : ¬ Adds R u (n+1) := fun ha => apart hs (by omega) ha h2
    have e1 := largeOutput d1 (by omega)
    have h0 := forceAdd b0 (by omega)
    have e0 := grow h0
    exact block (t := 3) (by decide) h0 (by omega) (by omega)
  · have h3 := forceAdd b3 (by omega)
    have e3 := grow h3
    apply block (t := R-2) (by omega) h3 hr
    have hsum : sequence R u (n+1+1+1) + (R-2) = n+5 := by omega
    rw [← hsum] at hr
    have := Nat.dvd_sub hr (dvd_refl (R-2))
    rwa [Nat.add_sub_cancel] at this

end SparseAdd

theorem OMA.solution : OMA.R_oeis_a262922_R3_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro R u N hR hu hs
  obtain ⟨C, hc, hb⟩ := SparseAdd.bounded (R := R) (u := u) (N := N) hs
  refine ⟨N + 10*C + 4, ?_⟩
  intro n hn hp hr ht
  obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4, by omega⟩
  exact SparseAdd.primeStep (n := m) hs hu hR hc hb (by omega) hp hr ht

