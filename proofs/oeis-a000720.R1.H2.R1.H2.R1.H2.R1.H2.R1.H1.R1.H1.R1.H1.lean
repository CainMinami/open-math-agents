import OMAReductions.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

namespace PrimeWindow

def indicator (a i : ℕ) : ℕ := if Nat.Prime (2*(a+i)+1) then 1 else 0

lemma count_prime (a k : ℕ) (ha : 31 < a) :
    Nat.primeCounting (2*(a+k)-1) ≤ Nat.primeCounting (2*a-1) +
      ∑ i ∈ Finset.range k, indicator a i := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have he : ¬ Nat.Prime (2*a) := by
      intro hp
      have := (Nat.dvd_prime hp).mp (show 2 ∣ 2*a by omega)
      omega
    have h₀ : Nat.primeCounting (2*a) = Nat.primeCounting (2*a-1) +
        if Nat.Prime (2*a) then 1 else 0 := by
      have h : Nat.primeCounting (2*a-1+1) = Nat.primeCounting (2*a-1) +
          if Nat.Prime (2*a-1+1) then 1 else 0 := Nat.count_succ Nat.Prime (2*a-1+1)
      rw [show 2*a-1+1=2*a by omega] at h
      exact h
    have h₁ : Nat.primeCounting (2*a+1) = Nat.primeCounting (2*a) +
        if Nat.Prime (2*a+1) then 1 else 0 := Nat.count_succ Nat.Prime (2*a+1)
    have hi := ih (a+1) (by omega)
    rw [show 2*(a+1)-1 = 2*a+1 by omega, h₁, h₀, if_neg he,
        Nat.add_zero, show a+1+k = a+(k+1) by omega, Nat.add_assoc] at hi
    have hs : (∑ i ∈ Finset.range (k+1), indicator a i) =
        (if Nat.Prime (2*a+1) then 1 else 0) + ∑ i ∈ Finset.range k, indicator (a+1) i := by
      rw [Finset.sum_range_succ', Nat.add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [indicator, show a+(i+1) = a+1+i by omega]
    rw [hs]
    exact hi


lemma prime_unit {a : ℕ} (ha : 37 < 2*a+1) (hp : Nat.Prime (2*a+1)) :
    Nat.gcd (2*a+1) 200560490130 = 1 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have h : 200560490130 ∣ Nat.factorial 31 := by decide +kernel
  have := hp.dvd_factorial.mp (dvd_trans hd h)
  omega

lemma transfer : ∀ x y k : ℕ, 65 < y → y%2 = 1 → Nat.Prime y → x+1 < 2*k →
    ∃ t < 100280245065, Nat.gcd (2*t+1) 200560490130 = 1 ∧
    ∃ r < 37, Nat.primeCounting (x+y) + 1 ≤ Nat.primeCounting y +
      ((Finset.range k).filter fun i => Nat.gcd (2*(t+i)+1) 200560490130 = 1 ∧
        (r+i)%37 ≠ 0).card := by
  intro x y k hy ho hp hk
  let a := y/2
  have he : 2*a+1 = y := by unfold a; omega
  let t := a%100280245065
  let r := (a+19)%37
  have eqg (i : ℕ) : Nat.gcd (2*(t+i)+1) 200560490130 =
      Nat.gcd (2*(a+i)+1) 200560490130 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm (2*(a+i)+1), Nat.gcd_rec 200560490130 (2*(a+i)+1)]
    congr 1
    unfold t
    omega
  have ht : Nat.gcd (2*t+1) 200560490130 = 1 := by
    simpa only [Nat.add_zero] using (eqg 0).trans
      (prime_unit (by omega) (by simpa only [Nat.add_zero, he] using hp))
  refine ⟨t, by unfold t; omega, ht, r, by unfold r; omega, ?_⟩
  have hcount : Nat.primeCounting y = Nat.primeCounting (2*a-1)+1 := by
    have h : Nat.primeCounting (2*a+1) = Nat.primeCounting (2*a) +
        if Nat.Prime (2*a+1) then 1 else 0 := Nat.count_succ Nat.Prime (2*a+1)
    rw [he, if_pos hp] at h
    have hn : ¬ Nat.Prime (2*a) := by
      intro hpa
      have := (Nat.dvd_prime hpa).mp (show 2 ∣ 2*a by omega)
      omega
    have h' : Nat.primeCounting (2*a-1+1) = Nat.primeCounting (2*a-1) +
        if Nat.Prime (2*a-1+1) then 1 else 0 := Nat.count_succ Nat.Prime (2*a-1+1)
    rw [show 2*a-1+1=2*a by omega, if_neg hn, Nat.add_zero] at h'
    rw [h, h']
  have hsubset : (∑ i ∈ Finset.range k, indicator a i) ≤
      ((Finset.range k).filter fun i => Nat.gcd (2*(t+i)+1) 200560490130 = 1 ∧
        (r+i)%37 ≠ 0).card := by
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold indicator
    split
    · rename_i h
      have hn : (r+i)%37 ≠ 0 := by
        intro hd
        have hdiv : 37 ∣ 2*(a+i)+1 := by unfold r at hd; omega
        have := (Nat.dvd_prime h).mp hdiv
        omega
      rw [if_pos ⟨(eqg i).trans (prime_unit (by omega) h), hn⟩]
    · exact Nat.zero_le _
  have hu : x+y ≤ 2*(a+k)-1 := by omega
  have hz := (Nat.monotone_primeCounting hu).trans (count_prime a k (by omega))
  omega

end PrimeWindow

theorem OMA.solution : OMA.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := PrimeWindow.transfer

