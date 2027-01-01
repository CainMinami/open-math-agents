import OMAReductions.R_oeis_a064709_R2_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Neighbors of a number supported on 2 and 3

If p^k is such a neighbor, the two lifting formulas applied to
p^(2k) - 1 bound the smooth number by (p²-1) k. This rules out
k ≥ 3. For a square, the two consecutive half-factors must be
powers of 2 and 3. A second application of the 2-adic bound
rules out consecutive powers in the required range.
-/

private lemma liftTwo (p k u : ℕ) (hp : 1 < p) (ho : ¬ 2 ∣ p) (hk : 0 < k)
    (hd : 2^u ∣ p^(2*k)-1) : 2^u ∣ (p^2-1)*k := by
  have hb : 1 < p^2 := by nlinarith
  have hz : 1 < p^(2*k) := one_lt_pow₀ hp (by omega)
  have hu := (padicValNat_dvd_iff_le (by omega : p^(2*k)-1 ≠ 0)).mp hd
  have ht := padicValNat.pow_two_sub_one hp ho
    (by omega : 2*k ≠ 0) (even_two_mul k)
  have hs := padicValNat.pow_two_sub_one hp ho (by decide : 2 ≠ 0) even_two
  rw [padicValNat.mul (by decide) (by omega)] at ht
  rw [padicValNat_dvd_iff_le (by exact Nat.mul_ne_zero (by omega) (by omega) : (p^2-1)*k ≠ 0),
    padicValNat.mul (by omega) (by omega)]
  omega

private lemma liftThree (p k v : ℕ) (hp : 1 < p) (ht : ¬ 3 ∣ p) (hk : 0 < k)
    (hd : 3^v ∣ p^(2*k)-1) : 3^v ∣ (p^2-1)*k := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hb : 1 < p^2 := by nlinarith
  have hc : 3 ∣ p^2-1 := by
    have m : p^2 % 3 = 1 := by
      rw [Nat.pow_mod]
      rcases (show p%3 = 1 ∨ p%3 = 2 by omega) with h|h <;> rw [h]
    omega
  have hn : ¬ 3 ∣ p^2 := fun h => ht (Nat.prime_three.dvd_of_dvd_pow h)
  have hz : 1 < p^(2*k) := one_lt_pow₀ hp (by omega)
  have hv := (padicValNat_dvd_iff_le (by omega : p^(2*k)-1 ≠ 0)).mp hd
  rw [pow_mul] at hv
  have eq := padicValNat.pow_sub_pow (by decide : Odd 3) hb hc hn (by omega : k ≠ 0)
  rw [one_pow] at eq
  rw [padicValNat_dvd_iff_le (by exact Nat.mul_ne_zero (by omega) (by omega) : (p^2-1)*k ≠ 0),
    padicValNat.mul (by omega) (by omega), ← eq]
  exact hv

private lemma gapBound (p k : ℕ) (hp : 5 ≤ p) (hk : 3 ≤ k) :
    (p^2-1)*k + 1 < p^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hh := Nat.mul_le_mul_right (p^2) hp
    nlinarith [Nat.sub_le (p^2) 1]
  | succ k hk ih =>
    rw [pow_succ p k, Nat.mul_add, mul_one]
    have h1 := Nat.mul_le_mul_left (p^k) hp
    have h2 := Nat.mul_le_mul_left (p^2-1) hk
    omega

private lemma adjacent (u v : ℕ) (hv : 4 ≤ v)
    (he : 2^u+1 = 3^v ∨ 3^v+1 = 2^u) : False := by
  have hvp : 0 < 3^v := by positivity
  have hd : 2^u ∣ 3^(2*v)-1 := by
    have hsq : (3^v)^2-1 = (3^v+1)*(3^v-1) := by
      simpa using Nat.pow_two_sub_pow_two (3^v) 1
    rw [mul_comm 2 v, pow_mul, hsq]
    rcases he with h|h
    · exact dvd_mul_of_dvd_right (dvd_of_eq (by omega)) _
    · exact dvd_mul_of_dvd_left (dvd_of_eq h.symm) _
  have h := Nat.le_of_dvd (by positivity : 0 < (3^2-1)*v)
    (liftTwo 3 v u (by decide) (by decide) (by omega) hd)
  have growth : 8*v + 1 < 3^v := by
    clear he hd h hvp
    induction v, hv using Nat.le_induction with
    | base => decide
    | succ v _ ih => rw [pow_succ]; omega
  omega

private lemma splitProd (r s t v : ℕ) (hr : 1 < r) (hs : 1 < s)
    (ho : ¬ 2 ∣ r) (hv : 4 ≤ v) (he : r+1 = s ∨ s+1 = r)
    (hm : r*s = 2^t*3^v) : False := by
  have dr : r ∣ 3^v := by
    have C := ((Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm).pow_right t
    exact C.dvd_of_dvd_mul_left (by rw [← hm]; exact dvd_mul_right _ _)
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dr
  have h3 : 3 ∣ r := by
    rw [hi]
    exact dvd_pow_self _ (by intro h; simp [h] at hi; omega)
  have ds : s ∣ 2^t := by
    have C := ((Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬ 3 ∣ s)).symm).pow_right v
    exact C.dvd_of_dvd_mul_right (by rw [← hm]; exact dvd_mul_left _ _)
  have hrv := Nat.le_of_dvd (by positivity) dr
  have hst := Nat.le_of_dvd (by positivity) ds
  have er : r = 3^v := by nlinarith
  have es : s = 2^t := by nlinarith
  exact adjacent t v hv (by omega)

private lemma squareCase (p u v : ℕ) (hp : 5 ≤ p) (ho : ¬ 2 ∣ p)
    (hu : 5 ≤ u) (hv : 4 ≤ v) (he : p^2 = 2^u * 3^v + 1) : False := by
  let r := p/2
  have pr : p = 2*r + 1 := by unfold r; omega
  have hu' : 2^u = 4 * 2^(u-2) := by
    exact (congrArg (fun i : ℕ => (2:ℕ)^i) (show u = 2 + (u-2) by omega)).trans (pow_add _ _ _)
  have hm : r*(r+1) = 2^(u-2)*3^v := by
    rw [pr,hu'] at he
    nlinarith
  by_cases h : 2 ∣ r
  · exact splitProd (r+1) r (u-2) v (by omega) (by omega) (by omega)
      hv (by omega) (by rw [mul_comm]; exact hm)
  · exact splitProd r (r+1) (u-2) v (by omega) (by omega) h hv (by omega) hm

set_option maxHeartbeats 550000 in
theorem OMA.solution : OMA.R_oeis_a064709_R2_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro u v z hu hv hshape hpower
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff z).mp hpower
  have h4 : 4 ∣ 2^u*3^v :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ u by omega)) _
  have h3 : 3 ∣ 2^u*3^v :=
    dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have hpo : ¬ 2 ∣ p := fun d => by
    have : 2 ∣ p^k := dvd_pow d (by omega)
    omega
  have hpt : ¬ 3 ∣ p := fun d => by
    have : 3 ∣ p^k := dvd_pow d (by omega)
    omega
  have p5 : 5 ≤ p := by have := hp.two_le; omega
  by_cases h1 : k = 1
  · simpa [h1] using hp
  by_cases h2 : k = 2
  · subst k
    have m : p^2 % 4 = 1 := by
      rw [Nat.pow_mod]
      rcases (show p%4 = 1 ∨ p%4 = 3 by omega) with h|h <;> rw [h]
    exact (squareCase p u v p5 hpo hu hv (by omega)).elim
  have hd : 2^u * 3^v ∣ p^(2*k)-1 := by
    have hsq : (p^k)^2-1 = (p^k+1)*(p^k-1) := by
      simpa using Nat.pow_two_sub_pow_two (p^k) 1
    rw [mul_comm 2 k, pow_mul, hsq]
    rcases hshape with h|h
    · exact dvd_mul_of_dvd_left (dvd_of_eq h.symm) _
    · exact dvd_mul_of_dvd_right (dvd_of_eq (by omega)) _
  have dl := liftTwo p k u hp.one_lt hpo hk ((dvd_mul_right _ _).trans hd)
  have dr := liftThree p k v hp.one_lt hpt hk ((dvd_mul_left _ _).trans hd)
  have d := (Nat.coprime_pow_primes u v Nat.prime_two Nat.prime_three
    (by decide)).mul_dvd_of_dvd_of_dvd dl dr
  have pos : 0 < (p^2-1)*k := Nat.mul_pos (Nat.sub_pos_of_lt (by nlinarith)) hk
  have := Nat.le_of_dvd pos d
  have := gapBound p k p5 (by omega)
  omega
