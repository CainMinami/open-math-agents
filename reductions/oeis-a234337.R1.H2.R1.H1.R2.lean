import OMAReductions.R_oeis_a234337_R1_H2_R1

namespace OMA.R_oeis_a234337_R1_H2_R1_H1_R2

open Finset

open scoped Classical

/-- Every positive multiple of z! lies on a surviving progression. -/
def H1 : Prop := ∀ b t z k p : ℕ, z.factorial ∣ k → p ∈ Icc 2 z → p.Prime →
  ¬ (¬ p ∣ b ∧ b^(k % (p-1)) + b^(t % (p-1)) ≡ 1 [MOD p])

/-- Identify the local forbidden pairs, including primes dividing the base. -/
def H2 : Prop := ∀ b k t p : ℕ, 2 ≤ b → 0 < k → 0 < t → p.Prime →
  (p ∣ b^k + b^t - 1 ↔ ¬ p ∣ b ∧ b^(k % (p-1)) + b^(t % (p-1)) ≡ 1 [MOD p])

/-- Total relative loss beyond some initial sieve level, grouping by the
first forbidden modulus and stopping each progression at the square root. -/
def H3 : Prop := ∀ b : ℕ, b = 2 ∨ b = 3 ∨ b = 4 → ∀ n : ℕ, 40 < n →
  let e (n k : ℕ) := (n-k).totient / 2
  let value (b n k : ℕ) := b^k + b^(e n k) - 1
  let hit (b k t p : ℕ) : Prop :=
    ¬ p ∣ b ∧ b^(k % (p-1)) + b^(t % (p-1)) ≡ 1 [MOD p]
  let sift (b n z : ℕ) :=
    (Icc 1 (n-3)).filter fun k => ∀ p ∈ Icc 2 z, p.Prime → ¬ hit b k (e n k) p
  let loss (b n p : ℕ) :=
    (sift b n (p-1)).filter fun k => p.Prime ∧ hit b k (e n k) p ∧ p^2 ≤ value b n k
  ∃ z : ℕ, 2 ≤ z ∧ z.factorial ≤ n-3 ∧
    (∑ p ∈ Ioc z (2*b^n), ((loss b n p).card : ℚ)) / (sift b n z).card < 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a234337_R1_H2_R1.H1 := by
  let e (n k : ℕ) := (n-k).totient / 2
  let value (b n k : ℕ) := b^k + b^(e n k) - 1
  let hit (b k t p : ℕ) : Prop :=
    ¬ p ∣ b ∧ b^(k % (p-1)) + b^(t % (p-1)) ≡ 1 [MOD p]
  let sift (b n z : ℕ) :=
    (Icc 1 (n-3)).filter fun k => ∀ p ∈ Icc 2 z, p.Prime → ¬ hit b k (e n k) p
  let loss (b n p : ℕ) :=
    (sift b n (p-1)).filter fun k => p.Prime ∧ hit b k (e n k) p ∧ p^2 ≤ value b n k
  have sift_iff (b n z k : ℕ) : k ∈ sift b n z ↔
      k ∈ Icc 1 (n-3) ∧ ∀ p ∈ Icc 2 z, p.Prime → ¬ hit b k (e n k) p := by
    simp only [sift, mem_filter]
  have loss_iff (b n p k : ℕ) : k ∈ loss b n p ↔
      k ∈ sift b n (p-1) ∧ p.Prime ∧ hit b k (e n k) p ∧ p^2 ≤ value b n k := by
    simp only [loss, mem_filter]
  intro prog localRule estimate b _ hb n hn
  have hb' : 2 ≤ b := by omega
  obtain ⟨z,_,hz,hest⟩ := estimate b hb n hn
  have hpos : (0 : ℚ) < (sift b n z).card := by
    have hh := card_pos.mpr (show (sift b n z).Nonempty from
      ⟨z.factorial,(sift_iff _ _ _ _).mpr ⟨mem_Icc.mpr ⟨Nat.factorial_pos _,hz⟩,
        fun p hp hprime => prog b (e n z.factorial) z _ p (dvd_refl _) hp hprime⟩⟩)
    exact_mod_cast hh
  change (∑ p ∈ Ioc z (2*b^n), ((loss b n p).card : ℚ)) / (sift b n z).card < 1 at hest
  rw [div_lt_iff₀ hpos, one_mul] at hest
  by_contra hnone
  have sub : sift b n z ⊆ (Ioc z (2*b^n)).biUnion (loss b n) := by
    intro k hk
    obtain ⟨hmem,havoid⟩ := (sift_iff _ _ _ _).mp hk
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hmem
    have ht : 0 < e n k := by
      have h := Nat.totient_pos.mpr (show 0 < n-k by omega)
      obtain ⟨u,hu⟩ := Nat.totient_even (show 2 < n-k by omega)
      unfold e
      omega
    have hsize : 2 ≤ value b n k := by
      have hk' := Nat.pow_le_pow_right (by omega : 0 < b) hk1
      rw [pow_one] at hk'
      have ht' : 0 < b^(e n k) := pow_pos (by omega) _
      unfold value
      omega
    have hub : value b n k ≤ 2*b^n := by
      have ht' : e n k ≤ n := by unfold e; have := Nat.totient_le (n-k); omega
      have hx := Nat.pow_le_pow_right (by omega : 0 < b) ht'
      have hy := Nat.pow_le_pow_right (by omega : 0 < b) (show k ≤ n by omega)
      unfold value
      omega
    have hcomp : ¬ (value b n k).Prime := fun h => hnone ⟨k,hk1,by omega,h⟩
    let p := (value b n k).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ value b n k := Nat.minFac_dvd _
    have hhit := (localRule b k _ p hb' hk1 ht hp).mp hd
    have hzp : z < p := lt_of_not_ge fun he =>
      havoid p (mem_Icc.mpr ⟨hp.two_le,he⟩) hp hhit
    refine mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨hzp,(Nat.le_of_dvd (by omega) hd).trans hub⟩,
      (loss_iff _ _ _ _).mpr ⟨(sift_iff _ _ _ _).mpr ⟨hmem,?_⟩, hp,hhit,Nat.minFac_sq_le_self (by omega) hcomp⟩⟩
    intro q hq hprime hbad
    have hdq : q ∣ value b n k := (localRule b k _ q hb' hk1 ht hprime).mpr hbad
    have hle : p ≤ q := Nat.minFac_le_of_dvd hprime.two_le hdq
    have := (mem_Icc.mp hq).2
    omega
  have hs := (card_le_card sub).trans card_biUnion_le
  exact (not_le.mpr hest) (by exact_mod_cast hs)

end OMA.R_oeis_a234337_R1_H2_R1_H1_R2
