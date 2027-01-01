import OMAReductions.R_oeis_a274122_R1
import Mathlib


open OMA.S_oeis_a274122 Finset

namespace Update274

private lemma addOne (g n : ℕ) (hn : 3 ≤ n) :
    (gapCount g (n+1) : ℤ) = gapCount g n +
      (if (n+1).Prime ∧ nextPrimeGap (n+1)=g then (1:ℤ) else 0) := by
  classical
  have eq : Icc 3 (n+1) = insert (n+1) (Icc 3 n) := by
    ext x
    simp only [mem_insert,mem_Icc]
    omega
  unfold gapCount
  rw [eq,filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
    push_cast
    rfl
  · simp

private lemma notTriple {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    ¬ ((p+2).Prime ∧ (p+4).Prime) := by
  rintro ⟨a,b⟩
  have u (x : ℕ) (hx : x.Prime) (lt : 3 < x) : ¬ 3 ∣ x := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hx).mp hd
    omega
  have := u p hp h
  have f := u _ a (by omega)
  have g := u _ b (by omega)
  omega

private lemma gap (p : ℕ) (hp : p.Prime) (h : 3 ≤ p) :
    (nextPrimeGap p = 2 ↔ (p+2).Prime) ∧
    (3 < p → (nextPrimeGap p = 4 ↔ (p+4).Prime)) := by
  let q := Nat.find (Nat.exists_infinite_primes (p+1))
  obtain ⟨l,r⟩ := (show p+1 ≤ q ∧ q.Prime from Nat.find_spec (Nat.exists_infinite_primes _))
  have op := hp.eq_two_or_odd
  have oq := r.eq_two_or_odd
  have least (d : ℕ) (hd : 0 < d) (pr : (p+d).Prime) : q ≤ p+d :=
    Nat.find_min' (Nat.exists_infinite_primes _) ⟨by omega,pr⟩
  change (q-p = 2 ↔ (p+2).Prime) ∧ (3 < p → (q-p = 4 ↔ (p+4).Prime))
  constructor
  · constructor
    · intro e
      rwa [show p+2 = q by omega]
    · intro pr
      have := least 2 (by decide) pr
      omega
  · intro big
    constructor
    · intro e
      rwa [show p+4 = q by omega]
    · intro pr
      have := least 4 (by decide) pr
      have ne : q ≠ p+2 := by
        intro e
        exact notTriple hp big ⟨e ▸ r,pr⟩
      omega

end Update274

open Update274

theorem OMA.solution : OMA.R_oeis_a274122_R1.H1 := by
  unfold OMA.R_oeis_a274122_R1.H1
  intro P D
  constructor
  · have e := (gap 3 (by decide) le_rfl).1.mpr (by decide)
    simp [D,gapCount,Finset.filter_singleton,e,show Nat.Prime 3 by decide]
  · intro n hn
    have h2 := addOne 2 n hn
    have h4 := addOne 4 n hn
    constructor
    · unfold D P
      rw [h2,h4]
      by_cases pr : (n+1).Prime
      · obtain ⟨e,f⟩ := gap (n+1) pr (by omega)
        have a := f (by omega)
        simp only [pr,true_and,if_true,one_mul,e,a]
        split_ifs <;> omega
      · simp [pr]
    · intro ne
      unfold D at ne
      by_contra bad
      have h : ¬ ((n+1).Prime ∧ nextPrimeGap (n+1)=2) :=
        fun x => bad ⟨x.1,Or.inl x.2⟩
      have k : ¬ ((n+1).Prime ∧ nextPrimeGap (n+1)=4) :=
        fun x => bad ⟨x.1,Or.inr x.2⟩
      rw [h2,h4,if_neg h,if_neg k,add_zero,add_zero] at ne
      exact ne rfl

