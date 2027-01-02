import OMAReductions.R_oeis_a002110_R1_H1_R1_H2_R1_H1_R1
import Mathlib

private theorem prescribe :
  ∀ K : ℕ, 2 ≤ K → ∀ n : ℕ, 1 ≤ n →
    ∃ (m a : ℕ) (S : Finset ℕ), 0 < m ∧ K.factorial ∣ m ∧ a.Coprime m ∧
      S.card = n ∧ ∀ r : ℕ, r ∈ S ↔ r.Prime ∧ r ∣ m ∧ r ∣ a + 1 := by
  intro K hK n hn
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨K.factorial,1,{2},Nat.factorial_pos _,dvd_rfl,by simp,by simp,?_⟩
    intro r
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Nat.prime_two,Nat.dvd_factorial (by decide) hK,dvd_rfl⟩
    · rintro ⟨hr,_,h⟩
      exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h
  | succ n _ ih =>
    obtain ⟨m, a, S, hm, hf, hc, hs, he⟩ := ih
    obtain ⟨b,hb,hp⟩ := Nat.exists_infinite_primes (m+1)
    have hnd : ¬ b ∣ m := fun h => (Nat.not_le.mpr hb) (Nat.le_of_dvd hm h)
    have hco := (hp.coprime_iff_not_dvd.mpr hnd).symm
    obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder hco a (b-1)
    have hxm : x.Coprime m := by
      rw [Nat.coprime_iff_gcd_eq_one, hx.gcd_eq]
      exact hc
    have hxb : x.Coprime b := by
      rw [Nat.coprime_iff_gcd_eq_one, hy.gcd_eq]
      exact (Nat.coprime_self_sub_left hp.pos).mpr (by simp)
    have hbx : b ∣ x + 1 := by
      apply ((hy.add_right 1).dvd_iff dvd_rfl).mpr
      simpa only [Nat.sub_add_cancel hp.pos] using (dvd_refl b)
    have hbS : b ∉ S := fun h => hnd ((he b).mp h).2.1
    refine ⟨m*b,x,insert b S,Nat.mul_pos hm hp.pos,hf.trans (dvd_mul_right _ _),
      Nat.coprime_mul_iff_right.mpr ⟨hxm,hxb⟩,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hbS, hs]
    intro r
    rw [Finset.mem_insert, he r]
    constructor
    · rintro (rfl | ⟨hr,hd,ha⟩)
      · exact ⟨hp,dvd_mul_left _ _,hbx⟩
      · exact ⟨hr,dvd_mul_of_dvd_left hd _,((hx.add_right 1).dvd_iff hd).mpr ha⟩
    · rintro ⟨hr,hd,ha⟩
      rcases hr.dvd_mul.mp hd with ht | ht
      · exact Or.inr ⟨hr,ht,((hx.add_right 1).dvd_iff ht).mp ha⟩
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp ht)

private theorem factors :
  ∀ K m a p q d : ℕ, K.factorial ∣ m → p ≡ a [MOD m] →
    0 < d → d ≤ K → q = p + m * d →
    ∀ r : ℕ, r ∈ (p + 1).primeFactors ∩ (q + 1).primeFactors ↔
      r.Prime ∧ r ∣ m ∧ r ∣ a + 1 := by
  intro K m a p q d hf ha hd hle he r
  have hq : q + 1 = p + 1 + m * d := by omega
  rw [Finset.mem_inter, Nat.mem_primeFactors, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hr,hp,_⟩,⟨_,ht,_⟩⟩
    rw [hq] at ht
    have hmd : r ∣ m * d := by simpa using Nat.dvd_sub ht hp
    have h : r ∣ m := by
      rcases hr.dvd_mul.mp hmd with h | h
      · exact h
      · exact h.trans ((Nat.dvd_factorial hd hle).trans hf)
    exact ⟨hr,h,((ha.add_right 1).dvd_iff h).mp hp⟩
  · rintro ⟨hr,h,ht⟩
    have hp := ((ha.add_right 1).dvd_iff h).mpr ht
    refine ⟨⟨hr,hp,by omega⟩,⟨hr,?_,by omega⟩⟩
    rw [hq]
    exact dvd_add hp (dvd_mul_of_dvd_left h _)

theorem OMA.solution : OMA.R_oeis_a002110_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro K hK n hn
  obtain ⟨m,a,S,hm,hf,hc,hs,hmem⟩ := prescribe K hK n hn
  refine ⟨m,a,hm,hf,hc,?_⟩
  intro p d ha hd hd'
  have ht : (p + 1).primeFactors ∩ (p + m*d + 1).primeFactors = S := by
    ext r
    exact (factors K m a p (p+m*d) d hf ha hd hd' rfl r).trans (hmem r).symm
  rw [ht, hs]
