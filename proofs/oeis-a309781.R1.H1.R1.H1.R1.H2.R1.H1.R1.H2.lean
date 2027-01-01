import OMAReductions.R_oeis_a309781_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.R_oeis_a309781_R1_H1_R1_H1_R1_H2_R1_H1_R1
open OMA.S_oeis_a309781

private lemma good_of_mod {m p q : ℕ} (hq : 1 < q) (h : q < p) (e : m % q = p % q) :
    Good m p := by
  refine ⟨p-q,by omega,by omega,?_⟩
  have hq' : (p : ℤ) - ((p-q : ℕ) : ℤ) = q := by omega
  have hs : (q:ℤ) ∣ (m:ℤ) - p := Nat.modEq_iff_dvd.mp (show p ≡ m [MOD q] from e.symm)
  rw [show (m:ℤ) - ((p-q : ℕ) : ℤ) = (m-p:ℤ) + (p - ((p-q : ℕ) : ℤ)) by ring,hq']
  exact dvd_add hs (dvd_refl _)

private lemma witness {m p : ℕ} (he : Even m) (hp : p.Prime) (h : Good m p) :
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q < p ∧ ¬ q ∣ m ∧ m % q = p % q := by
  obtain ⟨k,hk,hkp,hd⟩ := h
  let q := (p-k).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hle : q ≤ p-k := Nat.minFac_le_of_dvd (by omega : 2 ≤ p-k) (dvd_refl (p-k))
  have hlt : q < p := by omega
  have hdiv : (q : ℤ) ∣ (p:ℤ)-k := by
    rw [← Int.ofNat_sub (by omega : k ≤ p)]
    exact Int.ofNat_dvd.mpr (Nat.minFac_dvd _)
  have hdif : (q:ℤ) ∣ (p:ℤ)-m := by
    rw [show (p:ℤ)-m = (p-k:ℤ)-(m-k:ℤ) by ring]
    exact dvd_sub hdiv (hdiv.trans hd)
  have hnd : ¬ q ∣ m := by
    intro hm
    have hp' : (q:ℤ) ∣ p := (dvd_sub_left (Int.ofNat_dvd.mpr hm)).mp hdif
    rcases hp.eq_one_or_self_of_dvd q (Int.ofNat_dvd.mp hp') with h1 | h1
    · exact hq.ne_one h1
    omega
  have h2 := even_iff_two_dvd.mp he
  have hq2 := hq.two_le
  exact ⟨q,hq,by
    have : q ≠ 2 := by intro e; exact hnd (by rw [e]; exact h2)
    omega,hlt,hnd,Nat.modEq_iff_dvd.mpr hdif⟩

private lemma exchange_support {m r c : ℕ} (hm : 0 < m) (hr : r ∈ m.primeFactors)
    (hd : r*r ∣ m) (hc : 0 < c) (hs : c.primeFactors ⊆ m.primeFactors) :
    (c*(m/r)).primeFactors = m.primeFactors := by
  obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hr
  have hpos : 0 < m/r := Nat.div_pos (Nat.le_of_dvd hm hrd) hrp.pos
  have hrr : r ∣ m/r := (Nat.dvd_div_iff_mul_dvd hrd).mpr hd
  have eq : (m/r).primeFactors = m.primeFactors := by
    have eq' : r*(m/r) = m := Nat.mul_div_cancel' hrd
    conv => rhs; rw [← eq']
    rw [Nat.primeFactors_mul hrp.ne_zero hpos.ne',Finset.union_eq_right.mpr
      (Nat.primeFactors_mono hrr hpos.ne')]
  rw [Nat.primeFactors_mul hc.ne' hpos.ne',eq,Finset.union_eq_right.mpr hs]

theorem OMA.solution : OMA.R_oeis_a309781_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  constructor
  · intro m he
    constructor
    · intro h p hp
      exact witness he (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1 (h p hp)
    · intro h p hp
      obtain ⟨q,_,hq,hl,_,heq⟩ := h p hp
      exact good_of_mod (by omega) hl heq
  intro m hm he fail r hr hd c hc hcr hs
  let t := c*(m/r)
  have hpf : t.primeFactors = m.primeFactors := exchange_support hm hr hd hc hs
  obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hr
  have hpos : 0 < m/r := Nat.div_pos (Nat.le_of_dvd hm hrd) hrp.pos
  have ht : t < m := (Nat.mul_lt_mul_of_pos_right hcr hpos).trans_eq (Nat.mul_div_cancel' hrd)
  have het : Even t := by
    have h2 : 2 ∈ t.primeFactors := by
      rw [hpf]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even_iff_two_dvd.mp he,hm.ne'⟩
    exact even_iff_two_dvd.mpr (Nat.mem_primeFactors.mp h2).2.1
  have heq : oddPF t = oddPF m := by unfold oddPF; rw [hpf]
  have hf := fail t ht het heq
  rw [heq] at hf
  push Not at hf
  obtain ⟨p,hp,hfail⟩ := hf
  refine ⟨p,hp,?_⟩
  intro q hq hq2 hl hnd hbad
  have hco := (hq.coprime_iff_not_dvd.mpr (show ¬ q ∣ r from fun h => hnd (h.trans hrd)))
  have eq : r*t=c*m := by unfold t; rw [mul_left_comm,Nat.mul_div_cancel' hrd]
  have he' : r*t ≡ r*p [MOD q] := by rw [eq]; exact hbad
  exact hfail (good_of_mod (by omega) hl (Nat.ModEq.cancel_left_of_coprime hco he'))
