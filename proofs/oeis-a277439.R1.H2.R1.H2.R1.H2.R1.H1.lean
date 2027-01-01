import OMAReductions.R_oeis_a277439_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open Finset OMA.S_oeis_a277439 OMA.R_oeis_a277439_R1_H2_R1_H2_R1_H2_R1

/-!
The localization steps below follow @bing2572770813-cell and @cheniverse
in A277439.R1.H2.R1. The support induction now tracks every quotient
above two, and the final step uses negativity of the translated sum.
-/

/-- The support radius at an odd multiplier is at most half the ordinary one. -/
private theorem support (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (h : padicValRat p (c n) ≠ 0) :
    ∃ s : ℕ, (0 < s ∧ s*p < n+s ∧ n < s*p+s) ∧
      (Odd s → 2*(s*p) < 2*n+s ∧ 2*n < 2*(s*p)+s) ∧
      ∃ a r : ℕ, 0 < r ∧ s = 2^a*r ∧
        2*(s*p)+r+1 ≤ 2*n+2*s ∧ 2*n+r+1 ≤ 2*(s*p)+2*s := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : p ∣ n
    · obtain ⟨s,rfl⟩ := hp
      have hs : 0 < s := Nat.pos_of_mul_pos_left hn
      refine ⟨s, ⟨hs, ?_, ?_⟩, ?_, 0, s, hs, by simp, ?_⟩ <;> rw [Nat.mul_comm p s] <;> omega
    have hn2 : 2 ≤ n := by
      by_contra! h1
      have hn1 : n = 1 := by omega
      simp [hn1, c_one, padicValRat.one] at h
    have nonzero : (∑ d ∈ (n+1).properDivisors, padicValRat p (c d)) ≠ 0 ∨ (∑ d ∈ (n-1).properDivisors, padicValRat p (c d)) ≠ 0 := by
      by_contra! z
      exact h (by rw [val_recurrence p hn2, padicValNat.eq_zero_of_not_dvd hp, z.1, z.2]; simp)
    have descend (m : ℕ) (hl : n ≤ m+1) (hr : m ≤ n+1) (hz : (∑ d ∈ m.properDivisors, padicValRat p (c d)) ≠ 0) :
        ∃ s : ℕ, (0 < s ∧ s*p < n+s ∧ n < s*p+s) ∧
          (Odd s → 2*(s*p) < 2*n+s ∧ 2*n < 2*(s*p)+s) ∧
      ∃ a r : ℕ, 0 < r ∧ s = 2^a*r ∧
        2*(s*p)+r+1 ≤ 2*n+2*s ∧ 2*n+r+1 ≤ 2*(s*p)+2*s := by
      obtain ⟨d,hd,hdv⟩ : ∃ d ∈ m.properDivisors, padicValRat p (c d) ≠ 0 := by
        by_contra! hall
        exact hz (Finset.sum_eq_zero hall)
      obtain ⟨s,⟨hs,lo,hi⟩,half,a,r,rp,sr,rl,rh⟩ := ih d (child_lt hn2 hr hd) (Nat.pos_of_mem_properDivisors hd) hdv
      obtain ⟨q,hq,e⟩ := (Nat.mem_properDivisors_iff_exists
        (Nat.ne_of_gt (lt_trans (by decide) (Nat.one_lt_of_mem_properDivisors hd)))).1 hd
      refine ⟨s*q, ⟨Nat.mul_pos hs (by omega), ?_, ?_⟩, ?_, ?_⟩
      · have hz₁ := Nat.mul_le_mul_right q (show s*p+1 ≤ d+s by omega)
        nlinarith only [hz₁, hr, hq, e]
      · have hz₂ := Nat.mul_le_mul_right q (show d+1 ≤ s*p+s by omega)
        nlinarith only [hz₂, hl, hq, e]
      · intro odd
        obtain ⟨os,oq⟩ := Nat.odd_mul.mp odd
        have hq3 : 3 ≤ q := by have := Nat.odd_iff.mp oq; omega
        obtain ⟨l,r⟩ := half os
        constructor
        · have a := Nat.mul_le_mul_right q (show 2*(s*p)+1 ≤ 2*d+s by omega)
          nlinarith only [a,hr,hq3,e]
        · have b := Nat.mul_le_mul_right q (show 2*d+1 ≤ 2*(s*p)+s by omega)
          nlinarith only [b,hl,hq3,e]
      · have low := Nat.mul_le_mul_right q rl
        have high := Nat.mul_le_mul_right q rh
        by_cases small : q = 2
        · subst q
          refine ⟨a+1,r,rp,?_,?_,?_⟩
          · rw [sr,pow_succ]; ring
          · nlinarith only [low,e,rp,hr]
          · nlinarith only [high,e,rp,hl]
        refine ⟨a,r*q,Nat.mul_pos rp (by omega),?_,?_,?_⟩
        · rw [sr,mul_assoc]
        · nlinarith only [low,e,hr,show 3 ≤ q by omega]
        · nlinarith only [high,e,hl,show 3 ≤ q by omega]
    exact nonzero.elim (descend _ (by omega) (by omega)) (descend _ (by omega) (by omega))

/-- A contributing divisor near kp must have its quotient dividing k. The
cutoff m ≤ p² forces sq ≤ p, and oddness rules out the borderline q = 2, sq = p. -/
private theorem isolate {p k m d q : ℕ} [Fact p.Prime] (hp : 2 < p)
    (htop : m ≤ p^2) (hl : m ≤ k*p+2) (hr : k*p ≤ m+2)
    (hq : 2 ≤ q) (hm : d*q=m) (hd : 0 < d) (hv : padicValRat p (c d) ≠ 0) :
    ∃ s, k = s*q ∧ (0 < s ∧ s*p < d+s ∧ d < s*p+s) := by
  obtain ⟨s,hs,_,_⟩ := support p hd hv
  obtain ⟨_hspos,lo,hi⟩ := hs
  have lower : (s*q)*p+q ≤ m+s*q := by
    have h := Nat.mul_le_mul_right q (show s*p+1 ≤ d+s by omega)
    nlinarith only [h,hm]
  have upper : m+q ≤ (s*q)*p+s*q := by
    have h := Nat.mul_le_mul_right q (show d+1 ≤ s*p+s by omega)
    nlinarith only [h,hm]
  have bound : s*q ≤ p := by
    by_contra! hb
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show p+1 ≤ s*q by omega)
    have hzp := Nat.mul_le_mul_left z (show 1 ≤ p by omega)
    rw [hz] at lower
    nlinarith only [lower, htop, hzp, hq]
  have gap : s*q+2 < p+q := by
    by_cases h2 : q = 2
    · have hne : s*q ≠ p := by
        intro heq
        have hdiv : 2 ∣ p := ⟨s, by simpa [h2, Nat.mul_comm] using heq.symm⟩
        have hprime : p.Prime := Fact.out
        rcases (Nat.dvd_prime hprime).mp hdiv with h | h <;> omega
      omega
    · omega
  refine ⟨s, ?_, _hspos, lo, hi⟩
  rcases lt_trichotomy k (s*q) with h | h | h
  · have hmul := Nat.mul_le_mul_right p (show k+1 ≤ s*q by omega)
    nlinarith only [lower, hl, hmul, gap]
  · exact h
  · have hmul := Nat.mul_le_mul_right p (show s*q+1 ≤ k by omega)
    nlinarith only [upper, hr, hmul, gap]

private theorem contributing {p k m d : ℕ} [Fact p.Prime] (hp : 2 < p)
    (htop : m ≤ p^2) (hl : m ≤ k*p+2) (hr : k*p ≤ m+2)
    (hd : d ∈ m.properDivisors) (hv : padicValRat p (c d) ≠ 0) :
    ∃ q s, 2 ≤ q ∧ m = d*q ∧ k = s*q ∧ 0 < s := by
  have hpos := Nat.one_lt_of_mem_properDivisors hd
  obtain ⟨q,hq,e⟩ := (Nat.mem_properDivisors_iff_exists (by omega : m ≠ 0)).1 hd
  obtain ⟨s,hs,hb⟩ := isolate hp htop hl hr hq e.symm (Nat.pos_of_mem_properDivisors hd) hv
  exact ⟨q,s,hq,e,hs,hb.1⟩

private theorem divides_gap {q a b t : ℕ} (ha : q ∣ a) (hb : q ∣ b)
    (hgap : a = b+t ∨ a+t = b) : q ∣ t := by
  rcases hgap with h | h
  · exact (by simpa [h] using Nat.dvd_sub ha hb : q ∣ t)
  · exact (by simpa [← h] using Nat.dvd_sub hb ha : q ∣ t)

private theorem adjacent_sum {p k m : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hm : m ≤ p^2) (hnear : m = k*p+1 ∨ m+1 = k*p) : (∑ d ∈ m.properDivisors, padicValRat p (c d)) = 0 := by
  apply Finset.sum_eq_zero
  intro d hd
  by_contra hv
  obtain ⟨q,s,hq,e,ek,_⟩ := contributing (k := k) hp hm (by rcases hnear with h | h <;> omega)
    (by rcases hnear with h | h <;> omega) hd hv
  have hqm : q ∣ m := Dvd.intro_left d e.symm
  have hqk : q ∣ k := Dvd.intro_left s ek.symm
  have hbad := Nat.le_of_dvd (by decide : 0 < 1) (divides_gap hqm (dvd_mul_of_dvd_left hqk p) hnear)
  omega

private theorem val_multiple {p j : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hj : 0 < j) (hlt : j < p) : padicValRat p (c (j*p)) = 1 := by
  have hmin := Nat.mul_le_mul_right p (show 1 ≤ j by omega)
  have hmax := Nat.mul_le_mul_right p (show j+1 ≤ p by omega)
  have h₁ : j*p+1 ≤ p^2 := by nlinarith
  have h₂ : j*p-1 ≤ p^2 := by omega
  rw [val_recurrence p (by nlinarith : 2 ≤ j*p),
    adjacent_sum (k := j) hp h₁ (Or.inl rfl),
    adjacent_sum (k := j) hp h₂ (Or.inr (by omega)),
    padicValNat.mul (by omega : j ≠ 0) (by omega : p ≠ 0),
    padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hj hlt),
    padicValNat.self (by omega : 1 < p)]
  norm_num

/-- A shift of size at most two can only import an adjacent even multiplier.
The last inequality also controls the possible quotient of the contributing divisor. -/
private theorem locate {p k m d : ℕ} [Fact p.Prime] (hp : 2 < p)
    (budget : k + 2 < 2*p) (hl : m ≤ k*p+2) (hr : k*p ≤ m+2)
    (hd : d ∈ m.properDivisors) (hv : padicValRat p (c d) ≠ 0) :
    ∃ q s : ℕ, 2 ≤ q ∧ m = d*q ∧ 0 < s ∧
      (k = s*q ∨ (Odd k ∧ (s*q+1 = k ∨ k+1 = s*q) ∧ p+q ≤ s*q+2 ∧
        ∃ a r : ℕ, 0 < r ∧ s = 2^a*r ∧ 2*p+(r+1)*q ≤ 2*(s*q)+4)) := by
  obtain ⟨q,hq,e⟩ := (Nat.mem_properDivisors_iff_exists
    (Nat.ne_of_gt (lt_trans (by decide) (Nat.one_lt_of_mem_properDivisors hd)))).1 hd
  obtain ⟨s,⟨hs,lo,hi⟩,half,a,r,rp,sr,rl,rh⟩ := support p (Nat.pos_of_mem_properDivisors hd) hv
  refine ⟨q,s,hq,e,hs,?_⟩
  have lower : (s*q)*p+q ≤ m+s*q := by
    have h := Nat.mul_le_mul_right q (show s*p+1 ≤ d+s by omega)
    nlinarith only [h,e]
  have upper : m+q ≤ (s*q)*p+s*q := by
    have h := Nat.mul_le_mul_right q (show d+1 ≤ s*p+s by omega)
    nlinarith only [h,e]
  have right : s*q < k+2 := by
    by_contra! bad
    have h := Nat.mul_le_mul_right (p-1) bad
    have he (x : ℕ) : x*(p-1) + x = x*p := by
      simpa only [Nat.mul_one, Nat.sub_add_cancel (by omega : 1 ≤ p)] using (Nat.mul_add x (p-1) 1).symm
    nlinarith only [h,he (s*q),he (k+2),lower,hl,budget,hq]
  have left : k < s*q+2 := by
    by_contra! bad
    have h := Nat.mul_le_mul_right p bad
    nlinarith only [h,upper,hr,budget,hq,bad]
  by_cases heq : k = s*q
  · exact Or.inl heq
  have near : s*q+1 = k ∨ k+1 = s*q := by omega
  have narrow : ¬ Odd (s*q) := by
    intro odd
    obtain ⟨os,oq⟩ := Nat.odd_mul.mp odd
    have hq3 : 3 ≤ q := by have := Nat.odd_iff.mp oq; omega
    obtain ⟨l,r⟩ := half os
    rcases near with h | h
    · have b := Nat.mul_le_mul_right q (show 2*d+1 ≤ 2*(s*p)+s by omega)
      have eh := congrArg (fun x : ℕ => x*p) h
      nlinarith only [b,hr,hq3,e,eh,budget,h]
    · have b := Nat.mul_le_mul_right q (show 2*(s*p)+1 ≤ 2*d+s by omega)
      have eh := congrArg (fun x : ℕ => x*p) h
      nlinarith only [b,hl,hq3,e,eh,budget,h]
  have ok : Odd k := by rw [Nat.odd_iff] at narrow ⊢; omega
  refine Or.inr ⟨ok, near, ?_, a, r, rp, sr, ?_⟩
  · rcases near with h | h
    · have eh := congrArg (fun x : ℕ => x*p) h
      nlinarith only [upper,hr,eh]
    · have eh := congrArg (fun x : ℕ => x*p) h
      nlinarith only [lower,hl,eh]
  have low := Nat.mul_le_mul_right q rl
  have high := Nat.mul_le_mul_right q rh
  rcases near with h | h
  · have eh := congrArg (fun x : ℕ => x*p) h
    nlinarith only [high,hr,eh,e]
  · have eh := congrArg (fun x : ℕ => x*p) h
    nlinarith only [low,hl,eh,e]

private theorem center_locate {p k d : ℕ} [Fact p.Prime] (hp : 2 < p)
    (budget : k + 2 < 2*p) (hd : d ∈ (k*p).properDivisors) (hv : padicValRat p (c d) ≠ 0) :
    ∃ q s : ℕ, 2 ≤ q ∧ k*p = d*q ∧ k = s*q ∧ 0 < s := by
  obtain ⟨q,s,hq,e,hs,h⟩ := locate (k := k) hp budget (by omega) (by omega) hd hv
  refine ⟨q,s,hq,e,?_,hs⟩
  rcases h with he | ⟨ok,near,sz,_⟩
  · exact he
  have hd₁ : q ∣ k*p := Dvd.intro_left d e.symm
  have hd₂ : q ∣ s*q*p := dvd_mul_of_dvd_left (dvd_mul_left q s) p
  have hdq : q ∣ p := by
    apply divides_gap hd₁ hd₂
    rcases near with h | h
    · left; rw [← h, Nat.add_mul, Nat.one_mul]
    · right; rw [← h, Nat.add_mul, Nat.one_mul]
  have eq : q = p := ((Nat.dvd_prime (Fact.out : p.Prime)).mp hdq).resolve_left (by omega)
  have sm : s = 1 := by
    by_contra! h
    have hh := Nat.mul_le_mul_right q (show 2 ≤ s by omega)
    omega
  rw [sm,one_mul,eq] at near
  have op := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_iff.mpr (by omega))
  have ok' := Nat.odd_iff.mp ok
  omega

private theorem central_sum {p k : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hk : 0 < k) (budget : k + 2 < 2*p) : (∑ d ∈ (k*p).properDivisors, padicValRat p (c d)) = (k.properDivisors.card : ℤ) := by
  classical
  symm
  calc
    _ = ∑ _ ∈ k.properDivisors, (1 : ℤ) := by simp
    _ = (∑ d ∈ (k*p).properDivisors, padicValRat p (c d)) := by
      apply sum_bij_ne_zero (fun j _ _ => j*p)
      · intro j hj _
        obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp hj
        exact Nat.mem_properDivisors.mpr
          ⟨mul_dvd_mul_right hd p, Nat.mul_lt_mul_of_pos_right hl (by omega)⟩
      · intro i _ _ j _ _ e
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) e
      · intro d hd hv
        obtain ⟨q,s,hq,e,ek,hs⟩ := center_locate hp budget hd hv
        have ed : d = s*p := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q)
          (by calc d*q = k*p := e.symm
                   _ = (s*p)*q := by rw [ek]; ring)
        have hs' : s ∈ k.properDivisors :=
          (Nat.mem_properDivisors_iff_exists (by omega : k ≠ 0)).2 ⟨q,hq,ek⟩
        exact ⟨s, hs', by norm_num, ed.symm⟩
      · intro j hj _
        exact (val_multiple hp (Nat.pos_of_mem_properDivisors hj)
          (by
            obtain ⟨q,hq,e⟩ := (Nat.mem_properDivisors_iff_exists (by omega : k ≠ 0)).1 hj
            have := Nat.mul_le_mul_left j (show 2 ≤ q by omega)
            omega)).symm

theorem OMA.solution : OMA.R_oeis_a277439_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k p hk pr near budget ok he
  let : Fact p.Prime := ⟨pr⟩
  have hp : 2 < p := by omega
  have hn : 2 < n := by
    have := Nat.mul_le_mul_right p (show 2 ≤ k by omega)
    omega
  obtain ⟨m,hm,hshift,hpair,heq⟩ :
      ∃ m : ℕ, 0 < m ∧ (m=k*p+2 ∨ m+2=k*p) ∧
        ((n+1=k*p ∧ n-1=m) ∨ (n-1=k*p ∧ n+1=m)) ∧ m+k*p = 2*n := by
    rcases near with h | h
    · exact ⟨n+1, by omega, Or.inl (by omega), Or.inr ⟨by omega,rfl⟩, by omega⟩
    · exact ⟨n-1, by omega, Or.inr (by omega), Or.inl ⟨h,rfl⟩, by omega⟩
  have vp := val_recurrence p (show 2 ≤ n by omega)
  rw [he,padicValRat.of_nat] at vp
  have neg : (∑ d ∈ m.properDivisors, padicValRat p (c d)) < 0 := by
    have hkpos : 0 < k.properDivisors.card :=
      card_pos.mpr ⟨1, Nat.one_mem_properDivisors_iff_one_lt.mpr hk⟩
    rcases hpair with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
      rw [ha,hb,central_sum hp (by omega) budget] at vp <;> omega
  obtain ⟨d,hd,hneg⟩ : ∃ d ∈ m.properDivisors, padicValRat p (c d) < 0 := by
    by_contra! bad
    exact neg.not_ge (sum_nonneg bad)
  obtain ⟨q,s,hq,e,_,alt⟩ := locate (k := k) hp budget
    (by rcases hshift with h|h <;> omega) (by rcases hshift with h|h <;> omega)
    hd hneg.ne
  have qm : q ∣ m := Dvd.intro_left d e.symm
  have op := pr.odd_iff.mpr (by omega)
  have parity := Nat.odd_iff.mp (ok.mul op)
  have hq3 : 3 ≤ q := by
    by_contra! small
    rw [show q = 2 by omega] at e
    omega
  rcases alt with h|⟨_,ne,_,a,r,rp,sr,sz⟩
  · have qk : q ∣ k := Dvd.intro_left s h.symm
    have q2 := divides_gap qm (dvd_mul_of_dvd_left qk p) hshift
    have := Nat.le_of_dvd (by decide : 0 < 2) q2
    omega
  have oq : Odd q := by
    have om : Odd m := Nat.odd_iff.mpr (by omega)
    rw [e] at om
    exact (Nat.odd_mul.mp om).2
  refine ⟨m,s*q,q,heq,ne,hq3,qm,dvd_mul_left q s,oq,?_⟩
  intro t ot ht
  rw [sr,mul_assoc] at ht
  have cp : Nat.Coprime t 2 := Nat.coprime_two_right.mpr ot
  have dv : t ∣ r*q := (cp.pow_right a).dvd_of_dvd_mul_left ht
  have small := Nat.le_of_dvd (Nat.mul_pos rp (by omega : 0 < q)) dv
  rw [add_mul,one_mul] at sz
  omega

