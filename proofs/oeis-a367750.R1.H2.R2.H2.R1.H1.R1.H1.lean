import OMAReductions.R_oeis_a367750_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
When a prime q first appears, its square is still unused. Hence the
next term is at most q^2. If the multiplication branch produces a
prime power, its prime factor must be the older of the two terms.
This limits its exponent to three. The remaining branch selects a
least unused multiple, and the selector divides the prime power.
-/

namespace PowerWalk

open OMA.S_oeis_a367750 (lnm terms a)
open OMA.R_oeis_a367750_R1_H2_R2

noncomputable def out (k : ℕ) := OMA.S_oeis_a367750.next (terms k)

lemma novel_eq {p : ℕ} (hp : p.Prime) {l : List ℕ} (h : p ∉ l) : lnm l p = p := by
  have hs := least_novel_spec l hp.pos
  exact le_antisymm (Nat.sInf_le (s := {t : ℕ | 0 < t ∧ p ∣ t ∧ t ∉ l})
    (show p ∈ {t : ℕ | 0 < t ∧ p ∣ t ∧ t ∉ l} from ⟨hp.pos, dvd_refl _, h⟩))
    (Nat.le_of_dvd hs.1 hs.2.1)

lemma choose_spec {z : ℕ} (hz : 0 < z) :
    let q := sInf {p : ℕ | p.Prime ∧ ¬p ∣ z}
    q.Prime ∧ ¬q ∣ z := by
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (z+1)
  exact Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ¬p ∣ z})
    ⟨p, h, fun hd => by have := Nat.le_of_dvd hz hd; omega⟩

lemma shape {k : ℕ} (l : List ℕ) {j i : ℕ} (ht : terms k = j :: i :: l)
    (hi : 0 < i) (hj : 0 < j) :
    (0 < out k ∧ ¬(out k).Prime ∧ out k = i*j ∧ (i.Prime ∨ (j.Prime ∧ j ∣ i))) ∨
      (∃ p : ℕ, p.Prime ∧ out k = lnm (terms k) p ∧
        (p ∈ terms k ∨ ((i.Prime ↔ j.Prime) ∧ ¬p ∣ j))) := by
  unfold out
  rw [ht]
  let y := if i.Prime ∧ ¬ j.Prime then (if i ∣ j then i * j else lnm (j :: i :: l) i)
    else if j.Prime ∧ ¬ i.Prime then (if j ∣ i then i * j else lnm (j :: i :: l) j)
    else lnm (j :: i :: l) (sInf {q : ℕ | q.Prime ∧ ¬ q ∣ i * j})
  change (0 < y ∧ ¬ y.Prime ∧ y = i*j ∧ (i.Prime ∨ (j.Prime ∧ j ∣ i))) ∨ (∃ p : ℕ, p.Prime ∧ y = lnm (j :: i :: l) p ∧
    (p ∈ j :: i :: l ∨ ((i.Prime ↔ j.Prime) ∧ ¬p ∣ j)))
  unfold y
  by_cases h : i.Prime ∧ ¬ j.Prime
  · simp only [h]
    by_cases hd : i ∣ j
    · simp only [hd, if_true]
      left
      refine ⟨Nat.mul_pos hi hj, ?_, rfl, .inl trivial⟩
      have hh := (Nat.le_of_dvd hj hd).trans (le_refl j)
      exact Nat.not_prime_mul h.1.ne_one (by have := h.1.two_le; omega)
    · simp only [hd, if_false]
      exact .inr ⟨i, h.1, rfl, .inl (by simp)⟩
  · have hfirst := h
    simp only [h, if_false]
    by_cases h : j.Prime ∧ ¬ i.Prime
    · simp only [h]
      by_cases hd : j ∣ i
      · simp only [hd, if_true]
        left
        have hh := Nat.le_of_dvd hi hd
        exact ⟨Nat.mul_pos hi hj, Nat.not_prime_mul (by have := h.1.two_le; omega) h.1.ne_one, rfl, .inr ⟨trivial,by trivial⟩⟩
      · simp only [hd, if_false]
        exact .inr ⟨j, h.1, rfl, .inl (by simp)⟩
    · simp only [h, if_false]
      have c := choose_spec (Nat.mul_pos hi hj)
      exact .inr ⟨sInf {q : ℕ | q.Prime ∧ ¬ q ∣ i * j}, c.1, rfl,
        .inr ⟨by tauto, fun hd => c.2 (dvd_mul_of_dvd_right hd _)⟩⟩

lemma positive (k : ℕ) : ∃ j i l, terms k = j :: i :: l ∧ 0 < i ∧ 0 < j := by
  induction k with
  | zero => exact ⟨2,1,[],rfl,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨j,i,l,h,hi,hj⟩ := ih
    refine ⟨out k,j,i :: l, ?_, hj, ?_⟩
    · rw [terms, ← h]
      rfl
    rcases shape l h hi hj with hh | ⟨p,hp,he,_⟩
    · exact hh.1
    · rw [he]
      exact (least_novel_spec _ hp.pos).1

lemma prime_fresh {k : ℕ} (h : (out k).Prime) : out k ∉ terms k := by
  obtain ⟨j,i,l,ht,hi,hj⟩ := positive k
  rcases shape l ht hi hj with hh | ⟨p,hp,he,_⟩
  · exact (hh.2.1 h).elim
  · rw [he]
    exact (least_novel_spec _ hp.pos).2.2

lemma status (k : ℕ) (hp : (out k).Prime) :
    (((terms k).tail.headD 0).Prime ↔ ((terms k).headD 0).Prime) ∧
      ¬out k ∣ (terms k).headD 0 := by
  obtain ⟨j,i,l,ht,hi,hj⟩ := positive k
  rcases shape l ht hi hj with bad | ⟨p,hq,he,hor⟩
  · exact (bad.2.1 hp).elim
  have hd : p ∣ out k := by
    rw [he]
    exact (least_novel_spec _ hq.pos).2.1
  have heq : p = out k := ((Nat.dvd_prime hp).mp hd).resolve_left hq.ne_one
  rcases hor with hm | hc
  · exact (prime_fresh hp (heq ▸ hm)).elim
  · rw [ht, ← heq]
    exact hc

lemma prior_nonprime (k : ℕ) (hp : (out k).Prime) : ¬ ((terms k).headD 0).Prime := by
  induction k with
  | zero =>
    have h := (status 0 hp).1.mpr (show ((terms 0).headD 0).Prime from Nat.prime_two)
    exact (Nat.not_prime_one h).elim
  | succ k ih =>
    intro h
    exact ih h ((status (k+1) hp).1.mpr h)

lemma sq_seen {q v w : ℕ} (hq : q.Prime) (h : v*w = q*q) :
    v = q ∨ w = q ∨ v = q*q ∨ w = q*q := by
  have aux {a b : ℕ} (hab : a*b = q*q) (hd : q ∣ a) : a = q ∨ a = q*q := by
    obtain ⟨t,rfl⟩ := hd
    have he : t*b = q := by
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      rw [← Nat.mul_assoc, hab]
    have ht : t ∣ q := ⟨b, he.symm⟩
    rcases (Nat.dvd_prime hq).mp ht with ht | ht
    · left; rw [ht, Nat.mul_one]
    · right; rw [ht]
  have hd : q ∣ v*w := by rw [h]; exact dvd_mul_left _ _
  rcases hq.dvd_mul.mp hd with dv | dw
  · have := aux h dv
    tauto
  · have := aux ((Nat.mul_comm w v).trans h) dw
    tauto

lemma square_absent {q : ℕ} (hq : q.Prime) (k : ℕ) (hab : q ∉ terms k) :
    q*q ∉ terms k := by
  induction k with
  | zero =>
    have hh := hq.two_le
    have hgt : 2 < q*q := by nlinarith
    simp [terms]
    omega
  | succ k ih =>
    have hn : q ∉ terms k := fun h => hab (mem_prior_terms (Nat.le_succ k) h)
    have hs := ih hn
    intro hd
    rw [terms, List.mem_cons] at hd
    rcases hd with h | h
    · have he : out k = q*q := h.symm
      obtain ⟨j,i,l,ht,hi,hj⟩ := positive k
      rcases shape l ht hi hj with bad | ⟨p,hp,hsel,_⟩
      · rw [ht] at hn hs
        simp only [List.mem_cons, not_or] at hn hs
        have := sq_seen hq (bad.2.2.1.symm.trans he)
        tauto
      · have dvd : p ∣ q*q := by
          rw [← he, hsel]
          exact (least_novel_spec _ hp.pos).2.1
        have hh := ((Nat.dvd_prime hq).mp ((hp.dvd_mul.mp dvd).elim id id)).resolve_left hp.ne_one
        rw [hh, novel_eq hq hn] at hsel
        have hgt : q < q*q := by have := hq.two_le; nlinarith
        omega
    · exact hs h

lemma prime_constraint (k : ℕ) (hp : ((terms k).headD 0).Prime) :
    ¬ ((terms k).tail.headD 0).Prime ∧
    ¬ (terms k).headD 0 ∣ (terms k).tail.headD 0 ∧
    (terms k).headD 0 * (terms k).headD 0 ∉ terms k := by
  cases k with
  | zero =>
    change ¬ Nat.Prime 1 ∧ ¬ 2 ∣ 1 ∧ 2 * 2 ∉ [2,1]
    decide
  | succ k =>
    change (out k).Prime at hp
    refine ⟨prior_nonprime k hp, (status k hp).2, ?_⟩
    change out k * out k ∉ out k :: terms k
    have hgt : out k < out k * out k := by have := hp.two_le; nlinarith
    exact fun h => (List.mem_cons.mp h).elim hgt.ne' (square_absent hp k (prime_fresh hp))

lemma after_prime (k : ℕ) (hp : ((terms k).headD 0).Prime) :
    (terms k).headD 0 ∣ out k ∧ out k ≤ (terms k).headD 0 * (terms k).headD 0 := by
  obtain ⟨hi,hd,hs⟩ := prime_constraint k hp
  have he : out k = lnm (terms k) ((terms k).headD 0) := by
    simp only [out, OMA.S_oeis_a367750.next, hi, hp, not_false_eq_true, and_self,
      false_and, if_false, if_true, hd]
  rw [he]
  let p := (terms k).headD 0
  exact ⟨(least_novel_spec (terms k) hp.pos).2.1,
    Nat.sInf_le (s := {n : ℕ | 0 < n ∧ p ∣ n ∧ n ∉ terms k})
      ⟨Nat.mul_pos hp.pos hp.pos, dvd_mul_left _ _,hs⟩⟩

lemma prime_from_power {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hd : q ∣ p ^ e) :
    q = p := ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hd)).resolve_left hq.ne_one

lemma power_step (k p e : ℕ) (hp : p.Prime) (he : 3 < e)
    (hm : out k = p ^ e) : out k = lnm (terms k) p := by
  obtain ⟨j,i,l,ht,hi,hj⟩ := positive k
  rcases shape l ht hi hj with bad | ⟨q,hq,ho,_⟩
  · obtain ⟨_,_,hprod,hcases⟩ := bad
    rcases hcases with h | ⟨h,hd⟩
    · have hip : i = p := prime_from_power h hp (e := e) (by
        rw [← hm, hprod]
        exact dvd_mul_right _ _)
      have bound : j ≤ i*i := by
        cases k with
        | zero =>
          change [2,1] = _ at ht
          simp at ht
          exact (Nat.not_prime_one (ht.2.1.symm ▸ h)).elim
        | succ n =>
          change out n :: terms n = _ at ht
          obtain ⟨he,ht⟩ := List.cons.inj ht
          have hp' : ((terms n).headD 0).Prime := by rw [ht]; exact h
          have hb := (after_prime n hp').2
          rw [he,ht] at hb
          exact hb
      have hlt : p ^ 3 < p ^ e := pow_lt_pow_right₀ hp.one_lt he
      apply False.elim
      apply hlt.not_ge
      rw [← hm, hprod, ← hip, show i^3 = i*(i*i) by ring]
      exact Nat.mul_le_mul_left _ bound
    · have hp' : ((terms k).headD 0).Prime := by rw [ht]; exact h
      have hn := (prime_constraint k hp').2.1
      rw [ht] at hn
      exact (hn hd).elim
  · have hd : q ∣ p ^ e := by
      rw [← hm, ho]
      exact (least_novel_spec _ hq.pos).2.1
    exact (prime_from_power hq hp hd) ▸ ho

end PowerWalk

theorem OMA.solution : OMA.R_oeis_a367750_R1_H2_R2_H2_R1_H1_R1.H1 :=
  PowerWalk.power_step