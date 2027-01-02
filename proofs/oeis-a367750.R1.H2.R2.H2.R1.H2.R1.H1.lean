import OMAReductions.R_oeis_a367750_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
After a prime q the rule selects the least unused multiple of q.
Trace the first appearance of a smaller product p*q backwards in
the list. The multiplication branch would require that q or p*q
already occurred. A minimum from a prime selector can only use p
or q, and selecting q would first output q itself.
-/

namespace JumpWalk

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
    (0 < out k ∧ ¬(out k).Prime ∧ out k = i*j) ∨
      (∃ p : ℕ, p.Prime ∧ out k = lnm (terms k) p ∧
        (p ∈ terms k ∨ ((i.Prime ↔ j.Prime) ∧ ¬p ∣ j))) := by
  unfold out
  rw [ht]
  let y := if i.Prime ∧ ¬ j.Prime then (if i ∣ j then i * j else lnm (j :: i :: l) i)
    else if j.Prime ∧ ¬ i.Prime then (if j ∣ i then i * j else lnm (j :: i :: l) j)
    else lnm (j :: i :: l) (sInf {q : ℕ | q.Prime ∧ ¬ q ∣ i * j})
  change (0 < y ∧ ¬ y.Prime ∧ y = i*j) ∨ (∃ p : ℕ, p.Prime ∧ y = lnm (j :: i :: l) p ∧
    (p ∈ j :: i :: l ∨ ((i.Prime ↔ j.Prime) ∧ ¬p ∣ j)))
  unfold y
  by_cases h : i.Prime ∧ ¬ j.Prime
  · simp only [h]
    by_cases hd : i ∣ j
    · simp only [hd, if_true]
      left
      refine ⟨Nat.mul_pos hi hj, ?_, rfl⟩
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
        exact ⟨Nat.mul_pos hi hj, Nat.not_prime_mul (by have := h.1.two_le; omega) h.1.ne_one, rfl⟩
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

lemma factor_seen {r q v w : ℕ} (hr : r.Prime) (hq : q.Prime) (h : v*w = r*q) :
    v = q ∨ w = q ∨ v = r*q ∨ w = r*q := by
  have aux {a b : ℕ} (hab : a*b = r*q) (hd : q ∣ a) : a = q ∨ a = r*q := by
    obtain ⟨t,rfl⟩ := hd
    have he : t*b = r := by
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      rw [← Nat.mul_assoc, hab, Nat.mul_comm]
    have ht : t ∣ r := ⟨b, he.symm⟩
    rcases (Nat.dvd_prime hr).mp ht with ht | ht
    · left; rw [ht, Nat.mul_one]
    · right; rw [ht, Nat.mul_comm]
  have hd : q ∣ v*w := by rw [h]; exact dvd_mul_left _ _
  rcases hq.dvd_mul.mp hd with dv | dw
  · have := aux h dv
    tauto
  · have := aux ((Nat.mul_comm w v).trans h) dw
    tauto

lemma prod_prior {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (k : ℕ)
    (hab : q ∉ terms k) (hd : r*q ∈ terms k) :
    ∃ i < k, out i = lnm (terms i) r ∧ out i = r*q := by
  induction k with
  | zero =>
    have hh : 2 < r*q := by have := hq.two_le; have := hr.two_le; nlinarith
    have : r*q = 2 ∨ r*q = 1 := by simpa only [terms, List.mem_cons, List.not_mem_nil, or_false] using hd
    omega
  | succ k ih =>
    have hn : q ∉ terms k := fun h => hab (mem_prior_terms (Nat.le_succ k) h)
    rw [terms, List.mem_cons] at hd
    rcases hd with h | h
    · have he : out k = r*q := h.symm
      by_cases hs : r*q ∈ terms k
      · obtain ⟨i,hi,h⟩ := ih hn hs
        exact ⟨i, by omega, h⟩
      obtain ⟨j,i,l,ht,hi,hj⟩ := positive k
      rcases shape l ht hi hj with bad | ⟨p,hp,hsel,_⟩
      · rw [ht] at hn hs
        simp only [List.mem_cons, not_or] at hn hs
        have := factor_seen hr hq (bad.2.2.symm.trans he)
        tauto
      · have dvd : p ∣ r*q := by
          rw [← he, hsel]
          exact (least_novel_spec _ hp.pos).2.1
        rcases hp.dvd_mul.mp dvd with d | d
        · have hh := ((Nat.dvd_prime hr).mp d).resolve_left hp.ne_one
          exact ⟨k, by omega, hh ▸ hsel, he⟩
        · have hh := ((Nat.dvd_prime hq).mp d).resolve_left hp.ne_one
          rw [hh, novel_eq hq hn] at hsel
          have hlt : q < r*q := by have := hq.pos; have := hr.two_le; nlinarith
          omega
    · obtain ⟨i,hi,h⟩ := ih hn h
      exact ⟨i, by omega, h⟩

lemma jump (p k : ℕ) (hp : p.Prime) (hq : (out k).Prime)
    (h : p * out k < out (k+1)) :
    ∃ n < k, out n = lnm (terms n) p ∧ out n = p * out k := by
  have hn := prior_nonprime k hq
  have hd := (status k hq).2
  have ht : terms (k+1) = out k :: terms k := rfl
  have he : out (k+1) = lnm (terms (k+1)) (out k) := by
    change OMA.S_oeis_a367750.next (terms (k+1)) = _
    rw [ht]
    simp only [OMA.S_oeis_a367750.next, List.headD_cons, List.tail_cons, hn,
      hq, not_false_eq_true, and_self, false_and, if_false, if_true, hd]
  rw [he] at h
  have hm := least_novel_prior (terms (k+1)) (Nat.mul_pos hp.pos hq.pos)
    (dvd_mul_left (out k) p) h
  rw [ht,List.mem_cons] at hm
  have hlt : out k < p * out k := by have := hq.pos; have := hp.two_le; nlinarith
  exact prod_prior hp hq k (prime_fresh hq) (hm.resolve_left hlt.ne')

end JumpWalk

open OMA.R_oeis_a367750_R1_H2_R2

theorem OMA.solution : OMA.R_oeis_a367750_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro p k hp hq hg
  rw [next_eq_a k] at hq hg ⊢
  rw [show k+4 = k+1+3 by omega, next_eq_a (k+1)] at hg
  exact JumpWalk.jump p k hp hq hg