import OMAReductions.R_oeis_a247225_R1_H2_R1_H3_R1
import Mathlib
open OMA.S_oeis_a247225

namespace Closure247

lemma parent {l : List ℕ} {m p : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hd : p ∣ m) (he : p*m = next l) : m ∈ l := by
  let S := {a : ℕ | 0 < a ∧ a ∉ l ∧ 1 < Nat.gcd a (l.getD 2 0) ∧
    Nat.gcd a (l.getD 0 0*l.getD 1 0) = 1}
  change p*m = sInf S at he
  have hs : S.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn,Nat.sInf_empty] at he
    exact (Nat.mul_pos hp.pos hm).ne' he
  have hpm : p*m ∈ S := he.symm ▸ Nat.sInf_mem hs
  obtain ⟨_,_,hg,hc⟩ := hpm
  by_contra h
  have hcop : Nat.Coprime m (l.getD 0 0*l.getD 1 0) :=
    Nat.Coprime.of_dvd_left (dvd_mul_left m p) hc
  have hgm : 1 < Nat.gcd m (l.getD 2 0) := by
    obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hg.ne'
    have hqpm := dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hqm : q ∣ m := (hq.dvd_mul.mp hqpm).elim (fun h => h.trans hd) id
    have hqa := dvd_trans hqd (Nat.gcd_dvd_right _ _)
    exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm)
      (Nat.dvd_gcd hqm hqa))
  have hsmall : sInf S ≤ m := Nat.sInf_le ⟨hm,h,hgm,hcop.gcd_eq_one⟩
  nlinarith [Nat.mul_lt_mul_of_pos_right hp.one_lt hm]

lemma down (n p m : ℕ) (hp : p.Prime) (hm : 0 < m) (hd : p ∣ m)
    (he : p*m ∈ terms n) : m ∈ terms n := by
  induction n with
  | zero =>
    have hle : m ≤ p*m := Nat.le_mul_of_pos_left _ hp.pos
    have hpm := Nat.le_of_dvd hm hd
    have hgt := hp.one_lt
    simp [terms] at he ⊢
    by_contra h
    have hm4 : m = 4 := by omega
    rw [hm4] at he
    omega
  | succ n ih =>
    rw [terms,List.mem_cons] at he ⊢
    exact Or.inr (he.elim (fun e => parent hp hm hd e) ih)

end Closure247

theorem OMA.solution : OMA.R_oeis_a247225_R1_H2_R1_H3_R1.H1 := Closure247.down

