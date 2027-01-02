import OMAReductions.R_oeis_a099154_R1_H1_R3_H2_R1
import Mathlib

open ArithmeticFunction Finset OMA.R_oeis_a099154_R1_H1_R3_H2_R1

lemma reindex {k t p : ℕ} (hk : 2 ≤ k) (_tk : t < k) (hp : p.Prime) (pk : p ≤ k)
    (lt : t^3 ≤ (k+1)^2) (gt : (k+1)^2 < (t+1)^3) :
    let S := (Ico (k^2+3) ((k+1)^2)).filter (fun n =>
      (k+1)^2 < n.minFac^3 ∧ (k+1)^2 < (n-2).minFac^3)
    (S.filter (fun n => p ∣ n)).card =
    ((Icc (k+1) (((k+1)^2-1)/p)).filter (fun r =>
      t < p ∧ k^2+2 < p*r ∧ Nat.Prime r ∧ (p*r-2).Coprime t.factorial)).card := by
  intro S
  symm
  apply card_bij (fun r _ => p*r)
  · intro r hr
    obtain ⟨hrange,tp,low,rp,cop⟩ := mem_filter.mp hr
    obtain ⟨kr,rle⟩ := mem_Icc.mp hrange
    have top := (Nat.le_div_iff_mul_le hp.pos).mp rle
    rw [mul_comm] at top
    have h3 : 3 < p*r := by nlinarith
    have h1 : 1 < p*r := by omega
    have cp : p.Coprime t.factorial := hp.coprime_iff_not_dvd.mpr
      (fun h => tp.not_ge (hp.dvd_factorial.mp h))
    have cr : r.Coprime t.factorial := rp.coprime_iff_not_dvd.mpr
      (fun h => by have := rp.dvd_factorial.mp h; omega)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_,?_⟩,dvd_mul_right _ _⟩
    · exact (cube_iff h1 lt gt).mpr (cp.mul_left cr)
    · exact (cube_iff (by omega) lt gt).mpr cop
  · intro r hr s hs eq
    exact Nat.eq_of_mul_eq_mul_left hp.pos eq
  · intro n hn
    obtain ⟨hn,dv⟩ := mem_filter.mp hn
    obtain ⟨range,hc,hr⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Ico.mp range
    have e := Nat.mul_div_cancel' dv
    obtain ⟨me,rp,rk⟩ := fibre hk (show k^2 < n by omega) (by omega) hc hp pk dv
    have top : n/p ≤ ((k+1)^2-1)/p := by
      apply (Nat.le_div_iff_mul_le hp.pos).mpr
      rw [mul_comm,e]
      omega
    have h3 : 3 < n := by nlinarith
    have h1 : 1 < n := by omega
    have tp : t < p := by
      rw [← me]
      exact (small_free h1).mpr ((cube_iff h1 lt gt).mp hc)
    refine ⟨n/p,mem_filter.mpr ⟨mem_Icc.mpr ⟨rk,top⟩,tp,?_,rp,?_⟩,e⟩
    · rw [e]; omega
    · rw [e]; exact (cube_iff (by omega) lt gt).mp hr

theorem OMA.solution : OMA.R_oeis_a099154_R1_H1_R3_H2_R1.H2 := by
  intro k t p hk tk hp pk lo hi
  exact reindex hk tk hp pk lo hi
