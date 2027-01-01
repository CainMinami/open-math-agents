import OMAReductions.R_oeis_a358026_R2_H1_R1
import Mathlib

open OMA.S_oeis_a358026 OMA.R_oeis_a358026_R2

theorem OMA.solution : OMA.R_oeis_a358026_R2_H1_R1.H1 := by
  intro k hc hnp
  obtain ⟨h0,_,_,hpos,hinj,hstep,hmin⟩ := execution
  have rule : Rule (a (k+2)) (a (k+3)) (a (k+4)) := (hstep k).2.2
  rcases rule with ⟨_,_,hg⟩ | ⟨hg,hsub,ha,hb⟩ | ⟨_,_,p,hp,hd,_,hm⟩
  · exact (hg.ne' hc.symm).elim
  · have hgt : 1 < a (k+4) := by
      have hp : 0 < a (k+4) := hpos (k+3)
      have ne : a (k+4) ≠ 1 := fun h => (by
        have hx : k+3 = 0 := hinj (h.trans h0.symm)
        omega)
      omega
    have best (m : ℕ) (hm : 0 < m) (hu : ∀ t < k+3, a (t+1) ≠ m)
        (hi : m.Coprime (a (k+2))) (hj : m.Coprime (a (k+3))) : a (k+4) ≤ m :=
      hmin k m ⟨hm,hu,Or.inr (Or.inl ⟨hg,hsub,hi,hj⟩)⟩
    have occurs (m : ℕ) (hm : 0 < m) (hl : m < a (k+4)) (hd : m ∣ a (k+4)) :
        ∃ i < k+3, a (i+1) = m := by
      by_contra! h
      exact hl.not_ge (best m hm h (Nat.Coprime.of_dvd_left hd ha)
        (Nat.Coprime.of_dvd_left hd hb))
    refine ⟨hg,hsub,ha,?_,?_⟩
    · let x := a (k+4)
      let r := x.minFac
      have hr : r.Prime := Nat.minFac_prime (show x ≠ 1 from hgt.ne')
      have hrlt : r < x := (Nat.not_prime_iff_minFac_lt hgt).mp hnp
      obtain ⟨s,hs⟩ : r ∣ x := Nat.minFac_dvd _
      have hs1 : 1 < s := by
        by_contra! h
        have := Nat.mul_le_mul_left r h
        rw [mul_one] at this
        omega
      have hslt : s < x := by
        rw [hs]
        simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt (show 0 < s by omega)
      obtain ⟨i,hi,ei⟩ := occurs r hr.pos hrlt (Nat.minFac_dvd _)
      obtain ⟨j,hj,ej⟩ := occurs s (by omega) hslt ⟨r, hs.trans (Nat.mul_comm r s)⟩
      exact ⟨i,hi,j,hj,ei.symm ▸ hr.one_lt,ej.symm ▸ hs1,by rw [ei,ej]; exact hs⟩
    · intro p hp hf
      have le := best p hp.pos (fun t ht he => hf t ht (he ▸ dvd_refl _))
        (hp.coprime_iff_not_dvd.mpr (hf (k+1) (by omega)))
        (hp.coprime_iff_not_dvd.mpr (hf (k+2) (by omega)))
      exact lt_of_le_of_ne le (fun eq => hnp (eq.symm ▸ hp))
  · exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd hm hc).elim
