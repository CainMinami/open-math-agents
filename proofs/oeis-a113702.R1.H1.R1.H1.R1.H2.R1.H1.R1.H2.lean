import OMAReductions.R_oeis_a113702_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a113702_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro F inj zero correct
  have all (d : ℕ) (hd : 0 < d) : ∃ j < 2*d, F j = d := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      let m := 2*d-1
      have mp : 0 < m := by unfold m; omega
      have dv : d ∣ m*(m+1)/2 := by
        rw [show m+1 = 2*d by unfold m; omega,show m*(2*d) = (m*d)*2 by ring,
          Nat.mul_div_cancel _ (by decide : 0<2)]
        exact dvd_mul_left _ _
      obtain ⟨pos,_,le⟩ := correct m mp
      rcases lt_trichotomy (F m) d with h|h|h
      · obtain ⟨j,hj,eq⟩ := ih _ h pos
        have := inj eq
        unfold m at *
        omega
      · exact ⟨m,by unfold m; omega,h⟩
      · obtain ⟨j,hj,eq⟩ := le d dv h
        exact ⟨j,by unfold m at hj; omega,eq⟩
  have onto : Function.Surjective F := by
    intro d
    rcases Nat.eq_zero_or_pos d with rfl|hp
    · exact ⟨0,zero⟩
    · obtain ⟨j,_,e⟩ := all d hp
      exact ⟨j,e⟩
  let g := Function.invFun F
  have gl : Function.LeftInverse g F := Function.leftInverse_invFun inj
  have gr : Function.LeftInverse F g := Function.rightInverse_invFun onto
  refine ⟨g,gl,gr,?_⟩
  intro d hd
  obtain ⟨j,hj,eq⟩ := all d hd
  have jp : 0 < j := by
    by_contra! h
    rw [show j=0 by omega,zero] at eq
    omega
  rw [←eq,gl j,eq]
  exact ⟨jp,hj⟩

