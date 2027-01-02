import OMAReductions.R_oeis_a271778_c2_R1_H2_R1

open OMA.S_oeis_a271778_c2

namespace ScaleFour

private def twice (v : ℕ × ℕ × ℕ × ℕ) := (2*v.1,2*v.2.1,2*v.2.2.1,2*v.2.2.2)

private theorem inj : Function.Injective twice := by
  rintro ⟨x,y,z,w⟩ ⟨a,b,c,d⟩ h
  simp only [twice, Prod.mk.injEq] at h ⊢
  omega

private theorem lift {m : ℕ} {v : ℕ × ℕ × ℕ × ℕ} (h : Represents m v) :
    Represents (4*m) (twice v) := by
  rcases v with ⟨x,y,z,w⟩
  obtain ⟨hn,t,ht⟩ := h
  simp only [twice,Represents,Nat.cast_mul,Nat.cast_ofNat]
  refine ⟨?_,2*t,?_⟩
  · rw [hn]
    ring
  · linear_combination 4*ht

private theorem listed {m : ℕ} (hm : 3750 < m) (h : Listed m) : Listed (4*m) := by
  rcases h with h | ⟨k,a,ha,hka⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  · refine Or.inr ⟨k+1,a,ha,?_⟩
    rw [hka,show 2*(k+1)+1 = 2*k+1+2 by omega,pow_add]
    ring

end ScaleFour

theorem OMA.solution : OMA.R_oeis_a271778_c2_R1_H2_R1.H1 := by
  rintro m hm ⟨⟨v,hv⟩,uniq⟩
  refine ⟨⟨_,ScaleFour.lift hv⟩,?_⟩
  intro h
  exact ScaleFour.listed hm (uniq ⟨v,hv,fun u hu =>
    ScaleFour.inj (h.unique (ScaleFour.lift hu) (ScaleFour.lift hv))⟩)
