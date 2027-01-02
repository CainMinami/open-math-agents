import OMAReductions.R_oeis_a271778_c2_R1_H2_R1

open OMA.S_oeis_a271778_c2

theorem OMA.solution : OMA.R_oeis_a271778_c2_R1_H2_R1.H2 := by
  intro n x y z
  constructor
  · rintro ⟨w,hn,t,ht⟩
    have hn' : (n:ℤ) = x^2+y^2+z^2+w^2 := by exact_mod_cast hn
    refine ⟨⟨w,?_⟩,3*x+t,3*x-t,by ring,?_⟩
    · linear_combination hn'
    · linear_combination ht - 8*hn'
  · rintro ⟨⟨w,hw⟩,u,v,hadd,hprod⟩
    have hsq : (w.natAbs : ℤ)^2 = w*w := by simp [sq]
    have hn : (n:ℤ) = x^2+y^2+z^2+(w.natAbs:ℤ)^2 := by linear_combination hw-hsq
    refine ⟨w.natAbs,?_,u-3*x,?_⟩
    · exact_mod_cast hn
    · linear_combination hprod - u*hadd + 8*hn
