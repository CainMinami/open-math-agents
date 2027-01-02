import OMAReductions.R_oeis_a336744_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1


set_option maxHeartbeats 3500000 in
theorem OMA.solution : OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro b _ h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · obtain ⟨k,rfl⟩ : ∃ k, b = 65*k+50 := ⟨b / 65, by omega⟩
    refine ⟨53*k+41, 31*k+24, 58*k+45, 9*k+7, by omega, by omega, by omega, by omega, by omega,
      1,8,6,5,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;> push_cast <;> ring
  · obtain ⟨k,rfl⟩ : ∃ k, b = 101*k+31 := ⟨b / 101, by omega⟩
    refine ⟨25*k+8, 53*k+17, 34*k+11, 37*k+12, by omega, by omega, by omega, by omega, by omega,
      1,10,-4,9,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;> push_cast <;> ring
  · obtain ⟨k,rfl⟩ : ∃ k, b = 101*k+88 := ⟨b / 101, by omega⟩
    refine ⟨65*k+57, 57*k+50, 74*k+65, 33*k+29, by omega, by omega, by omega, by omega, by omega,
      1,10,4,9,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;> push_cast <;> ring
  · obtain ⟨k,rfl⟩ : ∃ k, b = 125*k+85 := ⟨b / 125, by omega⟩
    refine ⟨32*k+22, 74*k+51, 52*k+36, 36*k+25, by omega, by omega, by omega, by omega, by omega,
      2,11,-3,10,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;> push_cast <;> ring
  · obtain ⟨k,rfl⟩ : ∃ k, b = 137*k+14 := ⟨b / 137, by omega⟩
    refine ⟨20*k+2, 82*k+9, 52*k+6, 6*k+1, by omega, by omega, by omega, by omega, by omega,
      4,11,-3,8,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;> push_cast <;> ring
  · obtain ⟨k,rfl⟩ : ∃ k, b = 173*k+138 := ⟨b / 173, by omega⟩
    refine ⟨5*k+4, 54*k+44, 17*k+14, 24*k+20, by omega, by omega, by omega, by omega, by omega,
      2,13,-11,6,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;> push_cast <;> ring
  · obtain ⟨k,rfl⟩ : ∃ k, b = 173*k+84 := ⟨b / 173, by omega⟩
    refine ⟨148*k+72, 76*k+37, 160*k+78, 2*k+1, by omega, by omega, by omega, by omega, by omega,
      2,13,11,6,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;> push_cast <;> ring
  · obtain ⟨k,rfl⟩ : ∃ k, b = 197*k+135 := ⟨b / 197, by omega⟩
    refine ⟨10*k+7, 57*k+40, 17*k+12, 41*k+29, by omega, by omega, by omega, by omega, by omega,
      1,14,-12,7,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;> push_cast <;> ring
  · obtain ⟨k,rfl⟩ : ∃ k, b = 197*k+54 := ⟨b / 197, by omega⟩
    refine ⟨178*k+49, 69*k+19, 185*k+51, 29*k+8, by omega, by omega, by omega, by omega, by omega,
      1,14,12,7,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;> push_cast <;> ring
  · obtain ⟨k,rfl⟩ : ∃ k, b = 205*k+115 := ⟨b / 205, by omega⟩
    refine ⟨2*k+1, 59*k+34, 17*k+10, 11*k+7, by omega, by omega, by omega, by omega, by omega,
      3,14,-12,5,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;> push_cast <;> ring
  · obtain ⟨k,rfl⟩ : ∃ k, b = 205*k+124 := ⟨b / 205, by omega⟩
    refine ⟨74*k+45, 133*k+81, 113*k+69, 49*k+30, by omega, by omega, by omega, by omega, by omega,
      3,14,0,13,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;> push_cast <;> ring
  · obtain ⟨k,rfl⟩ : ∃ k, b = 221*k+118 := ⟨b / 221, by omega⟩
    refine ⟨58*k+31, 147*k+79, 113*k+61, 7*k+4, by omega, by omega, by omega, by omega, by omega,
      5,14,0,11,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;> push_cast <;> ring
  · obtain ⟨k,rfl⟩ : ∃ k, b = 265*k+210 := ⟨b / 265, by omega⟩
    refine ⟨117*k+93, 171*k+136, 162*k+129, 69*k+55, by omega, by omega, by omega, by omega, by omega,
      3,16,2,15,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;> push_cast <;> ring
  · obtain ⟨k,rfl⟩ : ∃ k, b = 281*k+89 := ⟨b / 281, by omega⟩
    refine ⟨13*k+4, 127*k+41, 58*k+19, 17*k+6, by omega, by omega, by omega, by omega, by omega,
      5,16,-10,9,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;> push_cast <;> ring
  · obtain ⟨k,rfl⟩ : ∃ k, b = 293*k+269 := ⟨b / 293, by omega⟩
    refine ⟨52*k+48, 144*k+133, 80*k+74, 94*k+87, by omega, by omega, by omega, by omega, by omega,
      2,17,-9,14,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;> push_cast <;> ring
  · obtain ⟨k,rfl⟩ : ∃ k, b = 293*k+61 := ⟨b / 293, by omega⟩
    refine ⟨205*k+43, 162*k+34, 233*k+49, 76*k+16, by omega, by omega, by omega, by omega, by omega,
      2,17,9,14,by decide,by decide,by decide,?_,?_,?_,?_⟩ <;> push_cast <;> ring
