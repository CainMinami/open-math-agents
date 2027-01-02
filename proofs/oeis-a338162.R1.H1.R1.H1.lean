import OMAReductions.R_oeis_a338162_R1_H1_R1
import Mathlib

open OMA.S_oeis_a338162

private theorem baseD (s : ℕ) (hs : s ∈ ([1,2,10,26,106,122,218,314,970,3370,4234,5018,15850,32762,83546,83642,210250,844058,1005226,1835530,2529130,7894394,27943898,35851322,40269514,125619866,268238890,697668490,700813546] : List ℕ)) :
    ∃ a b k : ℕ, a^2+7*b^2 = 2^k ∧ a^2+b^2 = s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,0,0,by decide,by decide⟩
  · exact ⟨1,1,3,by decide,by decide⟩
  · exact ⟨1,3,6,by decide,by decide⟩
  · exact ⟨5,1,5,by decide,by decide⟩
  · exact ⟨9,5,8,by decide,by decide⟩
  · exact ⟨11,1,7,by decide,by decide⟩
  · exact ⟨13,7,9,by decide,by decide⟩
  · exact ⟨5,17,11,by decide,by decide⟩
  · exact ⟨31,3,10,by decide,by decide⟩
  · exact ⟨57,11,12,by decide,by decide⟩
  · exact ⟨47,45,14,by decide,by decide⟩
  · exact ⟨67,23,13,by decide,by decide⟩
  · exact ⟨87,91,16,by decide,by decide⟩
  · exact ⟨181,1,15,by decide,by decide⟩
  · exact ⟨275,89,17,by decide,by decide⟩
  · exact ⟨101,271,19,by decide,by decide⟩
  · exact ⟨449,93,18,by decide,by decide⟩
  · exact ⟨797,457,21,by decide,by decide⟩
  · exact ⟨999,85,20,by decide,by decide⟩
  · exact ⟨1201,627,22,by decide,by decide⟩
  · exact ⟨393,1541,24,by decide,by decide⟩
  · exact ⟨2795,287,23,by decide,by decide⟩
  · exact ⟨5197,967,25,by decide,by decide⟩
  · exact ⟨4411,4049,27,by decide,by decide⟩
  · exact ⟨5983,2115,26,by decide,by decide⟩
  · exact ⟨7555,8279,29,by decide,by decide⟩
  · exact ⟨16377,181,28,by decide,by decide⟩
  · exact ⟨25199,7917,30,by decide,by decide⟩
  · exact ⟨10089,24475,32,by decide,by decide⟩

private theorem shiftsD (s j : ℕ) (hs : s ∈ ([1,2,10,26,106,122,218,314,970,3370,4234,5018,15850,32762,83546,83642,210250,844058,1005226,1835530,2529130,7894394,27943898,35851322,40269514,125619866,268238890,697668490,700813546] : List ℕ)) :
    ∃ a b k : ℕ, a^2+7*b^2 = 2^k ∧ a^2+b^2 = s*4^j := by
  obtain ⟨a,b,k,h,h'⟩ := baseD s hs
  refine ⟨a*2^j,b*2^j,k+j*2,?_,?_⟩
  · rw [pow_add, pow_mul,← h]
    ring
  · rw [← h',show (4:ℕ)^j=(2^j)^2 by rw [← pow_mul,mul_comm,pow_mul]; rfl]
    ring

theorem OMA.solution : OMA.R_oeis_a338162_R1_H1_R1.H1 := shiftsD
