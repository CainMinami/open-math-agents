import OMAReductions.R_oeis_a064097_R1_H2_R1_H2_R1_H1_R1_H1_R1



theorem OMA.solution : OMA.R_oeis_a064097_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro a a1 ap am w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro hw
    by_cases one : w = 1
    · exact ⟨[],by simp,by simp [one],by simp [one,a1]⟩
    by_cases hp : w.Prime
    · obtain ⟨L,hL,hpL,he⟩ := ih (w-1) (by omega) (by omega)
      refine ⟨w::L,?_,?_,?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl|h
        · exact hp
        exact hL q h
      · simp only [List.prod_cons,List.map_cons,hpL]
      · rw [List.length_cons,he,ap w hp,add_comm]
    obtain ⟨x,⟨y,hy⟩,hx,hxw⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 1 < w) hp
    have hyy : 1 < y := by nlinarith
    obtain ⟨L,hL,hpL,hl⟩ := ih x hxw (by omega)
    obtain ⟨K,hK,hpK,hk⟩ := ih y (by nlinarith) (by omega)
    refine ⟨L++K,?_,?_,?_⟩
    · intro q hq
      exact (List.mem_append.mp hq).elim (hL q) (hK q)
    · rw [List.prod_append,List.map_append,List.prod_append,hpL,hpK,hy]
      ring
    · rw [List.length_append,hl,hk,hy,am x y hx hyy]
