import OMAStatements.S_oeis_a083338_c2

open OMA.S_oeis_a083338_c2

private theorem binary (n : ℕ) (h : Even n) :
    0 < a n ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  simp only [a, if_pos h, Finset.card_pos, Finset.Nonempty, Prod.exists,
    Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨p,q,_,hp,hq,_,e⟩
    exact ⟨p,q,hp,hq,e⟩
  · rintro ⟨p,q,hp,hq,e⟩
    rcases le_total p q with l | l
    · exact ⟨p,q,by omega,hp,hq,l,e⟩
    · exact ⟨q,p,by omega,hq,hp,l,by omega⟩

private theorem ternary (n : ℕ) (h : Odd n) :
    0 < a n ↔ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  simp only [a, if_neg (Nat.not_even_iff_odd.mpr h), Finset.card_pos,
    Finset.Nonempty, Prod.exists, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨p,q,r,_,hp,hq,hr,_,_,e⟩
    exact ⟨p,q,r,hp,hq,hr,e⟩
  · rintro ⟨p,q,r,hp,hq,hr,e⟩
    rcases le_total p q with x | x
    · rcases le_total q r with y | y
      · exact ⟨p,q,r,by omega,hp,hq,hr,x,y,e⟩
      rcases le_total p r with z | z
      · exact ⟨p,r,q,by omega,hp,hr,hq,z,y,by omega⟩
      · exact ⟨r,p,q,by omega,hr,hp,hq,z,x,by omega⟩
    · rcases le_total p r with y | y
      · exact ⟨q,p,r,by omega,hq,hp,hr,x,y,by omega⟩
      rcases le_total q r with z | z
      · exact ⟨q,r,p,by omega,hq,hr,hp,z,y,by omega⟩
      · exact ⟨r,q,p,by omega,hr,hq,hp,z,x,by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a083338_c2.main := by
  constructor
  · intro H
    constructor
    · intro n h hn
      apply (binary n h).mp
      apply (H n (by omega)).mpr
      obtain ⟨k,hk⟩ := h
      omega
    · intro n h hn
      exact (ternary n h).mp ((H n (by omega)).mpr (by omega))
  · rintro ⟨B,T⟩ n hn
    rcases Nat.even_or_odd n with h | h
    · rw [binary n h]
      specialize B n h
      obtain ⟨k,hk⟩ := h
      constructor
      · rintro ⟨p,q,hp,hq,e⟩
        have := hp.two_le
        have := hq.two_le
        omega
      · intro H
        exact B (by omega)
    · rw [ternary n h]
      specialize T n h
      obtain ⟨k,hk⟩ := h
      constructor
      · rintro ⟨p,q,r,hp,hq,hr,e⟩
        have := hp.two_le
        have := hq.two_le
        have := hr.two_le
        omega
      · intro H
        exact T (by omega)
