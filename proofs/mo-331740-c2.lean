import OMAStatements.S_mo_331740_c2

open OMA.S_mo_331740_c2

private theorem criterion (a b c d : ℤ) :
    (∃ x y : ℤ, a*x*y + b*x + c*y + d = 1) ↔ test a b c d := by
  unfold test
  dsimp only
  split
  · subst a
    constructor
    · rintro ⟨x,y,h⟩
      rw [show 1-d = b*x+c*y by linarith]
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left b c) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right b c) _)
    · rintro ⟨k,h⟩
      refine ⟨Int.gcdA b c * k, Int.gcdB b c * k, ?_⟩
      rw [Int.gcd_eq_gcd_ab] at h
      linarith
  next ha =>
    have fac (x y : ℤ) :
        a*x*y + b*x + c*y + d = 1 ↔
        (a*x+c)*(a*y+b) = b*c + a*(1-d) := by
      rw [← mul_right_inj' ha]
      constructor <;> intro h <;> linarith
    simp_rw [fac]
    split
    next hd =>
      rw [hd]
      constructor
      · rintro ⟨x,y,h⟩
        rcases mul_eq_zero.mp h with hx | hy
        · exact Or.inl ⟨-x, by linarith⟩
        · exact Or.inr ⟨-y, by linarith⟩
      · rintro (⟨k,h⟩ | ⟨k,h⟩)
        · exact ⟨-k,0,by rw [h]; ring⟩
        · exact ⟨0,-k,by rw [h]; ring⟩
    · constructor
      · rintro ⟨x,y,h⟩
        exact ⟨_,_,h,⟨x,by ring⟩,⟨y,by ring⟩⟩
      · rintro ⟨u,v,h,⟨x,hx⟩,⟨y,hy⟩⟩
        exact ⟨x,y,by rw [← hx, ← hy, sub_add_cancel, sub_add_cancel, h]⟩

theorem OMA.solution : type_of% @OMA.S_mo_331740_c2.main := by
  constructor
  · rintro t ⟨u,rfl⟩
    exact ⟨↑u⁻¹, u.val_inv⟩
  · intro n m f _
    exact exists_congr fun z => criterion _ _ _ _
