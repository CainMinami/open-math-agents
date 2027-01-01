import OMAStatements.S_mo_283201_c2
open OMA.S_mo_283201_c2

private theorem sqIdeal (a B N : ℤ) (h : IsCoprime a B) (hn : a^2 ∣ N) :
    idealSquare B N a := by
  obtain ⟨s,t,ht⟩ := h
  obtain ⟨d,hd⟩ := hn
  intro x y
  constructor
  · rintro ⟨i,j,l,hx,_⟩
    exact ⟨i-d*l, by rw [hx, hd]; ring⟩
  · rintro ⟨i,hi⟩
    refine ⟨i+d*(t*y), s*y, t*y, ?_, ?_⟩
    · rw [hi, hd]; ring
    · linear_combination -y * ht

theorem OMA.solution : type_of% @OMA.S_mo_283201_c2.main := by
  intro p m n r u v w z A D C ε k hp pos unram _ hk hr he det basis trans
  obtain ⟨T,hT⟩ := hr
  simp only [form, one_pow, mul_one] at hT
  have ep : ε^2 = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  have nz := pow_ne_zero k pos.ne'
  obtain ⟨a,ha⟩ := (basis u v).mpr ⟨1,0,by ring,by ring⟩
  obtain ⟨b,hb⟩ := (basis w z).mpr ⟨0,1,by ring,by ring⟩
  let B := m+2*p*r
  have cop : IsCoprime p B := by
    apply hp.coprime_iff_not_dvd.mpr
    rintro ⟨q,hq⟩
    unfold B at hq
    apply unram
    refine ⟨(q-2*r)*m-4*n, ?_⟩
    linear_combination m * hq
  refine ⟨B,T,?_,?_,?_,?_,?_⟩
  · unfold B
    rw [pow_succ]
    linear_combination 4*p*hT
  · refine ⟨1,-r,0,1,by ring,?_⟩
    intro x y
    unfold form B
    linear_combination y^2*hT
  · refine ⟨a,b,ε*v,ε*z,?_,?_⟩
    · apply mul_left_cancel₀ nz
      linear_combination ε*det - ε*z*ha + ε*v*hb + p^k*ep
    intro x y
    apply mul_left_cancel₀ nz
    rw [← trans, show u = p^k*a+r*v by linear_combination ha,
      show w = p^k*b+r*z by linear_combination hb, pow_succ]
    unfold form B
    have ee : ε*(ε*v*x+ε*z*y) = v*x+z*y := by linear_combination (v*x+z*y)*ep
    have es : (ε*v*x+ε*z*y)^2 = (v*x+z*y)^2 := by linear_combination (v*x+z*y)^2*ep
    rw [es]
    rw [show ε*(m+2*p*r)*(a*x+b*y)*(ε*v*x+ε*z*y) = (m+2*p*r)*(a*x+b*y)*(v*x+z*y) by linear_combination (m+2*p*r)*(a*x+b*y)*ee]
    linear_combination (v*x+z*y)^2*hT
  · apply sqIdeal p B _ cop
    rcases hk with h | h <;> subst k
    · exact ⟨T,rfl⟩
    · exact ⟨p^2*T,by ring⟩
  · intro h
    subst k
    exact sqIdeal _ _ _ cop.pow_left ⟨T,by ring⟩
