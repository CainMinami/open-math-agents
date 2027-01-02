import OMAStatements.S_mo_337202_c2

open OMA.S_mo_337202_c2

private theorem orbit (s : ℝ) (hs : s = 1 ∨ s = -1) (X : V) :
    surface s X ↔ ∃ g, sl g ∧ act g (1,0,s) = X := by
  constructor
  · obtain ⟨u,v,w⟩ := X
    rintro ⟨e,h⟩
    change u*w-v^2 = s at e
    rcases hs with rfl | rfl
    · have hu : 0 < u := h rfl
      have hp := Real.sqrt_pos.2 hu
      have he := Real.sq_sqrt hu.le
      refine ⟨(Real.sqrt u,0,v/Real.sqrt u,1/Real.sqrt u), ?_, ?_⟩
      · simp [sl, hp.ne']
      · simp only [act, Prod.mk.injEq]
        refine ⟨by simpa using he, by field_simp; ring, ?_⟩
        field_simp
        rw [he]
        linarith
    · by_cases hu : u = 0
      · subst u
        have hv : v^2 = 1 := by linarith
        refine ⟨(1,-v,v*(w+1)/2,(1-w)/2), ?_, ?_⟩
        · simp only [sl]
          linear_combination (w+1)/2 * hv
        · simp only [act, Prod.mk.injEq]
          exact ⟨by linear_combination -hv, by ring, by linear_combination (w+1)^2/4 * hv⟩
      · refine ⟨((u+1)/2,(u-1)/2,((u+1)*v+u-1)/(2*u),((u-1)*v+u+1)/(2*u)), ?_, ?_⟩
        · simp only [sl]
          field_simp
          ring
        · simp only [act, Prod.mk.injEq]
          refine ⟨by ring, by field_simp; ring, ?_⟩
          field_simp
          grind => ring
  · rintro ⟨⟨a,b,c,d⟩,hg,rfl⟩
    simp only [sl] at hg
    simp only [surface, act]
    constructor
    · linear_combination s*(a*d-b*c+1) * hg
    · rintro rfl
      simp
      by_cases ha : a = 0
      · subst a
        have hb : b ≠ 0 := by intro h; subst b; norm_num at hg
        positivity
      · positivity

private theorem stabilizer (s : ℝ) (_hs : s = 1 ∨ s = -1)
    (a b c d : ℝ) (h : sl (a,b,c,d)) :
    act (a,b,c,d) (1,0,s) = (1,0,s) ↔ c = -s*b ∧ d = a := by
  simp only [sl] at h
  simp only [act, Prod.mk.injEq]
  constructor
  · rintro ⟨e,f,_⟩
    constructor
    · linear_combination a*f - c*e - s*b*h
    · linear_combination a*h - d*e + b*f
  · rintro ⟨rfl,rfl⟩
    refine ⟨by linear_combination h, by ring, ?_⟩
    linear_combination s*h

private theorem kerAct (s : ℝ) (hs : s = 1 ∨ s = -1) (g : M) (hg : sl g) :
    (∀ X, surface s X → act g X = X) ↔ g = (1,0,0,1) ∨ g = (-1,0,0,-1) := by
  constructor
  · obtain ⟨a,b,c,d⟩ := g
    intro f
    have e := f (1,0,s) (by simp [surface])
    obtain ⟨rfl,rfl⟩ := (stabilizer s hs a b c d hg).mp e
    have p := congrArg Prod.fst (f (1,1,s+1) (by simp [surface]))
    have q := congrArg Prod.fst (f (1,-1,s+1) (by simp [surface]))
    simp only [act, sl] at p q hg
    have hb : b^2 = 0 := by linear_combination p/2 + q/2 - hg
    have bz := sq_eq_zero_iff.mp hb
    subst b
    have ha : d = 1 ∨ d = -1 := by
      apply eq_or_eq_neg_of_sq_eq_sq
      linear_combination hg
    rcases ha with rfl | rfl <;> simp
  · rintro (rfl | rfl) ⟨u,v,w⟩ _ <;> simp [act]

private theorem patch (s : ℝ) (X : V) :
    (surface s X ∧ 0 < X.1) ↔ ∃ x z : ℝ, 0 < z ∧ chart s x z = X := by
  obtain ⟨u,v,w⟩ := X
  simp only [surface, chart, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨e,_⟩,hu⟩
    refine ⟨v/u,1/u,by positivity,by field_simp,by field_simp,?_⟩
    field_simp
    linarith
  · rintro ⟨x,z,hz,rfl,rfl,rfl⟩
    exact ⟨⟨by field_simp; ring, fun _ => by positivity⟩, by positivity⟩

theorem OMA.solution : type_of% @OMA.S_mo_337202_c2.main := by
  intro s hs
  refine ⟨?_, ?_, orbit s hs, stabilizer s hs, kerAct s hs, patch s, ?_, ?_⟩
  · rintro ⟨a,b,c,d⟩ ⟨p,q,r,t⟩ h k
    simp only [sl, mul] at *
    constructor
    · linear_combination (p*t-q*r)*h + k
    · rintro ⟨u,v,w⟩
      simp only [act, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
  · rintro ⟨a,b,c,d⟩ h ⟨u,v,w⟩ ⟨p,q,r⟩
    simp only [sl] at h
    simp only [act, chord]
    linear_combination s*((v-q)^2-(u-p)*(w-r))*(a*d-b*c+1)*h
  · constructor
    · intro h
      rcases hs with e | e
      · exact e
      · subst s
        have := h (0,1,0) (by norm_num [surface])
        norm_num at this
    · exact fun e X h => h.2 e
  · intro x z y w hz hw
    simp only [chord, chart]
    rcases hs with rfl | rfl <;> field_simp <;> ring
