import OMAStatements.S_mo_372073_c2
open OMA.S_mo_372073_c2

namespace Branch372073

variable {n : ℕ}

private theorem factorPair {a b U V : ℂ} (h : a ≠ 0 ∨ b ≠ 0) (e : U*b = V*a) :
    ∃ r : ℂ, U = r*a ∧ V = r*b := by
  rcases h with ha|hb
  · refine ⟨U/a,(div_mul_cancel₀ _ ha).symm,?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff ha,e]
  · refine ⟨V/b,?_,(div_mul_cancel₀ _ hb).symm⟩
    rw [div_mul_eq_mul_div,eq_div_iff hb,e]

private theorem uniqueFactor {a b r s : ℂ} (h : a ≠ 0 ∨ b ≠ 0)
    (e : r*a = s*a) (f : r*b = s*b) : r = s :=
  h.elim (fun ha => mul_right_cancel₀ ha e) (fun hb => mul_right_cancel₀ hb f)

private theorem descends (p q : Y n) (h : SameY p q) : SameB (rho p) (rho q) := by
  obtain ⟨u,v,hu,hv,hx,hy,_,hs,ht⟩ := h
  refine ⟨u^n,v^n,pow_ne_zero _ hu,pow_ne_zero _ hv,?_⟩
  simp [rho, hx, hy, hs, ht, mul_pow]

private theorem onto (hn : 0 < n) : Function.Surjective (rho (n := n)) := by
  rintro ⟨a,b,r,t,ab,rt⟩
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq a hn
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq b hn
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a+b) hn
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq r hn
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq t hn
  subst a b r t
  simp only [ne_eq, pow_eq_zero_iff hn.ne'] at ab rt
  exact ⟨⟨x,y,z,s,w,ab,rt,hz⟩,rfl⟩

private theorem scaleRoot (hn : 0 < n) {x y u : ℂ} (_hu : u ≠ 0)
    (h : y^n = u*x^n) : ∃ a : ℂ, a^n = u ∧ y = a*x := by
  by_cases hx : x = 0
  · obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq u hn
    exact ⟨a,ha,by simpa [hx, zero_pow hn.ne', pow_eq_zero_iff hn.ne'] using h⟩
  exact ⟨y/x, by rw [div_pow, h, mul_div_cancel_right₀ _ (pow_ne_zero n hx)],
    (div_mul_cancel₀ _ hx).symm⟩

private theorem orbit (hn : 0 < n) (p q : Y n) :
    SameB (rho p) (rho q) ↔ ∃ g h k, SameY (act g h k p) q := by
  constructor
  · simp only [SameB, rho]
    rintro ⟨u,v,hu,hv,hx,hy,hs,ht⟩
    obtain ⟨b,hb,bs⟩ := scaleRoot hn hv hs
    obtain ⟨c,hc,ct⟩ := scaleRoot hn (mul_ne_zero hu hv) ht
    have nb : b ≠ 0 := by intro e; exact hv (hb.symm.trans (by simp [e,zero_pow hn.ne']))
    let a := c/b
    have ha : a^n = u := by rw [show a = c/b from rfl,div_pow,hc,hb,mul_div_cancel_right₀ _ hv]
    have na : a ≠ 0 := by intro e; exact hu (ha.symm.trans (by simp [e,zero_pow hn.ne']))
    have factor : ∀ x y : ℂ, y^n = u*x^n →
        ∃ g : {w : ℂ // w^n = 1}, y = a*(g.val*x) := by
      intro x y e
      obtain ⟨d,hd,dy⟩ := scaleRoot hn hu e
      refine ⟨⟨d/a, by rw [div_pow,hd,ha,div_self hu]⟩, ?_⟩
      change y = a*(d/a*x)
      rw [← mul_assoc,mul_div_cancel₀ _ na,dy]
    obtain ⟨g,hg⟩ := factor _ _ hx
    obtain ⟨h,hh⟩ := factor _ _ hy
    obtain ⟨k,hk⟩ := factor p.z q.z (by rw [q.fermat,p.fermat,hx,hy,mul_add])
    exact ⟨g,h,k,a,b,na,nb,hg,hh,hk,bs,by
      change q.t = (c/b*b)*p.t
      rw [div_mul_cancel₀ _ nb,ct]⟩
  · rintro ⟨g,h,k,e⟩
    have he := descends _ _ e
    simpa only [SameB, rho, act, mul_pow, g.property, h.property, one_mul] using he

private theorem dp (x i : ℂ) :
    dPower n x i = (n : ℂ)*x^(n-1)*i := by
  have h := (((hasDerivAt_id' (0 : ℂ)).mul_const i).const_add x).pow n
  simp [dPower, ← Pi.pow_def, h.deriv]

private theorem recover (hn : 2 ≤ n) {x i u : ℂ} (hx : x ≠ 0)
    (h : dPower n x i = u*x^n) : i = (u/n)*x := by
  have nn : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [dp] at h
  apply mul_left_cancel₀ (mul_ne_zero nn (pow_ne_zero (n-1) hx))
  rw [h]
  conv => lhs; rhs; rw [← Nat.sub_add_cancel (show 1 ≤ n by omega), pow_succ]
  field_simp

private theorem critical (hn : 2 ≤ n) (p : Y n) :
    Ramified p ↔ p.x = 0 ∨ p.y = 0 ∨ p.z = 0 ∨ p.s = 0 ∨ p.t = 0 := by
  constructor
  · rintro ⟨i,j,k,l,m,hf,⟨u,v,hx,hy,hs,ht⟩,bad⟩
    by_contra! e
    obtain ⟨nx,ny,nz,ns,nt⟩ := e
    have hz : dPower n p.z k = u*p.z^n := by
      rw [hf,hx,hy,p.fermat,mul_add]; rfl
    apply bad
    exact ⟨u/n,v/n,recover hn nx hx,recover hn ny hy,recover hn nz hz,
      recover hn ns hs, by rw [← add_div]; exact recover hn nt ht⟩
  · have hm : n-1 ≠ 0 := by omega
    rintro (e|e|e|e|e)
    · refine ⟨1,0,0,0,0, ?_, ⟨0,0,?_⟩, ?_⟩ <;> simp [dp, e, zero_pow hm]
    · refine ⟨0,1,0,0,0, ?_, ⟨0,0,?_⟩, ?_⟩ <;> simp [dp, e, zero_pow hm]
    · refine ⟨0,0,1,0,0, ?_, ⟨0,0,?_⟩, ?_⟩ <;> simp [dp, e, zero_pow hm]
    · refine ⟨0,0,0,1,0, ?_, ⟨0,0,?_⟩, ?_⟩ <;> simp [dp, e, zero_pow hm]
    · refine ⟨0,0,0,0,1, ?_, ⟨0,0,?_⟩, ?_⟩ <;> simp [dp, e, zero_pow hm]

private theorem support (hn : 2 ≤ n) :
    branch n = l₁ ∪ l₂ ∪ l₃ ∪ l₄ ∪ E := by
  have pos : 0 < n := by omega
  have test (p : Y n) (q : Blowup) (h : SameB (rho p) q) :
      Ramified p ↔ q ∈ l₁ ∪ l₂ ∪ l₃ ∪ l₄ ∪ E := by
    obtain ⟨u,v,hu,hv,ha,hb,hr,ht⟩ := h
    rw [critical hn]
    simp only [Set.mem_union,l₁,l₂,l₃,l₄,E,Set.mem_ofPred_eq,ha,hb,hr,ht,rho,
      ← mul_add,← p.fermat,mul_eq_zero,hu,hv,pow_eq_zero_iff pos.ne']
    tauto
  ext q
  constructor
  · rintro ⟨p,h,hp⟩
    exact (test p q h).mp hp
  · obtain ⟨p,rfl⟩ := onto pos q
    have h : SameB (rho p) (rho p) := ⟨1,1,by simp⟩
    exact fun e => ⟨p,h,(test p _ h).mpr e⟩

end Branch372073

open Branch372073 in
theorem OMA.solution : type_of% @OMA.S_mo_372073_c2.main := by
  intro n hn
  have pos : 0 < n := by omega
  refine ⟨?_, ?_, ?_, descends, onto pos, orbit pos, support hn, ?_⟩
  · intro x y z A B C t hf nz
    have xy : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! h
      have hz : z = 0 := (pow_eq_zero_iff pos.ne').mp (by
        rw [hf,h.1,h.2,zero_pow pos.ne',add_zero])
      simp [h.1,h.2,hz] at nz
    constructor
    · rintro ⟨ne,e,f,g⟩
      obtain ⟨s,rfl,rfl⟩ := factorPair xy e
      have eq : C = s*z := by
        rcases xy with hx|hy
        · apply mul_right_cancel₀ hx
          rw [← f]; ring
        · apply mul_right_cancel₀ hy
          rw [← g]; ring
      subst C
      refine ⟨xy,s,⟨?_,rfl,rfl,rfl⟩,?_⟩
      · by_contra! h
        simp [h.1,h.2] at ne
      · rintro r ⟨_,a,b,_⟩
        exact uniqueFactor xy a.symm b.symm
    · rintro ⟨_,s,⟨ne,rfl,rfl,rfl⟩,_⟩
      refine ⟨?_,by ring,by ring,by ring⟩
      rcases ne with hs|ht
      · exact xy.elim (fun hx => Or.inl (mul_ne_zero hs hx))
          (fun hy => Or.inr (Or.inl (mul_ne_zero hs hy)))
      · exact Or.inr (Or.inr (Or.inr ht))
  · intro a b t U V ab
    constructor
    · rintro ⟨ne,e⟩
      obtain ⟨r,rfl,rfl⟩ := factorPair ab e
      refine ⟨r,⟨?_,rfl,rfl⟩,?_⟩
      · by_contra! h
        simp [h.1,h.2] at ne
      · rintro s ⟨_,x,y⟩
        exact uniqueFactor ab x.symm y.symm
    · rintro ⟨r,⟨ne,rfl,rfl⟩,_⟩
      refine ⟨?_,by ring⟩
      rcases ne with hr|ht
      · exact Or.inr (ab.imp (mul_ne_zero hr) (mul_ne_zero hr))
      · exact Or.inl ht
  · intro p
    simp [rho,mul_pow]
  intro C hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  constructor
  · rw [coeff,if_pos]
    rw [support hn]
    intro q hq
    simp only [Set.mem_union]
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> tauto
  · rcases hc with rfl|rfl|rfl|rfl|rfl
    · refine ⟨⟨0,1,1,1,by norm_num,by norm_num⟩, ?_, ?_⟩ <;>
        norm_num [l₁,l₂,l₃,l₄,E]
    · refine ⟨⟨1,0,1,1,by norm_num,by norm_num⟩, ?_, ?_⟩ <;>
        norm_num [l₁,l₂,l₃,l₄,E]
    · refine ⟨⟨1,-1,1,1,by norm_num,by norm_num⟩, ?_, ?_⟩ <;>
        norm_num [l₁,l₂,l₃,l₄,E]
    · refine ⟨⟨1,1,1,0,by norm_num,by norm_num⟩, ?_, ?_⟩ <;>
        norm_num [l₁,l₂,l₃,l₄,E]
    · refine ⟨⟨1,1,0,1,by norm_num,by norm_num⟩, ?_, ?_⟩ <;>
        norm_num [l₁,l₂,l₃,l₄,E]
