import OMAStatements.S_mo_149612_c2

namespace OMA.S_mo_149612_c2


set_option maxHeartbeats 2000000 in
private theorem cov (f : Cub) (p q r s : ℤ) (h : p*s-q*r = 1) :
    (f.change p q r s).Q = f.Q.change p q r s := by
  have e : (p*s-q*r)^2 = 1 := by rw [h]; norm_num
  have scale (x y : ℤ) (he : x = (p*s-q*r)^2*y) : x = y := by
    rwa [e, one_mul] at he
  unfold Cub.Q Quad.change Cub.change Cub.eval
  dsimp
  congr 1 <;> apply scale <;> ring

set_option maxHeartbeats 2000000 in
private theorem plane (f : Cub) :
    f.Q.C*f.a - f.Q.B*f.b + f.Q.A*f.c = 0 ∧
    f.Q.C*f.b - f.Q.B*f.c + f.Q.A*f.d = 0 := by
  simp only [Cub.Q]
  constructor <;> ring

/- The rows of the Hankel matrix span the full integral plane when
their minors generate the unit ideal. -/
set_option maxHeartbeats 2000000 in
private theorem spanRows (f : Cub) (hp : f.Q.primitive) (x y z : ℤ)
    (h : f.Q.C*x - f.Q.B*y + f.Q.A*z = 0) :
    ∃ m n : ℤ, x = m*f.a+n*f.b ∧ y = m*f.b+n*f.c ∧ z = m*f.c+n*f.d := by
  obtain ⟨u,v,w,e⟩ := hp
  refine ⟨u*(f.b*y-f.c*x)+v*(f.b*z-f.d*x)+w*(f.c*z-f.d*y),
    u*(f.b*x-f.a*y)+v*(f.c*x-f.a*z)+w*(f.c*y-f.b*z), ?_, ?_, ?_⟩
  all_goals simp only [Cub.Q] at e h
  · linear_combination -x*e + w*h
  · linear_combination -y*e - v*h
  · linear_combination -z*e + u*h

set_option maxHeartbeats 2000000 in
private theorem scalar (a b c d m n l t : ℤ)
    (hp : (Cub.mk a b c d).Q.primitive)
    (hd : (Cub.mk a b c d).Q.disc < -4)
    (h : m*b+n*c = l*a+t*b) (j : m*c+n*d = l*b+t*c)
    (det : m*t-n*l = 1) :
    n = 0 ∧ l = 0 ∧ m = t ∧ (m = 1 ∨ m = -1) := by
  obtain ⟨u,v,w,e⟩ := hp
  simp only [Quad.disc, Cub.Q] at hd e
  let k := u*n - v*(m-t) - w*l
  have hn : n = k*(b^2-a*c) := by
    unfold k
    linear_combination -n*e + v*(b*h-a*j) + w*(c*h-b*j)
  have hl : -l = k*(c^2-b*d) := by
    unfold k
    linear_combination l*e - u*(c*h-b*j) - v*(d*h-c*j)
  have hm : m-t = -k*(b*c-a*d) := by
    unfold k
    linear_combination -(m-t)*e + u*(b*h-a*j) - w*(d*h-c*j)
  have norm : (m+t)^2 + (4*(b^2-a*c)*(c^2-b*d)-(b*c-a*d)^2)*k^2 = 4 := by
    linear_combination 4*det + (m-t-k*(b*c-a*d))*hm + 4*l*hn - 4*k*(b^2-a*c)*hl
  have hk : k = 0 := by
    by_contra ne
    have hk1 : 1 ≤ k^2 := by
      rcases lt_or_gt_of_ne ne with hneg | hpos <;> nlinarith
    have big : 5 ≤ 4*(b^2-a*c)*(c^2-b*d)-(b*c-a*d)^2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hk1 (show 0 ≤ 4*(b^2-a*c)*(c^2-b*d)-(b*c-a*d)^2 by linarith),
      sq_nonneg (m+t)]
  rw [hk] at hn hl hm
  have hn0 : n = 0 := by linarith
  have eq : m = t := by linarith
  refine ⟨hn0, by linarith, eq, ?_⟩
  rw [hn0, ← eq] at det
  have hprod : (m-1)*(m+1) = 0 := by linear_combination det
  rcases mul_eq_zero.mp hprod with he | he <;> omega

set_option maxHeartbeats 2000000 in
private theorem uniqueQ (f g : Cub) (hp : g.Q.primitive) (hd : g.Q.disc < -4)
    (he : f.Q = g.Q) :
    f = g ∨ f = ⟨-g.a,-g.b,-g.c,-g.d⟩ := by
  have h := plane f
  rw [he] at h
  obtain ⟨m,n,ha,hb,hc⟩ := spanRows g hp _ _ _ h.1
  obtain ⟨l,t,hb',hc',hd'⟩ := spanRows g hp _ _ _ h.2
  have nz : g.Q.A ≠ 0 := by
    intro e
    unfold Quad.disc at hd
    rw [e] at hd
    nlinarith [sq_nonneg g.Q.B]
  have det : m*t-n*l = 1 := by
    apply mul_right_cancel₀ nz
    have eq := congrArg Quad.A he
    simp only [Cub.Q] at eq ⊢
    calc
      _ = (m*g.b+n*g.c)*(l*g.a+t*g.b)-(m*g.a+n*g.b)*(l*g.b+t*g.c) := by ring
      _ = _ := by rw [← hb, ← hb', ← ha, ← hc', one_mul, ← eq]; ring
  obtain ⟨hn,hl,ht,hm⟩ := scalar g.a g.b g.c g.d m n l t hp hd
    (hb.symm.trans hb') (hc.symm.trans hc') det
  cases f
  cases g
  rcases hm with hm | hm
  · left
    simp only [hn,hl,← ht,hm,one_mul,zero_mul,add_zero,zero_add] at ha hb hc hd'
    rw [ha,hb,hc,hd']
  · right
    simp only [hn,hl,← ht,hm,neg_one_mul,zero_mul,add_zero,zero_add] at ha hb hc hd'
    rw [ha,hb,hc,hd']

set_option maxHeartbeats 2000000 in
private theorem injectiveQ (f g : Cub) (hp : g.Q.primitive) (hd : g.Q.disc < -4)
    (he : f.Q.proper g.Q) : f.proper g := by
  obtain ⟨p,q,r,s,h,e⟩ := he
  rcases uniqueQ _ g hp hd ((cov f p q r s h).trans e) with eq | eq
  · exact ⟨p,q,r,s,h,eq⟩
  · refine ⟨-p,-q,-r,-s,by simpa using h,?_⟩
    calc
      _ = (let z := f.change p q r s; Cub.mk (-z.a) (-z.b) (-z.c) (-z.d)) := by
        simp only [Cub.change,Cub.eval]
        congr 1 <;> ring
      _ = g := by rw [eq]; simp

set_option maxHeartbeats 2000000 in
private theorem different : ¬ third.proper fourth := by
  rintro ⟨p,q,r,s,h,e⟩
  have he := cov third p q r s h
  rw [e] at he
  have ha := congrArg Quad.A he
  norm_num [third,fourth,Cub.Q,Quad.change] at ha
  have bound : (4*p+17*r)^2 + 23*r^2 = 16 := by linarith
  have hr : r = 0 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with hn | hn <;> nlinarith [sq_nonneg (4*p+17*r)]
  have h1 := congrArg Cub.a e
  norm_num [third,fourth,Cub.change,Cub.eval,hr] at h1
  rw [hr] at bound
  have h2 : p^2 = 1 := by nlinarith
  rw [show p^3 = p by rw [pow_succ,h2,one_mul]] at h1
  subst p
  norm_num at h2

end OMA.S_mo_149612_c2

open OMA.S_mo_149612_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_149612_c2.main := by
  refine ⟨?_,injectiveQ,rfl,rfl,rfl,?_,different⟩
  · rintro f g ⟨p,q,r,s,h,rfl⟩
    exact ⟨p,q,r,s,h,(cov f p q r s h).symm⟩
  · rintro ⟨u,v,w,h⟩
    norm_num [third,Cub.Q] at h
    omega
