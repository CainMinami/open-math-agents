import OMAStatements.S_mo_338317_c2

open OMA.S_mo_338317_c2

namespace FourthPower

variable {p q r : Form}

/- 这里只允许行列式为 1 的整换基。 -/
def Rel (p q : Form) : Prop :=
  ∃ i j k l : ℤ, i*l-j*k = 1 ∧
    ∀ x y : ℤ, p.eval x y = q.eval (i*x+j*y) (k*x+l*y)

lemma Rel.refl (p : Form) : Rel p p :=
  ⟨1,0,0,1,by decide,by intro x y; simp⟩

lemma Rel.trans (hp : Rel p q) (hq : Rel q r) : Rel p r := by
  obtain ⟨i,j,k,l,h,e⟩ := hp
  obtain ⟨a,b,c,d,t,f⟩ := hq
  refine ⟨a*i+b*k,a*j+b*l,c*i+d*k,c*j+d*l,?_,?_⟩
  · linear_combination (a*d-b*c)*h + t
  · intro x y
    rw [e,f]
    congr 1 <;> ring

lemma Rel.symm (hp : Rel p q) : Rel q p := by
  obtain ⟨i,j,k,l,h,e⟩ := hp
  refine ⟨l,-j,-k,i,by linear_combination h,?_⟩
  intro x y
  rw [e]
  congr 1
  · linear_combination -x*h
  · linear_combination -y*h

lemma primVec {i j k l x y : ℤ} (h : i*l-j*k = 1) (g : Int.gcd x y = 1) :
    Int.gcd (i*x+j*y) (k*x+l*y) = 1 := by
  obtain ⟨s,t,e⟩ := Int.gcd_dvd_iff.mp (show Int.gcd x y ∣ 1 by rw [g])
  apply Nat.eq_one_of_dvd_one
  apply Int.gcd_dvd_iff.mpr
  refine ⟨s*l-t*k,t*i-s*j,?_⟩
  linear_combination e - (x*s+y*t)*h

lemma divEval (p : Form) (x y : ℤ) : (p.content : ℤ) ∣ p.eval x y := by
  have h := Int.gcd_dvd_left (Int.gcd p.a p.b : ℤ) p.c
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left (h.trans (Int.gcd_dvd_left ..)) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h.trans (Int.gcd_dvd_right ..)) _) _))
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right ..) _)

lemma bez (hp : p.content = 1) :
    ∃ s t : ℤ, (Int.gcd p.a p.b : ℤ)*s + p.c*t = 1 := by
  unfold Form.content at hp
  obtain ⟨s,t,h⟩ := Int.gcd_dvd_iff.mp (show Int.gcd (Int.gcd p.a p.b : ℤ) p.c ∣ 1 by rw [hp])
  exact ⟨s,t,by simpa using h.symm⟩

lemma Rel.prim (h : Rel p q) (hp : p.content = 1) : q.content = 1 := by
  obtain ⟨i,j,k,l,_,e⟩ := h
  have H (x y : ℤ) : (q.content : ℤ) ∣ p.eval x y := e x y ▸ divEval q _ _
  have a := H 1 0
  have b := H 1 1
  have c := H 0 1
  simp [Form.eval] at a b c
  have hb : (q.content : ℤ) ∣ p.b := by
    simpa using dvd_sub (dvd_sub b c) a
  unfold Form.content at hp
  apply Nat.eq_one_of_dvd_one
  rw [← hp]
  exact Int.dvd_gcd (by exact_mod_cast (Int.dvd_gcd a hb)) c

/- 乘积坐标 (xx', xy'+yx', yy') 上的二次型与面积形式分别控制
倍乘的值与换基的行列式。 -/
structure Triple where
  x : ℤ
  y : ℤ
  z : ℤ

def lin (P Q : Triple) (x y : ℤ) : Triple :=
  ⟨P.x*x+Q.x*y, P.y*x+Q.y*y, P.z*x+Q.z*y⟩

def norm (p : Form) (P : Triple) : ℤ :=
  p.a^2*P.x^2 + p.a*p.b*P.x*P.y + p.a*p.c*P.y^2 +
    (p.b^2-2*p.a*p.c)*P.x*P.z + p.b*p.c*P.y*P.z + p.c^2*P.z^2

def area (p : Form) (P Q : Triple) : ℤ :=
  p.a*(P.x*Q.y-P.y*Q.x)+p.b*(P.x*Q.z-P.z*Q.x)+p.c*(P.y*Q.z-P.z*Q.y)

structure DupData (p : Form) where
  g : ℤ
  A : ℤ
  B : ℤ
  u : ℤ
  v : ℤ
  hg : g = (Int.gcd p.a p.b : ℤ)
  ha : p.a = g*A
  hb : p.b = g*B
  huv : A*u+B*v = 1
  formula : p.dup = ⟨A^2,p.b-2*A*v*p.c,p.c*(g*u+p.c*v^2)⟩

def data (p : Form) (h : p.a ≠ 0) : DupData p := by
  let g : ℤ := Int.gcd p.a p.b
  have hg : g ≠ 0 := by
    have := Int.gcd_pos_of_ne_zero_left p.b h
    unfold g
    omega
  have ha : p.a = g*(p.a/g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)).symm
  have hb : p.b = g*(p.b/g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)).symm
  refine ⟨g,p.a/g,p.b/g,Int.gcdA p.a p.b,Int.gcdB p.a p.b,rfl,ha,hb,?_,rfl⟩
  apply mul_left_cancel₀ hg
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← ha, ← hb, mul_one]
  exact (Int.gcd_eq_gcd_ab ..).symm

lemma dupFacts (h : p.a ≠ 0) : p.dup.a ≠ 0 ∧ p.dup.disc = p.disc := by
  let d := data p h
  rw [d.formula]
  constructor
  · exact pow_ne_zero 2 (show d.A ≠ 0 from fun he => h (d.ha.trans (by rw [he,mul_zero])))
  · simp only [Form.disc,d.ha,d.hb]
    linear_combination -4*d.A*d.g*p.c*d.huv

namespace DupData

variable (d : DupData p)

def fst (P : Triple) := d.g*P.x + d.v*p.c*P.y - d.u*p.c*P.z
def snd (P : Triple) := d.A*P.y + d.B*P.z

lemma norm_eq (P : Triple) : p.dup.eval (d.fst P) (d.snd P) = norm p P := by
  rw [d.formula]
  simp only [Form.eval, fst, snd, norm, d.ha, d.hb]
  linear_combination p.c*(-2*d.A*P.x*P.z*d.g + d.A*P.y^2*d.g +
    d.A*P.z^2*p.c*d.u + d.B*P.y*P.z*d.g + d.B*P.z^2*p.c*d.v + P.z^2*p.c)*d.huv

lemma area_eq (P Q : Triple) :
    d.fst P*d.snd Q - d.fst Q*d.snd P = area p P Q := by
  simp only [area,fst,snd,d.ha,d.hb]
  linear_combination p.c*(P.y*Q.z-P.z*Q.y)*d.huv

lemma map_lin (P Q : Triple) (x y : ℤ) :
    p.dup.eval (d.fst P*x+d.fst Q*y) (d.snd P*x+d.snd Q*y) = norm p (lin P Q x y) := by
  rw [← d.norm_eq]
  congr 1 <;> simp only [fst,snd,lin] <;> ring

/- 原式本原时，两个基向量都有整提升。 -/
lemma section_exists (h : p.a ≠ 0) (hp : p.content = 1) :
    ∃ P Q : Triple, area p P Q = 1 ∧ ∀ x y, p.dup.eval x y = norm p (lin P Q x y) := by
  let d := data p h
  obtain ⟨s,t,e⟩ := bez hp
  rw [← d.hg] at e
  let P : Triple := ⟨s,t*d.B,-t*d.A⟩
  let Q : Triple := ⟨0,d.u,d.v⟩
  have f : d.fst P = 1 := by
    simp only [fst,P]
    linear_combination e + p.c*t*d.huv
  have g : d.snd P = 0 := by simp only [snd,P]; ring
  have i : d.fst Q = 0 := by simp only [fst,Q]; ring
  have j : d.snd Q = 1 := d.huv
  refine ⟨P,Q,?_,?_⟩
  · rw [← d.area_eq,f,g,i,j]; norm_num
  · intro x y
    rw [← d.map_lin,f,g,i,j]
    simp

end DupData

lemma dupPrim (h : p.a ≠ 0) (hp : p.content = 1) : p.dup.content = 1 := by
  let d := data p h
  let n : ℤ := p.dup.content
  have H (x y z : ℤ) : n ∣ norm p ⟨x,y,z⟩ := by
    rw [← d.norm_eq]
    exact divEval ..
  obtain ⟨aa,ha⟩ := H 1 0 0
  obtain ⟨cc,hc⟩ := H 0 0 1
  obtain ⟨ac,hac⟩ := H 0 1 0
  obtain ⟨ab,hab⟩ := H 1 1 0
  obtain ⟨bc,hbc⟩ := H 0 1 1
  obtain ⟨bb,hb⟩ := H 1 0 1
  simp only [norm] at ha hc hac hab hbc hb
  obtain ⟨s,t,e⟩ := bez hp
  rw [Int.gcd_eq_gcd_ab] at e
  let i := Int.gcdA p.a p.b*s
  let j := Int.gcdB p.a p.b*s
  have one : p.a*i+p.b*j+p.c*t = 1 := by unfold i j; linear_combination e
  have div : n ∣ 1 := by
    refine ⟨aa*i^2+(bb-aa-cc+2*ac)*j^2+cc*t^2+2*(ab-aa-ac)*i*j+
      2*(bc-cc-ac)*j*t+2*ac*i*t,?_⟩
    linear_combination -(p.a*i+p.b*j+p.c*t+1)*one +
      (i^2-j^2-2*i*j)*ha + (t^2-j^2-2*j*t)*hc +
      (2*j^2-2*i*j-2*j*t+2*i*t)*hac + 2*i*j*hab + 2*j*t*hbc + j^2*hb
  exact_mod_cast Int.eq_one_of_dvd_one (show 0 ≤ (p.dup.content : ℤ) by omega) div

def subst (q : Form) (i j k l : ℤ) : Form :=
  ⟨q.eval i k, 2*q.a*i*j+q.b*(i*l+j*k)+2*q.c*k*l, q.eval j l⟩

lemma subst_eval (q : Form) (i j k l x y : ℤ) :
    (subst q i j k l).eval x y = q.eval (i*x+j*y) (k*x+l*y) := by
  simp only [Form.eval,subst]
  ring

lemma subst_eq {i j k l : ℤ} (e : ∀ x y, p.eval x y = q.eval (i*x+j*y) (k*x+l*y)) :
    p = subst q i j k l := by
  have a := e 1 0
  have b := e 1 1
  have c := e 0 1
  cases p
  simp only [Form.eval] at a b c
  unfold subst Form.eval
  congr 1
  · linear_combination a
  · linear_combination b - a - c
  · linear_combination c

lemma Rel.disc (h : Rel p q) : p.disc = q.disc := by
  obtain ⟨i,j,k,l,t,e⟩ := h
  rw [subst_eq e]
  simp only [subst,Form.disc,Form.eval]
  linear_combination (q.b^2-4*q.a*q.c)*(i*l-j*k+1)*t

def symSq (i j k l : ℤ) (P : Triple) : Triple :=
  ⟨i^2*P.x+i*j*P.y+j^2*P.z, 2*i*k*P.x+(i*l+j*k)*P.y+2*j*l*P.z,
    k^2*P.x+k*l*P.y+l^2*P.z⟩

lemma area_sub (q : Form) (i j k l : ℤ) (P Q : Triple) :
    area q (symSq i j k l P) (symSq i j k l Q) =
    (i*l-j*k)*area (subst q i j k l) P Q := by
  simp only [area,subst,Form.eval,symSq]
  ring

lemma norm_sub (q : Form) (i j k l : ℤ) (P : Triple) :
    norm (subst q i j k l) P = norm q (symSq i j k l P) := by
  simp only [norm,subst,Form.eval,symSq]
  ring

lemma Rel.dup (h : Rel p q) (hp : p.a ≠ 0) (hq : q.a ≠ 0) (pr : p.content = 1) :
    Rel p.dup q.dup := by
  obtain ⟨P,Q,s,e⟩ := DupData.section_exists hp pr
  obtain ⟨i,j,k,l,t,f⟩ := h
  let d := data q hq
  let U := symSq i j k l P
  let V := symSq i j k l Q
  refine ⟨d.fst U,d.fst V,d.snd U,d.snd V,?_,?_⟩
  · rw [d.area_eq, area_sub, ← subst_eq f, s, t, one_mul]
  · intro x y
    rw [e,d.map_lin,subst_eq f,norm_sub]
    congr 1
    simp only [lin,U,V,symSq]
    congr 1 <;> ring

def Rep (q : Form) (m : ℤ) : Prop :=
  ∃ x y : ℤ, Int.gcd x y = 1 ∧ q.eval x y = m

lemma Rel.rep {m : ℤ} (h : Rel p q) (r : Rep p m) : Rep q m := by
  obtain ⟨i,j,k,l,t,e⟩ := h
  obtain ⟨x,y,g,f⟩ := r
  exact ⟨_,_,primVec t g,(e x y).symm.trans f⟩


/- 先使非零首项系数的绝对值最小，再用剪切变换约化中间系数。 -/

lemma minAbs {α : Type} (P : α → Prop) (f : α → ℤ) (ex : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → |f x| ≤ |f y| := by
  classical
  have h : ∃ n : ℕ, ∃ x, P x ∧ (f x).natAbs = n := by
    obtain ⟨x,hx⟩ := ex
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,e⟩ := Nat.find_spec h
  refine ⟨x,hx,fun y hy => ?_⟩
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs, e]
  exact_mod_cast Nat.find_min' h ⟨y,hy,rfl⟩

lemma center (p : Form) (ha : p.a ≠ 0) :
    ∃ q, Rel p q ∧ q.a = p.a ∧ |q.b| ≤ |q.a| := by
  let n := (p.b + |p.a|) / (2*p.a)
  let q := subst p 1 (-n) 0 1
  have r : Rel q p := ⟨1,-n,0,1,by ring,subst_eval _ _ _ _ _⟩
  have e : q.a = p.a := by simp [q,subst,Form.eval]
  refine ⟨q,r.symm,e,?_⟩
  have t : 2*p.a ≠ 0 := by omega
  have hi := Int.emod_lt (p.b + |p.a|) t
  rw [Int.natCast_natAbs,abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)] at hi
  have lo := Int.emod_nonneg (p.b + |p.a|) t
  have eq : q.b + |p.a| = (p.b + |p.a|) % (2*p.a) := by
    simp only [q,subst,n,Int.emod_def]
    ring
  rw [e,abs_le]
  omega

lemma factor_bound {x y : ℤ} (h : x ≠ 0) : |y| ≤ |x*y| := by
  rw [abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs h)

lemma absMax (x : ℤ) : |x| = max x (-x) := by
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h,max_eq_right (by omega)]
  · rw [abs_of_nonneg h,max_eq_left (by omega)]

lemma smallForm (hp : p.a ≠ 0) (pr : p.content = 1) :
    ∃ q, Rel p q ∧ q.a ≠ 0 ∧ q.a^2 ≤ |p.disc|+1 ∧ |q.b| ≤ |q.a| ∧
     (p.disc = 0 → q.b = 0 ∧ q.c = 0) := by
  obtain ⟨r,⟨rr,ra⟩,mn⟩ := minAbs (fun r => Rel p r ∧ r.a ≠ 0) Form.a
    ⟨p,Rel.refl _,hp⟩
  obtain ⟨q,rq,eq,hb⟩ := center r ra
  have h := rr.trans rq
  have ha : q.a ≠ 0 := by rwa [eq]
  have least (i j k l : ℤ) (det : i*l-j*k = 1) (ne : q.eval i k ≠ 0) :
      |q.a| ≤ |q.eval i k| := by
    have rel : Rel (subst q i j k l) q := ⟨i,j,k,l,det,subst_eval _ _ _ _ _⟩
    rw [eq]
    exact mn _ ⟨h.trans rel.symm,ne⟩
  have h4 : |4*q.a*q.c| ≤ q.b^2 + |p.disc| := by
    rw [h.disc,Form.disc]
    have := sq_nonneg q.b
    simp only [absMax]
    omega
  have hsq : q.b^2 ≤ q.a^2 := by
    rw [← sq_abs, ← sq_abs q.a]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have big (hc : q.c ≠ 0) : 3*q.a^2 ≤ |p.disc| := by
    have hc' : |q.a| ≤ |q.c| := by
      simpa [Form.eval] using least 0 (-1) 1 0 (by decide) (by simpa [Form.eval] using hc)
    rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ) < 4)] at h4
    nlinarith [mul_le_mul_of_nonneg_left hc' (abs_nonneg q.a),sq_abs q.a]
  have small : q.a^2 ≤ |p.disc|+1 := by
    by_cases hc : q.c = 0
    · by_cases b : q.b = 0
      · have g := h.prim pr
        simp [Form.content,b,hc] at g
        rw [← Int.natCast_natAbs] at g
        simp only [Int.natAbs_natCast] at g
        rw [← sq_abs q.a,← Int.natCast_natAbs,g]
        simp
      have sub (z : ℤ) (hz : q.a + q.b*z ≠ 0) : |q.a| ≤ |q.a+q.b*z| := by
        simpa [Form.eval,hc] using least 1 0 z 1 (by ring) (by simpa [Form.eval,hc] using hz)
      have hab : |q.a| ≤ |q.b| := by
        by_contra! hh
        simp only [absMax] at hh
        have h₁ := sub 1 (by rw [mul_one]; omega)
        have h₂ := sub (-1) (by rw [mul_neg_one]; omega)
        rw [mul_one] at h₁
        rw [mul_neg_one] at h₂
        simp only [absMax] at h₁ h₂
        omega
      rw [h.disc,Form.disc,hc,mul_zero,sub_zero,abs_of_nonneg (sq_nonneg q.b)]
      have sq := pow_le_pow_left₀ (abs_nonneg q.a) hab 2
      rw [sq_abs,sq_abs] at sq
      omega
    linarith [big hc,sq_nonneg q.a]
  refine ⟨q,h,ha,small,hb,?_⟩
  · intro hz
    have hc : q.c = 0 := by
      by_contra ne
      have hne := big ne
      rw [hz,abs_zero] at hne
      linarith [sq_pos_of_ne_zero ha]
    rw [h.disc,Form.disc,hc,mul_zero,sub_zero] at hz
    exact ⟨by nlinarith,hc⟩


/- 对正非平方判别式，Pell 单位及其逆给出两个保向自同构。
选取 |y| 最小的本原表示，利用两个新纵坐标的乘积估计 y²。 -/

lemma auxExists (D : ℤ) : ∃ u v : ℕ, Aux D u v := by
  by_cases s : D ≤ 0
  · exact ⟨0,0,Or.inl s⟩
  by_cases h : IsSquare D
  · obtain ⟨z,rfl⟩ := h
    exact ⟨0,z.natAbs,Or.inr (Or.inl (by rw [Int.natCast_natAbs,sq_abs,pow_two]))⟩
  obtain ⟨a,hx,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare (lt_of_not_ge s) h
  refine ⟨a.x.toNat,a.y.toNat,Or.inr (Or.inr ⟨by omega,?_⟩)⟩
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ a.x),Int.toNat_of_nonneg hy.le]
  exact a.prop

lemma completeSq (p : Form) (x y : ℤ) :
    (2*p.a*x+p.b*y)^2 - p.disc*y^2 = 4*p.a*p.eval x y := by
  simp only [Form.eval,Form.disc]
  ring

lemma unitMove {x y u v : ℤ} (hu : u^2-p.disc*v^2 = 1) (hg : Int.gcd x y = 1) :
    ∃ z : ℤ, Int.gcd z (u*y+v*(2*p.a*x+p.b*y)) = 1 ∧
      p.eval z (u*y+v*(2*p.a*x+p.b*y)) = p.eval x y := by
  have det : (u-p.b*v)*(u+p.b*v)-(-2*p.c*v)*(2*p.a*v) = 1 := by
    unfold Form.disc at hu
    linear_combination hu
  refine ⟨(u-p.b*v)*x+(-2*p.c*v)*y,?_,?_⟩
  · convert primVec det hg using 2
    ring
  · simp only [Form.eval]
    unfold Form.disc at hu
    linear_combination (p.a*x^2+p.b*x*y+p.c*y^2)*hu

lemma prodBound {a b c : ℤ} (ha : |c| ≤ |a|) (hb : |c| ≤ |b|)
    (hs : 4*|c| ≤ |a+b|) : 2*c^2 ≤ |a*b| := by
  have h := abs_add_le a b
  rw [abs_mul,← sq_abs]
  by_cases h' : 2*|c| ≤ |a|
  · nlinarith [mul_le_mul h' hb (abs_nonneg _) (abs_nonneg _)]
  · have hb' : 2*|c| ≤ |b| := by omega
    nlinarith [mul_le_mul ha hb' (by positivity) (abs_nonneg _)]

lemma pellBound {x y u v : ℤ} (hg : Int.gcd x y = 1)
    (mn : ∀ z w : ℤ, Int.gcd z w = 1 → p.eval z w = p.eval x y → |y| ≤ |w|)
    (hu : 2 ≤ u) (he : u^2-p.disc*v^2 = 1) :
    y^2 ≤ |4*p.a*p.eval x y| * (v^2+1) := by
  let t := 2*p.a*x+p.b*y
  have lo (w : ℤ) (hw : u^2-p.disc*w^2 = 1) : |y| ≤ |u*y+w*t| := by
    obtain ⟨z,g,h⟩ := unitMove hw hg
    exact mn z _ g h
  have hs : 4*|y| ≤ |(u*y+v*t)+(u*y+(-v)*t)| := by
    rw [show u*y+v*t+(u*y+(-v)*t) = 2*u*y by ring,abs_mul,
      abs_of_nonneg (by omega : 0 ≤ 2*u)]
    exact mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _)
  have h := prodBound (lo v he) (lo (-v) (by rw [neg_sq]; exact he)) hs
  have e : (u*y+v*t)*(u*y+(-v)*t) = y^2-(4*p.a*p.eval x y)*v^2 := by
    unfold t
    linear_combination y^2*he - v^2*completeSq p x y
  rw [e] at h
  have h' := h.trans (abs_sub _ _)
  rw [abs_mul,abs_of_nonneg (sq_nonneg y),abs_of_nonneg (sq_nonneg v)] at h'
  linarith [abs_nonneg (4*p.a*p.eval x y)]

lemma splitBound {t y v n : ℤ} (hv : v ≠ 0) (hn : n ≠ 0)
    (e : t^2-v^2*y^2 = n) : |y| ≤ |n| := by
  have f : (t+v*y)*(t-v*y) = n := by linear_combination e
  have h := mul_ne_zero_iff.mp (f.symm ▸ hn : (t+v*y)*(t-v*y) ≠ 0)
  have h₁ := factor_bound (y := t-v*y) h.1
  have h₂ := factor_bound (y := t+v*y) h.2
  rw [f] at h₁
  rw [mul_comm (t-v*y) (t+v*y),f] at h₂
  have h₃ := factor_bound (y := y) hv
  rw [abs_le] at h₁ h₂
  exact h₃.trans (abs_le.mpr (by omega))

lemma sqrtBound {x n : ℤ} (h : x^2 ≤ n) : |x| ≤ Int.sqrt n := by
  rw [← Int.natCast_natAbs,← Int.sqrt_eq]
  unfold Int.sqrt
  rw [pow_two] at h
  exact_mod_cast Nat.sqrt_le_sqrt (Int.toNat_le_toNat h)

lemma memBox (x n : ℤ) : x ∈ box n ↔ |x| ≤ n := by
  simp only [box,List.mem_map,abs_le]
  constructor
  · rintro ⟨i,hi,e⟩
    have hi' := List.mem_range.mp hi
    omega
  · intro h
    exact ⟨(x+n).toNat,List.mem_range.mpr (by omega),by omega⟩

lemma boundedRep {u v : ℕ} {m : ℤ} (hm : 0 < m) (ha : p.a ≠ 0)
    (hz : p.disc = 0 → p.b = 0 ∧ p.c = 0)
    (aux : Aux p.disc u v) (r : Rep p m) :
    ∃ x y, Int.gcd x y = 1 ∧ p.eval x y = m ∧ |y| ≤ yBound p m v := by
  have hn : 4*p.a*m ≠ 0 := by exact mul_ne_zero (by omega) hm.ne'
  have pos := Int.one_le_abs hn
  have big : |4*p.a*m| ≤ |4*p.a*m| * ((v : ℤ)^2+1) :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith [sq_nonneg (v : ℤ)])
  by_cases hd : p.disc = 0
  · obtain ⟨x,y,_,e⟩ := r
    obtain ⟨b,c⟩ := hz hd
    refine ⟨x,1,by simp,by simpa [Form.eval,b,c] using e,?_⟩
    simp only [yBound,Int.natCast_natAbs]
    split
    · rw [abs_one]; exact pos
    · exact sqrtBound (by rw [one_pow]; omega)
  obtain ⟨⟨x,y⟩,⟨g,e⟩,least⟩ := minAbs
    (fun w : ℤ × ℤ => Int.gcd w.1 w.2 = 1 ∧ p.eval w.1 w.2 = m) Prod.snd
    (by obtain ⟨x,y,g,e⟩ := r; exact ⟨(x,y),g,e⟩)
  change Int.gcd x y = 1 at g
  change p.eval x y = m at e
  refine ⟨x,y,g,e,?_⟩
  have sq := completeSq p x y
  rw [e] at sq
  simp only [yBound,Int.natCast_natAbs]
  split
  next hs =>
    rw [hs] at sq
    exact splitBound (by intro h; apply hd; rw [hs,h]; norm_num) hn sq
  next hs =>
    apply sqrtBound
    rcases aux with neg|s|⟨hu,he⟩
    · have h1 : p.disc ≤ -1 := by omega
      apply le_trans _ big
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg y),
        le_abs_self (4*p.a*m),sq_nonneg (2*p.a*x+p.b*y)]
    · exact (hs s).elim
    · rw [← e]
      exact pellBound g (fun z w a b => least (z,w) ⟨a,b.trans e⟩) (by omega) he

lemma vectorSound {m v : ℤ} (h : vectorTest p m v = true) : Rep p m := by
  simp only [vectorTest,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨y,_,t,_,g,e⟩ := h
  exact ⟨_,y,g,e⟩

lemma vectorComplete {u v : ℕ} {m : ℤ} (hm : 0 < m) (ha : p.a ≠ 0)
    (hz : p.disc = 0 → p.b = 0 ∧ p.c = 0)
    (aux : Aux p.disc u v) (r : Rep p m) : vectorTest p m v = true := by
  obtain ⟨x,y,g,e,hy⟩ := boundedRep hm ha hz aux r
  let t := 2*p.a*x+p.b*y
  have root : Int.sqrt (p.disc*y^2 + 4*p.a*m) = |t| := by
    have s : p.disc*y^2 + 4*p.a*m = t*t := by
      rw [← e]
      unfold t
      linear_combination -completeSq p x y
    rw [s,Int.sqrt_eq,Int.natCast_natAbs]
  have div : (t-p.b*y)/(2*p.a) = x := by
    unfold t
    rw [add_sub_cancel_right,Int.mul_ediv_cancel_left _ (by omega : 2*p.a ≠ 0)]
  simp only [vectorTest,List.any_eq_true,decide_eq_true_eq]
  refine ⟨y,(memBox _ _).mpr hy,t,?_,?_⟩
  · rw [root]
    rcases le_total 0 t with h|h
    · simp [abs_of_nonneg h]
    · simp [abs_of_nonpos h]
  · rw [div]
    exact ⟨g,e⟩

lemma sound {D m : ℤ} {v : ℕ} (h : test D m v = true) : FourthRep D m := by
  simp only [test,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨a,_,b,_,⟨ne,e,pr⟩,r⟩ := h
  exact ⟨⟨a,b,(b^2-D)/(4*a)⟩,e,pr,ne,vectorSound r⟩

lemma complete {D m : ℤ} {u v : ℕ} (hm : 0 < m) (aux : Aux D u v)
    (h : FourthRep D m) : test D m v = true := by
  obtain ⟨p,rfl,pr,hp,r⟩ := h
  obtain ⟨q,rel,hq,ha,hb,hz⟩ := smallForm hp pr
  have sq := rel.dup hp hq pr
  obtain ⟨hp',_⟩ := dupFacts hp
  obtain ⟨hq',dq⟩ := dupFacts hq
  have fourth := sq.dup hp' hq' (dupPrim hp pr)
  obtain ⟨hq'',dq'⟩ := dupFacts hq'
  have disc := dq'.trans (dq.trans rel.disc.symm)
  have zero : q.dup.dup.disc = 0 → q.dup.dup.b = 0 ∧ q.dup.dup.c = 0 := by
    intro z
    obtain ⟨b,c⟩ := hz (disc.symm.trans z)
    simp [Form.dup,b,c]
  have success := vectorComplete hm hq'' zero (disc.symm ▸ aux : Aux q.dup.dup.disc u v)
    (fourth.rep r)
  have c : (q.b^2-p.disc)/(4*q.a) = q.c := by
    rw [rel.disc,Form.disc,sub_sub_cancel,Int.mul_ediv_cancel_left _ (by omega : 4*q.a ≠ 0)]
  simp only [test,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,memBox,
    Int.natCast_natAbs]
  refine ⟨q.a,sqrtBound ha,q.b,hb,?_⟩
  rw [c]
  exact ⟨⟨hq,rel.disc.symm,rel.prim pr⟩,success⟩

end FourthPower

theorem OMA.solution : type_of% @OMA.S_mo_338317_c2.main := by
  intro D m hm
  refine ⟨FourthPower.auxExists D,?_⟩
  intro u v h
  exact ⟨FourthPower.complete hm h,FourthPower.sound⟩
