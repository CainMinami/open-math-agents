import OMAStatements.S_mo_281382_c2

open OMA.S_mo_281382_c2
namespace CircleProof

/- Multiplication by 2+i and 2-i scales squared norm by five.
   In each compatible residue class modulo three, exactly one solution
   is outside the image of A. These exceptional solutions propagate by B. -/
abbrev R := ZMod 3 × ZMod 3
def res (p : Point) : R := (p.1, p.2)
def A (p : Point) : Point := (2*p.1-p.2, p.1+2*p.2)
def B (p : Point) : Point := (2*p.1+p.2, 2*p.2-p.1)
def free (p : Point) : Prop := (2*p.1+p.2) % 5 ≠ 0
def shell (k : ℕ) (r : R) : Set Point :=
  {p | p.1^2+p.2^2 = 5^k ∧ res p = r}
def special (k : ℕ) (r : R) := {p ∈ shell k r | free p}
def ra (r : R) : R := (r.1-r.2, r.1+r.2)
def rb (r : R) : R := (r.1+r.2, r.2-r.1)

lemma resA (p : Point) (r : R) : res (A p) = r ↔ res p = ra r := by
  have h : ∀ a b : ZMod 3, ∀ t : R, (2*a-b, a+2*b) = t ↔ (a,b) = ra t := by decide
  simpa [res,A] using h p.1 p.2 r

lemma resB (p : Point) (r : R) : res (B p) = r ↔ res p = rb r := by
  have h : ∀ a b : ZMod 3, ∀ t : R, (2*a+b, 2*b-a) = t ↔ (a,b) = rb t := by decide
  simpa [res,B] using h p.1 p.2 r

lemma split5 (x y : ℤ) (h : (x^2+y^2)%5 = 0) :
    (2*x+y)%5 = 0 ∨ (2*x-y)%5 = 0 := by
  have hh : (x : ZMod 5)^2 + (y : ZMod 5)^2 = 0 := by
    rw [← Int.cast_pow, ← Int.cast_pow, ← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero h
  have e : ∀ a b : ZMod 5, a^2+b^2 = 0 → 2*a+b = 0 ∨ 2*a-b = 0 := by decide
  have aux (a : ℤ) : a%5 = 0 ↔ (a : ZMod 5) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (Int.dvd_iff_emod_eq_zero).symm
  rw [aux,aux]
  push_cast
  exact e _ _ hh

lemma decomp (k : ℕ) (r : R) :
    special (k+1) r = B '' special k (rb r) ∧
    shell (k+1) r = special (k+1) r ∪ A '' shell k (ra r) := by
  have hA (p : Point) : A p ∈ shell (k+1) r ↔ p ∈ shell k (ra r) := by
    simp only [shell, Set.mem_ofPred_eq, resA, pow_succ]
    apply and_congr_left
    intro _
    simp only [A]
    constructor <;> intro e <;> linarith
  have hB (p : Point) : B p ∈ special (k+1) r ↔ p ∈ special k (rb r) := by
    simp only [special, shell, Set.mem_ofPred_eq, resB, pow_succ]
    apply and_congr
    · apply and_congr_left
      intro _
      simp only [B]
      constructor <;> intro e <;> linarith
    · simp only [free, B]
      omega
  constructor
  · ext ⟨x,y⟩
    constructor
    · intro h
      have hn : x^2+y^2 = 5^k*5 := (show x^2+y^2 = 5^(k+1) from h.1.1).trans (pow_succ _ _)
      have hf : (2*x+y)%5 ≠ 0 := h.2
      have hm := (split5 x y (by rw [hn]; omega)).resolve_left hf
      let p : Point := ((2*x-y)/5,(x+2*y)/5)
      have ep : B p = (x,y) := by simp only [p,B,Prod.mk.injEq]; omega
      exact ⟨p, (hB p).mp (ep.symm ▸ h : B p ∈ special (k+1) r), ep⟩
    · rintro ⟨p,h,e⟩
      exact e ▸ (hB p).mpr h
  · ext ⟨x,y⟩
    constructor
    · intro h
      by_cases hf : (2*x+y)%5 ≠ 0
      · exact Or.inl ⟨h,hf⟩
      let p : Point := ((2*x+y)/5,(2*y-x)/5)
      have ep : A p = (x,y) := by simp only [p,A,Prod.mk.injEq]; omega
      exact Or.inr ⟨p, (hA p).mp (ep.symm ▸ h : A p ∈ shell (k+1) r), ep⟩
    · rintro (h|⟨p,h,e⟩)
      · exact h.1
      · exact e ▸ (hA p).mpr h

lemma mod3 (a b : ℤ) (h : (a : ZMod 3) = b) : (3:ℤ) ∣ a-b := by
  have e : ((a-b:ℤ) : ZMod 3) = 0 := by rw [Int.cast_sub,h,sub_self]
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e

lemma unitBounds (x y : ℤ) (h : x^2+y^2 = 1) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 ∧ (2*x+y)%5 ≠ 0 := by
  have hx : x = -1 ∨ x = 0 ∨ x = 1 := by
    have lo : -2 < x := by nlinarith [sq_nonneg y]
    have hi : x < 2 := by nlinarith [sq_nonneg y]
    omega
  have hy : y = -1 ∨ y = 0 ∨ y = 1 := by
    have lo : -2 < y := by nlinarith [sq_nonneg x]
    have hi : y < 2 := by nlinarith [sq_nonneg x]
    omega
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> norm_num at *

lemma count (k : ℕ) (r : R) (hr : r.1^2+r.2^2 = 5^k) :
    (shell k r).ncard = k+1 ∧ (special k r).ncard = 1 := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero] at hr
    have ex : ∀ t : R, t.1^2+t.2^2 = 1 →
        t = res (1,0) ∨ t = res (-1,0) ∨ t = res (0,1) ∨ t = res (0,-1) := by decide
    have he : ∃ p, p ∈ shell 0 r := by
      rcases ex r hr with e|e|e|e <;> rw [e]
      · exact ⟨(1,0), by norm_num [shell]⟩
      · exact ⟨(-1,0), by norm_num [shell]⟩
      · exact ⟨(0,1), by norm_num [shell]⟩
      · exact ⟨(0,-1), by norm_num [shell]⟩
    obtain ⟨⟨x,y⟩,hp⟩ := he
    have aux (a b : ℤ) (h : (a,b) ∈ shell 0 r) := unitBounds a b (by simpa using h.1)
    have eq : shell 0 r = {(x,y)} := by
      ext ⟨a,b⟩
      constructor
      · intro h
        have e := h.2.trans hp.2.symm
        simp only [res, Prod.mk.injEq] at e
        have ex := mod3 _ _ e.1
        have ey := mod3 _ _ e.2
        have := aux a b h
        have := aux x y hp
        simp only [Set.mem_singleton_iff, Prod.mk.injEq]
        omega
      · intro h
        rw [Set.mem_singleton_iff.mp h]
        exact hp
    have es : special 0 r = {(x,y)} := by
      have hf : free (x,y) := (aux x y hp).2.2.2.2
      ext p
      simp [special, eq]
      exact fun e => e.symm ▸ hf
    simp [eq,es]
  | succ k ih =>
    have ha : (ra r).1^2+(ra r).2^2 = 5^k := by
      calc
        _ = 2*(r.1^2+r.2^2) := by simp only [ra]; ring
        _ = _ := by rw [hr,pow_succ,mul_left_comm,show (2:ZMod 3)*5=1 by decide,mul_one]
    have hb : (rb r).1^2+(rb r).2^2 = 5^k := by
      rw [← ha]; simp only [ra,rb]; ring
    obtain ⟨h1,h2⟩ := decomp k r
    obtain ⟨p,ep⟩ := Set.ncard_eq_one.mp (ih _ hb).2
    rw [ep, Set.image_singleton] at h1
    have hf : free (B p) := (show B p ∈ special (k+1) r from h1.symm ▸ Set.mem_singleton _).2
    have hn : B p ∉ A '' shell k (ra r) := by
      rintro ⟨q,_,e⟩
      rw [← e] at hf
      simp only [free,A] at hf
      omega
    have inj : Function.Injective A := by
      rintro ⟨x,y⟩ ⟨a,b⟩ h
      simp only [A, Prod.mk.injEq] at *
      omega
    have hc := (ih _ ha).1
    have fin := Set.finite_of_ncard_pos (s := shell k (ra r)) (by omega)
    rw [h2,h1, Set.singleton_union, Set.ncard_insert_of_notMem hn (fin.image A),
      Set.ncard_image_of_injective _ inj, hc, Set.ncard_singleton]
    exact ⟨rfl,rfl⟩

lemma residueExists (k : ℕ) : ∃ r : R, r.1^2+r.2^2 = 5^k := by
  induction k with
  | zero => exact ⟨(1,0),by simp⟩
  | succ k ih =>
    obtain ⟨⟨a,b⟩,h⟩ := ih
    refine ⟨(2*a-b,a+2*b), ?_⟩
    rw [pow_succ _ k, ← h]
    ring

/- Pull one residue class back along p ↦ 3p + (a,b). -/
lemma seed (k : ℕ) : ∃ x y s : ℝ, 0 < s ∧ s ≤ 5^(k+1) ∧ (pts x y s).ncard = k+1 := by
  obtain ⟨⟨u,v⟩,hr⟩ := residueExists k
  let a : ℤ := u.val
  let b : ℤ := v.val
  have ea : (a : ZMod 3) = u := by simp [a]
  have eb : (b : ZMod 3) = v := by simp [b]
  let f : Point → Point := fun p => (3*p.1+a,3*p.2+b)
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨m,n⟩ h
    simp only [f,Prod.mk.injEq] at h ⊢
    omega
  have eq (x y : ℤ) : (x,y) ∈ pts (-(a:ℝ)/3) (-(b:ℝ)/3) (5^k/9) ↔
      (3*x+a)^2+(3*y+b)^2 = 5^k := by
    change ((x:ℝ) - -↑a/3)^2 + ((y:ℝ) - -↑b/3)^2 = 5^k/9 ↔ _
    rw [← Int.cast_inj (α := ℝ) (m := (3*x+a)^2+(3*y+b)^2)]
    push_cast
    constructor <;> intro e <;> linarith
  have im : f '' pts (-(a:ℝ)/3) (-(b:ℝ)/3) (5^k/9) = shell k (u,v) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨m,n⟩,h,e⟩
      rw [← e]
      refine ⟨(eq m n).mp h, ?_⟩
      simp [res,f,ea,eb,show (3:ZMod 3) = 0 by decide]
    · rintro ⟨h,hr'⟩
      change x^2+y^2 = 5^k at h
      rw [← ea, ← eb] at hr'
      simp only [res, Prod.mk.injEq] at hr'
      have dx := mod3 _ _ hr'.1
      have dy := mod3 _ _ hr'.2
      obtain ⟨m,hm⟩ := dx
      obtain ⟨n,hn⟩ := dy
      have ex : 3*m+a = x := by omega
      have ey : 3*n+b = y := by omega
      exact ⟨(m,n),(eq m n).mpr (by rw [ex,ey,h]),Prod.ext ex ey⟩
  refine ⟨-(a:ℝ)/3,-(b:ℝ)/3,5^k/9,by positivity,?_,?_⟩
  · rw [pow_succ]; linarith [show (0:ℝ) < 5^k by positivity]
  · rw [← Set.ncard_image_of_injective _ inj, im]
    exact (count _ _ hr).1

lemma coord (x y s : ℝ) (h : (x-y)^2 ≤ s) (hy : y^2 ≤ s) : x^2 ≤ 4*s := by
  nlinarith [sq_nonneg (x-2*y)]

lemma inBox {x y s : ℝ} {n : ℕ} (hs : s ≤ 5^n) (h0 : x^2+y^2 = s)
    {p : Point} (hp : p ∈ pts x y s) : p ∈ box n := by
  have bound (z : ℤ) (hz : (z:ℝ)^2 ≤ 4*s) :
      z ∈ (Finset.range (4*5^n+1)).image (fun (i : ℕ) => (i:ℤ)-2*5^n) := by
    have h1 : (1:ℝ) ≤ 5^n := one_le_pow₀ (by norm_num)
    have h2 : (z:ℝ)^2 ≤ (2*5^n)^2 := by nlinarith
    have hlo : -(2*5^n) ≤ (z:ℝ) := by nlinarith
    have hhi : (z:ℝ) ≤ 2*5^n := by nlinarith
    have lo : -(2*5^n) ≤ z := by exact_mod_cast hlo
    have hi : z ≤ 2*5^n := by exact_mod_cast hhi
    refine Finset.mem_image.mpr ⟨(z+2*5^n).toNat, Finset.mem_range.mpr ?_, by omega⟩
    have e : ((5^n : ℕ) : ℤ) = 5^n := by norm_cast
    omega
  change ((p.1:ℝ)-x)^2 + ((p.2:ℝ)-y)^2 = s at hp
  exact Finset.mem_product.mpr
    ⟨bound _ (coord _ x _ (by nlinarith [sq_nonneg ((p.2:ℝ)-y)]) (by nlinarith [sq_nonneg y])),
     bound _ (coord _ y _ (by nlinarith [sq_nonneg ((p.1:ℝ)-x)]) (by nlinarith [sq_nonneg x]))⟩

lemma radius (c : Center) : (radSq c : ℝ) = (c.1:ℝ)^2+(c.2:ℝ)^2 := by
  simp [radSq]

lemma valid (c : Center) (n : ℕ) (h : radSq c ≤ 5^n) :
    ((box n).filter fun p => ((p.1 : ℚ) - c.1)^2 + ((p.2 : ℚ) - c.2)^2 = radSq c).card =
      (pts c.1 c.2 (radSq c)).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Finset.mem_coe, Finset.mem_filter, pts, Set.mem_ofPred_eq]
  constructor
  · intro hp
    exact_mod_cast hp.2
  · intro hp
    exact ⟨inBox (by exact_mod_cast h) (radius c).symm hp, by exact_mod_cast hp⟩

/- Three distinct points on a circle are noncollinear. -/
lemma independent (a b u v x y : ℝ)
    (hp : a^2+b^2 = 2*(a*x+b*y)) (hq : u^2+v^2 = 2*(u*x+v*y))
    (ha : 0 < a^2+b^2) (hu : 0 < u^2+v^2) (hd : 0 < (a-u)^2+(b-v)^2) :
    2*(a*v-b*u) ≠ 0 := by
  intro e
  have h1 : a*(u^2+v^2)-u*(a^2+b^2) = 0 := by
    linear_combination a*hq - u*hp + y*e
  have h2 : b*(u^2+v^2)-v*(a^2+b^2) = 0 := by
    linear_combination b*hq - v*hp - x*e
  have h3 : u^2+v^2-(a*u+b*v) = 0 := by
    apply (mul_eq_zero.mp (show (a^2+b^2)*(u^2+v^2-(a*u+b*v)) = 0 by
      linear_combination a*h1 + b*h2)).resolve_left ha.ne'
  have h4 : a*u+b*v-(a^2+b^2) = 0 := by
    apply (mul_eq_zero.mp (show (u^2+v^2)*(a*u+b*v-(a^2+b^2)) = 0 by
      linear_combination u*h1 + v*h2)).resolve_left hu.ne'
  linarith

lemma separation {p q : Point} (h : p ≠ q) :
    1 ≤ ((p.1:ℝ)-q.1)^2 + ((p.2:ℝ)-q.2)^2 := by
  have hi : 1 ≤ (p.1-q.1)^2+(p.2-q.2)^2 := by
    have hp : 0 < (p.1-q.1)^2+(p.2-q.2)^2 := by
      by_cases e : p.1 = q.1
      · have ne : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr (fun he => h (Prod.ext e he))
        positivity
      · have ne := sub_ne_zero.mpr e
        positivity
    omega
  exact_mod_cast hi

lemma recover {p q : Point} {x y s : ℝ} (h0 : x^2+y^2 = s)
    (hp : p ∈ pts x y s) (hq : q ∈ pts x y s)
    (h1 : p ≠ (0,0)) (h2 : q ≠ (0,0)) (h3 : p ≠ q) :
    ((circum p q).1 : ℝ) = x ∧ ((circum p q).2 : ℝ) = y := by
  let a : ℝ := p.1
  let b : ℝ := p.2
  let u : ℝ := q.1
  let v : ℝ := q.2
  change (a-x)^2+(b-y)^2 = s at hp
  change (u-x)^2+(v-y)^2 = s at hq
  have ep : a^2+b^2 = 2*(a*x+b*y) := by linarith
  have eq : u^2+v^2 = 2*(u*x+v*y) := by linarith
  have hd := independent a b u v x y ep eq
    (by simpa [a,b] using lt_of_lt_of_le zero_lt_one (separation h1))
    (by simpa [u,v] using lt_of_lt_of_le zero_lt_one (separation h2))
    (lt_of_lt_of_le zero_lt_one (separation h3))
  simp only [circum]
  push_cast
  change ((a^2+b^2)*v-(u^2+v^2)*b)/(2*(a*v-b*u)) = x ∧
    ((u^2+v^2)*a-(a^2+b^2)*u)/(2*(a*v-b*u)) = y
  rw [div_eq_iff hd, div_eq_iff hd, ep, eq]
  constructor <;> ring

lemma shift {x y s : ℝ} (a : Point) :
    (pts (x-a.1) (y-a.2) s).ncard = (pts x y s).ncard := by
  let f : Point → Point := fun p => p - a
  have inj : Function.Injective f := fun _ _ h => sub_left_inj.mp h
  have im : f '' pts x y s = pts (x-a.1) (y-a.2) s := by
    ext p
    constructor
    · rintro ⟨q,h,rfl⟩
      simpa [pts,f, sub_sub_sub_cancel_right] using h
    · intro h
      refine ⟨p+a,?_,add_sub_cancel_right p a⟩
      simp only [pts,Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Int.cast_add] at h ⊢
      convert h using 1; ring
  rw [← im, Set.ncard_image_of_injective _ inj]

lemma cover {n : ℕ} (hn : 2 < n) {x y s : ℝ} (hs : 0 < s) (hb : s ≤ 5^n)
    (hc : (pts x y s).ncard = n) :
    ∃ c ∈ candidates n, (radSq c : ℝ) = s := by
  have ht : 2 < (pts x y s).ncard := by omega
  obtain ⟨a,b,d,ha,hb',hd,hab,had,hbd⟩ :=
    (Set.two_lt_ncard_iff (Set.finite_of_ncard_pos (by omega : 0 < (pts x y s).ncard))).mp ht
  let X : ℝ := x-a.1
  let Y : ℝ := y-a.2
  have h0 : X^2+Y^2 = s := by
    simp only [pts,Set.mem_ofPred_eq] at ha
    unfold X Y
    linarith
  have move (p : Point) (h : p ∈ pts x y s) : p-a ∈ pts X Y s := by
    simpa [X,Y,pts,sub_sub_sub_cancel_right] using h
  have hp := move b hb'
  have hq := move d hd
  obtain ⟨ex,ey⟩ := recover h0 hp hq (sub_ne_zero.mpr hab.symm)
    (sub_ne_zero.mpr had.symm) (fun e => hbd (sub_left_inj.mp e))
  let c := circum (b-a) (d-a)
  have er : (radSq c : ℝ) = s := by rw [radius,show (c.1:ℝ) = X from ex,show (c.2:ℝ) = Y from ey,h0]
  have le : radSq c ≤ 5^n := by exact_mod_cast er.trans_le hb
  refine ⟨c, Finset.mem_filter.mpr ⟨?_,?_,le,?_⟩, er⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(b-a,d-a),Finset.mem_product.mpr ⟨inBox hb h0 hp,inBox hb h0 hq⟩,rfl⟩)
  · exact_mod_cast hs.trans_eq er.symm
  · rw [valid c n le, er,show (c.1:ℝ) = X from ex,show (c.2:ℝ) = Y from ey]
    exact (shift a).trans hc

lemma tiny (t : ℝ) (ht : 0 < t) (hle : t ≤ 1/2) (p : Point) (h : p ∈ pts t 0 (t^2)) :
    p = (0,0) ∨ (t = 1/2 ∧ p = (1,0)) := by
  rcases p with ⟨x,y⟩
  change ((x:ℝ)-t)^2+((y:ℝ)-0)^2 = t^2 at h
  have lo : 0 ≤ (x:ℝ) := by
    by_contra! hx
    nlinarith [sq_nonneg (y:ℝ)]
  have hi : (x:ℝ) ≤ 1 := by
    by_contra! hx
    nlinarith [sq_nonneg (y:ℝ)]
  have ey : (y:ℝ)^2 < 1 := by nlinarith [sq_nonneg ((x:ℝ)-t)]
  have ey' : y^2 < 1 := by exact_mod_cast ey
  have e : y = 0 := by
    have : -1 < y := by nlinarith
    have : y < 1 := by nlinarith
    omega
  have l : 0 ≤ x := by exact_mod_cast lo
  have u : x ≤ 1 := by exact_mod_cast hi
  subst y
  rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl
  · exact Or.inl rfl
  · norm_num at h
    exact Or.inr ⟨by linarith,rfl⟩

lemma two (n : ℕ) (hn : n = 2) : ((1/2,0) : Center) ∈ candidates n := by
  have h : pts (1/2) 0 ((1/2)^2) = {(0,0),(1,0)} := by
    ext p
    constructor
    · intro hp
      rcases tiny _ (by norm_num) le_rfl p hp with e|⟨_,e⟩ <;> simp [e]
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro (rfl|rfl) <;> norm_num [pts]
  have le : radSq (1/2,0) ≤ 5^n := by rw [hn]; norm_num [radSq]
  unfold candidates
  refine Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,by norm_num [radSq],le,?_⟩
  rw [valid _ _ le,radius]
  simp at h
  simp [h,hn]

lemma lower {x y s : ℝ} (hc : (pts x y s).ncard = 2) : 1/4 ≤ s := by
  have ht : 1 < (pts x y s).ncard := by omega
  obtain ⟨a,b,ha,hb,ne⟩ :=
    (Set.one_lt_ncard_iff (Set.finite_of_ncard_pos (by omega : 0 < (pts x y s).ncard))).mp ht
  simp only [pts,Set.mem_ofPred_eq] at ha hb
  nlinarith [separation ne, sq_nonneg ((a.1:ℝ)+b.1-2*x), sq_nonneg ((a.2:ℝ)+b.2-2*y)]

lemma existsCandidate (n : ℕ) (hn : 2 ≤ n) : (candidates n).Nonempty := by
  rcases hn.eq_or_lt with h|h
  · exact ⟨(1/2,0),two n h.symm⟩
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨x,y,s,hs,hb,hc⟩ := seed k
    obtain ⟨c,hm,_⟩ := cover h hs hb hc
    exact ⟨c,hm⟩

end CircleProof
open CircleProof

theorem OMA.solution : type_of% @OMA.S_mo_281382_c2.main := by
  constructor
  · intro n hn
    constructor
    · obtain ⟨c,hm,hmin⟩ := Finset.exists_min_image (candidates n) radSq (existsCandidate n hn)
      exact ⟨c,Finset.mem_filter.mpr ⟨hm,hmin⟩⟩
    intro c hm
    obtain ⟨hc,hmin⟩ := Finset.mem_filter.mp hm
    obtain ⟨_,hp,hb,he⟩ := Finset.mem_filter.mp hc
    refine ⟨hp,(valid c n hb).symm.trans he,?_⟩
    intro x y s hs hcount
    rcases hn.eq_or_lt with h|h
    · have le : radSq c ≤ 1/4 := by
        have := hmin (1/2,0) (two n h.symm)
        norm_num [radSq] at this ⊢
        exact this
      apply le_trans _ (lower (hcount.trans h.symm))
      simpa using (Rat.cast_le (K := ℝ)).mpr le
    rcases le_total s (5^n) with hle|hle
    · obtain ⟨d,hd,ed⟩ := cover h hs hle hcount
      rw [← ed]
      exact_mod_cast hmin d hd
    · exact le_trans (by exact_mod_cast hb : (radSq c : ℝ) ≤ 5^n) hle
  · intro ε he
    let t := min (1/4 : ℝ) ε
    have ht : 0 < t := lt_min (by norm_num) he
    have hl : t ≤ 1/4 := min_le_left _ _
    have hu : t ≤ ε := min_le_right _ _
    refine ⟨t,0,t^2,by positivity,by nlinarith,Set.ncard_eq_one.mpr ⟨(0,0),?_⟩⟩
    ext p
    constructor
    · intro hp
      rcases tiny t ht (by linarith) p hp with e|⟨e,_⟩
      · exact e
      · linarith
    · intro hp
      rw [Set.mem_singleton_iff.mp hp]
      simp [pts]
