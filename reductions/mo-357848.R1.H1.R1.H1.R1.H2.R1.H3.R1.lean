import OMAReductions.R_mo_357848_R1_H1_R1_H1_R1_H2_R1

-- Credit: @Qwert-ly

/-!
# Descent from a primitive Mordell equation

A short vector in the lattice of a square root of −3 gives a generator of
norm a. Comparing its cube with the original point by a determinant gives
the factorization in integral coordinates. The three coprime factors sum
to zero after a sign change. Putting all three primes on the same factor
decreases the absolute value of the denominator parameter by at least three.
The two remaining implications concern the forms with products 48 and 162.
-/

namespace OMA.R_mo_357848_R1_H1_R1_H1_R1_H2_R1_H3_R1

open OMA.S_mo_357848 (Rep)

private lemma primeTwo : Prime (2 : ℤ) := by
  exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_two

private lemma primeThree : Prime (3 : ℤ) := by
  exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_three

private lemma shift {a x y : ℤ} (h : IsCoprime a x) (d : a ∣ y - x) :
    IsCoprime a y := by
  obtain ⟨k, hk⟩ := d
  rw [show y = x + a*k by linarith]
  exact h.add_mul_left_right k

private lemma box {a : ℕ} (ha : 0 < a) (r : ℤ) :
    ∃ x y : ℤ, (a : ℤ) ∣ x - r*y ∧ 0 < x^2 + 3*y^2 ∧ x^2 + 3*y^2 < 4*a := by
  let m := a.sqrt
  let n := a / (m+1)
  have hm : m^2 ≤ a := Nat.sqrt_le' a
  have hn : n*(m+1) ≤ a := Nat.div_mul_le_self _ _
  have hmn : n < m+1 := by
    exact Nat.lt_of_mul_lt_mul_right (hn.trans_lt (Nat.lt_succ_sqrt a))
  have hn' : n^2 < a := by
    by_cases h : n = 0
    · simpa [h] using ha
    · rw [sq]
      exact (Nat.mul_lt_mul_of_pos_left hmn (Nat.pos_of_ne_zero h)).trans_le hn
  let : NeZero a := ⟨by omega⟩
  let f : Fin (m+1) × Fin (n+1) → ZMod a :=
    fun t => (t.1.val : ZMod a) - (r : ZMod a)*t.2.val
  have card : Fintype.card (ZMod a) < Fintype.card (Fin (m+1) × Fin (n+1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hd : a % (m+1) + (m+1)*n = a := Nat.mod_add_div _ _
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_lt a (show 0 < m+1 by omega)
    omega
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  let x : ℤ := i.1.val - (j.1.val : ℤ)
  let y : ℤ := i.2.val - (j.2.val : ℤ)
  refine ⟨x,y,?_,?_,?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp [x,y]
    push_cast
    dsimp [f] at eq
    linear_combination eq
  · by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hy
        dsimp [x,y] at hx hy
        exact ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      nlinarith [sq_pos_of_ne_zero hy]
    · nlinarith [sq_pos_of_ne_zero hx]
  · have xbd : -(m : ℤ) ≤ x ∧ x ≤ m := by dsimp [x]; omega
    have ybd : -(n : ℤ) ≤ y ∧ y ≤ n := by dsimp [y]; omega
    have ux : (m : ℤ)^2 ≤ a := by exact_mod_cast hm
    have uy : (n : ℤ)^2 < a := by exact_mod_cast hn'
    linarith only [ux, uy, mul_nonneg (sub_nonneg.mpr xbd.2) (show 0 ≤ (m : ℤ)+x by omega),
      mul_nonneg (sub_nonneg.mpr ybd.2) (show 0 ≤ (n : ℤ)+y by omega)]

private lemma normRoot {a r : ℤ} (ha : 0 < a) (h3 : IsCoprime a 3)
    (ha3 : (a : ZMod 3) = 1) (hr : a ∣ r^2 + 3) :
    ∃ x y : ℤ, x^2 + 3*y^2 = a ∧ a ∣ x - r*y := by
  obtain ⟨x,y,hxy,lo,hi⟩ : ∃ x y : ℤ, a ∣ x - r*y ∧
      0 < x^2 + 3*y^2 ∧ x^2 + 3*y^2 < 4*a := by
    simpa only [Int.toNat_of_nonneg ha.le] using box (show 0 < a.toNat by omega) r
  obtain ⟨t,ht⟩ := hxy
  obtain ⟨w,hw⟩ := hr
  have dv : a ∣ x^2 + 3*y^2 := by
    refine ⟨t*(x+r*y)+w*y^2, ?_⟩
    linear_combination (x+r*y)*ht + y^2*hw
  obtain ⟨k,hk⟩ := dv
  have kpos : 0 < k := pos_of_mul_pos_right (hk ▸ lo : 0 < a*k) ha.le
  have klt : k < 4 := by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith
  interval_cases k
  · exact ⟨x,y,by linarith, t,ht⟩
  · have h := congrArg (fun z : ℤ => (z : ZMod 3)) hk
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ha3] at h
    have bad : ∀ u v : ZMod 3, u^2 + 3*v^2 ≠ 1*2 := by decide
    exact (bad x y h).elim
  · have dx : (3 : ℤ) ∣ x := primeThree.dvd_of_dvd_pow (n := 2)
      ⟨a-y^2, by linarith⟩
    obtain ⟨z,hz⟩ := dx
    refine ⟨-y,z,?_,h3.dvd_of_dvd_mul_left ?_⟩
    · rw [hz] at hk
      linarith
    · refine ⟨-r*t-w*y,?_⟩
      linear_combination -r*ht - y*hw + r*hz

private lemma direction {a b d : ℤ} (ha : 0 < a)
    (h3 : IsCoprime a 3) (hd : IsCoprime a d) (h : b^2 + 3*d^2 = a^3) :
    ∃ x y : ℤ, x^2 + 3*y^2 = a ∧ IsCoprime a y ∧ a ∣ b*y - d*x := by
  have ha3 : (a : ZMod 3) = 1 := by
    have hn : (a : ZMod 3) ≠ 0 := by
      intro hz
      have dv : (3 : ℤ) ∣ a := by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp hz
      exact primeThree.not_isUnit (h3.symm.isUnit_of_dvd dv)
    have he := congrArg (fun z : ℤ => (z : ZMod 3)) h
    push_cast at he
    exact (show ∀ u v w : ZMod 3, u ≠ 0 → v^2 + 3*w^2 = u^3 → u = 1 by
      decide) a b d hn he
  obtain ⟨i,j,hij⟩ := hd.symm
  let r := i*b
  have hu : b-r*d = a*(j*b) := by
    dsimp [r]
    linear_combination -b*hij
  have hr : a ∣ r^2 + 3 := by
    apply (hd.pow_right (n := 2)).dvd_of_dvd_mul_right
    refine ⟨a^2-j*b*(b+r*d),?_⟩
    linear_combination h - (b+r*d)*hu
  obtain ⟨x,y,he,t,ht⟩ := normRoot ha h3 ha3 hr
  obtain ⟨w,hw⟩ := hr
  have hy : IsCoprime a y := by
    refine ⟨t^2, w*y+2*r*t, ?_⟩
    apply mul_left_cancel₀ ha.ne'
    linear_combination he - (x+r*y+a*t)*ht - y^2*hw
  refine ⟨x,y,he,hy,j*b*y-d*t,?_⟩
  linear_combination y*hu - d*ht

private lemma compareNorm {a b d B D : ℤ} (ha : 0 < a) (h2 : IsCoprime a 2)
    (hb : IsCoprime a b) (hD : IsCoprime a D)
    (h : b^2 + 3*d^2 = a^3) (H : B^2 + 3*D^2 = a^3)
    (ht : a ∣ b*D-d*B) : d = D ∨ d = -D := by
  obtain ⟨k,hk⟩ := ht
  have hs : IsCoprime a (b*D+d*B) := by
    apply shift ((h2.mul_right hb).mul_right hD)
    exact ⟨-k,by linarith⟩
  have hm : a^3 ∣ b*D-d*B := by
    apply (hs.pow_left (m := 3)).dvd_of_dvd_mul_right
    refine ⟨D^2-d^2,?_⟩
    linear_combination D^2*h - d^2*H
  obtain ⟨l,hl⟩ := hm
  have hdot : (b*B+3*d*D)^2 + 3*(b*D-d*B)^2 = (a^3)^2 := by
    linear_combination (B^2+3*D^2)*h + a^3*H
  have hl0 : l = 0 := by
    by_contra hn
    have hp : 1 ≤ l^2 := by
      have := sq_pos_of_ne_zero hn
      omega
    rw [hl, mul_pow] at hdot
    have hp' : 0 < (a^3)^2 := by positivity
    linarith only [hdot, hp', sq_nonneg (b*B+3*d*D),
      mul_le_mul_of_nonneg_left hp hp'.le]
  rw [hl0,mul_zero] at hl
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  apply mul_left_cancel₀ (pow_ne_zero 3 ha.ne')
  linear_combination D^2*h - d^2*H - (b*D+d*B)*hl

private lemma cubeRoot {a b d : ℤ} (ha : 0 < a) (h2 : IsCoprime a 2)
    (h3 : IsCoprime a 3) (hd : IsCoprime a d) (h : b^2 + 3*d^2 = a^3) :
    ∃ x y : ℤ, x^2 + 3*y^2 = a ∧ b = x*(x^2-9*y^2) ∧ d = 3*y*(x^2-y^2) := by
  obtain ⟨x,y,he,hy,t,ht⟩ := direction ha h3 hd h
  let B := x*(x^2-9*y^2)
  let D := 3*y*(x^2-y^2)
  have H : B^2 + 3*D^2 = a^3 := by
    dsimp [B,D]
    rw [← he]
    ring
  have hb : IsCoprime a b := by
    have hb2 : IsCoprime a (b^2) := by
      apply shift (h3.mul_right (hd.pow_right (n := 2))).neg_right
      exact ⟨a^2,by linarith⟩
    exact hb2.of_isCoprime_of_dvd_right (dvd_pow_self b (by decide : 2 ≠ 0))
  have hD : IsCoprime a D := by
    apply shift (((h3.mul_right h2).mul_right h2).mul_right
      (hy.pow_right (n := 3))).neg_right
    refine ⟨3*y,?_⟩
    dsimp [D]
    linear_combination 3*y*he
  have hdet : a ∣ b*D-d*B := by
    refine ⟨3*b*y-d*x-12*y^2*t,?_⟩
    dsimp [B,D]
    linear_combination (3*b*y-d*x)*he - 12*y^2*ht
  have di := compareNorm ha h2 hb hD h H hdet
  have db : b^2 = B^2 := by
    linarith only [h,H,sq_eq_sq_iff_eq_or_eq_neg.mpr di]
  have br := sq_eq_sq_iff_eq_or_eq_neg.mp db
  dsimp [B] at br
  dsimp [D] at di
  rcases br with r | r <;> rcases di with s | s
  · exact ⟨x,y,he,r,s⟩
  · exact ⟨x,-y,by linarith,by linarith,by linarith⟩
  · exact ⟨-x,y,by linarith,by linarith,by linarith⟩
  · exact ⟨-x,-y,by linarith,by linarith,by linarith⟩

private lemma sumCoprime {x y : ℤ} (h : IsCoprime x y) :
    IsCoprime (x+y) x ∧ IsCoprime (x+y) y := by
  exact ⟨by simpa using h.symm.mul_add_left_left 1,
    by simpa using h.add_mul_left_left 1⟩

private lemma factors {a b c p : ℤ} (ha : 0 < a) (co : IsCoprime a (6*p*c))
    (h : b^2 + 243*p^2*c^6 = a^3) :
    ∃ X Y Z : ℤ, X+Y+Z = 0 ∧ X*Y*Z = 6*p*c^3 ∧
      IsCoprime X Y ∧ IsCoprime Y Z ∧ IsCoprime Z X := by
  have h6 := co.of_mul_right_left.of_mul_right_left
  have h2 : IsCoprime a 2 := h6.of_isCoprime_of_dvd_right (by norm_num)
  have h3 : IsCoprime a 3 := h6.of_isCoprime_of_dvd_right (by norm_num)
  have hd : IsCoprime a (9*p*c^3) := by
    have h9 : IsCoprime a 9 := by
      rw [show (9 : ℤ) = 3^2 by norm_num]
      exact h3.pow_right
    exact (h9.mul_right co.of_mul_right_left.of_mul_right_right).mul_right
      co.of_mul_right_right.pow_right
  obtain ⟨x,y,he,_,hi⟩ := cubeRoot (b := b) ha h2 h3 hd (by linarith)
  let X := -(2*y)
  let Y := -(x-y)
  have hc : IsCoprime X Y := by
    have cy : IsCoprime a y := hd.of_isCoprime_of_dvd_right
      ⟨3*(x^2-y^2),by linarith⟩
    have cx : IsCoprime X a := (h2.mul_right cy).neg_right.symm
    have ct : IsCoprime X (Y^2) := by
      apply shift cx
      refine ⟨x+y,?_⟩
      dsimp [X,Y]
      linarith
    exact ct.of_isCoprime_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0))
  have hs : X+Y = -(x+y) := by dsimp [X,Y]; ring
  obtain ⟨hx,hy⟩ := sumCoprime hc
  rw [hs] at hx hy
  refine ⟨X,Y,x+y,by linarith,?_,hc,?_,?_⟩
  · dsimp [X,Y]
    linarith
  · exact (IsCoprime.neg_left_iff _ _ |>.mp hy).symm
  · exact (IsCoprime.neg_left_iff _ _ |>.mp hx)

private lemma rotate {p c X Y Z : ℤ} (hp : Prime p) (hs : X+Y+Z = 0)
    (hm : X*Y*Z = 6*p*c^3) (hxy : IsCoprime X Y) (hyz : IsCoprime Y Z)
    (hzx : IsCoprime Z X) :
    ∃ U V W : ℤ, U+V+p*W = 0 ∧ U*V*W = 6*c^3 ∧
      IsCoprime U V ∧ IsCoprime V W ∧ IsCoprime W U := by
  have aux : ∀ u v w : ℤ, u+v+w = 0 → u*v*w = 6*p*c^3 →
      IsCoprime u v → IsCoprime v w → IsCoprime w u → p ∣ w →
      ∃ k : ℤ, u+v+p*k = 0 ∧ u*v*k = 6*c^3 ∧
        IsCoprime u v ∧ IsCoprime v k ∧ IsCoprime k u := by
    rintro u v w e f i j l ⟨k,rfl⟩
    refine ⟨k,e,?_,i,j.of_mul_right_right,l.of_mul_left_right⟩
    apply mul_left_cancel₀ hp.ne_zero
    linarith
  have dv : p ∣ X*Y*Z := ⟨6*c^3,by linarith⟩
  rcases hp.dvd_or_dvd dv with d | d
  · rcases hp.dvd_or_dvd d with dx | dy
    · exact ⟨Y,Z,aux Y Z X (by linarith) (by linarith) hyz hzx hxy dx⟩
    · exact ⟨Z,X,aux Z X Y (by linarith) (by linarith) hzx hxy hyz dy⟩
  · exact ⟨X,Y,aux X Y Z hs hm hxy hyz hzx d⟩

private lemma peel {q m X Y Z : ℤ} (hq : Prime q) (hm : X*Y*Z = q*m)
    (hxy : IsCoprime X Y) (hyz : IsCoprime Y Z) (hzx : IsCoprime Z X) :
    ∃ A B C u v w : ℤ, X = A*u ∧ Y = B*v ∧ Z = C*w ∧
      u*v*w = m ∧ IsCoprime u v ∧ IsCoprime v w ∧ IsCoprime w u ∧
      ((A = q ∧ B = 1 ∧ C = 1) ∨ (A = 1 ∧ B = q ∧ C = 1) ∨
        (A = 1 ∧ B = 1 ∧ C = q)) := by
  have dv : q ∣ X*Y*Z := ⟨m,hm⟩
  rcases hq.dvd_or_dvd dv with d | ⟨w,rfl⟩
  · rcases hq.dvd_or_dvd d with ⟨u,rfl⟩ | ⟨v,rfl⟩
    · refine ⟨q,1,1,u,Y,Z,rfl,(one_mul _).symm,(one_mul _).symm,?_,
        hxy.of_mul_left_right,hyz,hzx.of_mul_right_right,.inl ⟨rfl,rfl,rfl⟩⟩
      apply mul_left_cancel₀ hq.ne_zero
      linarith
    · refine ⟨1,q,1,X,v,Z,(one_mul _).symm,rfl,(one_mul _).symm,?_,
        hxy.of_mul_right_right,hyz.of_mul_left_right,hzx,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
      apply mul_left_cancel₀ hq.ne_zero
      linarith
  · refine ⟨1,1,q,X,Y,w,(one_mul _).symm,(one_mul _).symm,rfl,?_,
      hxy,hyz.of_mul_right_right,hzx.of_mul_left_right,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩
    apply mul_left_cancel₀ hq.ne_zero
    linarith

private lemma cubes {X Y Z c : ℤ} (h : X*Y*Z = c^3)
    (i : IsCoprime X Y) (j : IsCoprime Y Z) (k : IsCoprime Z X) :
    ∃ x y z : ℤ, X = x^3 ∧ Y = y^3 ∧ Z = z^3 ∧ x*y*z = c := by
  have odd : Odd (3 : ℕ) := by decide
  obtain ⟨x,hx⟩ := Int.eq_pow_of_mul_eq_pow_odd_left (i.mul_right k.symm) odd
    (show X*(Y*Z) = c^3 by linarith)
  obtain ⟨y,hy⟩ := Int.eq_pow_of_mul_eq_pow_odd_left (j.mul_right i.symm) odd
    (show Y*(Z*X) = c^3 by linarith)
  obtain ⟨z,hz⟩ := Int.eq_pow_of_mul_eq_pow_odd_right (k.symm.mul_left j) odd h
  refine ⟨x,y,z,hx,hy,hz,odd.pow_injective ?_⟩
  dsimp only
  rw [mul_pow,mul_pow,← hx,← hy,← hz,h]

private lemma rationalPoint {p : ℕ} {A B k x y z : ℤ} (hz : z ≠ 0)
    (h : A*x^3+B*y^3+(p : ℤ)*(k*z^3) = 0) (hk : k ≠ 0) :
    Rep ((A : ℚ)*(k : ℚ)^2) ((B : ℚ)*(k : ℚ)^2) p := by
  have e : (A : ℚ)*(x : ℚ)^3+(B : ℚ)*(y : ℚ)^3+
      (p : ℚ)*((k : ℚ)*(z : ℚ)^3) = 0 := by exact_mod_cast h
  have nz : (z : ℚ) ≠ 0 := by exact_mod_cast hz
  have nk : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  refine ⟨-(x : ℚ)/((k : ℚ)*z),-(y : ℚ)/((k : ℚ)*z),?_⟩
  calc
    (p : ℚ) = (-(A : ℚ)*(x : ℚ)^3-(B : ℚ)*(y : ℚ)^3)/((k : ℚ)*(z : ℚ)^3) := by
      rw [eq_div_iff (mul_ne_zero nk (pow_ne_zero 3 nz))]
      linarith
    _ = _ := by field_simp; ring

private lemma classify {p : ℕ} {X Y Z c : ℤ} (hc : c ≠ 0)
    (hs : X+Y+(p : ℤ)*Z = 0) (hm : X*Y*Z = 6*c^3)
    (hxy : IsCoprime X Y) (hyz : IsCoprime Y Z) (hzx : IsCoprime Z X) :
    Rep 1 6 p ∨ Rep 2 3 p ∨ Rep 4 12 p ∨ Rep 9 18 p ∨
      ∃ x y z : ℤ, z ≠ 0 ∧ z ∣ c ∧ IsCoprime x y ∧ x^3+y^3 = 6*(p : ℤ)*z^3 := by
  obtain ⟨A,B,C,u,v,w,hX,hY,hZ,e,i,j,k,h2⟩ :=
    peel (m := 3*c^3) primeTwo (show X*Y*Z = 2*(3*c^3) by linarith) hxy hyz hzx
  obtain ⟨D,E,F,U,V,W,hu,hv,hw,ee,ii,jj,kk,h3⟩ := peel primeThree e i j k
  obtain ⟨x,y,z,hU,hV,hW,hc'⟩ := cubes ee ii jj kk
  have nz : z ≠ 0 := by
    intro ez
    exact hc (by rw [← hc',ez,mul_zero])
  rw [hX,hY,hZ,hu,hv,hw,hU,hV,hW] at hs
  have pt : ∀ a b l s t : ℤ, l ≠ 0 →
      a*s^3+b*t^3+(p : ℤ)*(l*z^3) = 0 → Rep ((a : ℚ)*(l : ℚ)^2) ((b : ℚ)*(l : ℚ)^2) p :=
    fun _ _ _ _ _ hl he => rationalPoint nz he hl
  have xy : IsCoprime x y := by
    rw [hU,hV] at ii
    exact ii.mono (dvd_pow_self _ (by decide : 3 ≠ 0)) (dvd_pow_self _ (by decide : 3 ≠ 0))
  rcases h2 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    rcases h3 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · left
    have r := pt 1 6 1 y x (by decide) (by linarith only [hs])
    norm_num at r
    exact r
  · right; left
    have r := pt 2 3 1 x y (by decide) (by linarith only [hs])
    norm_num at r
    exact r
  · right; right; right; left
    have r := pt 1 2 3 y x (by decide) (by linarith only [hs])
    norm_num at r
    exact r
  · right; left
    have r := pt 2 3 1 y x (by decide) (by linarith only [hs])
    norm_num at r
    exact r
  · left
    have r := pt 1 6 1 x y (by decide) (by linarith only [hs])
    norm_num at r
    exact r
  · right; right; right; left
    have r := pt 1 2 3 x y (by decide) (by linarith only [hs])
    norm_num at r
    exact r
  · right; right; left
    have r := pt 1 3 2 y x (by decide) (by linarith only [hs])
    norm_num at r
    exact r
  · right; right; left
    have r := pt 1 3 2 x y (by decide) (by linarith only [hs])
    norm_num at r
    exact r
  · right; right; right; right
    exact ⟨x,y,-z,neg_ne_zero.mpr nz,⟨-(x*y),by linarith only [hc']⟩,xy,by linarith only [hs]⟩

private lemma sumDiv {p : ℕ} (hp : p.Prime) (hr : p % 3 = 2) {x y : ℤ}
    (h : (p : ℤ) ∣ x^3+y^3) : (p : ℤ) ∣ x+y := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  push_cast at h ⊢
  let n := (2*p-1)/3
  have inv : ∀ u : ZMod p, (u^3)^n = u := by
    intro u
    rw [← pow_mul, show 3*n = p+(p-1) by dsimp [n]; omega, pow_add,
      ZMod.pow_card, ← pow_succ', Nat.sub_add_cancel hp.pos, ZMod.pow_card]
  have eq : (x : ZMod p)^3 = (-(y : ZMod p))^3 := by
    linear_combination h
  have e := congrArg (fun u : ZMod p => u^n) eq
  change ((x : ZMod p)^3)^n = ((-(y : ZMod p))^3)^n at e
  rw [inv,inv] at e
  exact add_eq_zero_iff_eq_neg.mpr e

private lemma splitSum {p x y z : ℤ} (hp : p ≠ 0) (h2 : IsCoprime 2 p)
    (h3 : IsCoprime 3 p) (hxy : IsCoprime x y) (hpS : p ∣ x+y)
    (h : x^3+y^3 = 6*p*z^3) :
    ∃ f e : ℤ, z = 3*f*e ∧ IsCoprime e (6*p*f) ∧
      (x-p*(3*f)^3)^2 + 243*p^2*f^6 = e^3 := by
  have d2 : (2 : ℤ) ∣ x+y := by
    have hh : ((2 : ℕ) : ℤ) ∣ x^3+y^3 := ⟨3*p*z^3,by push_cast; linarith⟩
    exact sumDiv Nat.prime_two (by decide) hh
  have d3 : (3 : ℤ) ∣ x+y := primeThree.dvd_of_dvd_pow (n := 3)
    ⟨2*p*z^3+x*y*(x+y),by linarith⟩
  obtain ⟨t,ht⟩ := d3
  obtain ⟨w,hw⟩ := h2.mul_dvd d2 hpS
  let Q := (x+y)*t-x*y
  have cop : IsCoprime (x+y) Q := by
    obtain ⟨i,j⟩ := sumCoprime hxy
    exact shift (i.mul_right j).neg_right ⟨t,by dsimp [Q]; ring⟩
  have prod : w*Q = z^3 := by
    apply mul_left_cancel₀ (show 6*p ≠ 0 by exact mul_ne_zero (by decide) hp)
    dsimp [Q]
    linear_combination h - (x+y)^2*ht - 3*((x+y)*t-x*y)*hw
  have odd : Odd (3 : ℕ) := by decide
  have cw : IsCoprime w Q := cop.of_isCoprime_of_dvd_left ⟨2*p,by linarith⟩
  obtain ⟨⟨d,hd⟩,⟨e,he⟩⟩ := Int.eq_pow_of_mul_eq_pow_odd cw odd prod
  have hz : z = d*e := by
    apply odd.pow_injective
    dsimp only
    rw [mul_pow,← hd,← he,prod]
  have dd : (3 : ℤ) ∣ d := by
    apply primeThree.dvd_of_dvd_pow (n := 3)
    rw [← hd]
    have h32 : IsCoprime (3 : ℤ) 2 := ⟨1,-1,by norm_num⟩
    exact (h32.mul_right h3).dvd_of_dvd_mul_left ⟨t,by linarith⟩
  obtain ⟨f,rfl⟩ := dd
  rw [hd] at hw
  refine ⟨f,e,hz,?_,?_⟩
  · have i : IsCoprime (x+y) e := cop.of_isCoprime_of_dvd_right
      (by rw [he]; exact dvd_pow_self e (by decide : 3 ≠ 0))
    exact i.symm.of_isCoprime_of_dvd_right ⟨9*f^2,by linarith⟩
  · dsimp [Q] at he
    have q : 3*e^3 = (x+y)^2-3*x*y := by
      linear_combination -3*he - (x+y)*ht
    apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
    linear_combination (3*x-(x+y)-2*p*(3*f)^3)*hw - q

private lemma descend {p : ℕ} (hp : p.Prime) (hr : p % 3 = 2) (hl : 5 ≤ p)
    {a b c : ℤ} (hc : c ≠ 0) (co : IsCoprime a (6*(p : ℤ)*c))
    (h : b^2 + 243*(p : ℤ)^2*c^6 = a^3) :
    Rep 1 6 p ∨ Rep 2 3 p ∨ Rep 4 12 p ∨ Rep 9 18 p := by
  have pp := Nat.prime_iff_prime_int.mp hp
  have p2 : IsCoprime 2 (p : ℤ) := by
    have h' := hp.coprime_iff_not_dvd.mpr
      (show ¬ p ∣ 2 from fun d => by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega)
    simpa using h'.symm.isCoprime
  have p3 : IsCoprime 3 (p : ℤ) := by
    have h' := hp.coprime_iff_not_dvd.mpr
      (show ¬ p ∣ 3 from fun d => by have := Nat.le_of_dvd (by decide : 0 < 3) d; omega)
    simpa using h'.symm.isCoprime
  suffices aux : ∀ n : ℕ, ∀ a b c : ℤ, c.natAbs = n → c ≠ 0 →
      IsCoprime a (6*(p : ℤ)*c) → b^2 + 243*(p : ℤ)^2*c^6 = a^3 →
      Rep 1 6 p ∨ Rep 2 3 p ∨ Rep 4 12 p ∨ Rep 9 18 p from
    aux c.natAbs a b c rfl hc co h
  clear hc co h a b c
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c hn hc co h
    have ha : 0 < a := by
      apply (show Odd (3 : ℕ) by decide).pow_pos_iff.mp
      rw [← h]
      have hp0 : 0 < (p : ℤ) := by omega
      positivity
    obtain ⟨X,Y,Z,s,m,i,j,k⟩ := factors ha co h
    obtain ⟨U,V,W,s',m',i',j',k'⟩ := rotate pp s m i j k
    rcases classify hc s' m' i' j' k' with r | r | r | r | ⟨x,y,z,hz,d,xy,eq⟩
    · exact .inl r
    · exact .inr (.inl r)
    · exact .inr (.inr (.inl r))
    · exact .inr (.inr (.inr r))
    · have ds := sumDiv hp hr (x := x) (y := y) ⟨6*z^3,by linarith⟩
      obtain ⟨f,e,ze,cef,ef⟩ := splitSum pp.ne_zero p2 p3 xy ds eq
      have nf : f ≠ 0 := by
        intro hf
        exact hz (by simp [ze,hf])
      have lt : f.natAbs < n := by
        have le := Int.natAbs_le_of_dvd_ne_zero
          (show 3*f ∣ c from dvd_trans (show 3*f ∣ z from ⟨e,ze⟩) d) hc
        rw [Int.natAbs_mul,hn] at le
        have := Int.natAbs_pos.mpr nf
        change 3*f.natAbs ≤ n at le
        omega
      exact ih f.natAbs lt e _ f rfl nf cef ef

def H1 : Prop :=
  ∀ p ∈ ([167,179,191,197,233,239,251,257,263,269,281,293] : List ℕ),
    Rep 4 12 p → Rep 1 6 p ∨ Rep 2 3 p

def H2 : Prop :=
  ∀ p ∈ ([167,179,191,197,233,239,251,257,263,269,281,293] : List ℕ),
    Rep 9 18 p → Rep 1 6 p ∨ Rep 2 3 p

theorem main : H1 → H2 → OMA.R_mo_357848_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 p mem a b c hc co ha primes h
  have facts : p.Prime ∧ p % 3 = 2 ∧ 5 ≤ p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  obtain ⟨hp,hr,hl⟩ := facts
  have cp : a.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    have := primes p hp d
    omega
  have c6 : IsCoprime (a : ℤ) 6 := by
    refine ⟨1,-((a : ℤ)/6),?_⟩
    omega
  have H : (b : ℤ)^2 + 243*(p : ℤ)^2*(c : ℤ)^6 = (a : ℤ)^3 := by
    exact_mod_cast h
  rcases descend hp hr hl (by omega : (c : ℤ) ≠ 0)
      ((c6.mul_right cp.isCoprime).mul_right co.isCoprime) H with r | r | r | r
  · exact .inl r
  · exact .inr r
  · exact h1 p mem r
  · exact h2 p mem r

end OMA.R_mo_357848_R1_H1_R1_H1_R1_H2_R1_H3_R1
