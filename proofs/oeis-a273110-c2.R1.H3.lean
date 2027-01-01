import OMAReductions.R_oeis_a273110_c2_R1

/- A primitive lift by a quaternion rotation of the lattice
   (x,y,w) ↦ (w+x-y,w+x+2y,w-2x-y). The squared length is three times the form.
   The vector part of the quaternion is divisible by 3. Its norm N is 2p or 4p.
   Choosing signs and the scalar part confines the last diagonal entry to [-N/2,N/2]. -/
/- For each seed m we choose an integral vector of norm m. After rotation its last
   coordinate W is large enough that ordering the other two coordinates gives z ≤ W.
   We also force W/N into a window containing no integral last coordinate at norm m.
   This rules out common divisibility by N. Cancelling 2 (once or twice) preserves
   the exclusion, giving a primitive lift even without the seed-dependent mod 3 condition.

   The imported threeSquare and eisenstein_cone_reduce are from the parent reduction. -/

namespace SunLift
open OMA.R_oeis_a273110_c2_R1

def Row (N A B D : ℤ) : Prop :=
  2*(A^2-A*B+B^2) = 3*(N^2-D^2) ∧
  ∀ x y w : ℤ, ∃ X Y : ℤ,
    2*(X^2+X*Y+Y^2)+(A*x+B*y+D*w)^2 = N^2*(2*(x^2+x*y+y^2)+w^2)

def Frame (N : ℤ) : Prop :=
  ∃ A B D : ℤ, -N ≤ 2*D ∧ 2*D ≤ N ∧ Row N A B D

set_option maxHeartbeats 3000000 in
lemma rotate (a s u v : ℤ) :
    Row (a^2+3*s^2+6*(u^2-u*v+v^2))
      (6*a*u-6*a*v+6*s*u+6*s*v) (6*a*u-6*s*u+12*s*v)
      (a^2+3*s^2-6*(u^2-u*v+v^2)) := by
  constructor
  · ring
  intro x y w
  refine ⟨(a^2-2*a*s-3*s^2+12*u*v-6*v^2)*x+(-4*a*s-6*u^2+12*u*v)*y+
    (-2*a*u+4*a*v+6*s*u)*w,
    (4*a*s-6*u^2+6*v^2)*x+(a^2+2*a*s-3*s^2-12*u*v+6*v^2)*y+
    (-2*a*u-2*a*v-6*s*u+6*s*v)*w, ?_⟩
  ring

lemma frameOf (n : ℕ) (a b c d : ℤ)
    (h : (n : ℤ) = a^2+9*(b^2+c^2+d^2))
    (lo : (n : ℤ) ≤ 4*(a^2+3*(b+c+d)^2))
    (hi : 4*(a^2+3*(b+c+d)^2) ≤ 3*(n : ℤ)) : Frame n := by
  have hn : (n : ℤ) = a^2+3*(b+c+d)^2+6*((b-d)^2-(b-d)*(c-d)+(c-d)^2) := by
    linear_combination h
  rw [hn] at lo hi ⊢
  exact ⟨_,_,_,by linarith, by linarith, rotate a (b+c+d) (b-d) (c-d)⟩

lemma balance (b c d : ℤ) :
    ∃ x y z : ℤ, x^2+y^2+z^2 = b^2+c^2+d^2 ∧ (x+y+z)^2 ≤ b^2+c^2+d^2 := by
  by_cases h : (b+c+d)^2 ≤ b^2+c^2+d^2
  · exact ⟨b,c,d,rfl,h⟩
  by_cases i : (b+c+ -d)^2 ≤ b^2+c^2+d^2
  · exact ⟨b,c,-d,by ring,i⟩
  by_cases j : (b+ -c+d)^2 ≤ b^2+c^2+d^2
  · exact ⟨b,-c,d,by ring,j⟩
  exact ⟨-b,c,d,by ring,by linarith⟩

-- n-a² is divisible by 9. The quotient is 1, 3 or 5 mod 8.
lemma fromScalar (n a : ℕ) (hn : n%8 = 2 ∨ n%8 = 4 ∨ n%8 = 6)
    (ha : a^2%8 = 1) (hm : a^2%9 = n%9) (hl : n ≤ 4*a^2)
    (hu : 8*a^2 ≤ 5*n) : Frame n := by
  let r := (n-a^2)/9
  have e : n = a^2+9*r := by dsimp [r]; omega
  obtain ⟨b,c,d,he⟩ := threeSquare r (by omega) (by omega)
  rw [he] at e
  zify at e hl hu
  obtain ⟨x,y,z,eq,le⟩ := balance b c d
  apply frameOf n a x y z
  · linarith
  · nlinarith [sq_nonneg (x+y+z)]
  · linarith

-- Pick the first positive representative above sqrt(n)/2 in a fixed class mod 18.
lemma large (n r : ℕ) (hn : n%8 = 2 ∨ n%8 = 4 ∨ n%8 = 6)
    (h : 4096 ≤ n) (hodd : r%2 = 1) (hm : r^2%9 = n%9) (hr' : r ≤ 17) : Frame n := by
  let t := Nat.sqrt n
  let k := (t/2+18-r)/18
  have ht : t^2 ≤ n := Nat.sqrt_le' n
  have ht' : n < (t+1)^2 := by simpa [t, pow_two] using Nat.lt_succ_sqrt n
  have ht64 : 64 ≤ t := by by_contra! h'; nlinarith
  have l : t+1 ≤ 2*(r+18*k) := by dsimp [k]; omega
  have u : 2*(r+18*k) ≤ t+36 := by dsimp [k]; omega
  apply fromScalar n (r+18*k) hn
  · rw [Nat.pow_mod]
    have hcases : (r+18*k)%8 = 1 ∨ (r+18*k)%8 = 3 ∨ (r+18*k)%8 = 5 ∨ (r+18*k)%8 = 7 := by omega
    rcases hcases with h'|h'|h'|h' <;> rw [h']
  · have e : (r+18*k)^2 = r^2+9*(4*r*k+36*k^2) := by ring
    omega
  · nlinarith [Nat.pow_le_pow_left l 2]
  · nlinarith [Nat.pow_le_pow_left u 2, show 64*t ≤ t^2 by nlinarith]
set_option maxHeartbeats 2000000 in
lemma build (n : ℕ) (hn : n%8 = 2 ∨ n%8 = 4 ∨ n%8 = 6)
    (hl : 1020 ≤ n) (hm : n%9 = 1 ∨ n%9 = 4 ∨ n%9 = 7) : Frame n := by
  rcases hm with hm|hm|hm
  · by_cases big : 4096 ≤ n
    · exact large n 1 hn big (by decide) (by omega) (by decide)
    by_cases v17 : n ≤ 1156
    · exact fromScalar n 17 hn (by decide) (by omega) (by omega) (by omega)
    by_cases v19 : n ≤ 1444
    · exact fromScalar n 19 hn (by decide) (by omega) (by omega) (by omega)
    -- A short gap between the intervals for a = 19 and 35 uses explicit quaternions.
    by_cases gap : n < 1960
    · have h : n = 1450 ∨ n = 1468 ∨ n = 1486 ∨ n = 1522 ∨ n = 1540 ∨ n = 1558 ∨ n = 1594 ∨ n = 1612 ∨ n = 1630 ∨ n = 1666 ∨ n = 1684 ∨ n = 1702 ∨ n = 1738 ∨ n = 1756 ∨ n = 1774 ∨ n = 1810 ∨ n = 1828 ∨ n = 1846 ∨ n = 1882 ∨ n = 1900 ∨ n = 1918 ∨ n = 1954 := by omega
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact frameOf 1450 1 1 (4) 12 (by decide) (by decide) (by decide)
      · exact frameOf 1468 1 1 (9) 9 (by decide) (by decide) (by decide)
      · exact frameOf 1486 1 1 (8) 10 (by decide) (by decide) (by decide)
      · exact frameOf 1522 1 0 (-13) 0 (by decide) (by decide) (by decide)
      · exact frameOf 1540 1 1 (-1) 13 (by decide) (by decide) (by decide)
      · exact frameOf 1558 1 0 (2) 13 (by decide) (by decide) (by decide)
      · exact frameOf 1594 1 2 (-2) 13 (by decide) (by decide) (by decide)
      · exact frameOf 1612 1 1 (3) 13 (by decide) (by decide) (by decide)
      · exact frameOf 1630 1 0 (9) 10 (by decide) (by decide) (by decide)
      · exact frameOf 1666 1 0 (4) 13 (by decide) (by decide) (by decide)
      · exact frameOf 1684 1 3 (-3) 13 (by decide) (by decide) (by decide)
      · exact frameOf 1702 1 2 (4) 13 (by decide) (by decide) (by decide)
      · exact frameOf 1738 1 0 (7) 12 (by decide) (by decide) (by decide)
      · exact frameOf 1756 1 1 (5) 13 (by decide) (by decide) (by decide)
      · exact frameOf 1774 1 0 (-14) 1 (by decide) (by decide) (by decide)
      · exact frameOf 1810 1 1 (-2) 14 (by decide) (by decide) (by decide)
      · exact frameOf 1828 1 1 (9) 11 (by decide) (by decide) (by decide)
      · exact frameOf 1846 1 0 (3) 14 (by decide) (by decide) (by decide)
      · exact frameOf 1882 1 1 (8) 12 (by decide) (by decide) (by decide)
      · exact frameOf 1900 1 9 (-3) 11 (by decide) (by decide) (by decide)
      · exact frameOf 1918 1 1 (4) 14 (by decide) (by decide) (by decide)
      · exact frameOf 1954 1 8 (-3) 12 (by decide) (by decide) (by decide)
    exact fromScalar n 35 hn (by decide) (by omega) (by omega) (by omega)
  · by_cases big : 4096 ≤ n
    · exact large n 7 hn big (by decide) (by omega) (by decide)
    by_cases v25 : n ≤ 2500
    · exact fromScalar n 25 hn (by decide) (by omega) (by omega) (by omega)
    by_cases v29 : n ≤ 3364
    · exact fromScalar n 29 hn (by decide) (by omega) (by omega) (by omega)
    exact fromScalar n 43 hn (by decide) (by omega) (by omega) (by omega)
  · by_cases big : 4096 ≤ n
    · exact large n 5 hn big (by decide) (by omega) (by decide)
    by_cases v23 : n ≤ 2116
    · exact fromScalar n 23 hn (by decide) (by omega) (by omega) (by omega)
    by_cases v31 : n ≤ 3844
    · exact fromScalar n 31 hn (by decide) (by omega) (by omega) (by omega)
    exact fromScalar n 41 hn (by decide) (by omega) (by omega) (by omega)
lemma Row.swap {N A B D : ℤ} (h : Row N A B D) : Row N B A D := by
  refine ⟨by linarith [h.1], ?_⟩
  intro x y w
  obtain ⟨X,Y,e⟩ := h.2 y x w
  exact ⟨X,Y,by linear_combination e⟩

lemma Row.neg {N A B D : ℤ} (h : Row N A B D) : Row N (-A) (-B) D := by
  refine ⟨by linarith [h.1], ?_⟩
  intro x y w
  obtain ⟨X,Y,e⟩ := h.2 (-x) (-y) w
  exact ⟨X,Y,by linear_combination e⟩

lemma Row.flip {N A B D : ℤ} (h : Row N A B D) : Row N A B (-D) := by
  refine ⟨by linarith [h.1], ?_⟩
  intro x y w
  obtain ⟨X,Y,e⟩ := h.2 x y (-w)
  exact ⟨X,Y,by linear_combination e⟩

lemma Row.reflect {N A B D : ℤ} (h : Row N A B D) : Row N A (A-B) D := by
  refine ⟨by linarith [h.1], ?_⟩
  intro x y w
  obtain ⟨X,Y,e⟩ := h.2 (x+y) (-y) w
  exact ⟨X,Y,by linear_combination e⟩

lemma canonical {N : ℤ} (h : Frame N) :
    ∃ A B D : ℤ, 0 ≤ D ∧ 2*D ≤ N ∧ B ≤ A ∧ A ≤ 2*B ∧ Row N A B D := by
  obtain ⟨a,b,d,l,u,r⟩ := h
  obtain ⟨D,hD,hu,R⟩ : ∃ D, 0 ≤ D ∧ 2*D ≤ N ∧ Row N a b D := by
    by_cases hd : 0 ≤ d
    · exact ⟨d,hd,u,r⟩
    exact ⟨-d,by omega,by omega,r.flip⟩
  obtain ⟨x,y,hx,hy,T⟩ : ∃ x y, 0 ≤ x ∧ y ≤ x ∧ Row N x y D := by
    rcases le_total b a with h | h
    · by_cases ha : 0 ≤ a
      · exact ⟨a,b,ha,h,R⟩
      exact ⟨-b,-a,by omega,by omega,R.neg.swap⟩
    · by_cases hb : 0 ≤ b
      · exact ⟨b,a,hb,h,R.swap⟩
      exact ⟨-a,-b,by omega,by omega,R.neg⟩
  obtain ⟨A,B,l',u',T'⟩ : ∃ A B, 0 ≤ B ∧ B ≤ A ∧ Row N A B D := by
    by_cases hy' : 0 ≤ y
    · exact ⟨x,y,hy',hy,T⟩
    exact ⟨x-y,x,hx,by omega,T.reflect.swap⟩
  by_cases h' : A ≤ 2*B
  · exact ⟨A,B,D,hD,hu,u',h',T'⟩
  exact ⟨A,A-B,D,hD,hu,by omega,by omega,T'.reflect⟩
-- Linear lower bounds on the selected sector. T/100 is a chord below sqrt(N²-D²).
set_option maxHeartbeats 1200000 in
lemma bounds {N A B D : ℤ} (hn : 0 < N) (hd : 0 ≤ D) (hu : 2*D ≤ N)
    (hb : B ≤ A) (ha : A ≤ 2*B) (r : Row N A B D) :
    10000*A ≥ 122*(100*N-27*D) ∧ 10000*(A+B) ≥ 212*(100*N-27*D) ∧
    100*(9*A+5*B) ≥ 16*(100*N-27*D) ∧
    100*A ≤ 142*N ∧ 100*(A+B) ≤ 245*N := by
  let T := 100*N-27*D
  have ht : 0 ≤ T := by dsimp [T]; omega
  have h : T^2 ≤ 10000*(N^2-D^2) := by
    dsimp [T]
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hu)]
  have he := r.1
  have hb' : 0 ≤ B := by omega
  have ha' : 0 ≤ A := by omega
  have ea : 3*(N^2-D^2) ≤ 2*A^2 := by nlinarith
  have es : 9*(N^2-D^2) ≤ 2*(A+B)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha)]
  have ev : 264*(N^2-D^2) ≤ (9*A+5*B)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha),
      mul_nonneg hb' (sub_nonneg.mpr ha)]
  change 10000*A ≥ 122*T ∧ 10000*(A+B) ≥ 212*T ∧ 100*(9*A+5*B) ≥ 16*T ∧ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hh : (122*T)^2 ≤ (10000*A)^2 := by nlinarith [sq_nonneg T]
    nlinarith only [hh,ha',ht]
  · have hh : (212*T)^2 ≤ (10000*(A+B))^2 := by nlinarith [sq_nonneg T]
    nlinarith only [hh,ha',hb',ht]
  · have hh : (16*T)^2 ≤ (100*(9*A+5*B))^2 := by nlinarith [sq_nonneg T]
    nlinarith only [hh,ha',hb',ht]
  · have hh : (100*A)^2 ≤ (142*N)^2 := by nlinarith [sq_nonneg (A-2*B),sq_nonneg D]
    nlinarith only [hh,ha',hn]
  · have hh : (100*(A+B))^2 ≤ (245*N)^2 := by nlinarith [sq_nonneg (A-B),sq_nonneg D]
    nlinarith only [hh,ha',hb',hn]
def Lift (N m : ℕ) : Prop :=
  ∃ y z w : ℕ, 0 < y ∧ z ≤ y ∧ z ≤ w ∧
    N^2*m = 2*(y^2+y*z+z^2)+w^2 ∧ ¬ (N ∣ y ∧ N ∣ z ∧ N ∣ w)

lemma half {N m : ℕ} (h : Lift (2*N) m) : Lift N m := by
  obtain ⟨y,z,w,hy,hzy,hzw,e,hn⟩ := h
  have he : (2*(y^2+y*z+z^2)+w^2)%4 = 0 := by
    rw [← e, show (2*N)^2*m = 4*(N^2*m) by ring]
    omega
  have hw : w%2 = 0 := by
    have hh : w^2%2 = 0 := by omega
    rw [Nat.pow_mod] at hh
    by_contra! h'
    rw [show w%2 = 1 by omega] at hh
    contradiction
  obtain ⟨c,rfl⟩ := Nat.dvd_of_mod_eq_zero hw
  have hq : (y^2+y*z+z^2)%2 = 0 := by
    rw [show (2*c)^2 = 4*c^2 by ring] at he
    omega
  have hyz : y%2 = 0 ∧ z%2 = 0 := by
    rw [Nat.add_mod, Nat.add_mod (y^2) (y*z), Nat.pow_mod y, Nat.mul_mod y z, Nat.pow_mod z] at hq
    have h1 : y%2 = 0 ∨ y%2 = 1 := by omega
    have h2 : z%2 = 0 ∨ z%2 = 1 := by omega
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2
    · exact ⟨h1,h2⟩
    all_goals rw [h1,h2] at hq; contradiction
  obtain ⟨a,rfl⟩ := Nat.dvd_of_mod_eq_zero hyz.1
  obtain ⟨b,rfl⟩ := Nat.dvd_of_mod_eq_zero hyz.2
  refine ⟨a,b,c,by omega,by omega,by omega,by linarith,?_⟩
  rintro ⟨i,j,k⟩
  exact hn ⟨Nat.mul_dvd_mul_left 2 i, Nat.mul_dvd_mul_left 2 j, Nat.mul_dvd_mul_left 2 k⟩

-- The interval [lo/100,hi/100) contains no w-coordinate of a representation of m.
def Window (m lo hi K : ℕ) : Prop :=
  m < K^2 ∧ 10000*m ≤ 7*lo^2 ∧
  ∀ w : Fin K, lo ≤ 100*w.val → 100*w.val < hi →
    ∀ a b : Fin K, m ≠ 2*(a.val^2+a.val*b.val+b.val^2)+w.val^2

lemma exclude {m lo hi K N w : ℕ} (hn : 0 < N) (t : Window m lo hi K)
    (l : lo*N ≤ 100*w) (u : 100*w < hi*N)
    {a b : ℕ} (e : N^2*m = 2*(a^2+a*b+b^2)+w^2) :
    ¬ (N ∣ a ∧ N ∣ b ∧ N ∣ w) := by
  rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩
  have h : m = 2*(x^2+x*y+y^2)+z^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < N^2 by positivity)
    linarith
  have h1 : lo ≤ 100*z := by
    apply Nat.le_of_mul_le_mul_right _ hn
    linarith
  have h2 : 100*z < hi := by
    apply Nat.lt_of_mul_lt_mul_right (a := N)
    linarith
  have hk := t.1
  have hx : x < K := by by_contra! h'; nlinarith
  have hy : y < K := by by_contra! h'; nlinarith
  have hz : z < K := by by_contra! h'; nlinarith
  exact t.2.2 ⟨z,hz⟩ h1 h2 ⟨x,hx⟩ ⟨y,hy⟩ h


set_option maxHeartbeats 850000 in
lemma applyRow {N m lo hi K : ℕ} (hn : 0 < N) (t : Window m lo hi K)
    {A B D : ℤ} (r : Row N A B D) (x y w : ℤ)
    (hm : 2*(x^2+x*y+y^2)+w^2 = (m : ℤ))
    (l : (lo : ℤ)*N ≤ 100*(A*x+B*y+D*w))
    (u : 100*(A*x+B*y+D*w) < (hi : ℤ)*N) : Lift N m := by
  obtain ⟨X,Y,he⟩ := r.2 x y w
  rw [hm] at he
  let W := (A*x+B*y+D*w).toNat
  have hw : (W : ℤ) = A*x+B*y+D*w := by
    apply Int.toNat_of_nonneg
    have : (0 : ℤ) ≤ (lo : ℤ)*N := by positivity
    omega
  rw [← hw] at he l u
  have ll : lo*N ≤ 100*W := by exact_mod_cast l
  have uu : 100*W < hi*N := by exact_mod_cast u
  have ne : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra! h
    rw [h.1,h.2] at he
    have e : N^2*m = W^2 := by
      zify
      linarith
    have dvd : N ∣ W := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨m,e.symm⟩
    exact exclude hn t ll uu (a := 0) (b := 0) (by simpa using e) ⟨dvd_zero _,dvd_zero _,dvd⟩
  obtain ⟨a,b,ha,hb,eq,_⟩ := eisenstein_cone_reduce X Y ne
  have e : N^2*m = 2*(a^2+a*b+b^2)+W^2 := by
    zify
    linarith
  have bound : N^2*m ≤ 7*W^2 := by
    have hh := Nat.pow_le_pow_left ll 2
    have ht := Nat.mul_le_mul_right (N^2) t.2.1
    linarith
  have bw : b ≤ W := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left b hb]
  exact ⟨a,b,W,ha,hb,bw,e,exclude hn t ll uu e⟩
-- Exclude scaled copies with the exact small form, including non-canonical triples.
lemma win7_101 : Window 7 101 4000 3 := by
  unfold Window
  decide +kernel
lemma win23_301 : Window 23 301 4000 5 := by
  unfold Window
  decide +kernel
lemma win31_211 : Window 31 211 500 6 := by
  unfold Window
  decide +kernel
lemma win39_501 : Window 39 501 4000 7 := by
  unfold Window
  decide +kernel
lemma win47_301 : Window 47 301 4000 7 := by
  unfold Window
  decide +kernel
lemma win55_281 : Window 55 281 700 8 := by
  unfold Window
  decide +kernel
lemma win71_320 : Window 71 320 4000 9 := by
  unfold Window
  decide +kernel
lemma win79_501 : Window 79 501 4000 9 := by
  unfold Window
  decide +kernel
lemma win119_413 : Window 119 413 900 11 := by
  unfold Window
  decide +kernel
lemma win151_501 : Window 151 501 4000 13 := by
  unfold Window
  decide +kernel
lemma win191_523 : Window 191 523 4000 14 := by
  unfold Window
  decide +kernel
lemma win311_1501 : Window 311 1501 4000 18 := by
  unfold Window
  decide +kernel
lemma win671_1501 : Window 671 1501 4000 26 := by
  unfold Window
  decide +kernel
lemma win119_901 : Window 119 901 4000 11 := by
  unfold Window
  decide +kernel

set_option maxHeartbeats 3000000 in
lemma seeds {n m : ℕ} (hn : 0 < n) (fr : Frame n)
    (hm : m ∈ ({7, 23, 31, 39, 47, 55, 71, 79, 119, 151, 191, 311, 671} : Finset ℕ)) : Lift n m := by
  obtain ⟨A,B,D,hd,hu,hb,ha,r⟩ := canonical fr
  have hn' : 0 < (n : ℤ) := by omega
  obtain ⟨a,s,v,i,j⟩ := bounds hn' hd hu hb ha r
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact applyRow hn win7_101 r 1 1 1 (by decide) (by omega) (by omega)
  · exact applyRow hn win23_301 r 2 1 3 (by decide) (by omega) (by omega)
  · exact applyRow hn win31_211 r 1 1 5 (by decide) (by omega) (by omega)
  · exact applyRow hn win39_501 r 3 2 1 (by decide) (by omega) (by omega)
  · exact applyRow hn win47_301 r 3 2 3 (by decide) (by omega) (by omega)
  · exact applyRow hn win55_281 r 6 (-3) 1 (by decide) (by omega) (by omega)
  · exact applyRow hn win71_320 r 5 1 3 (by decide) (by omega) (by omega)
  · exact applyRow hn win79_501 r 3 3 5 (by decide) (by omega) (by omega)
  · by_cases lo : 100*(3*A+2*B+9*D) < 900*(n : ℤ)
    · exact applyRow hn win119_413 r 3 2 9 (by decide) (by omega) (by omega)
    by_cases hi : 901*(n : ℤ) ≤ 100*(3*A+2*B+9*D)
    · exact applyRow hn win119_901 r 3 2 9 (by decide) (by omega) (by omega)
    exact applyRow hn win119_413 r 5 (-3) 9 (by decide) (by omega) (by omega)
  · exact applyRow hn win151_501 r 5 5 1 (by decide) (by omega) (by omega)
  · exact applyRow hn win191_523 r 9 1 3 (by decide) (by omega) (by omega)
  · exact applyRow hn win311_1501 r 9 5 3 (by decide) (by omega) (by omega)
  · exact applyRow hn win671_1501 r 11 6 15 (by decide) (by omega) (by omega)

lemma liftPrime {p m : ℕ} (hp : p.Prime) (hl : 509 < p)
    (hm : m ∈ ({7, 23, 31, 39, 47, 55, 71, 79, 119, 151, 191, 311, 671} : Finset ℕ)) : Lift p m := by
  have h2 : p % 2 = 1 := by rcases hp.eq_two_or_odd with h|h <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  by_cases h : p%3 = 2
  · exact half (seeds (by omega : 0 < 2*p) (build (2*p) (by omega) (by omega) (by omega)) hm)
  · apply half
    apply half
    rw [show 2*(2*p) = 4*p by omega]
    exact seeds (by omega) (build (4*p) (by omega) (by omega) (by omega)) hm

end SunLift

theorem OMA.solution : OMA.R_oeis_a273110_c2_R1.H3 := by
  intro p m hp hl hm
  apply SunLift.liftPrime hp hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
  tauto
