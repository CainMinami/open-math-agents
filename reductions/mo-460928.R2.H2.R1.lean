import OMAReductions.R_mo_460928_R2
import Mathlib

/-!
# Fifth powers: restrictions after cancelling the sum gcd

Source: https://mathoverflow.net/questions/460928
Credit: @retiredrats
Upstream fixed-sum split by @bigdegenenergy.

Write the two sums of bases as g*x and g*y, with x<y coprime.
For pairs coprime on each side, every prime divisor of x*y is 1 mod 10.
In fact x and y agree mod 30. If the sums are even, they agree mod 120.
We show x>=41, y>=71 in general for those pairs, and x>=191, y>=311
for even sums. Also g is coprime to x*y. We obtain a square congruence
mod g^2 and a fourth-power congruence mod g, with no exception at 5.
This is a restriction on the REDUCED sums.

For arbitrary pairs put m=gcd(a,b) and attach weight
W=m^4*(a+b)*epsilon, with epsilon=5 if 5 divides (a+b)/m, else 1.
The same support theorem holds for reduced weights, even when some
bases share factors. We also remove any common scale of all four bases.
The separation and weight lemmas below are unconditional.
-/

namespace OMA.R_mo_460928_R2_H2_R1

def H1 : Prop :=
  ∀ a b c d g x y : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    a.Coprime b → c.Coprime d → 0 < g → x.Coprime y →
    a+b=g*x → c+d=g*y → g.Coprime (x*y) →
    x*(a*b)^2 ≡ y*(c*d)^2 [MOD g^2] → x*a^4 ≡ y*c^4 [MOD g] →
    (∀ q : ℕ, q.Prime → q ∣ x*y → q%10=1) →
    x%10=1 → y%10=1 → 4*y < 7*x → 41 ≤ x → x+30 ≤ y → 30 ∣ y-x →
    (2 ∣ a+b → 191 ≤ x ∧ x+120 ≤ y ∧ 120 ∣ y-x) →
    a^5+b^5 ≠ c^5+d^5

def H2 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → a+b < c+d → 4*(c+d) < 7*(a+b) →
    let m := Nat.gcd a b
    let n := Nat.gcd c d
    let U := m^4*(a+b)*(if 5 ∣ (a+b)/m then 5 else 1)
    let V := n^4*(c+d)*(if 5 ∣ (c+d)/n then 5 else 1)
    m.Coprime n → m ≠ n →
    ∀ g x y : ℕ, 0 < g → 0 < x → 0 < y → x.Coprime y → U=g*x → V=g*y →
    (∀ q : ℕ, q.Prime → q ∣ x*y → q%10=1) → x%10=1 → y%10=1 →
    a^5+b^5 ≠ c^5+d^5

namespace FifthFactors

theorem fifth_split (a b : ℕ) :
    ∃ u : ℕ, a^5+b^5 = (a+b)*u ∧
      u+5*(a+b)^2*a*b = (a+b)^4+5*a^2*b^2 := by
  have bound : 5*(a+b)^2*a*b ≤ (a+b)^4+5*a^2*b^2 := by
    zify
    nlinarith only [mul_nonneg (sq_nonneg ((a:ℤ)-b))
      (show (0:ℤ) ≤ (a:ℤ)^2+(a:ℤ)*b+(b:ℤ)^2 by positivity),sq_nonneg ((a:ℤ)*b)]
  refine ⟨_,?_,Nat.sub_add_cancel bound⟩
  rw [Nat.mul_sub_left_distrib,eq_comm]
  apply Nat.sub_eq_of_eq_add
  ring

private theorem good_prime {a b q u : ℕ} (cop : a.Coprime b)
    (eq : a^5+b^5 = (a+b)*u)
    (aux : u+5*(a+b)^2*a*b = (a+b)^4+5*a^2*b^2)
    (hq : q.Prime) (dv : q ∣ u) (ne : q ≠ 5) : q%10=1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hu : (u : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  have norm : (a : ZMod q)^5+(b : ZMod q)^5=0 := by
    have t := congrArg (fun n : ℕ => (n : ZMod q)) eq
    push_cast at t
    rw [t,hu,mul_zero]
  have nz : (b : ZMod q) ≠ 0 := by
    intro bh
    rw [bh,zero_pow (by decide : 5 ≠ 0),add_zero] at norm
    have az := eq_zero_of_pow_eq_zero norm
    have both := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp az)
      ((ZMod.natCast_eq_zero_iff _ _).mp bh)
    rw [cop.gcd_eq_one] at both
    exact hq.not_dvd_one both
  let r := -(a : ZMod q)/(b : ZMod q)
  have root : r^5=1 := by
    dsimp [r]
    rw [div_pow,div_eq_iff (pow_ne_zero _ nz),one_mul]
    linear_combination -norm
  have large : r ≠ 1 := by
    intro bad
    have y : -(a : ZMod q) = b := by
      change -(a : ZMod q)/(b : ZMod q) = 1 at bad
      rwa [div_eq_iff nz, one_mul] at bad
    have z : (a : ZMod q) + b = 0 := by rw [← y];ring
    have other := congrArg (fun n : ℕ => (n : ZMod q)) aux
    push_cast at other
    rw [z,hu] at other
    have five : (5 : ZMod q) ≠ 0 := by
      change ((5:ℕ) : ZMod q) ≠ 0
      rw [Ne,ZMod.natCast_eq_zero_iff]
      intro h
      exact ne ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h)
    have na : (a : ZMod q) ≠ 0 := by intro h; rw [h,neg_zero] at y; exact nz y.symm
    simp [five,na,nz] at other
  have rn : r ≠ 0 := by intro h;rw [h] at root;norm_num at root
  have ord := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (orderOf_dvd_of_pow_eq_one root)
  have d := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one rn)
  rw [ord.resolve_left (mt orderOf_eq_one_iff.mp large)] at d
  have odd := hq.eq_two_or_odd
  have pos := hq.two_le
  omega

theorem strip_five {a b u : ℕ} (cop : a.Coprime b)
    (eq : a^5+b^5 = (a+b)*u)
    (aux : u+5*(a+b)^2*a*b = (a+b)^4+5*a^2*b^2) :
    ∃ v : ℕ, u=(if 5 ∣ a+b then 5 else 1)*v ∧
      ∀ q : ℕ, q.Prime → q ∣ v → q%10=1 := by
  have pr : Nat.Prime 5 := by decide
  have dw : 5 ∣ 5*(a+b)^2*a*b := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have dz : 5 ∣ 5*a^2*b^2 := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have factor : 5 ∣ u ↔ 5 ∣ (a+b)^4 := by
    rw [Nat.dvd_add_iff_left dw,aux,← Nat.dvd_add_iff_left dz]
  by_cases hs : 5 ∣ a+b
  · obtain ⟨v,ev⟩ := factor.mpr (dvd_pow hs (by decide : 4 ≠ 0))
    refine ⟨v,by rw [if_pos hs]; exact ev,?_⟩
    intro q hq qv
    have dv : q ∣ u := by rw [ev];exact dvd_mul_of_dvd_right qv 5
    apply good_prime cop eq aux hq dv
    intro q5
    subst q
    have du : 25 ∣ u := by
      rw [ev];exact Nat.mul_dvd_mul (dvd_refl 5) qv
    have dp : 25 ∣ (a+b)^2 := pow_dvd_pow_of_dvd hs 2
    have e : 25 ∣ 5*a^2*b^2 := by
      have both := dvd_add du (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right dp 5) a) b)
      rw [aux] at both
      exact (Nat.dvd_add_iff_right (dp.trans (pow_dvd_pow _ (by decide : 2 ≤ 4)))).mpr both
    rw [mul_assoc] at e
    have d := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5)
      (show 5*5 ∣ 5*(a^2*b^2) from e)
    have ca : 5 ∣ a ∨ 5 ∣ b := (pr.dvd_mul.mp d).imp pr.dvd_of_dvd_pow pr.dvd_of_dvd_pow
    have da : 5 ∣ a := ca.elim id (fun h => (Nat.dvd_add_iff_left h).mpr hs)
    have both := Nat.dvd_gcd da ((Nat.dvd_add_iff_right da).mpr hs)
    rw [cop.gcd_eq_one] at both
    exact pr.not_dvd_one both
  · refine ⟨u,by rw [if_neg hs,one_mul],?_⟩
    intro q hq dv
    apply good_prime cop eq aux hq dv
    rintro rfl
    exact hs (pr.dvd_of_dvd_pow (factor.mp dv))

theorem congruent_one {x : ℕ} (hx : 0 < x)
    (h : ∀ q : ℕ, q.Prime → q ∣ x → q%10=1) : x%10=1 := by
  induction x using Nat.recOnMul with
  | zero => omega
  | one => decide
  | prime p hp => exact h p hp (dvd_refl _)
  | mul a b ia ib =>
    have hn := Nat.pos_of_mul_pos_left hx
    have hm := Nat.pos_of_mul_pos_right hx
    rw [Nat.mul_mod,ia (by omega) (fun q hq d => h q hq (dvd_mul_of_dvd_left d _)),
      ib (by omega) (fun q hq d => h q hq (dvd_mul_of_dvd_right d _))]
end FifthFactors

namespace FifthFactors

theorem weighted (a b : ℕ) (ha : 0 < a) :
    let m := Nat.gcd a b
    let W := m^4*(a+b)*(if 5 ∣ (a+b)/m then 5 else 1)
    ∃ v : ℕ, a^5+b^5 = W*v ∧ ∀ q : ℕ, q.Prime → q ∣ v → q%10=1 := by
  intro m W
  let x := a/m
  let y := b/m
  have mp : 0 < m := Nat.gcd_pos_of_pos_left _ ha
  have cop : x.Coprime y := Nat.coprime_div_gcd_div_gcd mp
  have ax : m*x=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have byy : m*y=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have total : m*(x+y)=a+b := by rw [mul_add,ax,byy]
  obtain ⟨u,h,aux⟩ := fifth_split x y
  obtain ⟨v,hv,all⟩ := strip_five cop h aux
  refine ⟨v,?_,all⟩
  dsimp only [W]
  have divide : (a+b)/m=x+y := by rw [← total,Nat.mul_div_cancel_left _ mp]
  rw [divide]
  calc
    a^5+b^5 = m^5*(x^5+y^5) := by rw [mul_add,← mul_pow,← mul_pow,ax,byy]
    _ = _ := by rw [h,hv,← total];ring

theorem normalize {s t u v : ℕ} (hs : 0 < s) (ht : 0 < t) (eq : s*u=t*v)
    (hu : ∀ q : ℕ, q.Prime → q ∣ u → q%10=1)
    (hv : ∀ q : ℕ, q.Prime → q ∣ v → q%10=1) :
    ∃ g x y : ℕ, 0 < g ∧ 0 < x ∧ 0 < y ∧ x.Coprime y ∧ s=g*x ∧ t=g*y ∧
      (∀ q : ℕ, q.Prime → q ∣ x*y → q%10=1) ∧ x%10=1 ∧ y%10=1 := by
  let g := Nat.gcd s t
  let x := s/g
  let y := t/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hs
  have cop : x.Coprime y := Nat.coprime_div_gcd_div_gcd gp
  have gx : g*x=s := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have gy : g*y=t := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have xp : 0 < x := Nat.pos_of_mul_pos_left (show 0 < g*x by omega)
  have yp : 0 < y := Nat.pos_of_mul_pos_left (show 0 < g*y by omega)
  have cut : x*u=y*v := by
    apply Nat.eq_of_mul_eq_mul_left gp
    rw [← mul_assoc,← mul_assoc,gx,gy,eq]
  have xv := cop.dvd_of_dvd_mul_left (show x ∣ y*v by rw [← cut];exact dvd_mul_right _ _)
  have yu := cop.symm.dvd_of_dvd_mul_left (show y ∣ x*u by rw [cut];exact dvd_mul_right _ _)
  have xl : ∀ q : ℕ, q.Prime → q ∣ x → q%10=1 := fun q h d => hv q h (d.trans xv)
  have yl : ∀ q : ℕ, q.Prime → q ∣ y → q%10=1 := fun q h d => hu q h (d.trans yu)
  exact ⟨g,x,y,gp,xp,yp,cop,gx.symm,gy.symm,
    fun q h d => (h.dvd_mul.mp d).elim (xl q h) (yl q h),
    congruent_one xp xl,congruent_one yp yl⟩

private theorem fifth_mod (a : ℕ) : a^5%5=a%5 ∧ a^5%3=a%3 := by
  have h : ∀ i : Fin 5, i.val^5%5=i.val := by decide
  have k : ∀ i : Fin 3, i.val^5%3=i.val := by decide
  rw [Nat.pow_mod a 5 5,Nat.pow_mod a 5 3]
  exact ⟨h ⟨a%5,by omega⟩,k ⟨a%3,by omega⟩⟩

theorem equality_mod {a b c d : ℕ} (e : a^5+b^5=c^5+d^5) :
    (5 ∣ a+b ↔ 5 ∣ c+d) ∧ (a+b)%3=(c+d)%3 := by
  have u := congrArg (fun n : ℕ => n%5) e
  have v := congrArg (fun n : ℕ => n%3) e
  change (a^5+b^5)%5 = (c^5+d^5)%5 at u
  change (a^5+b^5)%3 = (c^5+d^5)%3 at v
  rw [Nat.add_mod,Nat.add_mod (c^5) (d^5), (fifth_mod a).1,(fifth_mod b).1,
    (fifth_mod c).1,(fifth_mod d).1,← Nat.add_mod,← Nat.add_mod] at u
  rw [Nat.add_mod,Nat.add_mod (c^5) (d^5), (fifth_mod a).2,(fifth_mod b).2,
    (fifth_mod c).2,(fifth_mod d).2,← Nat.add_mod,← Nat.add_mod] at v
  exact ⟨by rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,u],v⟩

theorem comparison {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (e : a^5+b^5=c^5+d^5) : 4*(c+d) < 7*(a+b) := by
  have lower : (c+d)^5 ≤ 16*(c^5+d^5) := by
    zify
    nlinarith only [mul_nonneg (sq_nonneg ((c:ℤ)-d))
      (show (0:ℤ) ≤ 15*(c:ℤ)^3+25*(c:ℤ)^2*d+25*c*(d:ℤ)^2+15*(d:ℤ)^3 by positivity)]
  have strict : a^5+b^5 < (a+b)^5 := by
    rw [show (a+b)^5 = a^5+b^5+(5*a^4*b+10*a^3*b^2+10*a^2*b^3+5*a*b^4) by ring]
    exact Nat.lt_add_of_pos_right (by positivity)
  rw [← e] at lower
  by_contra! fail
  have ord := Nat.pow_le_pow_left fail 5
  rw [mul_pow 7,mul_pow 4] at ord
  norm_num at ord
  omega
end FifthFactors

namespace FifthFactors

private theorem avoid {a b p : ℕ} (cop : a.Coprime b) (hp : p.Prime) (s : p ∣ a+b) :
    ¬ p ∣ a ∧ ¬ p ∣ b := by
  have left : ¬ p ∣ a := by
    intro h
    have both := Nat.dvd_gcd h ((Nat.dvd_add_iff_right h).mpr s)
    rw [cop.gcd_eq_one] at both
    exact hp.not_dvd_one both
  exact ⟨left,fun h => left ((Nat.dvd_add_iff_left h).mpr s)⟩

private theorem coeff3 {a b u : ℕ} (cop : a.Coprime b) (ds : 3 ∣ a+b)
    (h : u+5*(a+b)^2*a*b=(a+b)^4+5*a^2*b^2) : u%3=2 := by
  obtain ⟨na,nb⟩ := avoid cop (by decide) ds
  have sq (n : ℕ) (z : ¬ 3 ∣ n) : (n : ZMod 3)^2=1 := by
    have v : (n : ZMod 3) ≠ 0 := by rw [Ne,ZMod.natCast_eq_zero_iff]; exact z
    exact ZMod.pow_card_sub_one_eq_one v
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr ds
  rw [Nat.cast_add] at hz
  have hv := congrArg (fun n : ℕ => (n : ZMod 3)) h
  push_cast at hv
  rw [hz,sq a na,sq b nb] at hv
  have z : (u : ZMod 3)=5 := by simpa using hv
  have zz := congrArg ZMod.val z
  rw [ZMod.val_natCast] at zz
  exact zz

private theorem coeff8 {a b u : ℕ} (cop : a.Coprime b) (ds : 2 ∣ a+b)
    (h : u+5*(a+b)^2*a*b=(a+b)^4+5*a^2*b^2) :
    (u+5*(a+b)^2)%8=5 := by
  obtain ⟨na,nb⟩ := avoid cop (by decide) ds
  have any : ∀ i j : Fin 8, i.val%2=1 → j.val%2=1 →
      let x : ZMod 8 := i.val
      let y : ZMod 8 := j.val
      (x+y)^4+5*x^2*y^2+5*(x+y)^2 = 5*(x+y)^2*x*y+5 := by decide
  have test := any ⟨a%8,by omega⟩ ⟨b%8,by omega⟩ (by dsimp;omega) (by dsimp;omega)
  dsimp only at test
  simp only [ZMod.natCast_mod] at test
  have hv := congrArg (fun n : ℕ => (n : ZMod 8)) h
  push_cast at hv
  have z : ((u+5*(a+b)^2 : ℕ) : ZMod 8)=5 := by
    push_cast
    linear_combination hv + test
  have zz := congrArg ZMod.val z
  rw [ZMod.val_natCast] at zz
  exact zz

private theorem equal_mod {a b c d u v g x y : ℕ}
    (cop : a.Coprime b) (cp : c.Coprime d)
    (ha : u+5*(a+b)^2*a*b=(a+b)^4+5*a^2*b^2)
    (hb : v+5*(c+d)^2*c*d=(c+d)^4+5*c^2*d^2)
    (hs : (a+b)%3=(c+d)%3) (h1 : a+b=g*x) (h2 : c+d=g*y)
    (eq : x*u=y*v) (x1 : x%10=1) (y1 : y%10=1) :
    x%3=y%3 ∧ (2 ∣ a+b → x%8=y%8) := by
  constructor
  · by_cases three : 3 ∣ g
    · have ua := coeff3 cop (h1.symm ▸ dvd_mul_of_dvd_left three x) ha
      have vb := coeff3 cp (h2.symm ▸ dvd_mul_of_dvd_left three y) hb
      have z := congrArg (fun n : ℕ => n%3) eq
      change (x*u)%3=(y*v)%3 at z
      rw [Nat.mul_mod,Nat.mul_mod y v,ua,vb] at z
      omega
    · rw [h1,h2] at hs
      exact Nat.ModEq.cancel_left_of_coprime
        ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr three) hs
  · intro even
    have eg : 2 ∣ g := by
      rw [h1] at even
      exact (Nat.prime_two.dvd_mul.mp even).resolve_right (by omega)
    have e2 : 2 ∣ c+d := by rw [h2];exact dvd_mul_of_dvd_left eg _
    have ua := coeff8 cop even ha
    have vb := coeff8 cp e2 hb
    have sq (z : ℕ) (h : z%10=1) : z^2%8=1 := by
      have f : ∀ i : Fin 8, i.val%2=1 → i.val^2%8=1 := by decide
      rw [Nat.pow_mod]
      exact f ⟨z%8,by omega⟩ (by dsimp;omega)
    rw [h1,mul_pow,Nat.add_mod,Nat.mul_mod 5,Nat.mul_mod (g^2) (x^2),sq x x1] at ua
    rw [h2,mul_pow,Nat.add_mod,Nat.mul_mod 5,Nat.mul_mod (g^2) (y^2),sq y y1] at vb
    have uv : u ≡ v [MOD 8] := by change u%8=v%8;omega
    have odd : ¬ 2 ∣ u := by
      have ue := coeff8 cop even ha
      intro du
      have dh := dvd_add du (dvd_mul_of_dvd_right (dvd_pow even (by decide : 2 ≠ 0)) 5)
      omega
    have cu : Nat.Coprime 8 u := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).pow_left 3
    apply Nat.ModEq.cancel_left_of_coprime cu
    rw [mul_comm u x,eq,mul_comm u y]
    exact uv.symm.mul_left y
end FifthFactors

namespace FifthFactors

theorem square_congruence {a b c d u v g x y : ℕ}
    (ha : u+5*(a+b)^2*a*b=(a+b)^4+5*a^2*b^2)
    (hb : v+5*(c+d)^2*c*d=(c+d)^4+5*c^2*d^2)
    (h1 : a+b=g*x) (h2 : c+d=g*y) (eq : x*u=y*v)
    (x1 : x%10=1) (y1 : y%10=1) :
    x*(a*b)^2 ≡ y*(c*d)^2 [MOD g^2] := by
  have mod5 : x ≡ y [MOD 5] := by change x%5=y%5;omega
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp (mod5.pow 5)
  push_cast at hk
  rw [h1] at ha
  rw [h2] at hb
  rw [Nat.modEq_iff_dvd]
  push_cast
  zify at ha hb eq
  refine ⟨(y:ℤ)^3*c*d-(x:ℤ)^3*a*b-(g:ℤ)^2*k,?_⟩
  apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
  linear_combination (x:ℤ)*ha - (y:ℤ)*hb - eq - (g:ℤ)^4*hk

private theorem fourth_aux {a b g x : ℕ} (h : a+b=g*x) :
    (a*b)^2 ≡ a^4 [MOD g] := by
  rw [Nat.modEq_iff_dvd]
  push_cast
  zify at h
  refine ⟨(x:ℤ)*a^2*(a-b),?_⟩
  linear_combination (a:ℤ)^2*(a-b)*h

theorem fourth_congruence {a b c d g x y : ℕ}
    (h1 : a+b=g*x) (h2 : c+d=g*y)
    (m : x*(a*b)^2 ≡ y*(c*d)^2 [MOD g^2]) :
    x*a^4 ≡ y*c^4 [MOD g] := by
  have s := m.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
  exact (((fourth_aux h1).mul_left x).symm.trans s).trans ((fourth_aux h2).mul_left y)

theorem unitary {a b c d g x y : ℕ} (cop : a.Coprime b) (cp : c.Coprime d)
    (xy : x.Coprime y) (h1 : a+b=g*x) (h2 : c+d=g*y)
    (m : x*a^4 ≡ y*c^4 [MOD g]) : g.Coprime (x*y) := by
  apply Nat.coprime_of_dvd
  intro p pr pg dv
  have ma := m.dvd_iff pg
  have na := (avoid cop pr (h1.symm ▸ dvd_mul_of_dvd_left pg x)).1
  have nc := (avoid cp pr (h2.symm ▸ dvd_mul_of_dvd_left pg y)).1
  have cut : p ∣ x ↔ p ∣ y := by
    rw [pr.dvd_mul,pr.dvd_mul] at ma
    exact ⟨fun h => (ma.mp (Or.inl h)).resolve_right (mt pr.dvd_of_dvd_pow nc),
      fun h => (ma.mpr (Or.inl h)).resolve_right (mt pr.dvd_of_dvd_pow na)⟩
  have dx : p ∣ x := (pr.dvd_mul.mp dv).elim id cut.mpr
  have f := Nat.dvd_gcd dx (cut.mp dx)
  rw [xy.gcd_eq_one] at f
  exact pr.not_dvd_one f

end FifthFactors

namespace FifthFactors

private theorem reduced_bounds {x y : ℕ} (x1 : x%10=1) (y1 : y%10=1)
    (prime : ∀ q : ℕ, q.Prime → q ∣ x*y → q%10=1)
    (h : x < y) (upper : 4*y < 7*x) (m3 : x%3=y%3) :
    41 ≤ x ∧ x+30 ≤ y ∧ 30 ∣ y-x ∧ (x%8=y%8 → 191 ≤ x ∧ x+120 ≤ y ∧ 120 ∣ y-x) := by
  have sep : 30 ∣ y-x := by omega
  have least : x+30 ≤ y := by omega
  refine ⟨by omega,least,sep,?_⟩
  intro m8
  have big : 120 ∣ y-x := by omega
  have h3 : ¬ 3 ∣ x := fun dx => (by decide : ¬ (3:ℕ)%10=1)
    (prime 3 (by decide) (dvd_mul_of_dvd_left dx _))
  have h7 : ¬ 7 ∣ x := fun dx => (by decide : ¬ (7:ℕ)%10=1)
    (prime 7 (by decide) (dvd_mul_of_dvd_left dx _))
  have j7 : ¬ 7 ∣ y := fun dy => (by decide : ¬ (7:ℕ)%10=1)
    (prime 7 (by decide) (dvd_mul_of_dvd_right dy _))
  refine ⟨?_,by omega,big⟩
  by_contra! small
  have one : x=161 ∨ x=171 ∨ x=181 := by omega
  rcases one with e|e|e
  · omega
  · omega
  · have : y=301 := by omega
    omega

theorem primitive_separation (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b)
    (cop : a.Coprime b) (cp : c.Coprime d)
    (lt : a+b < c+d) (e : a^5+b^5=c^5+d^5) :
    ∃ g x y : ℕ, 0 < g ∧ x.Coprime y ∧ a+b=g*x ∧ c+d=g*y ∧
      g.Coprime (x*y) ∧ x*(a*b)^2 ≡ y*(c*d)^2 [MOD g^2] ∧
      x*a^4 ≡ y*c^4 [MOD g] ∧
      (∀ q : ℕ, q.Prime → q ∣ x*y → q%10=1) ∧ x%10=1 ∧ y%10=1 ∧
      4*y < 7*x ∧ 41 ≤ x ∧ x+30 ≤ y ∧ 30 ∣ y-x ∧
        (2 ∣ a+b → 191 ≤ x ∧ x+120 ≤ y ∧ 120 ∣ y-x) := by
  obtain ⟨u,hu,au⟩ := fifth_split a b
  obtain ⟨v,hv,av⟩ := fifth_split c d
  obtain ⟨w,uw,wu⟩ := strip_five cop hu au
  obtain ⟨z,vz,zv⟩ := strip_five cp hv av
  obtain ⟨five,three⟩ := equality_mod e
  have product : (a+b)*u=(c+d)*v := hu.symm.trans (e.trans hv)
  have pr : (a+b)*w=(c+d)*z := by
    rw [uw,vz,if_congr five rfl rfl,mul_left_comm (a+b),mul_left_comm (c+d)] at product
    exact Nat.eq_of_mul_eq_mul_left (by split <;> decide : 0 < if 5 ∣ c+d then 5 else 1) product
  obtain ⟨g,x,y,gp,_,_,xy,xg,yg,support,x1,y1⟩ :=
    normalize (by omega : 0 < a+b) (by omega : 0 < c+d) pr wu zv
  have less : x < y := by rw [xg,yg] at lt;exact Nat.lt_of_mul_lt_mul_left lt
  have cap := comparison ha hb e
  have high : 4*y < 7*x := by
    rw [xg,yg,mul_left_comm 4,mul_left_comm 7] at cap
    exact Nat.lt_of_mul_lt_mul_left cap
  rw [xg,yg,mul_assoc,mul_assoc g y] at product
  obtain ⟨m3,m8⟩ := equal_mod cop cp au av three xg yg
    (Nat.eq_of_mul_eq_mul_left gp product) x1 y1
  obtain ⟨low,l2,m30,even⟩ := reduced_bounds x1 y1 support less high m3
  have sc := square_congruence au av xg yg (Nat.eq_of_mul_eq_mul_left gp product) x1 y1
  have fc := fourth_congruence xg yg sc
  have unit := unitary cop cp xy xg yg fc
  exact ⟨g,x,y,gp,xy,xg,yg,unit,sc,fc,support,x1,y1,high,low,l2,m30,fun d2 => even (m8 d2)⟩

end FifthFactors

open FifthFactors

private theorem scaled (prim : H1) (other : H2)
    (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (cp : (Nat.gcd a b).Coprime (Nat.gcd c d)) (lt : a+b<c+d)
    (e : a^5+b^5=c^5+d^5) : False := by
  by_cases same : Nat.gcd a b = Nat.gcd c d
  · have h : a.Coprime b := by rw [← same] at cp;simpa [Nat.Coprime] using cp
    have h' : c.Coprime d := by rw [same] at cp;simpa [Nat.Coprime] using cp
    obtain ⟨g,x,y,hg,xy,s,t,unit,sc,fc,support,x1,y1,hi,lo,gap,m30,m120⟩ :=
      primitive_separation a b c d ha hb h h' lt e
    exact prim a b c d g x y ha hb hc hd h h' hg xy s t unit sc fc support x1 y1 hi lo gap m30 m120 e
  obtain ⟨u,hu,pu⟩ := weighted a b ha
  obtain ⟨v,hv,pv⟩ := weighted c d hc
  have up := Nat.gcd_pos_of_pos_left b ha
  have vp := Nat.gcd_pos_of_pos_left d hc
  obtain ⟨g,x,y,gp,xp,yp,xy,s,t,support,x1,y1⟩ :=
    normalize (by split <;> positivity) (by split <;> positivity) (hu.symm.trans (e.trans hv)) pu pv
  exact other a b c d ha hb hc hd lt (comparison ha hb e) cp same
    g x y gp xp yp xy s t support x1 y1 e

private theorem ordered (prim : H1) (other : H2)
    (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (lt : a+b<c+d) (e : a^5+b^5=c^5+d^5) : False := by
  let f := Nat.gcd (Nat.gcd a b) (Nat.gcd c d)
  have pos : 0 < f := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)
  have left : f ∣ Nat.gcd a b := Nat.gcd_dvd_left _ _
  have right : f ∣ Nat.gcd c d := Nat.gcd_dvd_right _ _
  obtain ⟨A,hA⟩ := left.trans (Nat.gcd_dvd_left _ _)
  obtain ⟨B,hB⟩ := left.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨C,hC⟩ := right.trans (Nat.gcd_dvd_left _ _)
  obtain ⟨D,hD⟩ := right.trans (Nat.gcd_dvd_right _ _)
  have cut : Nat.Coprime (Nat.gcd A B) (Nat.gcd C D) := by
    have old : Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = f := rfl
    rw [hA,hB,hC,hD,Nat.gcd_mul_left,Nat.gcd_mul_left,Nat.gcd_mul_left] at old
    exact Nat.eq_of_mul_eq_mul_left pos (old.trans (mul_one f).symm)
  rw [hA,hB,hC,hD,← mul_add,← mul_add] at lt
  rw [hA,hB,hC,hD,mul_pow,mul_pow,mul_pow,mul_pow,← mul_add,← mul_add] at e
  exact scaled prim other A B C D (Nat.pos_of_mul_pos_left (hA ▸ ha))
    (Nat.pos_of_mul_pos_left (hB ▸ hb)) (Nat.pos_of_mul_pos_left (hC ▸ hc))
    (Nat.pos_of_mul_pos_left (hD ▸ hd)) cut (Nat.lt_of_mul_lt_mul_left lt)
    (Nat.eq_of_mul_eq_mul_left (pow_pos pos _) e)

theorem main : H1 → H2 → OMA.R_mo_460928_R2.H2 := by
  intro prim other a b c d ha hb hc hd ne eq
  rcases lt_or_gt_of_ne ne with h|h
  · exact ordered prim other a b c d ha hb hc hd h eq
  · exact ordered prim other c d a b hc hd ha hb h eq.symm
end OMA.R_mo_460928_R2_H2_R1
