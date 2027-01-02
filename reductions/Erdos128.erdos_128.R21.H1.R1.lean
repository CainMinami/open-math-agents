import OMAReductions.R_Erdos128_erdos_128_R21
import Mathlib
/-
Sparse halves from one balanced equitable cut via complementary Gram trials.
In every triangle-free graph with a balanced 3-colouring, assume only that the cut A | (B union C) is biregular. Both individual A-to-colour valencies may vary from vertex to vertex, and B-C is completely unrestricted. A fractional half around a neighbourhood and its complementary half have tightly related expected costs; disjoint neighbourhoods at the endpoints of every B-C edge force a rectangular Gram covariance lower bound. Four small exact rational boxes suffice for the residual scalar estimate. Rounding yields an actual floor(n/2)-vertex set of cost at most 39 n^2/2000, permitting n^2/2000 arbitrary added edges and unlimited missing template edges. This is a whole finite-graph case, not an unrestricted solution. Residual H1 concerns the unequal-class one-equitable-cut regime; H2 is away from all such templates.
Credit: @damred for the complementary trials, aggregate-cut argument, exact certificate and formalization; compare the two separately biregular channels in the merged R21 (and #346689); @bigdegenenergy and @damred for the pre-existing finite rounding and induced-edit transfer. No priority claim.
-/
-- Credit: @damred, @bigdegenenergy
namespace OMA.R_Erdos128_erdos_128_R21_H1_R1
section
namespace ShoreAvJan2
open Finset
private def av {I:Type}[Fintype I](x:I→ℚ):ℚ:=(∑i,x i)/(Fintype.card I:ℚ)
variable {I J:Type}[Fintype I][Fintype J]
lemma congr {f g:I→ℚ}(e:∀i,f i=g i):av f=av g:=by rw[funext e]
lemma add (f g:I→ℚ):av (fun i=> f i+g i)=av f+av g:=by simp[av,sum_add_distrib,add_div]
lemma sub (f g:I→ℚ):av (fun i=> f i-g i)=av f-av g:=by simp[av,sum_sub_distrib,sub_div]
lemma smul (c:ℚ) (f:I→ℚ):av (fun i=> c*f i)=c*av f:=by simp only[av,←mul_sum];ring
lemma mulR(f:I→ℚ) (c:ℚ):av (fun i=> f i*c)=av f*c:=by simp only[av,←sum_mul];ring
lemma const [Nonempty I](c:ℚ):av (fun _:I=> c)=c:=by
 have p:(Fintype.card I:ℚ)≠0:=by exact_mod_cast Fintype.card_ne_zero
 unfold av;simp only[sum_const,card_univ,nsmul_eq_mul];field_simp
lemma mono {f g:I→ℚ}(e:∀i,f i≤ g i):av f≤ av g:=div_le_div_of_nonneg_right (sum_le_sum fun i _=> e i) (by positivity)
lemma nonneg {f:I→ℚ}(e:∀i,0≤ f i):0≤ av f:=div_nonneg (sum_nonneg fun i _=> e i) (by positivity)
lemma bnd [Nonempty I]{f:I→ℚ}{c:ℚ}(h:∀i,f i≤ c):av f≤ c:=(mono h).trans_eq (const c)
lemma lower [Nonempty I]{f:I→ℚ}{c:ℚ}(h:∀i,c≤ f i):c≤ av f:=(const c).symm.le.trans (mono h)
lemma swap (f:I→ J→ℚ):av (fun i=> av (f i))=av (fun j=> av (fun i=> f i j)):=by
 simp only[av,←sum_div];rw[sum_comm];ring
lemma prod (f:I→ℚ) (g:J→ℚ):av (fun i=> av (fun j=> f i*g j))=av f*av g:=by simp only[smul,mulR]
lemma choose [Nonempty I](f:I→ℚ):∃i,f i≤ av f:=by
 by_contra! h
 have lo:(∑i:I,av f)<∑i,f i:=sum_lt_sum_of_nonempty (univ_nonempty) fun i _=> h i
 have pp:(Fintype.card I:ℚ)≠0:=by exact_mod_cast Fintype.card_ne_zero
 simp only[sum_const,card_univ,nsmul_eq_mul]at lo
 dsimp only[av]at lo
 have e:(Fintype.card I:ℚ)*((∑i,f i)/(Fintype.card I:ℚ))=∑i,f i:=by field_simp
 linarith
lemma sqJensen [Nonempty I](x:I→ℚ):(av x)^2≤ av (fun i=>(x i)^2):=by
 have h:=nonneg (fun i=> sq_nonneg (x i-av x))
 have q:av (fun i=>(x i-av x)^2)=av (fun i=>(x i)^2)-(av x)^2:=by
  calc _=av (fun i=>((x i)^2-(2*av x)*x i)+(av x)^2):=congr fun _=> by ring
       _=_:=by rw[add,sub,smul,const];ring
 linarith
lemma pair (f:I→ J→ℚ):av (fun z:I×J=> f z.1 z.2)=av (fun i=> av (f i)):=by
 simp only[av,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,←sum_div];ring
lemma cauchy [Nonempty I](f g:I→ℚ):(av (fun i=> f i*g i))^2≤ av (fun i=>(f i)^2)*av (fun i=>(g i)^2):=by
 have h:=sum_mul_sq_le_sq_mul_sq (univ:Finset I) f g
 have pos:0<(Fintype.card I:ℚ):=by exact_mod_cast Fintype.card_pos
 simp only[av,div_pow];rw[div_mul_div_comm,←sq]
 exact div_le_div_of_nonneg_right h (sq_nonneg _)
end ShoreAvJan2
end

section
namespace ShoreGramJan2
open ShoreAvJan2
variable {I J K:Type}[Fintype I][Fintype J][Fintype K]
private def both (f:I→ J→ℚ):ℚ:=av (fun i=> av (f i))
lemma congr₂ {f g:I→ J→ℚ}(e:∀i j,f i j=g i j):both f=both g:=ShoreAvJan2.congr fun i=> ShoreAvJan2.congr (e i)
lemma plus(f g:I→ J→ℚ):both (fun i j=> f i j+g i j)=both f+both g:=by unfold both;simp only[add]
lemma minus(f g:I→ J→ℚ):both (fun i j=> f i j-g i j)=both f-both g:=by unfold both;simp only[sub]
lemma scale(c:ℚ) (f:I→ J→ℚ):both (fun i j=> c*f i j)=c*both f:=by unfold both;simp only[smul]
lemma constant [Nonempty I][Nonempty J](c:ℚ):both (fun _:I=> fun _:J=> c)=c:=by unfold both;simp only[const]
lemma nonneg₂ {f:I→ J→ℚ}(h:∀i j,0≤ f i j):0≤ both f:=nonneg fun i=> nonneg (h i)
lemma cauchy₂ [Nonempty I][Nonempty J](f g:I→ J→ℚ):(both (fun i j=> f i j*g i j))^2≤ both (fun i j=>(f i j)^2)*both (fun i j=>(g i j)^2):=by
 unfold both;rw[←pair (fun i j=> f i j*g i j),←pair (fun i j=>(f i j)^2),←pair (fun i j=>(g i j)^2)]
 exact cauchy (fun z:I×J=> f z.1 z.2) (fun z:I×J=> g z.1 z.2)
private def common (X:I→ J→ℚ) (i k:I):ℚ:=av (fun j=> X i j*X k j)
private def cross (X:I→ J→ℚ) (Y:I→ K→ℚ) (j:J) (k:K):ℚ:=av (fun i=> X i j*Y i k)
lemma swap4(F:I→ I→ J→ K→ℚ):
 (av (fun i=> av (fun h=> av (fun j=> av (F i h j)))))=av (fun j=> av (fun k=> av (fun i=> av (fun h=> F i h j k)))):=by
 calc _=av (fun i=> av (fun j=> av (fun h=> av (F i h j)))):=by
          apply ShoreAvJan2.congr;intro i;exact swap (fun h j=> av (F i h j))
      _=av (fun j=> av (fun i=> av (fun h=> av (F i h j)))):=swap _
      _=av (fun j=> av (fun i=> av (fun k=> av (fun h=> F i h j k)))):=by
          apply ShoreAvJan2.congr;intro j;apply ShoreAvJan2.congr;intro i;exact swap (fun h k=> F i h j k)
      _=_:=by apply ShoreAvJan2.congr;intro j;exact swap (fun i k=> av (fun h=> F i h j k))
lemma rectangle(X:I→ J→ℚ) (Y:I→ K→ℚ):
 both (fun i h=> common X i h*common Y i h)=both (fun j k=>(cross X Y j k)^2):=by
 let T:=fun i h j k=> (X i j*X h j)*(Y i k*Y h k)
 calc _=av (fun i=> av (fun h=> av (fun j=> av (T i h j)))):=by
         apply ShoreAvJan2.congr;intro i;apply ShoreAvJan2.congr;intro h;exact (prod _ _).symm
      _=av (fun j=> av (fun k=> av (fun i=> av (fun h=> T i h j k)))):=swap4 T
      _=_:=by
       apply ShoreAvJan2.congr;intro j;apply ShoreAvJan2.congr;intro k
       calc _=av (fun i=> av (fun h=>(X i j*Y i k)*(X h j*Y h k))):=ShoreAvJan2.congr fun i=> ShoreAvJan2.congr fun h=> by dsimp only[T];ring
            _=_:=by rw[prod];change cross X Y j k * cross X Y j k=(cross X Y j k)^2;ring
theorem gram(X:I→ J→ℚ) (Y:I→ K→ℚ):
 4*both (fun j k=>(cross X Y j k)^2)≤ both (fun i h=>(common X i h+common Y i h)^2):=by
 rw[←rectangle]
 have nn:= nonneg₂ (fun i h=> sq_nonneg (common X i h-common Y i h))
 have eq:both (fun i h=>(common X i h+common Y i h)^2)
  =4*both (fun i h=> common X i h*common Y i h)+both (fun i h=>(common X i h-common Y i h)^2):=by
   rw[←scale,←plus];apply congr₂;intros;ring
 linarith
end ShoreGramJan2
end

section
namespace ShoreScalarJan2
private def s:ℚ:=351/1000
private def P (p r:ℚ):ℚ:=(1-r)*(s/2-(3/2-2*p)*2*p^2+(1-2*p)*(p-r)+(4*p-1)*(p-s)^2)+(4*p-1)*s^2*r
private lemma cert0 (x y:ℚ) (x0:0≤ x) (x1:x≤1) (y0:0≤ y) (y1:y≤1):
 0≤ P (s+(1/2-s)*(x+0)/4) (s+((1/2-s)*(x+0)/4)*y):=by
 have ux:0≤1-x:=by linarith
 have uy:0≤1-y:=by linarith
 have E:P (s+(1/2-s)*(x+0)/4) (s+((1/2-s)*(x+0)/4)*y)
     =(1878903/500000000:ℚ)*(1-x)^4*(1-y)^2
        +(1878903/250000000:ℚ)*(1-x)^4*y*(1-y)
        +(1878903/500000000:ℚ)*(1-x)^4*y^2
        +(6753320401/500000000000:ℚ)*x*(1-x)^3*(1-y)^2
        +(5612539151/250000000000:ℚ)*x*(1-x)^3*y*(1-y)
        +(4471757901/500000000000:ℚ)*x*(1-x)^3*y^2
        +(1762728363/100000000000:ℚ)*x^2*(1-x)^2*(1-y)^2
        +(49014737369/2000000000000:ℚ)*x^2*(1-x)^2*y*(1-y)
        +(14587157359/2000000000000:ℚ)*x^2*(1-x)^2*y^2
        +(80273809733/8000000000000:ℚ)*x^3*(1-x)*(1-y)^2
        +(9826622381/800000000000:ℚ)*x^3*(1-x)*y*(1-y)
        +(23781324827/8000000000000:ℚ)*x^3*(1-x)*y^2
        +(17246219109/8000000000000:ℚ)*x^4*(1-y)^2
        +(86241640263/32000000000000:ℚ)*x^4*y*(1-y)
        +(27180610827/32000000000000:ℚ)*x^4*y^2:=by unfold P s;ring
 rw[E];positivity
private lemma cert1 (x y:ℚ) (x0:0≤ x) (x1:x≤1) (y0:0≤ y) (y1:y≤1):
 0≤ P (s+(1/2-s)*(x+1)/4) (s+((1/2-s)*(x+1)/4)*y):=by
 have ux:0≤1-x:=by linarith
 have uy:0≤1-y:=by linarith
 have E:P (s+(1/2-s)*(x+1)/4) (s+((1/2-s)*(x+1)/4)*y)
     =(17246219109/8000000000000:ℚ)*(1-x)^4*(1-y)^2
        +(86241640263/32000000000000:ℚ)*(1-x)^4*y*(1-y)
        +(27180610827/32000000000000:ℚ)*(1-x)^4*y^2
        +(57695943139/8000000000000:ℚ)*x*(1-x)^3*(1-y)^2
        +(18554264179/2000000000000:ℚ)*x*(1-x)^3*y*(1-y)
        +(30579896827/8000000000000:ℚ)*x*(1-x)^3*y^2
        +(36642334629/4000000000000:ℚ)*x^2*(1-x)^2*(1-y)^2
        +(61955724097/4000000000000:ℚ)*x^2*(1-x)^2*y*(1-y)
        +(19686086359/2000000000000:ℚ)*x^2*(1-x)^2*y^2
        +(11153311109/2000000000000:ℚ)*x^3*(1-x)*(1-y)^2
        +(7210811341/500000000000:ℚ)*x^3*(1-x)*y*(1-y)
        +(4695769001/400000000000:ℚ)*x^3*(1-x)*y^2
        +(1472287401/1000000000000:ℚ)*x^4*(1-y)^2
        +(10998739703/2000000000000:ℚ)*x^4*y*(1-y)
        +(9708139401/2000000000000:ℚ)*x^4*y^2:=by unfold P s;ring
 rw[E];positivity
private lemma cert2 (x y:ℚ) (x0:0≤ x) (x1:x≤1) (y0:0≤ y) (y1:y≤1):
 0≤ P (s+(1/2-s)*(x+2)/4) (s+((1/2-s)*(x+2)/4)*y):=by
 have ux:0≤1-x:=by linarith
 have uy:0≤1-y:=by linarith
 have E:P (s+(1/2-s)*(x+2)/4) (s+((1/2-s)*(x+2)/4)*y)
     =(1472287401/1000000000000:ℚ)*(1-x)^4*(1-y)^2
        +(10998739703/2000000000000:ℚ)*(1-x)^4*y*(1-y)
        +(9708139401/2000000000000:ℚ)*(1-x)^4*y^2
        +(12403287307/2000000000000:ℚ)*x*(1-x)^3*(1-y)^2
        +(2957333613/100000000000:ℚ)*x*(1-x)^3*y*(1-y)
        +(54186270203/2000000000000:ℚ)*x*(1-x)^3*y^2
        +(44142191817/4000000000000:ℚ)*x^2*(1-x)^2*(1-y)^2
        +(243776285473/4000000000000:ℚ)*x^2*(1-x)^2*y*(1-y)
        +(111808361953/2000000000000:ℚ)*x^2*(1-x)^2*y^2
        +(76989375317/8000000000000:ℚ)*x^3*(1-x)*(1-y)^2
        +(111197910143/2000000000000:ℚ)*x^3*(1-x)*y*(1-y)
        +(80010953601/1600000000000:ℚ)*x^3*(1-x)*y^2
        +(26539841703/8000000000000:ℚ)*x^4*(1-y)^2
        +(119766063003/6400000000000:ℚ)*x^4*y*(1-y)
        +(522442489203/32000000000000:ℚ)*x^4*y^2:=by unfold P s;ring
 rw[E];positivity
private lemma cert3 (x y:ℚ) (x0:0≤ x) (x1:x≤1) (y0:0≤ y) (y1:y≤1):
 0≤ P (s+(1/2-s)*(x+3)/4) (s+((1/2-s)*(x+3)/4)*y):=by
 have ux:0≤1-x:=by linarith
 have uy:0≤1-y:=by linarith
 have E:P (s+(1/2-s)*(x+3)/4) (s+((1/2-s)*(x+3)/4)*y)
     =(26539841703/8000000000000:ℚ)*(1-x)^4*(1-y)^2
        +(119766063003/6400000000000:ℚ)*(1-x)^4*y*(1-y)
        +(522442489203/32000000000000:ℚ)*(1-x)^4*y^2
        +(135329358307/8000000000000:ℚ)*x*(1-x)^3*(1-y)^2
        +(376434494729/4000000000000:ℚ)*x*(1-x)^3*y*(1-y)
        +(644830210401/8000000000000:ℚ)*x*(1-x)^3*y^2
        +(65826083151/2000000000000:ℚ)*x^2*(1-x)^2*(1-y)^2
        +(352946154401/2000000000000:ℚ)*x^2*(1-x)^2*y*(1-y)
        +(47262391/320000000:ℚ)*x^2*(1-x)^2*y^2
        +(7153963/250000000:ℚ)*x^3*(1-x)*(1-y)^2
        +(291691607/2000000000:ℚ)*x^3*(1-x)*y*(1-y)
        +(59441963/500000000:ℚ)*x^3*(1-x)*y^2
        +(18603/2000000:ℚ)*x^4*(1-y)^2
        +(17901/400000:ℚ)*x^4*y*(1-y)
        +(35451/1000000:ℚ)*x^4*y^2:=by unfold P s;ring
 rw[E];positivity
theorem rectangle (p r:ℚ) (lp:s≤ p) (up:p≤1/2) (lr:s≤ r) (ur:r≤ p):0≤ P p r:=by
 let t:ℚ:=(p-s)/(1/2-s)
 have d0:0<(1/2-s:ℚ):=by norm_num[s]
 have tx:0≤ t:=div_nonneg (sub_nonneg.mpr lp) d0.le
 have ty:t≤1:=by dsimp only[t];apply (div_le_iff₀ d0).2;linarith
 let y:ℚ:=if h:p=s then 0 else (r-s)/(p-s)
 have prodt:(1/2-s)*t=p-s:=by rw[mul_comm];exact div_mul_cancel₀ _ d0.ne'
 have nu:s+(1/2-s)*t=p:=by rw[prodt];ring
 have yz:0≤ y∧y≤1∧s+(1/2-s)*t*y=r:=by
  by_cases hh:p=s
  · have eq:r=s:=by linarith
    simp[y,hh,eq]
  · have dp:0< p-s:=by have hp:s< p:=lt_of_le_of_ne lp (Ne.symm hh);linarith
    have ep:(1/2-s)*t=p-s:=by linarith
    dsimp only[y];rw[dif_neg hh];refine ⟨div_nonneg (sub_nonneg.mpr lr) dp.le,(div_le_iff₀ dp).2 (by linarith),?_⟩
    rw[ep];field_simp;ring
 have lift(k:ℕ) (x:ℚ) (eq:x+k=4*t):
  P (s+(1/2-s)*(x+k)/4) (s+((1/2-s)*(x+k)/4)*y)=P p r:=by
    rw[eq];have q:(1/2-s)*(4*t)/4=(1/2-s)*t:=by ring
    rw[q,nu,yz.2.2]
 by_cases u0:4*t≤1
 · have h:=cert0 (4*t-0) y (by linarith) (by linarith) yz.1 yz.2.1
   have eq:=lift 0 (4*t-0) (by norm_num)
   norm_num only[Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at eq
   exact eq ▸ h
 by_cases u1:4*t≤2
 · have h:=cert1 (4*t-1) y (by linarith) (by linarith) yz.1 yz.2.1
   have eq:=lift 1 (4*t-1) (by norm_num)
   norm_num only[Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at eq
   exact eq ▸ h
 by_cases u2:4*t≤3
 · have h:=cert2 (4*t-2) y (by linarith) (by linarith) yz.1 yz.2.1
   have eq:=lift 2 (4*t-2) (by norm_num)
   norm_num only[Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at eq
   exact eq ▸ h
 have h:=cert3 (4*t-3) y (by linarith) (by linarith) yz.1 yz.2.1
 have eq:=lift 3 (4*t-3) (by norm_num)
 norm_num only[Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at eq
 exact eq ▸ h
end ShoreScalarJan2
end

section
namespace ShoreBudgetJan2
open ShoreScalarJan2
private def lam(p:ℚ):ℚ:=(4*p-1)/(4*p^2)
lemma cost {p r v z:ℚ}(lp:s≤ p) (up:p≤1/2) (lr:s≤ r) (ur:r≤1)
 (vc:v≤ p*(p-s)) (cov:4*((1-r)*v^2+r*(p^2-v)^2)≤(1-r)*z):
 (3/2-2*p)*(2*p^2)-lam p*z-(1-2*p)*(p-min p r)≤ s/2:=by
 let w:=p*(p-s);let u:=min p r
 have sp:0< s:=by norm_num[s]
 have pp:0< p:=sp.trans_le lp
 have rp:0< r:=sp.trans_le lr
 have h0:0≤1-r:=by linarith
 have zz:p*(1-r)≤ s:=by
  have t:=mul_nonneg (sub_nonneg.mpr up) h0
  unfold s at lr ⊢;nlinarith
 have wd:w≤ r*p^2:=by
  dsimp only[w];nlinarith only[mul_nonneg pp.le (sub_nonneg.mpr zz)]
 have cv:v≤ w:=vc
 have dec:=mul_nonneg (sub_nonneg.mpr cv) (show 0≤2*r*p^2-v-w by linarith)
 have strong:4*p^2*((1-r)*(p-s)^2+r*s^2)≤(1-r)*z:=by
  dsimp only[w]at dec;nlinarith only[cov,dec]
 let U:=z-4*p^2*(p-s)^2
 have edge:4*p^2*r*s^2≤(1-r)*U:=by dsimp only[U];nlinarith only[strong]
 have pos:0<4*p^2*r*s^2:=by positivity
 have posU:0< U:=by
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h0 h)) (pos.trans_le edge)
 have a:u≤ r:=min_le_right _ _;have b:u≤ p:=min_le_left _ _
 have l:s≤ u:=le_min lp lr
 have mon:4*p^2*u*s^2≤(1-u)*U:=calc
  _≤4*p^2*r*s^2:=by gcongr
  _≤(1-r)*U:=edge
  _≤_:=by gcongr
 have num:4*p^2*((1-u)*(p-s)^2+u*s^2)≤(1-u)*z:=by
  dsimp only[U]at mon;nlinarith only[mon]
 have ln:0≤ lam p:=by apply div_nonneg _ (by positivity);unfold s at lp;linarith
 have lq:lam p*(4*p^2)=4*p-1:=div_mul_cancel₀ _ (by positivity)
 have lm:(4*p-1)*((1-u)*(p-s)^2+u*s^2)≤ lam p*((1-u)*z):=by
  rw[←lq,mul_assoc];exact mul_le_mul_of_nonneg_left num ln
 have sq:=rectangle p u lp up l b
 dsimp only[P]at sq
 change (3/2-2*p)*(2*p^2)-lam p*z-(1-2*p)*(p-u)≤ s/2
 apply le_of_mul_le_mul_left (a:=1-u) _ (by linarith)
 nlinarith only[sq,lm]
end ShoreBudgetJan2
end

section
namespace ShoreSceneJan2
open ShoreAvJan2 ShoreGramJan2
private structure Scene (I:Type)[Fintype I] where
 X:I→ I→ℚ
 Y:I→ I→ℚ
 Z:I→ I→ℚ
 p:ℚ
 xbit:∀i j,X i j=0∨X i j=1
 ybit:∀i j,Y i j=0∨Y i j=1
 zbit:∀j k,Z j k=0∨Z j k=1
 row:∀i,av (X i)+av (Y i)=2*p
 colx:∀j,av (fun i=> X i j)=p
 coly:∀k,av (fun i=> Y i k)=p
 tri:∀i j k,X i j*Y i k*Z j k=0
variable {I:Type}[Fintype I][Nonempty I]
private def r (G:Scene I):ℚ:=both G.Z
private def t (G:Scene I) (i:I):ℚ:=av (G.X i)-G.p
private def v (G:Scene I):ℚ:=av (fun i=>(t G i)^2)
private def meet (G:Scene I) (i h:I):ℚ:=common G.X i h+common G.Y i h
private def V (G:Scene I):ℚ:=both (fun i h=>(meet G i h-2*G.p^2)^2)
private def ctr (X:I→ I→ℚ) (p:ℚ):I→ I→ℚ:=fun i j=> X i j-p
private def cov (G:Scene I):I→ I→ℚ:=cross (ctr G.X G.p) (ctr G.Y G.p)
lemma box {x:ℚ}(e:x=0∨x=1):0≤ x∧x≤1:=by rcases e with rfl|rfl <;> norm_num
lemma pbox (G:Scene I):0≤ G.p∧G.p≤1:=by
 let j:I:=Classical.choice ‹Nonempty I›
 rw[←G.colx j];exact ⟨nonneg (fun i=>(box (G.xbit i j)).1),bnd (fun i=>(box (G.xbit i j)).2)⟩
lemma rbox (G:Scene I):0≤ r G∧r G≤1:=by
 exact ⟨nonneg₂ (fun i j=>(box (G.zbit i j)).1),bnd (fun i=> bnd (fun j=>(box (G.zbit i j)).2))⟩
lemma pHalf (G:Scene I) (rp:0< r G):G.p≤1/2:=by
 have ex:∃j k,G.Z j k=1:=by
  by_contra! h
  have z(j k:I):G.Z j k=0:= (G.zbit _ _).resolve_right (h _ _)
  have e:r G=0:=(congr₂ (fun j k=> z j k)).trans (constant 0)
  linarith
 obtain ⟨j,k,e⟩:=ex
 have b(i:I):G.X i j+G.Y i k≤1:=by
  have tt:=G.tri i j k
  rcases G.xbit i j with x|x <;> rcases G.ybit i k with y|y <;> rw[x,y,e] at tt <;> rw[x,y] <;> norm_num at *
 have a:= bnd b;rw[add,G.colx,G.coly]at a;linarith
lemma mx (G:Scene I):both G.X=G.p:=by unfold both;rw[swap];simp only[G.colx,const]
lemma my (G:Scene I):both G.Y=G.p:=by unfold both;rw[swap];simp only[G.coly,const]
lemma tz (G:Scene I):av (t G)=0:=by
 change av (fun i=> av (G.X i)-G.p)=0
 rw[sub,const,show (av fun i=> av (G.X i))=G.p from mx G];ring
lemma xr (G:Scene I) (i:I):av (G.X i)=G.p+t G i:=by unfold t;ring
lemma yr (G:Scene I) (i:I):av (G.Y i)=G.p-t G i:=by have h:=G.row i;unfold t;linarith
lemma tb (G:Scene I) (i:I):-G.p≤ t G i∧t G i≤ G.p:=by
 have x:=nonneg (fun j=>(box (G.xbit i j)).1);have y:=nonneg (fun j=>(box (G.ybit i j)).1)
 rw[xr]at x;rw[yr]at y;constructor <;> linarith
lemma meetMean (G:Scene I) (i:I):av (meet G i)=2*G.p^2:=by
 have q(X:I→ I→ℚ) (c:∀j,av (fun h=> X h j)=G.p):av (common X i)=av (X i)*G.p:=by
  change (av fun h=> av (fun j=> X i j*X h j))=_
  rw[swap];simp only[smul,c,mulR]
 change av (fun h=> common G.X i h+common G.Y i h)=_
 rw[add,q _ G.colx,q _ G.coly];nlinarith only[congrArg (fun x:ℚ=> x*G.p) (G.row i)]
lemma meetBox (G:Scene I) (i h:I):0≤ meet G i h∧meet G i h≤2*G.p:=by
 have q(X:I→ I→ℚ) (b:∀i j,X i j=0∨X i j=1):
  0≤ common X i h∧common X i h≤ av (X i):=
  ⟨nonneg (fun j=> mul_nonneg (box (b i j)).1 (box (b h j)).1),
   mono (fun j=> mul_le_of_le_one_right (box (b i j)).1 (box (b h j)).2)⟩
 rcases q G.X G.xbit with ⟨a,b⟩;rcases q G.Y G.ybit with ⟨c,d⟩
 change 0≤_+_∧_+_≤_
 constructor;exact add_nonneg a c;exact (add_le_add b d).trans_eq (G.row i)
lemma shift(f g:I→ℚ) (p:ℚ):av (fun j=>(f j-p)*(g j-p))=av (fun j=> f j*g j)-p*av f-p*av g+p^2:=by
 calc _=av (fun j=>((f j*g j-p*f j)-p*g j)+p^2):=ShoreAvJan2.congr fun _=> by ring
      _=_:=by rw[add,sub,sub,smul,smul,const]
lemma gramBound (G:Scene I):4*both (fun j k=>(cov G j k)^2)≤ V G:=by
 have g:=gram (ctr G.X G.p) (ctr G.Y G.p)
 have eq(i h:I):common (ctr G.X G.p) i h+common (ctr G.Y G.p) i h=meet G i h-2*G.p^2:=by
  unfold common ctr meet;rw[shift,shift]
  change _=(av _+av _)-_
  have hi:=congrArg (fun x:ℚ=> G.p*x) (G.row i);have hh:=congrArg (fun x:ℚ=> G.p*x) (G.row h)
  nlinarith only[hi,hh]
 apply g.trans;exact (congr₂ fun i h=> congrArg (fun x:ℚ=> x^2) (eq i h)).le
lemma edgeCov (G:Scene I) (j k:I) (z:G.Z j k=1):cov G j k= -G.p^2:=by
 change av (fun i=>(G.X i j-G.p)*(G.Y i k-G.p))=_
 rw[shift,G.colx,G.coly];have zero(i:I):G.X i j*G.Y i k=0:=by simpa only[z,mul_one]using G.tri i j k
 rw[ShoreAvJan2.congr zero,const];ring
lemma covMean (G:Scene I):both (cov G)= -v G:=by
 change av (fun j=> av (fun k=> av (fun i=>(G.X i j-G.p)*(G.Y i k-G.p))))=_
 calc _=av (fun j=> av (fun i=> av (fun k=>(G.X i j-G.p)*(G.Y i k-G.p)))):=ShoreAvJan2.congr fun j=> swap _
      _=av (fun i=> av (fun j=> av (fun k=>(G.X i j-G.p)*(G.Y i k-G.p)))):=swap _
      _=av (fun i=>(av (G.X i)-G.p)*(av (G.Y i)-G.p)):=by
        apply ShoreAvJan2.congr;intro i;rw[prod,sub,sub,const]
      _=av (fun i=> (-1)*(t G i)^2):=ShoreAvJan2.congr fun i=> by rw[xr,yr];ring
      _=_:=by rw[smul];unfold v;ring
end ShoreSceneJan2
end

section
namespace ShoreCovJan2
open ShoreAvJan2 ShoreGramJan2 ShoreSceneJan2
variable {I:Type}[Fintype I][Nonempty I]
lemma shift₂(f g:I→ I→ℚ) (a b:ℚ):
 both (fun i j=>(f i j-a)*(g i j-b))=both (fun i j=> f i j*g i j)-b*both f-a*both g+a*b:=by
 calc _=both (fun i j=>((f i j*g i j-b*f i j)-a*g i j)+a*b):=congr₂ fun _ _=> by ring
      _=_:=by rw[plus,minus,minus,scale,scale,constant]
lemma var₂ (f:I→ I→ℚ) (a:ℚ) (e:both f=a):both (fun i j=>(f i j-a)^2)=both (fun i j=>(f i j)^2)-a^2:=by
 calc _=both (fun i j=>(f i j-a)*(f i j-a)):=congr₂ fun _ _=> by ring
      _=_:=by rw[shift₂,e,show (fun i j=> f i j*f i j)=(fun i j=>(f i j)^2) from funext fun _=> funext fun _=> by ring];ring
theorem covariance (G:Scene I) (rp:0< r G):
 4*((1-r G)*(v G)^2+r G*(G.p^2-v G)^2)≤(1-r G)*V G:=by
 let C:=cov G;let Z:=G.Z;let r0:=r G;let v0:=v G;let S:=both (fun i j=>(C i j)^2)
 have cz:both (fun j k=> C j k*Z j k)=-G.p^2*r0:=by
  calc _=both (fun j k=>(-G.p^2)*Z j k):=by
        apply congr₂;intro j k;rcases G.zbit j k with h|h
        · dsimp only[Z];rw[h,mul_zero,mul_zero]
        · dsimp only[C,Z];rw[edgeCov G _ _ h,h]
       _=_:=scale _ _
 have zz:both (fun i j=>(Z i j)^2)=r0:=by
  apply congr₂;intro i j;dsimp only[Z];rcases G.zbit i j with x|x <;> rw[x] <;> norm_num
 have cm:both C= -v0:=covMean G
 have zm:both Z=r0:=rfl
 let f:=fun i j=> C i j-(-v0);let g:=fun i j=> Z i j-r0
 have x:both (fun i j=> f i j*g i j)= -r0*(G.p^2-v0):=by
  dsimp only[f,g];rw[shift₂,cm,zm,cz];ring
 have xx:both (fun i j=>(f i j)^2)=S-v0^2:=by
  dsimp only[f];rw[var₂ C _ cm];dsimp only[S];ring
 have yy:both (fun i j=>(g i j)^2)=r0*(1-r0):=by dsimp only[g];rw[var₂ Z _ zm,zz];ring
 have cs:=cauchy₂ f g;rw[x,xx,yy]at cs
 have cc:r0*(G.p^2-v0)^2≤(S-v0^2)*(1-r0):=by
  apply le_of_mul_le_mul_left (a:=r0) _ rp;nlinarith only[cs]
 have w:=mul_le_mul_of_nonneg_left (gramBound G) (sub_nonneg.mpr (rbox G).2)
 change 4*((1-r0)*v0^2+r0*(G.p^2-v0)^2)≤(1-r0)*V G
 change (1-r0)*(4*S)≤(1-r0)*V G at w
 nlinarith only[cc,w]
end ShoreCovJan2
end

section
namespace ShorePlanJan2
open ShoreAvJan2 ShoreGramJan2 ShoreSceneJan2
variable {I:Type}[Fintype I][Nonempty I]
private def bill (K:I→ I→ℚ) (f g:I→ℚ):ℚ:=both (fun i j=> K i j*f i*g j)
private def cost (G:Scene I) (f g h:I→ℚ):ℚ:=bill G.X f g+bill G.Y f h+bill G.Z g h
private def boxP(f:I→ℚ):Prop:=∀i,0≤ f i∧f i≤1
private def plan (G:Scene I) (L:ℚ):Prop:=∃f g h:I→ℚ, boxP f∧boxP g∧boxP h∧
 av f+av g+av h=3/2 ∧ cost G f g h≤ L
lemma weaken {G:Scene I}{L K:ℚ}(e:plan G L) (h:L≤ K):plan G K:=by
 obtain ⟨f,g,j,a,b,c,d,fs⟩:=e;exact ⟨f,g,j,a,b,c,d,fs.trans h⟩
lemma constBill (K:I→ I→ℚ) (a b:ℚ):bill K (fun _=> a) (fun _=> b)=a*b*both K:=by
 unfold bill;rw[←scale];apply congr₂;intro i j;ring
theorem smallP (G:Scene I):plan G (G.p/2):=by
 refine ⟨fun _=>1,fun _=>1/2,fun _=>0,by intro i;norm_num,by intro i;norm_num,by intro i;norm_num,?_,?_⟩
 · rw[const,const,const];norm_num
 · simp only[cost,constBill,mx,my];ring_nf; rfl
theorem smallR (G:Scene I):plan G (r G/2):=by
 refine ⟨fun _=>0,fun _=>1,fun _=>1/2,by intro i;norm_num,by intro i;norm_num,by intro i;norm_num,?_,?_⟩
 · rw[const,const,const];norm_num
 · simp only[cost,constBill];dsimp only[r];ring_nf;rfl
lemma rightConstant (K:I→ I→ℚ) (f:I→ℚ) (b:ℚ):bill K f (fun _=> b)=b*av (fun i=> f i*av (K i)):=by
 unfold bill both
 calc (av fun i=> av (fun j=> K i j*f i*b))=av (fun i=> b*(f i*av (K i))):=by
       apply ShoreAvJan2.congr;intro i;rw[mulR,mulR];ring
      _=_:=smul _ _
theorem varianceTrial (G:Scene I) (pos:0< G.p):plan G (G.p/2-v G/(2*G.p)):=by
 let w:=fun i=>1/2-(1/(2*G.p))*t G i
 have bx:boxP w:=by
  intro i;rcases tb G i with ⟨a,b⟩
  have n:0<2*G.p:=by linarith
  have lo: -1/2≤ t G i/(2*G.p):=(le_div_iff₀ n).mpr (by linarith)
  have hi:t G i/(2*G.p)≤1/2:=(div_le_iff₀ n).mpr (by linarith)
  change 0≤1/2-(1/(2*G.p))*t G i∧1/2-(1/(2*G.p))*t G i≤1
  rw[show (1/(2*G.p))*t G i=t G i/(2*G.p) by ring];constructor <;> linarith
 have norm:av w=1/2:=by dsimp only[w];rw[sub,const,smul,tz];ring
 refine ⟨w,fun _=>1,fun _=>0,bx,by intro i;norm_num,by intro i;norm_num,?_,?_⟩
 · rw[norm,const,const];norm_num
 · have xp:av (fun i=> w i*av (G.X i))=G.p/2-v G/(2*G.p):=by
    calc _=av (fun i=>(G.p/2+(1/2-G.p/(2*G.p))*t G i)-(1/(2*G.p))*(t G i)^2):=by
          apply ShoreAvJan2.congr;intro i;rw[xr];dsimp only[w];ring
         _=_:=by rw[sub,add,const,smul,smul,tz];dsimp only[v];ring
   simp only[cost,rightConstant,xp,zero_mul,one_mul,add_zero,le_refl]
end ShorePlanJan2
end

section
namespace ShoreAnchorJan2
open ShoreAvJan2 ShoreGramJan2 ShoreSceneJan2 ShorePlanJan2 ShoreBudgetJan2
variable {I:Type}[Fintype I][Nonempty I]
private def unmet (x:I→ℚ):I→ℚ:= fun j=>1-x j
lemma negBox {x:I→ℚ}(bx:boxP x):boxP (unmet x):=by intro j;rcases bx j with ⟨a,b⟩;dsimp only[unmet];constructor <;> linarith
lemma negAv(x:I→ℚ):av (unmet x)=1-av x:=by change av (fun i=>1-x i)=_;rw[sub,const]
lemma contact (K:I→ I→ℚ) (w:I→ℚ) (i:I):bill K w (K i)=av (fun h=> w h*common K i h):=by
 unfold bill both
 apply ShoreAvJan2.congr;intro h;unfold common;rw[←smul];apply ShoreAvJan2.congr;intro j;ring
lemma avoid (K:I→ I→ℚ) (w:I→ℚ) (i:I):bill K w (unmet (K i))=av (fun h=> w h*(av (K h)-common K i h)):=by
 unfold bill both
 apply ShoreAvJan2.congr;intro h;unfold common;rw[←sub,←smul];apply ShoreAvJan2.congr;intro j;dsimp only[unmet];ring
lemma own (G:Scene I) (i:I):bill G.Z (G.X i) (G.Y i)=0:=
 (congr₂ fun j k=> show G.Z j k*G.X i j*G.Y i k=0 from by nlinarith only[G.tri i j k]).trans (constant 0)
lemma sumContact (G:Scene I) (i:I) (w:I→ℚ):cost G w (G.X i) (G.Y i)=av (fun h=> w h*meet G i h):=by
 rw[ShorePlanJan2.cost,contact,contact,own,add_zero,←add];apply ShoreAvJan2.congr;intro h;unfold meet;ring
lemma sumAvoid (G:Scene I) (i:I) (w:I→ℚ):cost G w (unmet (G.X i)) (unmet (G.Y i))=
 av (fun h=> w h*(2*G.p-meet G i h))+bill G.Z (unmet (G.X i)) (unmet (G.Y i)):=by
 rw[ShorePlanJan2.cost,avoid,avoid,←add];congr 1;apply ShoreAvJan2.congr;intro h;unfold meet;rw[←G.row h];ring
lemma rotate(F:I→ I→ I→ℚ):av (fun i=> both (F i))=both (fun j k=> av (fun i=> F i j k)):=by
 unfold both;rw[swap];apply ShoreAvJan2.congr;intro j;exact swap (fun i k=> F i j k)
lemma bc (G:Scene I):av (fun i=> bill G.Z (unmet (G.X i)) (unmet (G.Y i)))=(1-2*G.p)*r G:=by
 unfold bill r;rw[rotate,←scale];apply congr₂;intro j k
 calc (av fun i=> G.Z j k*unmet (G.X i) j*unmet (G.Y i) k)=
       av (fun i=> G.Z j k*(1-(G.X i j+G.Y i k))):=by
         apply ShoreAvJan2.congr;intro i;dsimp only[unmet];nlinarith only[G.tri i j k]
      _=_:=by rw[smul,sub,add,const,G.colx,G.coly];ring
lemma mu (G:Scene I):both (meet G)=2*G.p^2:=by unfold both;simp only[meetMean,const]
lemma m2(G:Scene I):both (fun i h=>(meet G i h)^2)=V G+(2*G.p^2)^2:=by
 have x:=ShoreCovJan2.var₂ (meet G) _ (mu G);unfold V;linarith
private def q (G:Scene I) (i h:I):ℚ:=lam G.p*meet G i h
lemma lamId {p:ℚ}(lp:0< p):lam p*(4*p^2)=4*p-1:=div_mul_cancel₀ _ (by positivity)
lemma qMean (G:Scene I) (lp:0< G.p) (i:I):av (q G i)=2*G.p-1/2:=by
 unfold q;rw[smul,meetMean];nlinarith only[lamId lp]
lemma qBox (G:Scene I) (lp:ShoreScalarJan2.s≤ G.p) (hp:G.p≤1/2) (i:I):boxP (q G i):=by
 have p:0< G.p:=by unfold ShoreScalarJan2.s at lp;linarith
 have l:0≤ lam G.p:=by apply div_nonneg _ (by positivity);unfold ShoreScalarJan2.s at lp;linarith
 have hi:lam G.p*(2*G.p)≤1:=by
  apply le_of_mul_le_mul_left (a:=2*G.p) _ (by positivity)
  nlinarith only[lamId p,hp]
 intro h;rcases meetBox G i h with ⟨a,b⟩
 exact ⟨mul_nonneg l a,(mul_le_mul_of_nonneg_left b l).trans hi⟩
lemma firstMean (G:Scene I) (p:0< G.p):av (fun i=> cost G (unmet (q G i)) (G.X i) (G.Y i))=
 (3/2-2*G.p)*(2*G.p^2)-lam G.p*V G:=by
 simp_rw[sumContact]
 change both (fun i h=> unmet (q G i) h*meet G i h)=_
 calc _=both (fun i h=> meet G i h-lam G.p*(meet G i h)^2):=by apply congr₂;intros;dsimp only[unmet,q];ring
      _=_:=by rw[minus,scale,mu,m2];nlinarith only[congrArg (fun x:ℚ=> x*G.p^2) (lamId p)]
lemma compMean (G:Scene I) (p:0< G.p):av (fun i=> cost G (q G i) (unmet (G.X i)) (unmet (G.Y i)))=
 (3/2-2*G.p)*(2*G.p^2)-lam G.p*V G+(1-2*G.p)*(r G-G.p):=by
 simp_rw[sumAvoid];rw[add,bc]
 change both (fun i h=> q G i h*(2*G.p-meet G i h))+_=_
 have e:both (fun i h=> q G i h*(2*G.p-meet G i h))=
        (2*G.p*lam G.p)*(2*G.p^2)-lam G.p*(V G+(2*G.p^2)^2):=by
   calc _=both (fun i h=>(2*G.p*lam G.p)*meet G i h-lam G.p*(meet G i h)^2):=by apply congr₂;intros;dsimp only[q];ring
        _=_:=by rw[minus,scale,scale,mu,m2]
 rw[e];nlinarith only[congrArg (fun x:ℚ=> x*G.p^2) (lamId p),congrArg (fun x:ℚ=> x*G.p) (lamId p)]
lemma anchorPlan (G:Scene I) (lp:ShoreScalarJan2.s≤ G.p) (hp:G.p≤1/2):
 plan G ((3/2-2*G.p)*(2*G.p^2)-lam G.p*V G-(1-2*G.p)*(G.p-min G.p (r G))):=by
 have p:0< G.p:=by unfold ShoreScalarJan2.s at lp;linarith
 by_cases h:G.p≤ r G
 · rw[min_eq_left h,sub_self,mul_zero,sub_zero]
   obtain ⟨i,e⟩:=ShoreAvJan2.choose (fun i=> cost G (unmet (q G i)) (G.X i) (G.Y i))
   refine ⟨_,_,_,negBox (qBox G lp hp i),fun j=> box (G.xbit _ j),fun k=> box (G.ybit _ k),?_,e.trans_eq (firstMean G p)⟩
   rw[negAv,qMean G p];linarith only[G.row i]
 · rw[min_eq_right (le_of_not_ge h)]
   obtain ⟨i,e⟩:=ShoreAvJan2.choose (fun i=> cost G (q G i) (unmet (G.X i)) (unmet (G.Y i)))
   refine ⟨_,_,_,qBox G lp hp i,negBox (fun j=> box (G.xbit i j)),negBox (fun k=> box (G.ybit i k)),?_,?_⟩
   · rw[negAv,negAv,qMean G p];linarith only[G.row i]
   · refine (e.trans_eq (compMean G p)).trans_eq ?_;ring
theorem allPlan (G:Scene I):plan G (ShoreScalarJan2.s/2):=by
 let s:=ShoreScalarJan2.s
 by_cases l:G.p≤ s
 · exact weaken (smallP G) (by linarith)
 by_cases h:r G≤ s
 · exact weaken (smallR G) (by linarith)
 have l0:s≤ G.p:=le_of_not_ge l;have h0:s≤ r G:=le_of_not_ge h
 have s0:0< s:=by norm_num[s,ShoreScalarJan2.s]
 have p:0< G.p:=s0.trans_le l0;have r0:0< r G:=s0.trans_le h0
 by_cases vc:v G≤ G.p*(G.p-s)
 · exact weaken (anchorPlan G l0 (pHalf G r0)) (ShoreBudgetJan2.cost l0 (pHalf G r0) h0 (rbox G).2 vc (ShoreCovJan2.covariance G r0))
 · have e:G.p/2-v G/(2*G.p)≤ s/2:=by
    have hu:v G/(2*G.p)≥(G.p-s)/2:=(le_div_iff₀ (by positivity)).mpr (by nlinarith only[le_of_not_ge vc])
    linarith
   exact weaken (varianceTrial G p) e
end ShoreAnchorJan2
end

section
namespace ShoreFiniteJan2
open Finset SimpleGraph ShoreAvJan2 ShoreGramJan2 ShoreSceneJan2
open scoped Classical
noncomputable section
private abbrev Role (i j k:ℕ):Type:=Fin i ⊕ (Fin j ⊕ Fin k)
private def left {i j k:ℕ}(a:Fin i):Role i j k:=Sum.inl a
private def mid {i j k:ℕ}(b:Fin j):Role i j k:=Sum.inr (Sum.inl b)
private def right {i j k:ℕ}(c:Fin k):Role i j k:=Sum.inr (Sum.inr c)
private def EVal {V:Type}(G:SimpleGraph V) (u v:V):ℚ:=if G.Adj u v then 1 else 0
lemma EValBit {V:Type}(G:SimpleGraph V) (u v:V):EVal G u v=0∨EVal G u v=1:=by unfold EVal;split_ifs <;> simp

lemma EValSym {V:Type}(G:SimpleGraph V) (u v:V):EVal G u v=EVal G v u:=by
 unfold EVal
 by_cases h:G.Adj u v
 · simp[h,h.symm]
 · have k:¬G.Adj v u:=fun e=> h e.symm;simp[h,k]

private def bill {U V:Type}[Fintype U][Fintype V](A:U→ V→ℚ) (f:U→ℚ) (g:V→ℚ):ℚ:=∑i,∑j,A i j*f i*g j
lemma transpose {U V:Type}[Fintype U][Fintype V](M:U→ V→ℚ) (f:U→ℚ) (g:V→ℚ):(∑j,∑i,M i j*g j*f i)=bill M f g:=by
 unfold bill;rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
private def plan {I J K:Type}(f:I→ℚ) (g:J→ℚ) (h:K→ℚ):I⊕(J⊕K)→ℚ:=Sum.elim f (Sum.elim g h)
private def block {I J K:Type}(A:I→ J→ℚ) (B:J→ K→ℚ) (C:I→ K→ℚ):(I⊕(J⊕K))→(I⊕(J⊕K))→ℚ
 | .inl i,.inr (.inl j)=> A i j
 | .inr (.inl j),.inl i=> A i j
 | .inr (.inl j),.inr (.inr k)=> B j k
 | .inr (.inr k),.inr (.inl j)=> B j k
 | .inl i,.inr (.inr k)=> C i k
 | .inr (.inr k),.inl i=> C i k
 | _,_=>0
lemma blockBill {I J K:Type}[Fintype I][Fintype J][Fintype K](A:I→ J→ℚ) (B:J→ K→ℚ) (C:I→ K→ℚ) (f:I→ℚ) (g:J→ℚ) (h:K→ℚ):
 (∑s:I⊕(J⊕K),∑v:I⊕(J⊕K),block A B C s v*plan f g h s*plan f g h v)=2*(bill A f g+bill B g h+bill C f h):=by
 simp only[Fintype.sum_sum_type,block,plan,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,Finset.sum_add_distrib,zero_add,add_zero]
 rw[transpose A f g,transpose B g h,transpose C f h]
 change _=2*((∑i,∑j,A i j*f i*g j)+(∑j,∑k,B j k*g j*h k)+(∑i,∑k,C i k*f i*h k))
 unfold bill;ring

private def AggregateModel {V:Type}(G:SimpleGraph V):Prop:=
 ∃ m:ℕ, ∃ e:Role m m m ≃ V,
    (∀a a':Fin m,¬G.Adj (e (left a)) (e (left a'))) ∧
    (∀b b':Fin m,¬G.Adj (e (mid b)) (e (mid b'))) ∧
    (∀c c':Fin m,¬G.Adj (e (right c)) (e (right c'))) ∧
    ∃ k:ℕ,
     (∀a:Fin m,(∑b:Fin m,EVal G (e (left a)) (e (mid b))) +
               (∑c:Fin m,EVal G (e (left a)) (e (right c)))=2*(k:ℚ)) ∧
     (∀b:Fin m,∑a:Fin m,EVal G (e (left a)) (e (mid b))=(k:ℚ)) ∧
     (∀c:Fin m,∑a:Fin m,EVal G (e (left a)) (e (right c))=(k:ℚ))
lemma finAv {m:ℕ}(hm:0< m) (f:Fin m→ℚ):(∑i,f i)=(m:ℚ)*av f:=by
 have p:(m:ℚ)≠0:=by exact_mod_cast hm.ne'
 simp only[av,Fintype.card_fin];field_simp
lemma finBill {m:ℕ}(hm:0< m) (K:Fin m→ Fin m→ℚ) (f g:Fin m→ℚ):
 bill K f g=(m:ℚ)^2*ShorePlanJan2.bill K f g:=by
 unfold bill ShorePlanJan2.bill both
 calc (∑i,∑j,K i j*f i*g j)=∑i,(m:ℚ)*av (fun j=> K i j*f i*g j):=by
        apply sum_congr rfl;intro i _;exact finAv hm _
      _=_:=by rw[←mul_sum,finAv hm];ring
theorem natural {V:Type}[Fintype V](H:SimpleGraph V) (tri:H.CliqueFree 3) (model:AggregateModel H):
 ∃S:Finset V,S.card=Fintype.card V/2∧2000*(H.induce (S:Set V)).edgeSet.ncard≤39*(Fintype.card V)^2:=by
 classical
 obtain ⟨m,e,hi,hj,hk,k,ar,ac,cc⟩:=model
 have nc:Fintype.card V=3*m:=by rw[←Fintype.card_congr e];simp[Role];omega
 by_cases zero:m=0
 · obtain ⟨S,hs,c⟩:=BalancedPentagonCoreRound29.round_to H (fun _=>0) 0 (by norm_num)
    (fun _=> by norm_num) (by simp[nc,zero]) (by simp)
   refine ⟨S,hs,?_⟩
   have q:(H.induce (S:Set V)).edgeSet.ncard=0:=by exact_mod_cast (show ((H.induce (S:Set V)).edgeSet.ncard:ℚ)=0 by exact le_antisymm c (by positivity))
   rw[q];simp
 have hm:0< m:=Nat.pos_of_ne_zero zero
 letI : NeZero m:=⟨zero⟩
 have pos:(0:ℚ)< m:=by exact_mod_cast hm
 let X:=fun a:Fin m=> fun b:Fin m=> EVal H (e (left a)) (e (mid b))
 let Y:=fun a:Fin m=> fun c:Fin m=> EVal H (e (left a)) (e (right c))
 let Z:=fun b:Fin m=> fun c:Fin m=> EVal H (e (mid b)) (e (right c))
 let p:ℚ:=(k:ℚ)/m
 have row(a):av (X a)+av (Y a)=2*p:=by
  change _=((2:ℚ)*((k:ℚ)/m))
  simp only[av,Fintype.card_fin,←add_div]
  change ((∑b:Fin m,EVal H (e (left a)) (e (mid b)))+(∑c:Fin m,EVal H (e (left a)) (e (right c))))/m=_
  rw[ar];ring
 have nt(a:Fin m) (b:Fin m) (c:Fin m):X a b*Y a c*Z b c=0:=by
  unfold X Y Z EVal
  split_ifs with h1 h2 h3
  all_goals first | exact (H.isIndepSet_neighborSet_of_triangleFree tri (e (left a)) h1 h2 h3.ne h3).elim | norm_num
 let G:Scene (Fin m):=⟨X,Y,Z,p,fun _ _=> EValBit _ _ _,fun _ _=> EValBit _ _ _,fun _ _=> EValBit _ _ _,row,
   fun b=> by simp only[av,Fintype.card_fin,X,ac,p],fun c=> by simp only[av,Fintype.card_fin,Y,cc,p],nt⟩
 obtain ⟨f,g,h,fb,gb,hb,hmass,price⟩:=ShoreAnchorJan2.allPlan G
 let P:=plan f g h
 let x:V→ℚ:=fun v=> P (e.symm v)
 have xeq(s:Role m m m):x (e s)=P s:=by simp[x]
 have pb(s:Role m m m):0≤ P s∧P s≤1:=by rcases s with a|(b|c);exact fb a;exact gb b;exact hb c
 have xb(v:V):0≤ x v∧x v≤1:=pb _
 have nq:(Fintype.card V:ℚ)=3*(m:ℚ):=by exact_mod_cast nc
 have s1:(∑v:V,x v)=∑s:Role m m m,P s:=by rw[←Equiv.sum_comp e x];simp only[xeq]
 have sm:(Fintype.card V:ℚ)/2≤∑v,x v:=by
  rw[s1,nq];simp only[P,plan,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,finAv hm]
  nlinarith only[congrArg (fun z:ℚ=>(m:ℚ)*z) hmass]
 have blockEq(s v:Role m m m):EVal H (e s) (e v)=block X Z Y s v:=by
  rcases s with a|(b|c) <;> rcases v with a'|(b'|c')
  all_goals first | exact if_neg (hi a a') | exact if_neg (hj b b') | exact if_neg (hk c c') | rfl | exact EValSym H _ _
 have en:(∑v:V,∑w:V,if H.Adj v w then x v*x w else 0)=2*(bill X f g+bill Z g h+bill Y f h):=by
  have trans(v w:V):(if H.Adj v w then x v*x w else 0)=EVal H v w*x v*x w:=by unfold EVal;split_ifs <;> ring
  simp_rw[trans]
  rw[←Equiv.sum_comp e (fun v=>∑w:V,EVal H v w*x v*x w)]
  calc _ = ∑s:Role m m m,∑v:Role m m m,EVal H (e s) (e v)*x (e s)*x (e v):=by
         apply sum_congr rfl;intro s _;rw[Equiv.sum_comp e (fun w:V=> EVal H (e s) w*x (e s)*x w)]
       _ = _:=by simp_rw[xeq,blockEq];exact blockBill X Z Y f g h
 change ShorePlanJan2.bill X f g+ShorePlanJan2.bill Y f h+ShorePlanJan2.bill Z g h≤ ShoreScalarJan2.s/2 at price
 have fac:=mul_le_mul_of_nonneg_left price (sq_nonneg (m:ℚ))
 have price0:bill X f g+bill Z g h+bill Y f h≤(39/2000)*(Fintype.card V:ℚ)^2:=by
  rw[nq,finBill hm,finBill hm,finBill hm];unfold ShoreScalarJan2.s at fac
  nlinarith only[fac]
 obtain ⟨S,hs,c⟩:=BalancedPentagonCoreRound29.round_to H x ((39/2000)*(Fintype.card V:ℚ)^2) (by positivity) xb sm (by rw[en];linarith)
 refine ⟨S,hs,?_⟩
 exact_mod_cast (show (2000:ℚ)*(H.induce (S:Set V)).edgeSet.ncard≤39*(Fintype.card V:ℚ)^2 by linarith)
theorem edit {V:Type}[Fintype V](G H:SimpleGraph V) (tri:H.CliqueFree 3) (model:AggregateModel H)
 (budget:2000*(G\H).edgeSet.ncard≤(Fintype.card V)^2):∃S:Set V,2*S.ncard+1≥ Fintype.card V∧50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 obtain ⟨S,hs,cost⟩:=natural H tri model
 have m:=BiregularGraph30.inducedDiff G H S
 have t:=BiregularGraph30.induceLe (G\H) S
 exact ⟨(S:Set V),by rw[Set.ncard_coe_finset,hs];omega,by omega⟩
end
end ShoreFiniteJan2
end

open Finset SimpleGraph ShoreFiniteJan2
open scoped Classical
noncomputable section
/-- All three colour classes have m vertices. The cut between the first class and the union of the other two is biregular. The two individual channels need not be regular. -/
theorem balancedEquitableCut_half {V:Type}[Fintype V](H:SimpleGraph V)(tri:H.CliqueFree 3)
 (m k:ℕ)(e:Fin m ⊕ (Fin m ⊕ Fin m) ≃ V)
 (hi:∀a a':Fin m,¬ H.Adj (e (Sum.inl a)) (e (Sum.inl a')))
 (hj:∀b b':Fin m,¬ H.Adj (e (Sum.inr (Sum.inl b))) (e (Sum.inr (Sum.inl b'))))
 (hk:∀c c':Fin m,¬ H.Adj (e (Sum.inr (Sum.inr c))) (e (Sum.inr (Sum.inr c'))))
 (ar:∀a:Fin m,(∑b:Fin m,if H.Adj (e (Sum.inl a)) (e (Sum.inr (Sum.inl b))) then (1:ℚ) else 0)+
                 (∑c:Fin m,if H.Adj (e (Sum.inl a)) (e (Sum.inr (Sum.inr c))) then (1:ℚ) else 0)=2*(k:ℚ))
 (ac:∀b:Fin m,(∑a:Fin m,if H.Adj (e (Sum.inl a)) (e (Sum.inr (Sum.inl b))) then (1:ℚ) else 0)=(k:ℚ))
 (cc:∀c:Fin m,(∑a:Fin m,if H.Adj (e (Sum.inl a)) (e (Sum.inr (Sum.inr c))) then (1:ℚ) else 0)=(k:ℚ)):
 ∃S:Finset V,S.card=Fintype.card V/2 ∧ 2000*(H.induce (S:Set V)).edgeSet.ncard≤39*(Fintype.card V)^2:=
 ShoreFiniteJan2.natural H tri ⟨m,e,hi,hj,hk,k,ar,ac,cc⟩
private def OldModel {V:Type}(H:SimpleGraph V):Prop:=
 ∃ i j k : ℕ, k ≤ j ∧ j ≤ i ∧ ∃ e : Role i j k ≃ V,
 (∀a a':Fin i,¬H.Adj (e (left a)) (e (left a')))∧
 (∀b b':Fin j,¬H.Adj (e (mid b)) (e (mid b')))∧
 (∀c c':Fin k,¬H.Adj (e (right c)) (e (right c')))∧
 ∃p q r:ℚ,
  (∀a:Fin i,∑b:Fin j,EVal H (e (left a)) (e (mid b))=(j:ℚ)*p)∧
  (∀b:Fin j,∑a:Fin i,EVal H (e (left a)) (e (mid b))=(i:ℚ)*p)∧
  (∀a:Fin i,∑c:Fin k,EVal H (e (left a)) (e (right c))=(k:ℚ)*q)∧
  (∀c:Fin k,∑a:Fin i,EVal H (e (left a)) (e (right c))=(i:ℚ)*q)∧
  ((∑b:Fin j,∑c:Fin k,EVal H (e (mid b)) (e (right c)))=(j:ℚ)*(k:ℚ)*r)
private def AnyCut {V:Type}(H:SimpleGraph V):Prop:=
 ∃ i j k : ℕ, ∃ e : Role i j k ≃ V,
 (∀a a':Fin i,¬H.Adj (e (left a)) (e (left a')))∧
 (∀b b':Fin j,¬H.Adj (e (mid b)) (e (mid b')))∧
 (∀c c':Fin k,¬H.Adj (e (right c)) (e (right c')))∧
 ∃ p:ℚ,
 (∀a:Fin i,(∑b:Fin j,EVal H (e (left a)) (e (mid b)))+
           (∑c:Fin k,EVal H (e (left a)) (e (right c)))=((j:ℚ)+k)*p) ∧
 (∀b:Fin j,∑a:Fin i,EVal H (e (left a)) (e (mid b))=(i:ℚ)*p) ∧
 (∀c:Fin k,∑a:Fin i,EVal H (e (left a)) (e (right c))=(i:ℚ)*p)

private def Zone {V:Type}[Fintype V](G:SimpleGraph V)(P:SimpleGraph V→ Prop)(q:ℕ):Prop:=
 ∃ H:SimpleGraph V,H.CliqueFree 3 ∧ P H ∧ q*(G\H).edgeSet.ncard≤(Fintype.card V)^2
def H1 : Prop :=
 ∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3 → G.Colorable 3 →
   ¬Zone G OldModel 10000 → ¬Zone G AggregateModel 2000 →
   Zone G AnyCut 2000 →
   ∃ S:Set V,2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2
def H2 : Prop :=
 ∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3 → G.Colorable 3 →
   ¬Zone G OldModel 10000 → ¬Zone G AggregateModel 2000 →
   ¬Zone G AnyCut 2000 →
   ∃ S:Set V,2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R21.H1 :=by
 classical
 intro reg far V _ G tri col old
 by_cases near:Zone G AggregateModel 2000
 · obtain ⟨F,ft,model,bd⟩:=near
   exact ShoreFiniteJan2.edit G F ft model bd
 · by_cases wider:Zone G AnyCut 2000
   · exact reg V G tri col old near wider
   · exact far V G tri col old near wider
end
end OMA.R_Erdos128_erdos_128_R21_H1_R1
