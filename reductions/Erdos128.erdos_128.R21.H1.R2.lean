import OMAReductions.R_Erdos128_erdos_128_R21
import Mathlib
/-
Sparse halves for unequal tripartitions when a non-largest colour has one equitable cut.
Let a finite triangle-free graph have three independent colour classes of completely arbitrary sizes. If the cut A | (B union C) is biregular, and A is not the unique largest class, then an actual floor(n/2)-vertex set spans at most n^2/50 edges. The A-B and A-C channels need not be individually regular; B-C is arbitrary. The predicate also allows unlimited missing edges relative to a template on the same vertex set. The size-asymmetric Gram argument combines the very different masses of the original anchored half and the complementary trial at a 3:1 ratio. One endpoint trial captures variability inside A in its irregular A-B valency. A rational change of coordinates and 4 positive three-variable Bernstein boxes cover every unequal configuration of this type. Remaining within the one-cut class is only the case where the distinguished colour is strictly largest, unless a different adequate template exists. No solution of unrestricted Erdos 128 or priority claim.
Credit: @damred for the weighted Gram, complement, endpoint, rectangular-certificate and graph-transfer proof; compare the stronger 39/2000 constant in the separate equal-size case, and the two separately biregular channels in merged R21. @bigdegenenergy and @damred for the pre-existing finite rational rounding used in that parent.
-/
-- Credit: @damred, @bigdegenenergy
namespace OMA.R_Erdos128_erdos_128_R21_H1_R2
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
namespace ShoreSceneJan2
open ShoreAvJan2 ShoreGramJan2
variable {I:Type}[Fintype I][Nonempty I]
private def ctr (X:I→ I→ℚ) (p:ℚ):I→ I→ℚ:=fun i j=> X i j-p
lemma box {x:ℚ}(e:x=0∨x=1):0≤ x∧x≤1:=by rcases e with rfl|rfl <;> norm_num
lemma shift(f g:I→ℚ) (p:ℚ):av (fun j=>(f j-p)*(g j-p))=av (fun j=> f j*g j)-p*av f-p*av g+p^2:=by
 calc _=av (fun j=>((f j*g j-p*f j)-p*g j)+p^2):=ShoreAvJan2.congr fun _=> by ring
      _=_:=by rw[add,sub,sub,smul,smul,const]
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
end ShoreCovJan2
end

section
namespace ShorePlanJan2
open ShoreAvJan2 ShoreGramJan2 ShoreSceneJan2
variable {I:Type}[Fintype I][Nonempty I]
private def bill (K:I→ I→ℚ) (f g:I→ℚ):ℚ:=both (fun i j=> K i j*f i*g j)
private def boxP(f:I→ℚ):Prop:=∀i,0≤ f i∧f i≤1
lemma constBill (K:I→ I→ℚ) (a b:ℚ):bill K (fun _=> a) (fun _=> b)=a*b*both K:=by
 unfold bill;rw[←scale];apply congr₂;intro i j;ring
lemma rightConstant (K:I→ I→ℚ) (f:I→ℚ) (b:ℚ):bill K f (fun _=> b)=b*av (fun i=> f i*av (K i)):=by
 unfold bill both
 calc (av fun i=> av (fun j=> K i j*f i*b))=av (fun i=> b*(f i*av (K i))):=by
       apply ShoreAvJan2.congr;intro i;rw[mulR,mulR];ring
      _=_:=smul _ _
end ShorePlanJan2
end

section
namespace ShoreAnchorJan2
open ShoreAvJan2 ShoreGramJan2 ShoreSceneJan2 ShorePlanJan2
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
lemma rotate(F:I→ I→ I→ℚ):av (fun i=> both (F i))=both (fun j k=> av (fun i=> F i j k)):=by
 unfold both;rw[swap];apply ShoreAvJan2.congr;intro j;exact swap (fun i k=> F i j k)
end ShoreAnchorJan2
end

section
namespace UnequalSceneJan2
open ShoreAvJan2 ShoreGramJan2 ShorePlanJan2
private structure World (I:Type)[Fintype I] where
 X:I→ I→ℚ
 Y:I→ I→ℚ
 Z:I→ I→ℚ
 p:ℚ
 a:ℚ
 b:ℚ
 c:ℚ
 ap:0< a
 bp:0< b
 cp:0< c
 normalized:a+b+c=1
 xbit:∀i j,X i j=0∨X i j=1
 ybit:∀i j,Y i j=0∨Y i j=1
 zbit:∀j k,Z j k=0∨Z j k=1
 row:∀i,b*(av (X i))+c*(av (Y i))=(b+c)*p
 cx:∀j,av (fun i=> X i j)=p
 cy:∀k,av (fun i=> Y i k)=p
 tri:∀i j k,X i j*Y i k*Z j k=0
variable {I:Type}[Fintype I][Nonempty I]
private def rb(G:World I):ℚ:=both G.Z
private def t(G:World I) (i:I):ℚ:=G.b*(av (G.X i)-G.p)
private def v(G:World I):ℚ:=av (fun i=>(t G i)^2)
private def z(G:World I):ℚ:=v G/(G.b*G.c)
private def d(G:World I):ℚ:=(G.b+G.c)*G.p
private def S(G:World I):ℚ:=(G.b+G.c)*G.p^2
private def M(G:World I) (i h:I):ℚ:=G.b*common G.X i h+G.c*common G.Y i h
private def V(G:World I):ℚ:=both (fun i h=>(M G i h-S G)^2)
private def covW(G:World I):I→ I→ℚ:=cross (ShoreSceneJan2.ctr G.X G.p) (ShoreSceneJan2.ctr G.Y G.p)
lemma mx(G:World I):both G.X=G.p:=by unfold both;rw[swap];simp only[G.cx,const]
lemma my(G:World I):both G.Y=G.p:=by unfold both;rw[swap];simp only[G.cy,const]
lemma pb(G:World I):0≤ G.p∧G.p≤1:=by
 let j:I:=Classical.choice ‹Nonempty I›
 rw[←G.cx j];exact ⟨nonneg (fun i=>(ShoreSceneJan2.box (G.xbit i j)).1),bnd (fun i=>(ShoreSceneJan2.box (G.xbit i j)).2)⟩
lemma rbox(G:World I):0≤ rb G∧rb G≤1:=⟨nonneg₂ (fun i j=>(ShoreSceneJan2.box (G.zbit i j)).1),bnd (fun i=> bnd (fun j=>(ShoreSceneJan2.box (G.zbit i j)).2))⟩
lemma phalf(G:World I) (hr:0< rb G):G.p≤1/2:=by
 have ex:∃j k,G.Z j k=1:=by
  by_contra! h
  have zz(i j:I):G.Z i j=0:=(G.zbit i j).resolve_right (h i j)
  have e:rb G=0:=(congr₂ zz).trans (constant 0);linarith
 obtain ⟨j,k,e⟩:=ex
 have b(i:I):G.X i j+G.Y i k≤1:=by
  have tt:=G.tri i j k
  rcases G.xbit i j with x|x <;> rcases G.ybit i k with y|y <;> rw[x,y,e] at tt <;> rw[x,y] <;> norm_num at *
 have a:=bnd b;rw[add,G.cx,G.cy] at a;linarith
lemma tz(G:World I):av (t G)=0:=by
 change av (fun i=> G.b*(av (G.X i)-G.p))=0;rw[smul,sub,const,show (av fun i=> av (G.X i))=G.p from mx G];ring
lemma tx(G:World I) (i:I):G.b*av (G.X i)=G.b*G.p+t G i:=by unfold t;ring
lemma ty(G:World I) (i:I):G.c*av (G.Y i)=G.c*G.p-t G i:=by nlinarith only[G.row i,tx G i]
lemma tbox(G:World I) (i:I):-G.b*G.p≤ t G i∧t G i≤ G.c*G.p:=by
 have x:=mul_nonneg G.bp.le (nonneg fun j=>(ShoreSceneJan2.box (G.xbit i j)).1)
 have y:=mul_nonneg G.cp.le (nonneg fun k=>(ShoreSceneJan2.box (G.ybit i k)).1)
 constructor <;> nlinarith only[x,y,tx G i,ty G i]
lemma mm(G:World I) (i:I):av (M G i)=S G:=by
 have q(X:I→ I→ℚ) (h:∀j,av (fun k=> X k j)=G.p):av (common X i)=av (X i)*G.p:=by
  change (av fun g=> av (fun j=> X i j*X g j))=_;rw[swap];simp only[smul,h,mulR]
 unfold M S;rw[add,smul,smul,q _ G.cx,q _ G.cy]
 nlinarith only[congrArg (fun z:ℚ=> z*G.p) (G.row i)]
lemma mb(G:World I) (i h:I):0≤ M G i h∧M G i h≤ d G:=by
 have q(X:I→ I→ℚ) (bit:∀i j,X i j=0∨X i j=1):0≤ common X i h∧common X i h≤ av (X i):=
  ⟨nonneg fun j=> mul_nonneg (ShoreSceneJan2.box (bit i j)).1 (ShoreSceneJan2.box (bit h j)).1,mono fun j=> mul_le_of_le_one_right (ShoreSceneJan2.box (bit i j)).1 (ShoreSceneJan2.box (bit h j)).2⟩
 rcases q G.X G.xbit with ⟨a,b⟩;rcases q G.Y G.ybit with ⟨c,e⟩
 exact ⟨add_nonneg (mul_nonneg G.bp.le a) (mul_nonneg G.cp.le c),
  (add_le_add (mul_le_mul_of_nonneg_left b G.bp.le) (mul_le_mul_of_nonneg_left e G.cp.le)).trans_eq (G.row i)⟩
lemma gram(G:World I):4*G.b*G.c*both (fun j k=>(covW G j k)^2)≤ V G:=by
 let P:=ShoreSceneJan2.ctr G.X G.p;let Q:=ShoreSceneJan2.ctr G.Y G.p
 have sh(i h:I):G.b*common P i h+G.c*common Q i h=M G i h-S G:=by
  unfold P Q common ShoreSceneJan2.ctr M S;rw[ShoreSceneJan2.shift,ShoreSceneJan2.shift]
  change _=G.b*av _+G.c*av _-_
  nlinarith only[congrArg (fun z:ℚ=> G.p*z) (G.row i),congrArg (fun z:ℚ=> G.p*z) (G.row h)]
 have nn:=nonneg₂ (fun i h=> sq_nonneg (G.b*common P i h-G.c*common Q i h))
 have eq:V G=(4*G.b*G.c)*both (fun i h=> common P i h*common Q i h)+
       both (fun i h=>(G.b*common P i h-G.c*common Q i h)^2):=by
   unfold V;rw[←scale,←plus];apply congr₂;intro i h;rw[←sh];ring
 rw[eq];change (4*G.b*G.c)*both (fun j k=>(cross P Q j k)^2)≤_
 rw[←rectangle];exact le_add_of_nonneg_right nn
lemma cz(G:World I) (j k:I) (edge:G.Z j k=1):covW G j k= -G.p^2:=by
 change av (fun i=>(G.X i j-G.p)*(G.Y i k-G.p))=_
 rw[ShoreSceneJan2.shift,G.cx,G.cy];have e(i:I):G.X i j*G.Y i k=0:=by simpa only[edge,mul_one]using G.tri i j k
 rw[ShoreAvJan2.congr e,const];ring
lemma cm(G:World I):both (covW G)= -z G:=by
 change av (fun j=> av (fun k=> av (fun i=>(G.X i j-G.p)*(G.Y i k-G.p))))=_
 calc _=av (fun j=> av (fun i=> av (fun k=>(G.X i j-G.p)*(G.Y i k-G.p)))):=ShoreAvJan2.congr fun j=> swap _
      _=av (fun i=> av (fun j=> av (fun k=>(G.X i j-G.p)*(G.Y i k-G.p)))):=swap _
      _=av (fun i=>(av (G.X i)-G.p)*(av (G.Y i)-G.p)):=by
        apply ShoreAvJan2.congr;intro i;rw[prod,sub,sub,const]
      _=av (fun i=>(-1/(G.b*G.c))*(t G i)^2):=by
        apply ShoreAvJan2.congr;intro i
        have h1:G.b*(av (G.X i)-G.p)=t G i:=by rfl
        have h2:G.c*(av (G.Y i)-G.p)= -t G i:=by nlinarith only[ty G i]
        have bc:(av (G.X i)-G.p)*(av (G.Y i)-G.p)*(G.b*G.c)= -(t G i)^2:=by nlinarith only[congrArg₂ (·*·) h1 h2]
        field_simp [G.bp.ne',G.cp.ne'];nlinarith only[bc]
      _=_:=by rw[smul];unfold z v;ring
theorem covariance(G:World I) (hr:0< rb G):
 4*G.b*G.c*((1-rb G)*(z G)^2+rb G*(G.p^2-z G)^2)≤(1-rb G)*V G:=by
 let K:=covW G;let Z:=G.Z;let r:=rb G;let v:=z G;let B:=both (fun i j=>(K i j)^2)
 have kz:both (fun j k=> K j k*Z j k)=-G.p^2*r:=by
  calc _=both (fun j k=>(-G.p^2)*Z j k):=by
         apply congr₂;intro j k;rcases G.zbit j k with h|h
         · dsimp only[Z];rw[h,mul_zero,mul_zero]
         · dsimp only[K,Z];rw[cz G _ _ h,h]
       _=_:=scale _ _
 have zz:both (fun i j=>(Z i j)^2)=r:=by
  apply congr₂;intro i j;dsimp only[Z];rcases G.zbit i j with e|e <;> rw[e] <;> norm_num
 have km:both K= -v:=cm G;have zm:both Z=r:=rfl
 let f:=fun i j=> K i j-(-v);let g:=fun i j=> Z i j-r
 have x:both (fun i j=> f i j*g i j)= -r*(G.p^2-v):=by dsimp only[f,g];rw[ShoreCovJan2.shift₂,km,zm,kz];ring
 have xx:both (fun i j=>(f i j)^2)=B-v^2:=by dsimp only[f];rw[ShoreCovJan2.var₂ K _ km];dsimp only[B];ring
 have yy:both (fun i j=>(g i j)^2)=r*(1-r):=by dsimp only[g];rw[ShoreCovJan2.var₂ Z _ zm,zz];ring
 have cs:=cauchy₂ f g;rw[x,xx,yy]at cs
 have cc:r*(G.p^2-v)^2≤(B-v^2)*(1-r):=by apply le_of_mul_le_mul_left (a:=r) _ hr;nlinarith only[cs]
 have w:=mul_le_mul_of_nonneg_left (gram G) (sub_nonneg.mpr (rbox G).2)
 have xe:=mul_le_mul_of_nonneg_left cc (show 0≤4*G.b*G.c by have u:=G.bp;have w:=G.cp;positivity)
 change 4*G.b*G.c*((1-r)*v^2+r*(G.p^2-v)^2)≤(1-r)*V G
 change (1-r)*(4*G.b*G.c*B)≤(1-r)*V G at w
 nlinarith only[xe,w]
end UnequalSceneJan2
end

section
namespace UnequalScalarJan2
private def U(x:ℚ):ℚ:=(x+5)*(5-2*x)
private def A(x y:ℚ):ℚ:=(5-2*x+3*x*y)/15
private def B(x:ℚ):ℚ:=(x+5)/15
private def boundary(x:ℚ):ℚ:=9/U x
private def P(x z:ℚ):ℚ:=(18+(U x-18)*z)/(2*U x)
private def slack(a b p s:ℚ):ℚ:=a+(1-a)*p-1/2
private def slope(a b p s:ℚ):ℚ:=4*((1-a)*p-(1/2-a))*s^2-1/4*(1-2*p)*(1-s)^2*(1-a)
private def budget(a b p s:ℚ):ℚ:=(1-a)*(1-s)*(1/50-(1/2-(1-a)*p)*(1-a)*p^2-
 1/4*(1-2*p)*(b*(1-a-b)*s-(1/2-a)*(1-a)*p))+
 4*b*(1-a-b)*((1-a)*p-(1/2-a))*((1-s)*(p-s)^2+s^3)
lemma uPos(x:ℚ) (h:0≤ x) (k:x≤1):0< U x:=mul_pos (by linarith) (by linarith)
private def slackNum(x y z:ℚ):ℚ:=((55+z*70)+x*(((-39+z*-36)+y*(96+z*-21))+x*(((30+z*-30)+y*(-30+z*15))+x*((8+z*-4)+y*(-12+z*6)))))
private lemma slackId(x y z:ℚ) (h:0< U x):
 slack (A x y) (B x) (P x z) (boundary x)*(30*(U x)^1)=slackNum x y z:=by
 simp only[slack,A,B,P,boundary,slackNum]
 field_simp [h.ne']
 unfold U
 ring
private def slack00row0(y z:ℚ):ℚ:=
 ((55)*(1-z) + (125)*z)*(1-y) +
 ((55)*(1-z) + (125)*z)*y
private lemma slack00row0Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ slack00row0 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold slack00row0;positivity
private def slack00row1(y z:ℚ):ℚ:=
 ((126)*(1-z) + (300)*z)*(1-y) +
 ((222)*(1-z) + (375)*z)*y
private lemma slack00row1Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ slack00row1 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold slack00row1;positivity
private def slack00row2(y z:ℚ):ℚ:=
 ((117)*(1-z) + (225)*z)*(1-y) +
 ((279)*(1-z) + (360)*z)*y
private lemma slack00row2Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ slack00row2 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold slack00row2;positivity
private def slack00row3(y z:ℚ):ℚ:=
 ((54)*(1-z) + (54)*z)*(1-y) +
 ((108)*(1-z) + (108)*z)*y
private lemma slack00row3Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ slack00row3 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold slack00row3;positivity
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma slackCell00(x y z:ℚ) (hx:0≤ x) (kx:x≤1) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):
 0≤ slackNum x y z:=by
 have ux:0≤1-x:=by linarith
 have e:slackNum x y z=(slack00row0 y z)*(1-x)^3 + (slack00row1 y z)*x*(1-x)^2 + (slack00row2 y z)*x^2*(1-x) + (slack00row3 y z)*x^3:=by unfold slackNum slack00row0 slack00row1 slack00row2 slack00row3;ring
 rw[e]
 have h0:=slack00row0Pos y z hy ky hz kz
 have h1:=slack00row1Pos y z hy ky hz kz
 have h2:=slack00row2Pos y z hy ky hz kz
 have h3:=slack00row3Pos y z hy ky hz kz
 positivity
theorem slackBox(x y z:ℚ) (hx:0≤ x) (kx:x≤1) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ slack (A x y) (B x) (P x z) (boundary x):=by
 have pos:=uPos x hx kx
 have ni:0≤ slackNum x y z:=by
  exact slackCell00 x y z hx kx hy ky hz kz
 have eq:=slackId x y z pos
 have nn:0<30*(U x)^1:=by positivity
 exact nonneg_of_mul_nonneg_left (eq.trans_ge ni) nn
private def slopeNum(x y z:ℚ):ℚ:=((17720+z*63280)+x*(((-4856+z*-43744)+y*(67584+z*-18984))+x*(((24090+z*-24090)+y*(-26640+z*16920))+x*(((-1396+z*3988)+y*(-7731+z*3843))+x*(((-1370+z*1370)+y*(1965+z*-1965))+x*(((588+z*-588)+y*(18+z*-18))+x*(((200+z*-200)+y*(-180+z*180))+x*((16+z*-16)+y*(-24+z*24)))))))))
private lemma slopeId(x y z:ℚ) (h:0< U x):
 slope (A x y) (B x) (P x z) (boundary x)*(60*(U x)^3)=slopeNum x y z:=by
 simp only[slope,A,B,P,boundary,slopeNum]
 field_simp [h.ne']
 unfold U
 ring
private def slope00row0(y z:ℚ):ℚ:=
 ((17720)*(1-z) + (81000)*z)*(1-y) +
 ((17720)*(1-z) + (81000)*z)*y
private lemma slope00row0Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ slope00row0 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold slope00row0;positivity
private def slope00row1(y z:ℚ):ℚ:=
 ((119184)*(1-z) + (518400)*z)*(1-y) +
 ((186768)*(1-z) + (567000)*z)*y
private lemma slope00row1Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ slope00row1 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold slope00row1;positivity
private def slope00row2(y z:ℚ):ℚ:=
 ((367074)*(1-z) + (1409400)*z)*(1-y) +
 ((745938)*(1-z) + (1691280)*z)*y
private lemma slope00row2Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ slope00row2 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold slope00row2;positivity
private def slope00row3(y z:ℚ):ℚ:=
 ((666414)*(1-z) + (2108592)*z)*(1-y) +
 ((1539243)*(1-z) + (2785104)*z)*y
private lemma slope00row3Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ slope00row3 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold slope00row3;positivity
private def slope00row4(y z:ℚ):ℚ:=
 ((757026)*(1-z) + (1873368)*z)*(1-y) +
 ((1813347)*(1-z) + (2732616)*z)*y
private lemma slope00row4Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ slope00row4 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold slope00row4;positivity
private def slope00row5(y z:ℚ):ℚ:=
 ((528282)*(1-z) + (987552)*z)*(1-y) +
 ((1235169)*(1-z) + (1596024)*z)*y
private lemma slope00row5Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ slope00row5 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold slope00row5;positivity
private def slope00row6(y z:ℚ):ℚ:=
 ((207036)*(1-z) + (285768)*z)*(1-y) +
 ((454167)*(1-z) + (513216)*z)*y
private lemma slope00row6Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ slope00row6 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold slope00row6;positivity
private def slope00row7(y z:ℚ):ℚ:=
 ((34992)*(1-z) + (34992)*z)*(1-y) +
 ((69984)*(1-z) + (69984)*z)*y
private lemma slope00row7Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ slope00row7 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold slope00row7;positivity
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma slopeCell00(x y z:ℚ) (hx:0≤ x) (kx:x≤1) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):
 0≤ slopeNum x y z:=by
 have ux:0≤1-x:=by linarith
 have e:slopeNum x y z=(slope00row0 y z)*(1-x)^7 + (slope00row1 y z)*x*(1-x)^6 + (slope00row2 y z)*x^2*(1-x)^5 + (slope00row3 y z)*x^3*(1-x)^4 + (slope00row4 y z)*x^4*(1-x)^3 + (slope00row5 y z)*x^5*(1-x)^2 + (slope00row6 y z)*x^6*(1-x) + (slope00row7 y z)*x^7:=by unfold slopeNum slope00row0 slope00row1 slope00row2 slope00row3 slope00row4 slope00row5 slope00row6 slope00row7;ring
 rw[e]
 have h0:=slope00row0Pos y z hy ky hz kz
 have h1:=slope00row1Pos y z hy ky hz kz
 have h2:=slope00row2Pos y z hy ky hz kz
 have h3:=slope00row3Pos y z hy ky hz kz
 have h4:=slope00row4Pos y z hy ky hz kz
 have h5:=slope00row5Pos y z hy ky hz kz
 have h6:=slope00row6Pos y z hy ky hz kz
 have h7:=slope00row7Pos y z hy ky hz kz
 positivity
theorem slopeBox(x y z:ℚ) (hx:0≤ x) (kx:x≤1) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ slope (A x y) (B x) (P x z) (boundary x):=by
 have pos:=uPos x hx kx
 have ni:0≤ slopeNum x y z:=by
  exact slopeCell00 x y z hx kx hy ky hz kz
 have eq:=slopeId x y z pos
 have nn:0<60*(U x)^3:=by positivity
 exact nonneg_of_mul_nonneg_left (eq.trans_ge ni) nn
private def budgetNum(x y z:ℚ):ℚ:=((9900000+z*(-34048000+z*(24696000+z*21952000)))+x*(((-25650000+z*(130048700+z*(-16419900+z*-40728800)))+y*(25380000+z*(-46216800+z*(-13406400+z*-19756800))))+x*(((37611000+z*(-19625260+z*(-20419980+z*-2965760)))+y*((-13945500+z*(-37953720+z*(3866940+z*40607280)))+y*(-2319840+z*(30980880+z*(599760+z*4939200)))))+x*(((28209600+z*(-74468184+z*(-4693032+z*29891616)))+y*((-17355600+z*(61982928+z*(15769944+z*-5452272)))+y*((1103382+z*(-17345799+z*(5073327+z*-11139660)))+y*(-7760448+z*(-4215456+z*(-1227744+z*-296352))))))+x*(((-60480+z*(-12823800+z*(8806680+z*2889600)))+y*((-6009120+z*(32071680+z*(8362440+z*-25812000)))+y*((-4714200+z*(-17915715+z*(-7319835+z*3591000)))+y*(4913460+z*(4751730+z*(1925910+z*727650))))))+x*(((-3655584+z*(7318092+z*(8696772+z*-9432480)))+y*((-759672+z*(-4882464+z*(-8556624+z*2561760)))+y*((2283066+z*(1924911+z*(-3177927+z*5734800)))+y*(798984+z*(373842+z*(-35586+z*-360990))))))+x*(((-942840+z*(2853060+z*(1552500+z*-2987520)))+y*((832140+z*(-3945240+z*(-7542180+z*7976880)))+y*((1240920+z*(2236275+z*(3821715+z*-1787400)))+y*(-811620+z*(-971730+z*(-651510+z*-271890))))))+x*(((-66960+z*(536208+z*(-1274976+z*688224)))+y*((440424+z*(-636336+z*(-294408+z*1093392)))+y*((-272160+z*(-37800+z*(1746576+z*-1636740)))+y*(-40824+z*(21654+z*(-103302+z*161622))))))+x*(((4320+z*(160800+z*(-754560+z*554880)))+y*((75600+z*(-278640+z*(1265760+z*-838080)))+y*((-142560+z*(36720+z*(-356400+z*54000)))+y*(58320+z*(65880+z*(50760+z*65880))))))+x*(((576+z*(42688+z*(-170496+z*124928)))+y*((4320+z*(-120096+z*(464832+z*-331776)))+y*((-12960+z*(95040+z*(-320544+z*198720)))+y*(7776+z*(-16416+z*(31968+z*-16416))))))+x*(((z*(5440+z*(-18240+z*12800)))+y*((z*(-20160+z*(66240+z*-46080)))+y*((z*(23760+z*(-62640+z*43200)))+y*(z*(-8640+z*(8640+z*-8640))))))+x*((z*(256+z*(-768+z*512)))+y*((z*(-1152+z*(3456+z*-2304)))+y*((z*(1728+z*(-4032+z*2880)))+y*(z*(-864+z*(864+z*-864)))))))))))))))))
private lemma budgetId(x y z:ℚ) (h:0< U x):
 budget (A x y) (B x) (P x z) (boundary x)*(54000*(U x)^4)=budgetNum x y z:=by
 simp only[budget,A,B,P,boundary,budgetNum]
 field_simp [h.ne']
 unfold U
 ring
private def budget00row0(y z:ℚ):ℚ:=
 ((9900000)*(1-z)^3 + (12676000)*z*(1-z)^2 + (1826000)*z^2*(1-z) + (1794000)*z^3)*(1-y)^3 +
 ((29700000)*(1-z)^3 + (38028000)*z*(1-z)^2 + (5478000)*z^2*(1-z) + (5382000)*z^3)*y*(1-y)^2 +
 ((29700000)*(1-z)^3 + (38028000)*z*(1-z)^2 + (5478000)*z^2*(1-z) + (5382000)*z^3)*y^2*(1-y) +
 ((9900000)*(1-z)^3 + (12676000)*z*(1-z)^2 + (1826000)*z^2*(1-z) + (1794000)*z^3)*y^3
private lemma budget00row0Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget00row0 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget00row0;positivity
private def budget00row1(y z:ℚ):ℚ:=
 ((96075000)*(1-z)^3 + (133473175)*z*(1-z)^2 + ((89165725/2:ℚ))*z^2*(1-z) + ((69646275/2:ℚ))*z^3)*(1-y)^3 +
 ((300915000)*(1-z)^3 + (426935325)*z*(1-z)^2 + ((294068775/2:ℚ))*z^2*(1-z) + ((205389225/2:ℚ))*z^3)*y*(1-y)^2 +
 ((313605000)*(1-z)^3 + (453451125)*z*(1-z)^2 + ((320640375/2:ℚ))*z^2*(1-z) + ((201839625/2:ℚ))*z^3)*y^2*(1-y) +
 ((108765000)*(1-z)^3 + (159988975)*z*(1-z)^2 + ((115737325/2:ℚ))*z^2*(1-z) + ((66096675/2:ℚ))*z^3)*y^3
private lemma budget00row1Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget00row1 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget00row1;positivity
private def budget00row2(y z:ℚ):ℚ:=
 ((425652750)*(1-z)^3 + ((1326613685/2:ℚ))*z*(1-z)^2 + ((1469697245/4:ℚ))*z^2*(1-z) + ((1020568155/4:ℚ))*z^3)*(1-y)^3 +
 ((1400371875)*(1-z)^3 + ((4479750375/2:ℚ))*z*(1-z)^2 + ((2430850125/2:ℚ))*z^2*(1-z) + ((1481916375/2:ℚ))*z^3)*y*(1-y)^2 +
 ((1523205540)*(1-z)^3 + ((4983925155/2:ℚ))*z*(1-z)^2 + ((5338480065/4:ℚ))*z^2*(1-z) + ((2879898975/4:ℚ))*z^3)*y^2*(1-y) +
 ((548486415)*(1-z)^3 + ((1830788465/2:ℚ))*z*(1-z)^2 + (486619265)*z^2*(1-z) + (234158595)*z^3)*y^3
private lemma budget00row2Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget00row2 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget00row2;positivity
private def budget00row3(y z:ℚ):ℚ:=
 ((1144525950)*(1-z)^3 + (2060933046)*z*(1-z)^2 + ((3206006817/2:ℚ))*z^2*(1-z) + (1024439499)*z^3)*(1-y)^3 +
 ((3971081025)*(1-z)^3 + (7236545661)*z*(1-z)^2 + (5231250711)*z^2*(1-z) + ((11740340961/4:ℚ))*z^3)*y*(1-y)^2 +
 (((18014009931/4:ℚ))*(1-z)^3 + ((132941062557/16:ℚ))*z*(1-z)^2 + ((182600982603/32:ℚ))*z^2*(1-z) + ((90472020579/32:ℚ))*z^3)*y^2*(1-y) +
 (((6703909407/4:ℚ))*(1-z)^3 + ((50080482573/16:ℚ))*z*(1-z)^2 + ((66385853979/32:ℚ))*z^2*(1-z) + ((29290508235/32:ℚ))*z^3)*y^3
private lemma budget00row3Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget00row3 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget00row3;positivity
private def budget00row4(y z:ℚ):ℚ:=
 ((2094704820)*(1-z)^3 + ((17766827817/4:ℚ))*z*(1-z)^2 + ((34747522719/8:ℚ))*z^2*(1-z) + ((20775318021/8:ℚ))*z^3)*(1-y)^3 +
 ((7663673790)*(1-z)^3 + ((63753987267/4:ℚ))*z*(1-z)^2 + ((55720290807/4:ℚ))*z^2*(1-z) + ((29413213263/4:ℚ))*z^3)*y*(1-y)^2 +
 (((18046326609/2:ℚ))*(1-z)^3 + ((595899024597/32:ℚ))*z*(1-z)^2 + ((962078767713/64:ℚ))*z^2*(1-z) + ((450090839619/64:ℚ))*z^3)*y^2*(1-y) +
 (((13786963911/4:ℚ))*(1-z)^3 + ((227223531183/32:ℚ))*z*(1-z)^2 + ((346834751799/64:ℚ))*z^2*(1-z) + ((72529920315/32:ℚ))*z^3)*y^3
private lemma budget00row4Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget00row4 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget00row4;positivity
private def budget00row5(y z:ℚ):ℚ:=
 ((2768973903)*(1-z)^3 + ((110885040735/16:ℚ))*z*(1-z)^2 + ((251673404289/32:ℚ))*z^2*(1-z) + ((142144924239/32:ℚ))*z^3)*(1-y)^3 +
 (((42462275517/4:ℚ))*(1-z)^3 + ((400118401665/16:ℚ))*z*(1-z)^2 + ((793100160099/32:ℚ))*z^2*(1-z) + ((398456843409/32:ℚ))*z^3)*y*(1-y)^2 +
 (((206037922077/16:ℚ))*(1-z)^3 + ((1879959834693/64:ℚ))*z*(1-z)^2 + ((3382107298983/128:ℚ))*z^2*(1-z) + ((1515103782597/128:ℚ))*z^3)*y^2*(1-y) +
 (((80092611081/16:ℚ))*(1-z)^3 + ((717823661451/64:ℚ))*z*(1-z)^2 + ((1205073770505/128:ℚ))*z^2*(1-z) + ((242862523029/64:ℚ))*z^3)*y^3
private lemma budget00row5Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget00row5 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget00row5;positivity
private def budget00row6(y z:ℚ):ℚ:=
 (((21786673329/8:ℚ))*(1-z)^3 + ((253457243241/32:ℚ))*z*(1-z)^2 + ((629793255885/64:ℚ))*z^2*(1-z) + ((338194495251/64:ℚ))*z^3)*(1-y)^3 +
 (((172785498273/16:ℚ))*(1-z)^3 + ((908062695351/32:ℚ))*z*(1-z)^2 + ((976097027745/32:ℚ))*z^2*(1-z) + ((470012171103/32:ℚ))*z^3)*y*(1-y)^2 +
 (((26714187153/2:ℚ))*(1-z)^3 + ((4248922570839/128:ℚ))*z*(1-z)^2 + ((8221095916803/256:ℚ))*z^2*(1-z) + ((3555575901585/256:ℚ))*z^3)*y^2*(1-y) +
 (((20934388035/4:ℚ))*(1-z)^3 + ((1610683854549/128:ℚ))*z*(1-z)^2 + ((2888497842081/256:ℚ))*z^2*(1-z) + ((566318317113/128:ℚ))*z^3)*y^3
private lemma budget00row6Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget00row6 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget00row6;positivity
private def budget00row7(y z:ℚ):ℚ:=
 (((4006820925/2:ℚ))*(1-z)^3 + ((210328789641/32:ℚ))*z*(1-z)^2 + ((548896344207/64:ℚ))*z^2*(1-z) + ((281556536139/64:ℚ))*z^3)*(1-y)^3 +
 ((8070554043)*(1-z)^3 + ((741762934119/32:ℚ))*z*(1-z)^2 + ((1676066367663/64:ℚ))*z^2*(1-z) + ((388586538513/32:ℚ))*z^3)*y*(1-y)^2 +
 (((160932944421/16:ℚ))*(1-z)^3 + ((3432596527485/128:ℚ))*z*(1-z)^2 + ((6970210950393/256:ℚ))*z^2*(1-z) + ((1462940030349/128:ℚ))*z^3)*y^2*(1-y) +
 (((62949128265/16:ℚ))*(1-z)^3 + ((641671225509/64:ℚ))*z*(1-z)^2 + ((301336935249/32:ℚ))*z^2*(1-z) + ((1850046241131/512:ℚ))*z^3)*y^3
private lemma budget00row7Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget00row7 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget00row7;positivity
private def budget00row8(y z:ℚ):ℚ:=
 (((8633854125/8:ℚ))*(1-z)^3 + (3851984883)*z*(1-z)^2 + ((164143783641/32:ℚ))*z^2*(1-z) + ((80716863591/32:ℚ))*z^3)*(1-y)^3 +
 (((69322798917/16:ℚ))*(1-z)^3 + ((425793589263/32:ℚ))*z*(1-z)^2 + ((494511175503/32:ℚ))*z^2*(1-z) + ((221569097625/32:ℚ))*z^3)*y*(1-y)^2 +
 (((43023688299/8:ℚ))*(1-z)^3 + ((969781340403/64:ℚ))*z*(1-z)^2 + ((2031182967123/128:ℚ))*z^2*(1-z) + ((415311064911/64:ℚ))*z^3)*y^2*(1-y) +
 (((16650515439/8:ℚ))*(1-z)^3 + ((88954285197/16:ℚ))*z*(1-z)^2 + (5394867495)*z^2*(1-z) + ((520617943557/256:ℚ))*z^3)*y^3
private lemma budget00row8Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget00row8 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget00row8;positivity
private def budget00row9(y z:ℚ):ℚ:=
 (((1610657037/4:ℚ))*(1-z)^3 + ((12076989331/8:ℚ))*z*(1-z)^2 + ((16098908111/8:ℚ))*z^2*(1-z) + ((3805533501/4:ℚ))*z^3)*(1-y)^3 +
 (((12677577381/8:ℚ))*(1-z)^3 + ((81540822309/16:ℚ))*z*(1-z)^2 + ((47922988227/8:ℚ))*z^2*(1-z) + ((41608242423/16:ℚ))*z^3)*y*(1-y)^2 +
 (((3878894169/2:ℚ))*(1-z)^3 + ((91132723941/16:ℚ))*z*(1-z)^2 + ((194458554159/32:ℚ))*z^2*(1-z) + ((77683178799/32:ℚ))*z^3)*y^2*(1-y) +
 (((1473896025/2:ℚ))*(1-z)^3 + ((16347783181/8:ℚ))*z*(1-z)^2 + ((64910593103/32:ℚ))*z^2*(1-z) + ((6025972467/8:ℚ))*z^3)*y^3
private lemma budget00row9Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget00row9 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget00row9;positivity
private def budget00row10(y z:ℚ):ℚ:=
 ((92696769)*(1-z)^3 + ((709274533/2:ℚ))*z*(1-z)^2 + (467302726)*z^2*(1-z) + ((425808801/2:ℚ))*z^3)*(1-y)^3 +
 (((707131161/2:ℚ))*(1-z)^3 + ((4677924669/4:ℚ))*z*(1-z)^2 + (1376348853)*z^2*(1-z) + ((2320721073/4:ℚ))*z^3)*y*(1-y)^2 +
 ((423376929)*(1-z)^3 + ((2561175849/2:ℚ))*z*(1-z)^2 + (1379599122)*z^2*(1-z) + (539559432)*z^3)*y^2*(1-y) +
 ((156983148)*(1-z)^3 + ((1792394423/4:ℚ))*z*(1-z)^2 + (451725760)*z^2*(1-z) + (165569130)*z^3)*y^3
private lemma budget00row10Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget00row10 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget00row10;positivity
private def budget00row11(y z:ℚ):ℚ:=
 ((9870696)*(1-z)^3 + (37731188)*z*(1-z)^2 + (48757192)*z^2*(1-z) + (21450396)*z^3)*(1-y)^3 +
 ((36263700)*(1-z)^3 + (121615890)*z*(1-z)^2 + (142255344)*z^2*(1-z) + (58337730)*z^3)*y*(1-y)^2 +
 ((42266664)*(1-z)^3 + (130368480)*z*(1-z)^2 + (140920230)*z^2*(1-z) + (54052218)*z^3)*y^2*(1-y) +
 ((15222906)*(1-z)^3 + (44414984)*z*(1-z)^2 + (45225520)*z^2*(1-z) + (16385664)*z^3)*y^3
private lemma budget00row11Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget00row11 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget00row11;positivity
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma budgetCell00(x y z:ℚ) (hx:0≤ x) (kx:x≤1) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):
 0≤ budgetNum ((x+0)/2) y ((z+0)/2):=by
 have ux:0≤1-x:=by linarith
 have e:budgetNum ((x+0)/2) y ((z+0)/2)=(budget00row0 y z)*(1-x)^11 + (budget00row1 y z)*x*(1-x)^10 + (budget00row2 y z)*x^2*(1-x)^9 + (budget00row3 y z)*x^3*(1-x)^8 + (budget00row4 y z)*x^4*(1-x)^7 + (budget00row5 y z)*x^5*(1-x)^6 + (budget00row6 y z)*x^6*(1-x)^5 + (budget00row7 y z)*x^7*(1-x)^4 + (budget00row8 y z)*x^8*(1-x)^3 + (budget00row9 y z)*x^9*(1-x)^2 + (budget00row10 y z)*x^10*(1-x) + (budget00row11 y z)*x^11:=by unfold budgetNum budget00row0 budget00row1 budget00row2 budget00row3 budget00row4 budget00row5 budget00row6 budget00row7 budget00row8 budget00row9 budget00row10 budget00row11;ring
 rw[e]
 have h0:=budget00row0Pos y z hy ky hz kz
 have h1:=budget00row1Pos y z hy ky hz kz
 have h2:=budget00row2Pos y z hy ky hz kz
 have h3:=budget00row3Pos y z hy ky hz kz
 have h4:=budget00row4Pos y z hy ky hz kz
 have h5:=budget00row5Pos y z hy ky hz kz
 have h6:=budget00row6Pos y z hy ky hz kz
 have h7:=budget00row7Pos y z hy ky hz kz
 have h8:=budget00row8Pos y z hy ky hz kz
 have h9:=budget00row9Pos y z hy ky hz kz
 have h10:=budget00row10Pos y z hy ky hz kz
 have h11:=budget00row11Pos y z hy ky hz kz
 positivity
private def budget01row0(y z:ℚ):ℚ:=
 ((1794000)*(1-z)^3 + (8938000)*z*(1-z)^2 + (26900000)*z^2*(1-z) + (22500000)*z^3)*(1-y)^3 +
 ((5382000)*(1-z)^3 + (26814000)*z*(1-z)^2 + (80700000)*z^2*(1-z) + (67500000)*z^3)*y*(1-y)^2 +
 ((5382000)*(1-z)^3 + (26814000)*z*(1-z)^2 + (80700000)*z^2*(1-z) + (67500000)*z^3)*y^2*(1-y) +
 ((1794000)*(1-z)^3 + (8938000)*z*(1-z)^2 + (26900000)*z^2*(1-z) + (22500000)*z^3)*y^3
private lemma budget01row0Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget01row0 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget01row0;positivity
private def budget01row1(y z:ℚ):ℚ:=
 (((69646275/2:ℚ))*(1-z)^3 + ((328711925/2:ℚ))*z*(1-z)^2 + (373019375)*z^2*(1-z) + (271125000)*z^3)*(1-y)^3 +
 (((205389225/2:ℚ))*(1-z)^3 + ((938266575/2:ℚ))*z*(1-z)^2 + (1071133125)*z^2*(1-z) + (786375000)*z^3)*y*(1-y)^2 +
 (((201839625/2:ℚ))*(1-z)^3 + ((890397375/2:ℚ))*z*(1-z)^2 + (1023208125)*z^2*(1-z) + (759375000)*z^3)*y^2*(1-y) +
 (((66096675/2:ℚ))*(1-z)^3 + ((280842725/2:ℚ))*z*(1-z)^2 + (325094375)*z^2*(1-z) + (244125000)*z^3)*y^3
private lemma budget01row1Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget01row1 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget01row1;positivity
private def budget01row2(y z:ℚ):ℚ:=
 (((1020568155/4:ℚ))*(1-z)^3 + ((4653711685/4:ℚ))*z*(1-z)^2 + ((4510628125/2:ℚ))*z^2*(1-z) + (1472400000)*z^3)*(1-y)^3 +
 (((1481916375/2:ℚ))*(1-z)^3 + ((6460648125/2:ℚ))*z*(1-z)^2 + ((12539346375/2:ℚ))*z^2*(1-z) + (4145343750)*z^3)*y*(1-y)^2 +
 (((2879898975/4:ℚ))*(1-z)^3 + ((11940913785/4:ℚ))*z*(1-z)^2 + ((11586358875/2:ℚ))*z^2*(1-z) + (3882037500)*z^3)*y^2*(1-y) +
 ((234158595)*(1-z)^3 + (918332305)*z*(1-z)^2 + ((3557640625/2:ℚ))*z^2*(1-z) + (1209093750)*z^3)*y^3
private lemma budget01row2Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget01row2 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget01row2;positivity
private def budget01row3(y z:ℚ):ℚ:=
 ((1024439499)*(1-z)^3 + ((9087267171/2:ℚ))*z*(1-z)^2 + (7942193400)*z^2*(1-z) + (4760842500)*z^3)*(1-y)^3 +
 (((11740340961/4:ℚ))*(1-z)^3 + ((24758521461/2:ℚ))*z*(1-z)^2 + (21532565700)*z^2*(1-z) + (13057689375)*z^3)*y*(1-y)^2 +
 (((90472020579/32:ℚ))*(1-z)^3 + ((360231140871/32:ℚ))*z*(1-z)^2 + ((310571220825/16:ℚ))*z^2*(1-z) + ((47628050625/4:ℚ))*z^3)*y^2*(1-y) +
 (((29290508235/32:ℚ))*(1-z)^3 + ((109357195431/32:ℚ))*z*(1-z)^2 + ((93051824025/16:ℚ))*z^2*(1-z) + ((14433913125/4:ℚ))*z^3)*y^3
private lemma budget01row3Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget01row3 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget01row3;positivity
private def budget01row4(y z:ℚ):ℚ:=
 (((20775318021/8:ℚ))*(1-z)^3 + ((89904385407/8:ℚ))*z*(1-z)^2 + ((72923690505/4:ℚ))*z^2*(1-z) + (10190265750)*z^3)*(1-y)^3 +
 (((29413213263/4:ℚ))*(1-z)^3 + ((120758988771/4:ℚ))*z*(1-z)^2 + ((193831383195/4:ℚ))*z^2*(1-z) + ((54638911125/2:ℚ))*z^3)*y*(1-y)^2 +
 (((450090839619/64:ℚ))*(1-z)^3 + ((1738466270001/64:ℚ))*z*(1-z)^2 + ((1372286526885/32:ℚ))*z^2*(1-z) + ((194815661625/8:ℚ))*z^3)*y^2*(1-y) +
 (((72529920315/32:ℚ))*(1-z)^3 + ((523524291981/64:ℚ))*z*(1-z)^2 + ((403913071365/32:ℚ))*z^2*(1-z) + ((14420075625/2:ℚ))*z^3)*y^3
private lemma budget01row4Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget01row4 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget01row4;positivity
private def budget01row5(y z:ℚ):ℚ:=
 (((142144924239/32:ℚ))*(1-z)^3 + ((601196141145/32:ℚ))*z*(1-z)^2 + ((460407777591/16:ℚ))*z^2*(1-z) + ((30337423425/2:ℚ))*z^3)*(1-y)^3 +
 (((398456843409/32:ℚ))*(1-z)^3 + ((1597640900355/32:ℚ))*z*(1-z)^2 + ((1204659141921/16:ℚ))*z^2*(1-z) + ((159503688675/4:ℚ))*z^3)*y*(1-y)^2 +
 (((1515103782597/128:ℚ))*(1-z)^3 + ((5708515396599/128:ℚ))*z*(1-z)^2 + ((4206367932309/64:ℚ))*z^2*(1-z) + ((557992128375/16:ℚ))*z^3)*y^2*(1-y) +
 (((242862523029/64:ℚ))*(1-z)^3 + ((1709276505843/128:ℚ))*z*(1-z)^2 + ((1222026396789/64:ℚ))*z^2*(1-z) + ((81003690225/8:ℚ))*z^3)*y^3
private lemma budget01row5Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget01row5 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget01row5;positivity
private def budget01row6(y z:ℚ):ℚ:=
 (((338194495251/64:ℚ))*(1-z)^3 + ((1399373715621/64:ℚ))*z*(1-z)^2 + ((1023037702977/32:ℚ))*z^2*(1-z) + (16029976950)*z^3)*(1-y)^3 +
 (((470012171103/32:ℚ))*(1-z)^3 + ((1843975998873/32:ℚ))*z*(1-z)^2 + ((2643820637607/32:ℚ))*z^2*(1-z) + (41445739125)*z^3)*y*(1-y)^2 +
 (((3555575901585/256:ℚ))*(1-z)^3 + ((13112359492707/256:ℚ))*z*(1-z)^2 + ((9140186146743/128:ℚ))*z^2*(1-z) + ((1142062234155/32:ℚ))*z^3)*y^2*(1-y) +
 (((566318317113/128:ℚ))*(1-z)^3 + ((3907321963275/256:ℚ))*z*(1-z)^2 + ((2629507975743/128:ℚ))*z^2*(1-z) + ((81563634045/8:ℚ))*z^3)*y^3
private lemma budget01row6Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget01row6 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget01row6;positivity
private def budget01row7(y z:ℚ):ℚ:=
 (((281556536139/64:ℚ))*(1-z)^3 + ((1140442872627/64:ℚ))*z*(1-z)^2 + ((801875318061/32:ℚ))*z^2*(1-z) + ((24061368789/2:ℚ))*z^3)*(1-y)^3 +
 (((388586538513/32:ℚ))*(1-z)^3 + ((2986972094493/64:ℚ))*z*(1-z)^2 + ((2052668660949/32:ℚ))*z^2*(1-z) + ((122728463955/4:ℚ))*z^3)*y*(1-y)^2 +
 (((1462940030349/128:ℚ))*(1-z)^3 + ((10585069413795/256:ℚ))*z*(1-z)^2 + ((7047454990887/128:ℚ))*z^2*(1-z) + ((417603480201/16:ℚ))*z^3)*y^2*(1-y) +
 (((1850046241131/512:ℚ))*(1-z)^3 + ((3139443241401/256:ℚ))*z*(1-z)^2 + ((2012090210427/128:ℚ))*z^2*(1-z) + ((470896697097/64:ℚ))*z^3)*y^3
private lemma budget01row7Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget01row7 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget01row7;positivity
private def budget01row8(y z:ℚ):ℚ:=
 (((80716863591/32:ℚ))*(1-z)^3 + ((320157397905/32:ℚ))*z*(1-z)^2 + ((27205671549/2:ℚ))*z^2*(1-z) + (6285980943)*z^3)*(1-y)^3 +
 (((221569097625/32:ℚ))*(1-z)^3 + ((834903410247/32:ℚ))*z*(1-z)^2 + ((1106578058751/32:ℚ))*z^2*(1-z) + (15857801865)*z^3)*y*(1-y)^2 +
 (((415311064911/64:ℚ))*(1-z)^3 + ((2952549811809/128:ℚ))*z*(1-z)^2 + ((1891148185089/64:ℚ))*z^2*(1-z) + ((26734242483/2:ℚ))*z^3)*y^2*(1-y) +
 (((520617943557/256:ℚ))*(1-z)^3 + ((871310791311/128:ℚ))*z*(1-z)^2 + ((536584892739/64:ℚ))*z^2*(1-z) + ((119289983229/32:ℚ))*z^3)*y^3
private lemma budget01row8Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget01row8 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget01row8;positivity
private def budget01row9(y z:ℚ):ℚ:=
 (((3805533501/4:ℚ))*(1-z)^3 + ((29567493901/8:ℚ))*z*(1-z)^2 + ((39014160911/8:ℚ))*z^2*(1-z) + (2178196020)*z^3)*(1-y)^3 +
 (((41608242423/16:ℚ))*(1-z)^3 + ((38450869521/4:ℚ))*z*(1-z)^2 + ((197455825569/16:ℚ))*z^2*(1-z) + (5450532714)*z^3)*y*(1-y)^2 +
 (((77683178799/32:ℚ))*(1-z)^3 + ((271640518635/32:ℚ))*z*(1-z)^2 + ((168314688417/16:ℚ))*z^2*(1-z) + (4565618838)*z^3)*y^2*(1-y) +
 (((6025972467/8:ℚ))*(1-z)^3 + ((79712746105/32:ℚ))*z*(1-z)^2 + ((11874429841/4:ℚ))*z^2*(1-z) + ((10097168895/8:ℚ))*z^3)*y^3
private lemma budget01row9Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget01row9 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget01row9;positivity
private def budget01row10(y z:ℚ):ℚ:=
 (((425808801/2:ℚ))*(1-z)^3 + (810123677)*z*(1-z)^2 + ((2080558337/2:ℚ))*z^2*(1-z) + (450602064)*z^3)*(1-y)^3 +
 (((2320721073/4:ℚ))*(1-z)^3 + ((4209465513/2:ℚ))*z*(1-z)^2 + ((10504995897/4:ℚ))*z^2*(1-z) + (1121443488)*z^3)*y*(1-y)^2 +
 ((539559432)*(1-z)^3 + (1857757470)*z*(1-z)^2 + ((4473809241/2:ℚ))*z^2*(1-z) + (935877888)*z^3)*y^2*(1-y) +
 ((165569130)*(1-z)^3 + (541689020)*z*(1-z)^2 + ((2512100503/4:ℚ))*z^2*(1-z) + ((513728127/2:ℚ))*z^3)*y^3
private lemma budget01row10Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget01row10 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget01row10;positivity
private def budget01row11(y z:ℚ):ℚ:=
 ((21450396)*(1-z)^3 + (79945184)*z*(1-z)^2 + (100107172)*z^2*(1-z) + (42166080)*z^3)*(1-y)^3 +
 ((58337730)*(1-z)^3 + (207771036)*z*(1-z)^2 + (252647274)*z^2*(1-z) + (104648544)*z^3)*y*(1-y)^2 +
 ((54052218)*(1-z)^3 + (183393078)*z*(1-z)^2 + (215314176)*z^2*(1-z) + (87207120)*z^3)*y^2*(1-y) +
 ((16385664)*(1-z)^3 + (53088464)*z*(1-z)^2 + (60140872)*z^2*(1-z) + (23790294)*z^3)*y^3
private lemma budget01row11Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget01row11 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget01row11;positivity
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma budgetCell01(x y z:ℚ) (hx:0≤ x) (kx:x≤1) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):
 0≤ budgetNum ((x+0)/2) y ((z+1)/2):=by
 have ux:0≤1-x:=by linarith
 have e:budgetNum ((x+0)/2) y ((z+1)/2)=(budget01row0 y z)*(1-x)^11 + (budget01row1 y z)*x*(1-x)^10 + (budget01row2 y z)*x^2*(1-x)^9 + (budget01row3 y z)*x^3*(1-x)^8 + (budget01row4 y z)*x^4*(1-x)^7 + (budget01row5 y z)*x^5*(1-x)^6 + (budget01row6 y z)*x^6*(1-x)^5 + (budget01row7 y z)*x^7*(1-x)^4 + (budget01row8 y z)*x^8*(1-x)^3 + (budget01row9 y z)*x^9*(1-x)^2 + (budget01row10 y z)*x^10*(1-x) + (budget01row11 y z)*x^11:=by unfold budgetNum budget01row0 budget01row1 budget01row2 budget01row3 budget01row4 budget01row5 budget01row6 budget01row7 budget01row8 budget01row9 budget01row10 budget01row11;ring
 rw[e]
 have h0:=budget01row0Pos y z hy ky hz kz
 have h1:=budget01row1Pos y z hy ky hz kz
 have h2:=budget01row2Pos y z hy ky hz kz
 have h3:=budget01row3Pos y z hy ky hz kz
 have h4:=budget01row4Pos y z hy ky hz kz
 have h5:=budget01row5Pos y z hy ky hz kz
 have h6:=budget01row6Pos y z hy ky hz kz
 have h7:=budget01row7Pos y z hy ky hz kz
 have h8:=budget01row8Pos y z hy ky hz kz
 have h9:=budget01row9Pos y z hy ky hz kz
 have h10:=budget01row10Pos y z hy ky hz kz
 have h11:=budget01row11Pos y z hy ky hz kz
 positivity
private def budget10row0(y z:ℚ):ℚ:=
 ((9870696)*(1-z)^3 + (37731188)*z*(1-z)^2 + (48757192)*z^2*(1-z) + (21450396)*z^3)*(1-y)^3 +
 ((36263700)*(1-z)^3 + (121615890)*z*(1-z)^2 + (142255344)*z^2*(1-z) + (58337730)*z^3)*y*(1-y)^2 +
 ((42266664)*(1-z)^3 + (130368480)*z*(1-z)^2 + (140920230)*z^2*(1-z) + (54052218)*z^3)*y^2*(1-y) +
 ((15222906)*(1-z)^3 + (44414984)*z*(1-z)^2 + (45225520)*z^2*(1-z) + (16385664)*z^3)*y^3
private lemma budget10row0Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget10row0 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget10row0;positivity
private def budget10row1(y z:ℚ):ℚ:=
 ((124458543)*(1-z)^3 + ((950897739/2:ℚ))*z*(1-z)^2 + (605355498)*z^2*(1-z) + ((518008623/2:ℚ))*z^3)*(1-y)^3 +
 (((888471639/2:ℚ))*(1-z)^3 + ((6024273651/4:ℚ))*z*(1-z)^2 + (1753268715)*z^2*(1-z) + ((2812999167/4:ℚ))*z^3)*y*(1-y)^2 +
 ((506489679)*(1-z)^3 + ((3175037271/2:ℚ))*z*(1-z)^2 + (1720645938)*z^2*(1-z) + (649589364)*z^3)*y^2*(1-y) +
 ((177920784)*(1-z)^3 + ((2116124169/4:ℚ))*z*(1-z)^2 + (543235680)*z^2*(1-z) + (194915478)*z^3)*y^3
private lemma budget10row1Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget10row1 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget10row1;positivity
private def budget10row2(y z:ℚ):ℚ:=
 (((2881127997/4:ℚ))*(1-z)^3 + ((21741917571/8:ℚ))*z*(1-z)^2 + ((27143129871/8:ℚ))*z^2*(1-z) + ((5649529941/4:ℚ))*z^3)*(1-y)^3 +
 (((19931196501/8:ℚ))*(1-z)^3 + ((135394781589/16:ℚ))*z*(1-z)^2 + ((78076577187/8:ℚ))*z^2*(1-z) + ((61299366183/16:ℚ))*z^3)*y*(1-y)^2 +
 (((5541149169/2:ℚ))*(1-z)^3 + ((140241637701/16:ℚ))*z*(1-z)^2 + ((303593535279/32:ℚ))*z^2*(1-z) + ((112892757039/32:ℚ))*z^3)*y^2*(1-y) +
 (((1892648745/2:ℚ))*(1-z)^3 + ((22822378101/8:ℚ))*z*(1-z)^2 + ((94193767503/32:ℚ))*z^2*(1-z) + ((8373680307/8:ℚ))*z^3)*y^3
private lemma budget10row2Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget10row2 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget10row2;positivity
private def budget10row3(y z:ℚ):ℚ:=
 (((20101001607/8:ℚ))*(1-z)^3 + ((37166805207/4:ℚ))*z*(1-z)^2 + ((362817688671/32:ℚ))*z^2*(1-z) + ((147015340713/32:ℚ))*z^3)*(1-y)^3 +
 (((134690458959/16:ℚ))*(1-z)^3 + ((910519684101/32:ℚ))*z*(1-z)^2 + ((1037040314121/32:ℚ))*z^2*(1-z) + ((398674999683/32:ℚ))*z^3)*y*(1-y)^2 +
 (((72929885949/8:ℚ))*(1-z)^3 + ((1852931083509/64:ℚ))*z*(1-z)^2 + ((3993751222245/128:ℚ))*z^2*(1-z) + ((731890091853/64:ℚ))*z^3)*y^2*(1-y) +
 (((24168152601/8:ℚ))*(1-z)^3 + ((147086386839/16:ℚ))*z*(1-z)^2 + ((152070251607/16:ℚ))*z^2*(1-z) + ((857960265915/256:ℚ))*z^3)*y^3
private lemma budget10row3Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget10row3 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget10row3;positivity
private def budget10row4(y z:ℚ):ℚ:=
 (((11695464369/2:ℚ))*(1-z)^3 + ((675063081801/32:ℚ))*z*(1-z)^2 + ((1607188246767/64:ℚ))*z^2*(1-z) + ((634237537131/64:ℚ))*z^3)*(1-y)^3 +
 ((18993526704)*(1-z)^3 + ((2034581647383/32:ℚ))*z*(1-z)^2 + ((4567043505231/64:ℚ))*z^2*(1-z) + ((860259814497/32:ℚ))*z^3)*y*(1-y)^2 +
 (((320279146821/16:ℚ))*(1-z)^3 + ((8134080975261/128:ℚ))*z*(1-z)^2 + ((17417386657305/256:ℚ))*z^2*(1-z) + ((3148084950381/128:ℚ))*z^3)*y^2*(1-y) +
 (((102830800617/16:ℚ))*(1-z)^3 + ((1258776253413/64:ℚ))*z*(1-z)^2 + ((650578696641/32:ℚ))*z^2*(1-z) + ((3641444156619/512:ℚ))*z^3)*y^3
private lemma budget10row4Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget10row4 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget10row4;positivity
private def budget10row5(y z:ℚ):ℚ:=
 (((76064500791/8:ℚ))*(1-z)^3 + ((1068152687253/32:ℚ))*z*(1-z)^2 + ((2478384730917/64:ℚ))*z^2*(1-z) + ((953003371239/64:ℚ))*z^3)*(1-y)^3 +
 (((479804173839/16:ℚ))*(1-z)^3 + ((3171004633755/32:ℚ))*z*(1-z)^2 + ((437796968931/4:ℚ))*z^2*(1-z) + ((1293835818591/32:ℚ))*z^3)*y*(1-y)^2 +
 (((246079332207/8:ℚ))*(1-z)^3 + ((12453731766495/128:ℚ))*z*(1-z)^2 + ((26451437294331/256:ℚ))*z^2*(1-z) + ((9436361735835/256:ℚ))*z^3)*y^2*(1-y) +
 (((76486428009/8:ℚ))*(1-z)^3 + ((3754971126711/128:ℚ))*z*(1-z)^2 + ((7747723335375/256:ℚ))*z^2*(1-z) + ((2689934528331/256:ℚ))*z^3)*y^3
private lemma budget10row5Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget10row5 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget10row5;positivity
private def budget10row6(y z:ℚ):ℚ:=
 (((22001505039/2:ℚ))*(1-z)^3 + ((600797683107/16:ℚ))*z*(1-z)^2 + ((1358091320553/32:ℚ))*z^2*(1-z) + ((509137031403/32:ℚ))*z^3)*(1-y)^3 +
 (((67512711141/2:ℚ))*(1-z)^3 + ((1758199287645/16:ℚ))*z*(1-z)^2 + ((3819217251789/32:ℚ))*z^2*(1-z) + ((1384459897905/32:ℚ))*z^3)*y*(1-y)^2 +
 (((539490379617/16:ℚ))*(1-z)^3 + ((6784472305917/64:ℚ))*z*(1-z)^2 + ((14278384408239/128:ℚ))*z^2*(1-z) + ((5029767035811/128:ℚ))*z^3)*y^2*(1-y) +
 (((162282483693/16:ℚ))*(1-z)^3 + ((1991957316273/64:ℚ))*z*(1-z)^2 + ((4096528891155/128:ℚ))*z^2*(1-z) + ((1411981493733/128:ℚ))*z^3)*y^3
private lemma budget10row6Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget10row6 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget10row6;positivity
private def budget10row7(y z:ℚ):ℚ:=
 (((18092506437/2:ℚ))*(1-z)^3 + (30026095011)*z*(1-z)^2 + ((264537921303/8:ℚ))*z^2*(1-z) + ((96744064203/8:ℚ))*z^3)*(1-y)^3 +
 (((108247561731/4:ℚ))*(1-z)^3 + (86683527405)*z*(1-z)^2 + ((1480867662015/16:ℚ))*z^2*(1-z) + ((527126960979/16:ℚ))*z^3)*y*(1-y)^2 +
 (((210749561721/8:ℚ))*(1-z)^3 + ((2629766222217/32:ℚ))*z*(1-z)^2 + ((5480236845243/64:ℚ))*z^2*(1-z) + ((1907317956627/64:ℚ))*z^3)*y^2*(1-y) +
 (((61354642563/8:ℚ))*(1-z)^3 + ((751654043145/32:ℚ))*z*(1-z)^2 + ((1539102975543/64:ℚ))*z^2*(1-z) + ((526783785687/64:ℚ))*z^3)*y^3
private lemma budget10row7Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget10row7 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget10row7;positivity
private def budget10row8(y z:ℚ):ℚ:=
 ((5177796858)*(1-z)^3 + (16724369538)*z*(1-z)^2 + ((35910787131/2:ℚ))*z^2*(1-z) + ((12819058947/2:ℚ))*z^3)*(1-y)^3 +
 ((15129620073)*(1-z)^3 + (47662207353)*z*(1-z)^2 + (50031056403)*z^2*(1-z) + (17500063446)*z^3)*y*(1-y)^2 +
 (((57466755801/4:ℚ))*(1-z)^3 + ((710677422621/16:ℚ))*z*(1-z)^2 + ((1465921021671/32:ℚ))*z^2*(1-z) + ((504337778001/32:ℚ))*z^3)*y^2*(1-y) +
 (((16195992525/4:ℚ))*(1-z)^3 + ((197712579159/16:ℚ))*z*(1-z)^2 + ((402763656501/32:ℚ))*z^2*(1-z) + ((8557217055/2:ℚ))*z^3)*y^3
private lemma budget10row8Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget10row8 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget10row8;positivity
private def budget10row9(y z:ℚ):ℚ:=
 ((1963733544)*(1-z)^3 + (6179674680)*z*(1-z)^2 + (6472754550)*z^2*(1-z) + (2256813414)*z^3)*(1-y)^3 +
 ((5614693848)*(1-z)^3 + (17395126812)*z*(1-z)^2 + (17956978047)*z^2*(1-z) + (6176545083)*z^3)*y*(1-y)^2 +
 (((10411460631/2:ℚ))*(1-z)^3 + (15938880057)*z*(1-z)^2 + ((130151692053/8:ℚ))*z^2*(1-z) + ((44286494121/8:ℚ))*z^3)*y^2*(1-y) +
 (((2841811857/2:ℚ))*(1-z)^3 + (4315537116)*z*(1-z)^2 + ((34963680537/8:ℚ))*z^2*(1-z) + ((11806631037/8:ℚ))*z^3)*y^3
private lemma budget10row9Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget10row9 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget10row9;positivity
private def budget10row10(y z:ℚ):ℚ:=
 ((444048480)*(1-z)^3 + (1363323312)*z*(1-z)^2 + (1394501184)*z^2*(1-z) + (475226352)*z^3)*(1-y)^3 +
 ((1244280528)*(1-z)^3 + (3792362976)*z*(1-z)^2 + (3851884368)*z^2*(1-z) + (1303801920)*z^3)*y*(1-y)^2 +
 ((1127481606)*(1-z)^3 + (3417342777)*z*(1-z)^2 + (3452240736)*z^2*(1-z) + (1162379565)*z^3)*y^2*(1-y) +
 ((298197450)*(1-z)^3 + (900438201)*z*(1-z)^2 + (906284052)*z^2*(1-z) + (304043301)*z^3)*y^3
private lemma budget10row10Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget10row10 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget10row10;positivity
private def budget10row11(y z:ℚ):ℚ:=
 ((45349632)*(1-z)^3 + (136048896)*z*(1-z)^2 + (136048896)*z^2*(1-z) + (45349632)*z^3)*(1-y)^3 +
 ((124711488)*(1-z)^3 + (374134464)*z*(1-z)^2 + (374134464)*z^2*(1-z) + (124711488)*z^3)*y*(1-y)^2 +
 ((110539728)*(1-z)^3 + (331619184)*z*(1-z)^2 + (331619184)*z^2*(1-z) + (110539728)*z^3)*y^2*(1-y) +
 ((28343520)*(1-z)^3 + (85030560)*z*(1-z)^2 + (85030560)*z^2*(1-z) + (28343520)*z^3)*y^3
private lemma budget10row11Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget10row11 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget10row11;positivity
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma budgetCell10(x y z:ℚ) (hx:0≤ x) (kx:x≤1) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):
 0≤ budgetNum ((x+1)/2) y ((z+0)/2):=by
 have ux:0≤1-x:=by linarith
 have e:budgetNum ((x+1)/2) y ((z+0)/2)=(budget10row0 y z)*(1-x)^11 + (budget10row1 y z)*x*(1-x)^10 + (budget10row2 y z)*x^2*(1-x)^9 + (budget10row3 y z)*x^3*(1-x)^8 + (budget10row4 y z)*x^4*(1-x)^7 + (budget10row5 y z)*x^5*(1-x)^6 + (budget10row6 y z)*x^6*(1-x)^5 + (budget10row7 y z)*x^7*(1-x)^4 + (budget10row8 y z)*x^8*(1-x)^3 + (budget10row9 y z)*x^9*(1-x)^2 + (budget10row10 y z)*x^10*(1-x) + (budget10row11 y z)*x^11:=by unfold budgetNum budget10row0 budget10row1 budget10row2 budget10row3 budget10row4 budget10row5 budget10row6 budget10row7 budget10row8 budget10row9 budget10row10 budget10row11;ring
 rw[e]
 have h0:=budget10row0Pos y z hy ky hz kz
 have h1:=budget10row1Pos y z hy ky hz kz
 have h2:=budget10row2Pos y z hy ky hz kz
 have h3:=budget10row3Pos y z hy ky hz kz
 have h4:=budget10row4Pos y z hy ky hz kz
 have h5:=budget10row5Pos y z hy ky hz kz
 have h6:=budget10row6Pos y z hy ky hz kz
 have h7:=budget10row7Pos y z hy ky hz kz
 have h8:=budget10row8Pos y z hy ky hz kz
 have h9:=budget10row9Pos y z hy ky hz kz
 have h10:=budget10row10Pos y z hy ky hz kz
 have h11:=budget10row11Pos y z hy ky hz kz
 positivity
private def budget11row0(y z:ℚ):ℚ:=
 ((21450396)*(1-z)^3 + (79945184)*z*(1-z)^2 + (100107172)*z^2*(1-z) + (42166080)*z^3)*(1-y)^3 +
 ((58337730)*(1-z)^3 + (207771036)*z*(1-z)^2 + (252647274)*z^2*(1-z) + (104648544)*z^3)*y*(1-y)^2 +
 ((54052218)*(1-z)^3 + (183393078)*z*(1-z)^2 + (215314176)*z^2*(1-z) + (87207120)*z^3)*y^2*(1-y) +
 ((16385664)*(1-z)^3 + (53088464)*z*(1-z)^2 + (60140872)*z^2*(1-z) + (23790294)*z^3)*y^3
private lemma budget11row0Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget11row0 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget11row0;positivity
private def budget11row1(y z:ℚ):ℚ:=
 (((518008623/2:ℚ))*(1-z)^3 + (948670371)*z*(1-z)^2 + ((2324157231/2:ℚ))*z^2*(1-z) + (477051696)*z^3)*(1-y)^3 +
 (((2812999167/4:ℚ))*(1-z)^3 + ((4932460071/2:ℚ))*z*(1-z)^2 + ((11727964215/4:ℚ))*z^2*(1-z) + (1180824480)*z^3)*y*(1-y)^2 +
 ((649589364)*(1-z)^3 + (2176890246)*z*(1-z)^2 + ((5000014503/2:ℚ))*z^2*(1-z) + (982678752)*z^3)*y^2*(1-y) +
 ((194915478)*(1-z)^3 + (626257188)*z*(1-z)^2 + ((2780296233/4:ℚ))*z^2*(1-z) + ((533044809/2:ℚ))*z^3)*y^3
private lemma budget11row1Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget11row1 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget11row1;positivity
private def budget11row2(y z:ℚ):ℚ:=
 (((5649529941/4:ℚ))*(1-z)^3 + ((40651229421/8:ℚ))*z*(1-z)^2 + ((48758116671/8:ℚ))*z^2*(1-z) + (2442692340)*z^3)*(1-y)^3 +
 (((61299366183/16:ℚ))*(1-z)^3 + ((52910760681/4:ℚ))*z*(1-z)^2 + ((246374558289/16:ℚ))*z^2*(1-z) + (6044342634)*z^3)*y*(1-y)^2 +
 (((112892757039/32:ℚ))*(1-z)^3 + ((373763006955/32:ℚ))*z*(1-z)^2 + ((210411109377/16:ℚ))*z^2*(1-z) + (5033627478)*z^3)*y^2*(1-y) +
 (((8373680307/8:ℚ))*(1-z)^3 + ((106774559865/32:ℚ))*z*(1-z)^2 + ((14556387141/4:ℚ))*z^2*(1-z) + ((10869836175/8:ℚ))*z^3)*y^3
private lemma budget11row2Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget11row2 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget11row2;positivity
private def budget11row3(y z:ℚ):ℚ:=
 (((147015340713/32:ℚ))*(1-z)^3 + ((519274355607/32:ℚ))*z*(1-z)^2 + ((76280971941/4:ℚ))*z^2*(1-z) + (7472401497)*z^3)*(1-y)^3 +
 (((398674999683/32:ℚ))*(1-z)^3 + ((1355009683977/32:ℚ))*z*(1-z)^2 + ((1546458423813/32:ℚ))*z^2*(1-z) + (18528037227)*z^3)*y*(1-y)^2 +
 (((731890091853/64:ℚ))*(1-z)^3 + ((4788929879991/128:ℚ))*z*(1-z)^2 + ((2648109741255/64:ℚ))*z^2*(1-z) + ((30938792805/2:ℚ))*z^3)*y^2*(1-y) +
 (((857960265915/256:ℚ))*(1-z)^3 + ((1357318784889/128:ℚ))*z*(1-z)^2 + ((729102319389/64:ℚ))*z^2*(1-z) + ((133071190011/32:ℚ))*z^3)*y^3
private lemma budget11row3Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget11row3 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget11row3;positivity
private def budget11row4(y z:ℚ):ℚ:=
 (((634237537131/64:ℚ))*(1-z)^3 + ((2198236976019/64:ℚ))*z*(1-z)^2 + ((1266111811053/32:ℚ))*z^2*(1-z) + ((30348274293/2:ℚ))*z^3)*(1-y)^3 +
 (((860259814497/32:ℚ))*(1-z)^3 + ((5756074268733/64:ℚ))*z*(1-z)^2 + ((3223612410885/32:ℚ))*z^2*(1-z) + ((151170243219/4:ℚ))*z^3)*y*(1-y)^2 +
 (((3148084950381/128:ℚ))*(1-z)^3 + ((20359632747267/256:ℚ))*z*(1-z)^2 + ((11076327065223/128:ℚ))*z^2*(1-z) + ((506979383049/16:ℚ))*z^3)*y^2*(1-y) +
 (((3641444156619/512:ℚ))*(1-z)^3 + ((5719702896729/256:ℚ))*z*(1-z)^2 + ((3032625830427/128:ℚ))*z^2*(1-z) + ((543043887849/64:ℚ))*z^3)*y^3
private lemma budget11row4Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget11row4 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget11row4;positivity
private def budget11row5(y z:ℚ):ℚ:=
 (((953003371239/64:ℚ))*(1-z)^3 + ((3239635496517/64:ℚ))*z*(1-z)^2 + ((1829403452853/32:ℚ))*z^2*(1-z) + (21477856077)*z^3)*(1-y)^3 +
 (((1293835818591/32:ℚ))*(1-z)^3 + ((2130319580049/16:ℚ))*z*(1-z)^2 + ((4687531451055/32:ℚ))*z^2*(1-z) + ((107724028923/2:ℚ))*z^3)*y*(1-y)^2 +
 (((9436361735835/256:ℚ))*(1-z)^3 + ((30166733120679/256:ℚ))*z*(1-z)^2 + ((16169027592843/128:ℚ))*z^2*(1-z) + ((1453191643089/32:ℚ))*z^3)*y^2*(1-y) +
 (((2689934528331/256:ℚ))*(1-z)^3 + ((8391883834611/256:ℚ))*z*(1-z)^2 + ((4399131625947/128:ℚ))*z^2*(1-z) + ((387612711963/32:ℚ))*z^3)*y^3
private lemma budget11row5Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget11row5 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget11row5;positivity
private def budget11row6(y z:ℚ):ℚ:=
 (((509137031403/32:ℚ))*(1-z)^3 + ((1696730867865/32:ℚ))*z*(1-z)^2 + ((939437230419/16:ℚ))*z^2*(1-z) + ((43243601301/2:ℚ))*z^3)*(1-y)^3 +
 (((1384459897905/32:ℚ))*(1-z)^3 + ((4487542135641/32:ℚ))*z*(1-z)^2 + ((2426524171497/16:ℚ))*z^2*(1-z) + ((218925493551/4:ℚ))*z^3)*y*(1-y)^2 +
 (((5029767035811/128:ℚ))*(1-z)^3 + ((15900217806627/128:ℚ))*z*(1-z)^2 + ((8406305704305/64:ℚ))*z^2*(1-z) + ((743320605033/16:ℚ))*z^3)*y^2*(1-y) +
 (((1411981493733/128:ℚ))*(1-z)^3 + ((4375360071243/128:ℚ))*z*(1-z)^2 + ((2270788496361/64:ℚ))*z^2*(1-z) + ((197413222599/16:ℚ))*z^3)*y^3
private lemma budget11row6Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget11row6 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget11row6;positivity
private def budget11row7(y z:ℚ):ℚ:=
 (((96744064203/8:ℚ))*(1-z)^3 + ((315926463915/8:ℚ))*z*(1-z)^2 + (42873230664)*z^2*(1-z) + (15481040355)*z^3)*(1-y)^3 +
 (((527126960979/16:ℚ))*(1-z)^3 + ((1681894103859/16:ℚ))*z*(1-z)^2 + ((223623665271/2:ℚ))*z^2*(1-z) + (39651729363)*z^3)*y*(1-y)^2 +
 (((1907317956627/64:ℚ))*(1-z)^3 + ((5963670894519/64:ℚ))*z*(1-z)^2 + ((3113200271493/32:ℚ))*z^2*(1-z) + ((271333083393/8:ℚ))*z^3)*y^2*(1-y) +
 (((526783785687/64:ℚ))*(1-z)^3 + ((1621599738579/64:ℚ))*z*(1-z)^2 + ((834150806181/32:ℚ))*z^2*(1-z) + ((71704676925/8:ℚ))*z^3)*y^3
private lemma budget11row7Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget11row7 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget11row7;positivity
private def budget11row8(y z:ℚ):ℚ:=
 (((12819058947/2:ℚ))*(1-z)^3 + ((41003566551/2:ℚ))*z*(1-z)^2 + (21817148958)*z^2*(1-z) + (7725603744)*z^3)*(1-y)^3 +
 ((17500063446)*(1-z)^3 + (54969324273)*z*(1-z)^2 + (57538743093)*z^2*(1-z) + (20071076589)*z^3)*y*(1-y)^2 +
 (((504337778001/32:ℚ))*(1-z)^3 + ((1560105646335/32:ℚ))*z*(1-z)^2 + ((804862047285/16:ℚ))*z^2*(1-z) + ((69249222675/4:ℚ))*z^3)*y^2*(1-y) +
 (((8557217055/2:ℚ))*(1-z)^3 + ((418729180779/32:ℚ))*z*(1-z)^2 + ((213678103437/16:ℚ))*z^2*(1-z) + (4548485421)*z^3)*y^3
private lemma budget11row8Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget11row8 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget11row8;positivity
private def budget11row9(y z:ℚ):ℚ:=
 ((2256813414)*(1-z)^3 + (7068125934)*z*(1-z)^2 + (7370417448)*z^2*(1-z) + (2559104928)*z^3)*(1-y)^3 +
 ((6176545083)*(1-z)^3 + (19102292451)*z*(1-z)^2 + (19685755620)*z^2*(1-z) + (6760008252)*z^3)*y*(1-y)^2 +
 (((44286494121/8:ℚ))*(1-z)^3 + ((135567272673/8:ℚ))*z*(1-z)^2 + (17292775212)*z^2*(1-z) + (5882677893)*z^3)*y^2*(1-y) +
 (((11806631037/8:ℚ))*(1-z)^3 + ((35876105685/8:ℚ))*z*(1-z)^2 + (4543643403)*z^2*(1-z) + (1534959072)*z^3)*y^3
private lemma budget11row9Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget11row9 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget11row9;positivity
private def budget11row10(y z:ℚ):ℚ:=
 ((475226352)*(1-z)^3 + (1456856928)*z*(1-z)^2 + (1488034800)*z^2*(1-z) + (506404224)*z^3)*(1-y)^3 +
 ((1303801920)*(1-z)^3 + (3970927152)*z*(1-z)^2 + (4030448544)*z^2*(1-z) + (1363323312)*z^3)*y*(1-y)^2 +
 ((1162379565)*(1-z)^3 + (3522036654)*z*(1-z)^2 + (3556934613)*z^2*(1-z) + (1197277524)*z^3)*y^2*(1-y) +
 ((304043301)*(1-z)^3 + (917975754)*z*(1-z)^2 + (923821605)*z^2*(1-z) + (309889152)*z^3)*y^3
private lemma budget11row10Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget11row10 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget11row10;positivity
private def budget11row11(y z:ℚ):ℚ:=
 ((45349632)*(1-z)^3 + (136048896)*z*(1-z)^2 + (136048896)*z^2*(1-z) + (45349632)*z^3)*(1-y)^3 +
 ((124711488)*(1-z)^3 + (374134464)*z*(1-z)^2 + (374134464)*z^2*(1-z) + (124711488)*z^3)*y*(1-y)^2 +
 ((110539728)*(1-z)^3 + (331619184)*z*(1-z)^2 + (331619184)*z^2*(1-z) + (110539728)*z^3)*y^2*(1-y) +
 ((28343520)*(1-z)^3 + (85030560)*z*(1-z)^2 + (85030560)*z^2*(1-z) + (28343520)*z^3)*y^3
private lemma budget11row11Pos (y z:ℚ) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget11row11 y z:=by
 have uy:0≤1-y:=by linarith
 have uz:0≤1-z:=by linarith
 unfold budget11row11;positivity
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma budgetCell11(x y z:ℚ) (hx:0≤ x) (kx:x≤1) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):
 0≤ budgetNum ((x+1)/2) y ((z+1)/2):=by
 have ux:0≤1-x:=by linarith
 have e:budgetNum ((x+1)/2) y ((z+1)/2)=(budget11row0 y z)*(1-x)^11 + (budget11row1 y z)*x*(1-x)^10 + (budget11row2 y z)*x^2*(1-x)^9 + (budget11row3 y z)*x^3*(1-x)^8 + (budget11row4 y z)*x^4*(1-x)^7 + (budget11row5 y z)*x^5*(1-x)^6 + (budget11row6 y z)*x^6*(1-x)^5 + (budget11row7 y z)*x^7*(1-x)^4 + (budget11row8 y z)*x^8*(1-x)^3 + (budget11row9 y z)*x^9*(1-x)^2 + (budget11row10 y z)*x^10*(1-x) + (budget11row11 y z)*x^11:=by unfold budgetNum budget11row0 budget11row1 budget11row2 budget11row3 budget11row4 budget11row5 budget11row6 budget11row7 budget11row8 budget11row9 budget11row10 budget11row11;ring
 rw[e]
 have h0:=budget11row0Pos y z hy ky hz kz
 have h1:=budget11row1Pos y z hy ky hz kz
 have h2:=budget11row2Pos y z hy ky hz kz
 have h3:=budget11row3Pos y z hy ky hz kz
 have h4:=budget11row4Pos y z hy ky hz kz
 have h5:=budget11row5Pos y z hy ky hz kz
 have h6:=budget11row6Pos y z hy ky hz kz
 have h7:=budget11row7Pos y z hy ky hz kz
 have h8:=budget11row8Pos y z hy ky hz kz
 have h9:=budget11row9Pos y z hy ky hz kz
 have h10:=budget11row10Pos y z hy ky hz kz
 have h11:=budget11row11Pos y z hy ky hz kz
 positivity
theorem budgetBox(x y z:ℚ) (hx:0≤ x) (kx:x≤1) (hy:0≤ y) (ky:y≤1) (hz:0≤ z) (kz:z≤1):0≤ budget (A x y) (B x) (P x z) (boundary x):=by
 have pos:=uPos x hx kx
 have ni:0≤ budgetNum x y z:=by
  by_cases a:x≤1/2 <;> by_cases b:z≤1/2
  · have e:=budgetCell00 (2*x-0) y (2*z-0) (by linarith) (by linarith) hy ky (by linarith) (by linarith)
    convert e using 2 <;> ring
  · have e:=budgetCell01 (2*x-0) y (2*z-1) (by linarith) (by linarith) hy ky (by linarith) (by linarith)
    convert e using 2 <;> ring
  · have e:=budgetCell10 (2*x-1) y (2*z-0) (by linarith) (by linarith) hy ky (by linarith) (by linarith)
    convert e using 2 <;> ring
  · have e:=budgetCell11 (2*x-1) y (2*z-1) (by linarith) (by linarith) hy ky (by linarith) (by linarith)
    convert e using 2 <;> ring
 have eq:=budgetId x y z pos
 have nn:0<54000*(U x)^4:=by positivity
 exact nonneg_of_mul_nonneg_left (eq.trans_ge ni) nn
end UnequalScalarJan2
end

section
namespace UnequalParamJan2
open UnequalScalarJan2
private def small(b:ℚ):ℚ:=(1/50)/(b*(1/2-b))
lemma scale {b:ℚ}(bp:0< b) (bh:b<1/2):b*(1/2-b)*small b=1/50:=by unfold small;rw[mul_comm];exact div_mul_cancel₀ _ (mul_pos bp (sub_pos.mpr bh)).ne'
lemma smallpos {b:ℚ}(bp:0< b) (bh:b<1/2):0< small b:=div_pos (by norm_num) (mul_pos bp (sub_pos.mpr bh))
lemma smallest {b:ℚ}(bp:0< b) (bh:b<1/2) (third:1/3≤ b):9/25≤ small b:=by
 rw[small,le_div_iff₀ (mul_pos bp (sub_pos.mpr bh))]
 have t:=mul_nonneg (sub_nonneg.mpr third) (show 0≤ b-1/6 by linarith)
 nlinarith only[t]
lemma parameterize {a b c p:ℚ}(norm:a+b+c=1) (abl:a≤ b) (cbl:c≤ b) (bp:0< b) (bh:b<1/2)
 (pp:small b< p) (ph:p≤1/2):
 ∃x y z:ℚ,0≤ x∧x≤1∧0≤ y∧y≤1∧0≤ z∧z≤1∧A x y=a∧B x=b∧P x z=p∧boundary x=small b:=by
 have third:1/3≤ b:=by linarith
 have st:small b<1/2:=pp.trans_le ph
 have bd:=scale bp bh
 have q:(1/50:ℚ)< b*(1/2-b)/2:=by
  have t:=mul_lt_mul_of_pos_left st (mul_pos bp (sub_pos.mpr bh));linarith
 have bf:b<2/5:=by
  by_contra! h
  have e:=mul_nonneg (sub_nonneg.mpr h) (show 0≤ b-1/10 by linarith)
  nlinarith
 let x:=15*b-5
 have x0:0≤ x:=by dsimp only[x];linarith
 have x1:x≤1:=by dsimp only[x];linarith
 let y:=if b=1/3 then 0 else (a-(1-2*b))/(3*b-1)
 have yu:0≤ y∧y≤1∧(3*b-1)*y=a-(1-2*b):=by
  by_cases e:b=1/3
  · rw[show y=0 by simp[y,e]];constructor;norm_num;constructor;norm_num;nlinarith only[norm,abl,cbl,e]
  · have b1:0<3*b-1:=by have b0:=lt_of_le_of_ne third (Ne.symm e);linarith
    rw[show y=(a-(1-2*b))/(3*b-1) by simp only[y,if_neg e]]
    refine ⟨div_nonneg (by linarith) b1.le,(div_le_iff₀ b1).mpr (by linarith),?_⟩
    rw[mul_comm];exact div_mul_cancel₀ _ b1.ne'
 let z:=(p-small b)/(1/2-small b)
 have zu:0≤ z∧z≤1∧(1/2-small b)*z=p-small b:=by
  have h:=sub_pos.mpr st;refine ⟨div_nonneg (sub_nonneg.mpr pp.le) h.le,(div_le_iff₀ h).mpr (by linarith),?_⟩
  dsimp only[z];rw[mul_comm];exact div_mul_cancel₀ _ h.ne'
 have us:U x=450*(b*(1/2-b)):=by unfold U x;ring
 have sx:boundary x=small b:=by unfold boundary small;rw[us];field_simp [bp.ne',(sub_pos.mpr bh).ne'];ring
 refine ⟨x,y,z,x0,x1,yu.1,yu.2.1,zu.1,zu.2.1,?_,?_,?_,sx⟩
 · unfold A x;nlinarith only[yu.2.2]
 · unfold B x;ring
 · have up:=uPos x x0 x1
   calc P x z=boundary x+(1/2-boundary x)*z:=by unfold P boundary;field_simp[up.ne'];ring
        _=p:=by rw[sx,zu.2.2];ring
theorem all {a b c p:ℚ}(norm:a+b+c=1) (abl:a≤ b) (cbl:c≤ b) (bp:0< b) (bh:b<1/2)
 (pp:small b< p) (ph:p≤1/2):
 0≤ slack a b p (small b) ∧0≤ slope a b p (small b) ∧0≤ budget a b p (small b):=by
 obtain ⟨x,y,z,hx,kx,hy,ky,hz,kz,ea,eb,ep,es⟩:=parameterize norm abl cbl bp bh pp ph
 exact ⟨by simpa only[ea,eb,ep,es]using slackBox x y z hx kx hy ky hz kz,
  by simpa only[ea,eb,ep,es]using slopeBox x y z hx kx hy ky hz kz,
  by simpa only[ea,eb,ep,es]using budgetBox x y z hx kx hy ky hz kz⟩
end UnequalParamJan2
end

section
namespace UnequalMoneyJan2
open UnequalSceneJan2 UnequalParamJan2
lemma moment {s p r z Q:ℚ}(hs:9/25≤ s) (sp:s≤ p) (hp:p≤1/2) (sr:s≤ r) (hr:r≤1)
 (vc:z≤ p*(p-s)) (cov:(1-r)*z^2+r*(p^2-z)^2≤(1-r)*Q):
 r<1 ∧ p^2*((p-s)^2+s^2*r/(1-r))≤ Q:=by
 have rp:0< r:=by linarith
 have pp:0< p:=by linarith
 have s0:0< s:=by linarith
 have pr:p*(1-r)≤ s:=by
  have t:=mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hr);nlinarith only[t,sr,hs]
 let w:=p*(p-s)
 have wd:w≤ r*p^2:=by dsimp only[w];nlinarith only[mul_nonneg pp.le (sub_nonneg.mpr pr)]
 have cv:z≤ w:=vc
 have dec:=mul_nonneg (sub_nonneg.mpr cv) (show 0≤2*r*p^2-z-w by linarith)
 have h:p^2*((1-r)*(p-s)^2+r*s^2)≤(1-r)*Q:=by dsimp only[w]at dec;nlinarith only[cov,dec]
 have rh:r<1:=by
  apply lt_of_le_of_ne hr;intro e
  rw[e]at h;norm_num at h
  have nz:0< p^2*s^2:=by positivity
  nlinarith only[h,nz]
 have rr:0<1-r:=sub_pos.mpr rh
 refine ⟨rh,?_⟩
 apply le_of_mul_le_mul_left (a:=1-r) _ rr
 have key:s^2*r/(1-r)*(1-r)=s^2*r:=div_mul_cancel₀ _ rr.ne'
 nlinarith only[h,congrArg (fun z:ℚ=> p^2*z) key]
lemma monotone {K h p s r:ℚ}(kp:0≤ K) (hp:p≤1/2) (sr:s≤ r) (rr:r<1)
 (slope:0≤4*h*s^2-1/4*(1-2*p)*(1-s)^2*K):
 (4*h*s^2)*(s/(1-s))-(1/4*(1-2*p)*K)*s≤(4*h*s^2)*(r/(1-r))-(1/4*(1-2*p)*K)*r:=by
 let A:=4*h*s^2;let B:=1/4*(1-2*p)*K
 have s1:0<1-s:=by linarith
 have r1:0<1-r:=by linarith
 have bp:0≤ B:=by dsimp only[B];exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) kp
 have sl:0≤ A-B*(1-s)*(1-r):=by
  dsimp only[A,B] at *
  nlinarith only[slope,mul_nonneg (mul_nonneg bp s1.le) (sub_nonneg.mpr sr)]
 have diff:=mul_nonneg sl (sub_nonneg.mpr sr)
 change A*(s/(1-s))-B*s≤ A*(r/(1-r))-B*r
 apply le_of_mul_le_mul_right (a:=(1-s)*(1-r)) _ (mul_pos s1 r1)
 have sa:s/(1-s)*(1-s)=s:=div_mul_cancel₀ _ s1.ne'
 have ra:r/(1-r)*(1-r)=r:=div_mul_cancel₀ _ r1.ne'
 nlinarith only[diff,congrArg (fun z:ℚ=> A*z*(1-r)) sa,congrArg (fun z:ℚ=> A*z*(1-s)) ra]
private def coef(a p:ℚ):ℚ:=((1-a)*p-(1/2-a))/((1-a)*p^2)
theorem price {a b c p r z Q:ℚ}(ap:0< a) (bp:0< b) (cp:0< c) (su:a+b+c=1) (abl:a≤ b) (cbl:c≤ b) (bh:b<1/2)
 (sp:small b< p) (hp:p≤1/2) (sr:small b< r) (hr:r≤1) (vc:z≤ p*(p-small b))
 (cov:4*b*c*((1-r)*z^2+r*(p^2-z)^2)≤(1-r)*Q):
 (1/2-(1-a)*p)*((1-a)*p^2)-coef a p*Q+
   1/4*((1-2*p)*(b*c*r-(1/2-a)*(1-a)*p))≤1/50:=by
 let s:=small b;let K:=1-a;let h:=K*p-(1/2-a);let base:=(1/2-K*p)*(K*p^2);let bc:=b*c
 have k0:0< K:=by dsimp only[K];linarith
 have pp:0< p:=(smallpos bp bh).trans sp
 have s0:0< s:=smallpos bp bh
 have sn:9/25≤ s:=smallest bp bh (by linarith)
 have bcp:0< bc:=mul_pos bp cp
 have bs:=(UnequalParamJan2.all su abl cbl bp bh sp hp)
 have h0:0≤ h:=by dsimp only[h,K];unfold UnequalScalarJan2.slack at bs;linarith only[bs.1]
 have ce:coef a p*(K*p^2)=h:=div_mul_cancel₀ _ (mul_pos k0 (sq_pos_of_pos pp)).ne'
 have co:0≤ coef a p:=div_nonneg h0 (mul_pos k0 (sq_pos_of_pos pp)).le
 have cb:((1-r)*z^2+r*(p^2-z)^2)≤(1-r)*(Q/(4*bc)):=by
  have divi:Q/(4*bc)*(4*bc)=Q:=div_mul_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_left (a:=4*bc) _ (by positivity)
  dsimp only[bc]at *;nlinarith only[cov,congrArg (fun z:ℚ=>(1-r)*z) divi]
 obtain ⟨r1,m0⟩:=moment sn sp.le hp sr.le hr vc cb
 let F:= (p-s)^2+s^2*r/(1-r)
 have mm:4*bc*p^2*F≤ Q:=by
  have divi:Q/(4*bc)*(4*bc)=Q:=div_mul_cancel₀ _ (by positivity)
  change p^2*F≤ Q/(4*bc) at m0
  nlinarith only[mul_le_mul_of_nonneg_left m0 (show 0≤4*bc by positivity),divi]
 have paid:4*bc*h*F≤ K*(coef a p*Q):=by
  have l:=mul_le_mul_of_nonneg_left mm (mul_nonneg k0.le co)
  nlinarith only[l,congrArg (fun x:ℚ=>4*bc*F*x) ce]
 have slope:0≤4*h*s^2-1/4*(1-2*p)*(1-s)^2*K:=bs.2.1
 have mo:=monotone k0.le hp sr.le r1 slope
 have B:0≤ K*(1-s)*(1/50-base-1/4*(1-2*p)*(bc*s-(1/2-a)*K*p))+
      4*bc*h*((1-s)*(p-s)^2+s^3):=by
  have eq:1-a-b=c:=by linarith
  simpa only[UnequalScalarJan2.budget,eq,K,h,s,bc,base,mul_assoc]using bs.2.2
 have sl:0<1-s:=by linarith only[sr,r1]
 have sP:s/(1-s)*(1-s)=s:=div_mul_cancel₀ _ sl.ne'
 have e:0≤ K*(1/50-base-1/4*(1-2*p)*(bc*s-(1/2-a)*K*p))+
    4*bc*h*((p-s)^2+s^2*(s/(1-s))):=by
  apply nonneg_of_mul_nonneg_right (a:=1-s) _ sl
  nlinarith only[B,congrArg (fun x:ℚ=>4*bc*h*s^2*x) sP]
 have rP:s^2*(r/(1-r))=s^2*r/(1-r):=by ring
 have e':0≤ K*(1/50-base-1/4*(1-2*p)*(bc*r-(1/2-a)*K*p))+4*bc*h*F:=by
  dsimp only[F];nlinarith only[e,mul_le_mul_of_nonneg_left mo bcp.le,congrArg (fun x:ℚ=>4*bc*h*x) rP]
 change base-coef a p*Q+1/4*((1-2*p)*(bc*r-(1/2-a)*K*p))≤1/50
 apply le_of_mul_le_mul_left (a:=K) _ k0;nlinarith only[e',paid]
end UnequalMoneyJan2
end

section
namespace UnequalPlanJan2
open ShoreAvJan2 ShoreGramJan2 ShorePlanJan2 UnequalSceneJan2 UnequalParamJan2
variable {I:Type}[Fintype I][Nonempty I]
private def costW(G:World I) (x y z:I→ℚ):ℚ:=G.a*G.b*bill G.X x y+G.a*G.c*bill G.Y x z+G.b*G.c*bill G.Z y z
private def Plan(G:World I) (L:ℚ):Prop:=∃f g h:I→ℚ,boxP f ∧ boxP g ∧ boxP h ∧ G.a*av f+G.b*av g+G.c*av h=1/2 ∧ costW G f g h≤ L
lemma weaken{G:World I}{x y:ℚ}(e:Plan G x) (h:x≤ y):Plan G y:=by obtain ⟨f,g,j,a,b,c,d,fs⟩:=e;exact ⟨f,g,j,a,b,c,d,fs.trans h⟩
lemma quarter{G:World I}{x y:ℚ}(e:Plan G x) (j:Plan G y):Plan G (x+(y-x)/4):=by
 rcases le_total x y with h|h;exact weaken e (by linarith);exact weaken j (by linarith)
lemma fullB(G:World I) (h:1/2≤ G.b):Plan G 0:=by
 let w:=1/(2*G.b)
 have p:0<2*G.b:=by have b:=G.bp;linarith
 have bx:boxP (fun _:I=> w):=fun _=> ⟨div_nonneg (by norm_num) p.le,(div_le_iff₀ p).mpr (by linarith)⟩
 refine ⟨fun _=>0,_,fun _=>0,by intro i;norm_num,bx,by intro i;norm_num,?_,?_⟩
 · simp only[const,mul_zero,add_zero,zero_add];dsimp only[w];field_simp[G.bp.ne']
 · simp only[costW,constBill,zero_mul,mul_zero,add_zero,le_refl]
lemma bIntoA(G:World I) (bh:G.b<1/2) (ch:G.c≤ G.b):Plan G (G.b*(1/2-G.b)*G.p):=by
 let f:ℚ:=(1/2-G.b)/G.a
 have fbox:boxP (fun _:I=> f):=fun _=>⟨div_nonneg (sub_pos.mpr bh).le G.ap.le,(div_le_iff₀ G.ap).mpr (by linarith only[G.normalized,bh,ch])⟩
 have af:G.a*f=1/2-G.b:=by rw[mul_comm];exact div_mul_cancel₀ _ G.ap.ne'
 refine ⟨_,fun _=>1,fun _=>0,fbox,by intro i;norm_num,by intro i;norm_num,?_,?_⟩
 · rw[const,const,const,af];ring
 · simp only[costW,constBill,mul_one,mul_zero,zero_mul,add_zero,mx]
   nlinarith only[congrArg (fun z:ℚ=> G.b*G.p*z) af]
lemma bIntoC(G:World I) (bh:G.b<1/2) (ah:G.a≤ G.b):Plan G (G.b*(1/2-G.b)*rb G):=by
 let f:ℚ:=(1/2-G.b)/G.c
 have fbox:boxP (fun _:I=> f):=fun _=>⟨div_nonneg (sub_pos.mpr bh).le G.cp.le,(div_le_iff₀ G.cp).mpr (by linarith only[G.normalized,bh,ah])⟩
 have af:G.c*f=1/2-G.b:=by rw[mul_comm];exact div_mul_cancel₀ _ G.cp.ne'
 refine ⟨fun _=>0,fun _=>1,_,by intro i;norm_num,by intro i;norm_num,fbox,?_,?_⟩
 · rw[const,const,const,af];ring
 · simp only[costW,constBill,mul_one,mul_zero,zero_mul,zero_add,one_mul];unfold rb
   nlinarith only[congrArg (fun z:ℚ=> G.b*both G.Z*z) af]
theorem varPlan(G:World I) (pp:0< G.p) (bh:G.b<1/2) (ch:G.c≤ G.b) (ah:G.a≤ G.b) (big: G.p*(G.p-small G.b)≤ z G):Plan G (1/50):=by
 let f:ℚ:=(1/2-G.b)/G.a;let L:=f/(G.c*G.p);let w:=fun i=> f-L*t G i
 have af:G.a*f=1/2-G.b:=by rw[mul_comm];exact div_mul_cancel₀ _ G.ap.ne'
 have fp:0< f:=div_pos (sub_pos.mpr bh) G.ap
 have l:0< L:=div_pos fp (mul_pos G.cp pp)
 have lk:L*(G.c*G.p)=f:=div_mul_cancel₀ _ (mul_pos G.cp pp).ne'
 have lg:(f+L*G.b*G.p)≤1:=by
  apply le_of_mul_le_mul_left (a:=G.a*G.c) _ (mul_pos G.ap G.cp)
  have e:0≤(G.b-G.c)*(1/2-G.a):=mul_nonneg (sub_nonneg.mpr ch) (by linarith only[ah,bh])
  have g:=congrArg (fun x:ℚ=> x*G.b*G.a) lk
  have b1:G.a=1-G.b-G.c:=by linarith only[G.normalized]
  have bi:G.a*G.c-(1/2-G.b)*(G.b+G.c)=(G.b-G.c)*(1/2-G.a):=by rw[b1];ring
  nlinarith only[g,congrArg (fun x:ℚ=> x*(G.b+G.c)) af,bi,e]
 have wbox(i:I):0≤ w i∧w i≤1:=by
  have x:=tbox G i
  dsimp only[w];constructor
  · linarith only[mul_le_mul_of_nonneg_left x.2 l.le,lk]
  · nlinarith only[mul_le_mul_of_nonneg_left x.1 l.le,lg]
 have wm:av w=f:=by unfold w;rw[sub,const,smul,tz];ring
 refine ⟨w,fun _=>1,fun _=>0,wbox,by intro i;norm_num,by intro i;norm_num,?_,?_⟩
 · rw[wm,const,const,af];ring
 · have ex:G.b*av (fun i=> w i*av (G.X i))=f*G.b*G.p-L*v G:=by
    calc _=av (fun i=> w i*(G.b*G.p+t G i)):=by
             rw[←smul];apply ShoreAvJan2.congr;intro i;rw[←tx];ring
         _=av (fun i=>(f*G.b*G.p+(f-L*G.b*G.p)*t G i)-L*(t G i)^2):=by apply ShoreAvJan2.congr;intro i;dsimp only[w];ring
         _=_:=by rw[sub,add,const,smul,smul,tz];unfold v;ring
   have bz:z G*(G.b*G.c)=v G:=div_mul_cancel₀ _ (mul_pos G.bp G.cp).ne'
   have sl:=scale G.bp bh
   have am:G.a*L*v G=(G.b*(1/2-G.b))*(z G/G.p):=by
    calc _=(G.b*(1/2-G.b)*z G)/G.p:=(eq_div_iff pp.ne').mpr (by nlinarith only[congrArg (fun x:ℚ=> G.a*L*G.p*x) bz,congrArg (fun x:ℚ=> G.a*G.b*z G*x) lk,congrArg (fun x:ℚ=> G.b*z G*x) af])
         _=_:=by ring
   have vn:G.p-small G.b≤ z G/G.p:=(le_div_iff₀ pp).mpr (by nlinarith only[big])
   have mul:=mul_le_mul_of_nonneg_left vn (mul_pos G.bp (sub_pos.mpr bh)).le
   simp only[costW,rightConstant,one_mul,zero_mul,mul_zero,add_zero]
   nlinarith only[congrArg (fun x:ℚ=> G.a*x) ex,am,congrArg (fun x:ℚ=> G.b*G.p*x) af,mul,sl]
end UnequalPlanJan2
end

section
namespace UnequalAnchorJan2
open ShoreAvJan2 ShoreGramJan2 ShorePlanJan2 ShoreAnchorJan2 UnequalSceneJan2 UnequalParamJan2 UnequalPlanJan2 UnequalMoneyJan2
variable {I:Type}[Fintype I][Nonempty I]
private def L(G:World I):ℚ:=coef G.a G.p/G.a
private def take(G:World I) (i h:I):ℚ:=L G*M G i h
lemma k(G:World I):G.b+G.c=1-G.a:=by linarith only[G.normalized]
lemma md(G:World I):S G=d G*G.p:=by unfold S d;ring
lemma mu(G:World I):both (M G)=S G:=by unfold both;simp only[mm,const]
lemma m2(G:World I):both (fun i h=>(M G i h)^2)=V G+(S G)^2:=by have x:=ShoreCovJan2.var₂ (M G) _ (mu G);unfold V;linarith
lemma la(G:World I):G.a*L G=coef G.a G.p:=by unfold L;rw[mul_comm];exact div_mul_cancel₀ _ G.ap.ne'
lemma ls(G:World I) (pp:0< G.p):G.a*(L G*(S G))=G.a-1/2+d G:=by
 rw[←mul_assoc,la];unfold S d;rw[k]
 have K:0<1-G.a:=by linarith only[G.bp,G.cp,G.normalized]
 have eq:coef G.a G.p*((1-G.a)*G.p^2)=(1-G.a)*G.p-(1/2-G.a):=div_mul_cancel₀ _ (mul_pos K (sq_pos_of_pos pp)).ne'
 linarith
lemma tbx(G:World I) (pp:0< G.p) (ph:G.p≤1/2) (ah:G.a≤1/2) (f:0≤ G.a-1/2+d G) (i:I):boxP (take G i):=by
 have sp:0< S G:=mul_pos (add_pos G.bp G.cp) (sq_pos_of_pos pp)
 have lp:0≤ L G:=by
  by_contra! h
  have n:=mul_neg_of_pos_of_neg G.ap (mul_neg_of_neg_of_pos h sp);rw[ls G pp]at n;linarith
 have b:L G*d G≤1:=by
  apply le_of_mul_le_mul_left (a:=G.a*S G) _ (mul_pos G.ap sp)
  have ex:=congrArg (fun z:ℚ=> z*d G) (ls G pp)
  have delta:G.a*S G-(G.a-1/2+d G)*d G=d G*(1/2-G.a)*(1-2*G.p):=by unfold S d;rw[k];ring
  have n:=mul_nonneg (mul_nonneg (mul_pos (add_pos G.bp G.cp) pp).le (show 0≤1/2-G.a by linarith)) (show 0≤1-2*G.p by linarith)
  change 0≤ d G*(1/2-G.a)*(1-2*G.p) at n
  nlinarith only[ex,delta,n]
 intro h;rcases mb G i h with ⟨lo,hi⟩;exact ⟨mul_nonneg lp lo,(mul_le_mul_of_nonneg_left hi lp).trans b⟩
lemma tmean(G:World I) (i:I):av (take G i)=L G*S G:=by unfold take;rw[smul,mm]
lemma contactW(G:World I) (i:I) (w:I→ℚ):costW G w (G.X i) (G.Y i)=G.a*av (fun h=> w h*M G i h):=by
 have ow:bill G.Z (G.X i) (G.Y i)=0:=(congr₂ (fun j k=> show G.Z j k*G.X i j*G.Y i k=0 from by nlinarith only[G.tri i j k])).trans (constant 0)
 rw[costW,ShoreAnchorJan2.contact,ShoreAnchorJan2.contact,ow,mul_zero,add_zero]
 have e:av (fun h=> w h*M G i h)=G.b*av (fun h=> w h*common G.X i h)+G.c*av (fun h=> w h*common G.Y i h):=by
  rw[←smul,←smul,←add];apply ShoreAvJan2.congr;intro h;unfold M;ring
 rw[e];ring
lemma avoidW(G:World I) (i:I) (w:I→ℚ):costW G w (unmet (G.X i)) (unmet (G.Y i))=
 G.a*av (fun h=> w h*(d G-M G i h))+G.b*G.c*bill G.Z (unmet (G.X i)) (unmet (G.Y i)):=by
 rw[costW,ShoreAnchorJan2.avoid,ShoreAnchorJan2.avoid]
 have e:av (fun h=> w h*(d G-M G i h))=G.b*av (fun h=> w h*(av (G.X h)-common G.X i h))+G.c*av (fun h=> w h*(av (G.Y h)-common G.Y i h)):=by
  rw[←smul,←smul,←add];apply ShoreAvJan2.congr;intro h;unfold M d;rw[←G.row h];ring
 rw[e];ring
lemma bcW(G:World I):av (fun i=> bill G.Z (unmet (G.X i)) (unmet (G.Y i)))=(1-2*G.p)*rb G:=by
 unfold bill rb;rw[rotate,←ShoreGramJan2.scale];apply congr₂;intro j k
 calc (av fun i=> G.Z j k*unmet (G.X i) j*unmet (G.Y i) k)=av (fun i=> G.Z j k*(1-(G.X i j+G.Y i k))):=by
        apply ShoreAvJan2.congr;intro i;dsimp only[unmet];nlinarith only[G.tri i j k]
      _=_:=by rw[smul,sub,add,const,G.cx,G.cy];ring
private def base(G:World I):ℚ:=(1/2-d G)*(S G)-coef G.a G.p*V G
private def gap(G:World I):ℚ:=(1-2*G.p)*(G.b*G.c*rb G-(1/2-G.a)*d G)
lemma firstW(G:World I) (pp:0< G.p):av (fun i=> costW G (unmet (take G i)) (G.X i) (G.Y i))=base G:=by
 simp_rw[contactW];rw[smul]
 change G.a*both (fun i h=> unmet (take G i) h*M G i h)=_
 have e:both (fun i h=> unmet (take G i) h*M G i h)=S G-L G*(V G+(S G)^2):=by
  calc _=both (fun i h=> M G i h-L G*(M G i h)^2):=by apply congr₂;intros;dsimp only[unmet,take];ring
       _=_:=by rw[minus,ShoreGramJan2.scale,mu,m2]
 rw[e];unfold base
 nlinarith only[congrArg (fun x:ℚ=> x*S G) (ls G pp),congrArg (fun x:ℚ=> x*V G) (la G)]
lemma compW(G:World I) (pp:0< G.p):av (fun i=> costW G (take G i) (unmet (G.X i)) (unmet (G.Y i)))=base G+gap G:=by
 simp_rw[avoidW];rw[add,smul,smul,bcW]
 change G.a*both (fun i h=> take G i h*(d G-M G i h))+_=_
 have e:both (fun i h=> take G i h*(d G-M G i h))=(d G*L G)*(S G)-L G*(V G+(S G)^2):=by
  calc _=both (fun i h=>(d G*L G)*M G i h-L G*(M G i h)^2):=by apply congr₂;intros;dsimp only[take];ring
       _=_:=by rw[minus,ShoreGramJan2.scale,ShoreGramJan2.scale,mu,m2]
 rw[e];unfold base gap
 have eq1: (d G)^2-(G.a-1/2+d G)*(S G)-(1/2-d G)*(S G)+
             (G.a-1/2)*d G= -(1-2*G.p)*(1/2-G.a)*d G:=by unfold S d;rw[k];ring
 nlinarith only[congrArg (fun x:ℚ=> x*S G) (ls G pp),congrArg (fun x:ℚ=> x*d G) (ls G pp),congrArg (fun x:ℚ=> x*V G) (la G),eq1]
theorem anchor(G:World I) (pp:0< G.p) (ph:G.p≤1/2) (ah:G.a≤1/2) (sl:0≤ G.a-1/2+d G):Plan G (base G+gap G/4):=by
 have first:Plan G (base G):=by
  obtain ⟨i,e⟩:=ShoreAvJan2.choose (fun i=> costW G (unmet (take G i)) (G.X i) (G.Y i))
  refine ⟨_,_,_,negBox (tbx G pp ph ah sl i),fun j=> ShoreSceneJan2.box (G.xbit _ j),fun k=> ShoreSceneJan2.box (G.ybit _ k),?_,e.trans_eq (firstW G pp)⟩
  rw[negAv,tmean];nlinarith only[G.row i,ls G pp,show d G=(G.b+G.c)*G.p from rfl]
 have comp:Plan G (base G+gap G):=by
  obtain ⟨i,e⟩:=ShoreAvJan2.choose (fun i=> costW G (take G i) (unmet (G.X i)) (unmet (G.Y i)))
  refine ⟨_,_,_,tbx G pp ph ah sl i,negBox (fun j=> ShoreSceneJan2.box (G.xbit i j)),negBox (fun k=> ShoreSceneJan2.box (G.ybit i k)),?_,e.trans_eq (compW G pp)⟩
  rw[negAv,negAv,tmean];nlinarith only[G.row i,ls G pp,show d G=(G.b+G.c)*G.p from rfl,G.normalized]
 convert quarter first comp using 2 <;> ring
theorem allPlan(G:World I) (ab:G.a≤ G.b) (cb:G.c≤ G.b):Plan G (1/50):=by
 by_cases bh:1/2≤ G.b
 · exact UnequalPlanJan2.weaken (fullB G bh) (by norm_num)
 have b1:G.b<1/2:=lt_of_not_ge bh
 have db:=UnequalParamJan2.scale G.bp b1
 have dp:=mul_pos G.bp (sub_pos.mpr b1)
 by_cases r:rb G≤ small G.b
 · refine UnequalPlanJan2.weaken (bIntoC G b1 ab) ?_;exact (mul_le_mul_of_nonneg_left r dp.le).trans_eq db
 have r1:small G.b< rb G:=lt_of_not_ge r
 have ph:=phalf G ((smallpos G.bp b1).trans r1)
 by_cases p:G.p≤ small G.b
 · exact UnequalPlanJan2.weaken (bIntoA G b1 cb) ((mul_le_mul_of_nonneg_left p dp.le).trans_eq db)
 have sp:small G.b< G.p:=lt_of_not_ge p;have pp:0< G.p:=(smallpos G.bp b1).trans sp
 by_cases vc:G.p*(G.p-small G.b)≤ z G
 · exact varPlan G pp b1 cb ab vc
 have lower:0≤ G.a-1/2+d G:=by
  have x:=(UnequalParamJan2.all G.normalized ab cb G.bp b1 sp ph).1
  unfold UnequalScalarJan2.slack at x;unfold d;rw[k];linarith
 refine UnequalPlanJan2.weaken (anchor G pp ph (ab.trans b1.le) lower) ?_
 have p0:=price G.ap G.bp G.cp G.normalized ab cb b1 sp ph r1 (rbox G).2 (le_of_not_ge vc) (covariance G ((smallpos G.bp b1).trans r1))
 unfold base gap d S;rw[k];nlinarith only[p0]
end UnequalAnchorJan2
end

section
namespace UnequalFiberJan2
open ShoreAvJan2 ShoreGramJan2
variable {U A B C D:Type}[Fintype U][Fintype A][Fintype B][Fintype C][Fintype D]
private def fold(e:U≃A×B) (f:U→ℚ) (a:A):ℚ:=av (fun b=> f (e.symm (a,b)))
lemma relab(e:U≃A) (f:A→ℚ):av (fun i=> f (e i))=av f:=by
 unfold av;rw[Equiv.sum_comp e,Fintype.card_congr e]
lemma integrate(e:U≃A×B) (f:U→ℚ) (g:A→ℚ):
 av (fun i=> g (e i).1*f i)=av (fun a=> g a*fold e f a):=by
 let w:=fun z:A×B=> g z.1*f (e.symm z)
 have q:av (fun i=> w (e i))=av w:=relab e w
 calc _=av w:=by simpa only[w,Equiv.symm_apply_apply]using q
      _=av (fun a=> av (fun b=> g a*f (e.symm (a,b)))):=pair (fun a b=> g a*f (e.symm (a,b)))
      _=_:=by simp only[smul,fold]
lemma mass(e:U≃A×B) (f:U→ℚ):av f=av (fold e f):=by simpa only[one_mul]using integrate e f (fun _=>1)
lemma box [Nonempty B](e:U≃A×B) (f:U→ℚ) (h:ShorePlanJan2.boxP f):ShorePlanJan2.boxP (fold e f):=by
 intro a;exact ⟨nonneg (fun b=>(h _).1),bnd (fun b=>(h _).2)⟩
lemma onProjection [Nonempty B](e:U≃A×B) (f:A→ℚ):av (fun i=> f (e i).1)=av f:=by
 have q:=integrate e (fun _=>1) f
 simpa only[mul_one,fold,const]using q
private def ubill(K:A→ C→ℚ) (f:A→ℚ) (g:C→ℚ):ℚ:=both (fun i j=> K i j*f i*g j)
lemma transfer(e:U≃A×B) (v:U≃C×D) (K:A→ C→ℚ) (f g:U→ℚ):
 ShorePlanJan2.bill (fun i j=> K (e i).1 (v j).1) f g=ubill K (fold e f) (fold v g):=by
 unfold ShorePlanJan2.bill ubill both
 calc (av fun i=> av (fun j=> K (e i).1 (v j).1*f i*g j))=
        av (fun i=>(av (fun c=> K (e i).1 c*fold v g c))*f i):=by
          apply ShoreAvJan2.congr;intro i
          calc _=av (fun j=>(K (e i).1 (v j).1*g j)*f i):=ShoreAvJan2.congr fun j=> by ring
               _=_:=by rw[mulR,integrate]
      _=av (fun a=>(av (fun c=> K a c*fold v g c))*fold e f a):=integrate e f (fun a=> av (fun c=> K a c*fold v g c))
      _=_:=by apply ShoreAvJan2.congr;intro a;rw[←mulR];apply ShoreAvJan2.congr;intro c;ring
private def swap12: A×(B×C)≃B×(A×C) where
 toFun t:=(t.2.1,(t.1,t.2.2))
 invFun t:=(t.2.1,(t.1,t.2.2))
 left_inv _:=rfl
 right_inv _:=rfl
private def rotate3: A×(B×C)≃C×(A×B) where
 toFun t:=(t.2.2,(t.1,t.2.1))
 invFun t:=(t.2.1,(t.2.2,t.1))
 left_inv _:=rfl
 right_inv _:=rfl
lemma unnorm {i j:ℕ}(hi:0< i) (hj:0< j) (K:Fin i→ Fin j→ℚ) (f:Fin i→ℚ) (g:Fin j→ℚ):
 (∑a:Fin i,∑b:Fin j,K a b*f a*g b)=(i:ℚ)*(j:ℚ)*ubill K f g:=by
 have m:(i:ℚ)≠0:=by exact_mod_cast hi.ne'
 have n:(j:ℚ)≠0:=by exact_mod_cast hj.ne'
 simp only[ubill,both,av,Fintype.card_fin,←Finset.sum_div];field_simp
end UnequalFiberJan2
end

section
namespace UnequalNatJan2
open Finset ShoreAvJan2 ShoreGramJan2 ShorePlanJan2 UnequalFiberJan2
lemma sumAv {m:ℕ}(hm:0< m) (f:Fin m→ℚ):(∑i,f i)=(m:ℚ)*av f:=by
 have p:(m:ℚ)≠0:=by exact_mod_cast hm.ne'
 simp only[av,Fintype.card_fin];field_simp
private def billU {i j:ℕ}(K:Fin i→ Fin j→ℚ) (f:Fin i→ℚ) (g:Fin j→ℚ):ℚ:=∑a,∑b,K a b*f a*g b
set_option maxHeartbeats 1000000 in
theorem weights (i j k:ℕ) (ij:i≤ j) (kj:k≤ j) (X:Fin i→ Fin j→ℚ) (Y:Fin i→ Fin k→ℚ) (Z:Fin j→ Fin k→ℚ)
 (p:ℚ) (row:∀a,(∑b,X a b)+(∑c,Y a c)=((j:ℚ)+k)*p)
 (cx:∀b,∑a,X a b=(i:ℚ)*p) (cy:∀c,∑a,Y a c=(i:ℚ)*p)
 (xb:∀i j,X i j=0∨X i j=1) (yb:∀i j,Y i j=0∨Y i j=1) (zb:∀i j,Z i j=0∨Z i j=1)
 (tri:∀a b c,X a b*Y a c*Z b c=0):
 ∃f:Fin i→ℚ,∃g:Fin j→ℚ,∃h:Fin k→ℚ,boxP f∧boxP g∧boxP h∧
 (((i:ℚ)+j+k)/2≤(∑a,f a)+(∑b,g b)+(∑c,h c)) ∧ billU X f g+billU Y f h+billU Z g h≤((i:ℚ)+j+k)^2/50:=by
 classical
 by_cases bj:i+j+k≤2*j
 · refine ⟨fun _=>0,fun _=>1,fun _=>0,by intro w;norm_num,by intro w;norm_num,by intro w;norm_num,?_,?_⟩
   · simp only[sum_const_zero,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,mul_one,zero_add,add_zero]
     have h:(i:ℚ)+j+k≤2*j:=by exact_mod_cast bj
     linarith
   · simp only[billU,mul_zero,zero_mul,sum_const_zero,add_zero];positivity
 have hi:0< i:=by omega
 have hj:0< j:=by omega
 have hk:0< k:=by omega
 letI : NeZero i:=⟨hi.ne'⟩
 letI : NeZero j:=⟨hj.ne'⟩
 letI : NeZero k:=⟨hk.ne'⟩
 let N:ℚ:=(i:ℚ)+j+k
 let a:ℚ:=(i:ℚ)/N;let b:ℚ:=(j:ℚ)/N;let c:ℚ:=(k:ℚ)/N
 have ip:(0:ℚ)< i:=by exact_mod_cast hi
 have jp:(0:ℚ)< j:=by exact_mod_cast hj
 have kp:(0:ℚ)< k:=by exact_mod_cast hk
 have np:0< N:=by dsimp only[N];linarith
 have an:a*N=(i:ℚ):=div_mul_cancel₀ _ np.ne'
 have bn:b*N=(j:ℚ):=div_mul_cancel₀ _ np.ne'
 have cn:c*N=(k:ℚ):=div_mul_cancel₀ _ np.ne'
 have norm:a+b+c=1:=by unfold a b c;rw[←add_div,←add_div];exact div_self np.ne'
 let U:=Fin i×(Fin j×Fin k)
 let A:U≃Fin i×(Fin j×Fin k):=Equiv.refl _
 let B:U≃Fin j×(Fin i×Fin k):=swap12
 let Cc:U≃Fin k×(Fin i×Fin j):=rotate3
 let LX:=fun u v:U=> X (A u).1 (B v).1
 let LY:=fun u v:U=> Y (A u).1 (Cc v).1
 let LZ:=fun u v:U=> Z (B u).1 (Cc v).1
 have we(u:U):b*av (LX u)+c*av (LY u)=(b+c)*p:=by
  change b*(av fun v=> X (A u).1 (B v).1)+c*(av fun v=> Y (A u).1 (Cc v).1)=_
  rw[onProjection B,onProjection Cc]
  apply (mul_left_inj' np.ne').mp
  have x:=sumAv hj (X (A u).1); have y:=sumAv hk (Y (A u).1)
  nlinarith only[row (A u).1,x,y,congrArg (fun z:ℚ=> z*av (X (A u).1)) bn,congrArg (fun z:ℚ=> z*av (Y (A u).1)) cn,congrArg (fun z:ℚ=> z*p) bn,congrArg (fun z:ℚ=> z*p) cn]
 have xx(v:U):av (fun u=> LX u v)=p:=by
  change (av (fun u=>(fun a=> X a (B v).1) (A u).1))=p;rw[onProjection A (fun a=> X a (B v).1)]
  have z:=sumAv hi (fun a=> X a (B v).1);rw[cx]at z;exact (mul_left_cancel₀ ip.ne' z).symm
 have yy(v:U):av (fun u=> LY u v)=p:=by
  change (av (fun u=>(fun a=> Y a (Cc v).1) (A u).1))=p;rw[onProjection A (fun a=> Y a (Cc v).1)]
  have z:=sumAv hi (fun a=> Y a (Cc v).1);rw[cy]at z;exact (mul_left_cancel₀ ip.ne' z).symm
 let G:UnequalSceneJan2.World U:=⟨LX,LY,LZ,p,a,b,c,div_pos ip np,div_pos jp np,div_pos kp np,norm,fun _ _=> xb _ _,fun _ _=> yb _ _,fun _ _=> zb _ _,we,xx,yy,fun _ _ _=> tri _ _ _⟩
 have ab:a≤ b:=div_le_div_of_nonneg_right (by exact_mod_cast ij) np.le
 have cb:c≤ b:=div_le_div_of_nonneg_right (by exact_mod_cast kj) np.le
 obtain ⟨f,g,h,fb,gb,hb,hm,hc⟩:=UnequalAnchorJan2.allPlan G ab cb
 let f0:=fold A f;let g0:=fold B g;let h0:=fold Cc h
 refine ⟨f0,g0,h0,UnequalFiberJan2.box A _ fb,UnequalFiberJan2.box B _ gb,UnequalFiberJan2.box Cc _ hb,?_,?_⟩
 · change a*av f+b*av g+c*av h=1/2 at hm
   rw[mass A f,mass B g,mass Cc h]at hm
   change a*av f0+b*av g0+c*av h0=1/2 at hm
   rw[sumAv hi, sumAv hj, sumAv hk]
   change N/2≤_
   nlinarith only[congrArg (fun z:ℚ=> N*z) hm,congrArg (fun z:ℚ=> z*av f0) an,congrArg (fun z:ℚ=> z*av g0) bn,congrArg (fun z:ℚ=> z*av h0) cn]
 · change a*b*ShorePlanJan2.bill LX f g+a*c*ShorePlanJan2.bill LY f h+b*c*ShorePlanJan2.bill LZ g h≤1/50 at hc
   rw[transfer A B X f g,transfer A Cc Y f h,transfer B Cc Z g h]at hc
   change a*b*ubill X f0 g0+a*c*ubill Y f0 h0+b*c*ubill Z g0 h0≤1/50 at hc
   unfold billU;rw[unnorm hi hj,unnorm hi hk,unnorm hj hk]
   change _≤ N^2/50
   have x:a*b*N^2=(i:ℚ)*j:=by rw[←an,←bn];ring
   have y:a*c*N^2=(i:ℚ)*k:=by rw[←an,←cn];ring
   have z:b*c*N^2=(j:ℚ)*k:=by rw[←bn,←cn];ring
   nlinarith only[mul_le_mul_of_nonneg_left hc (sq_nonneg N),congrArg (fun z:ℚ=> z*ubill X f0 g0) x,congrArg (fun z:ℚ=> z*ubill Y f0 h0) y,congrArg (fun z:ℚ=> z*ubill Z g0 h0) z]
end UnequalNatJan2
end

section
namespace UnequalGraphJan2
open Finset SimpleGraph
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

private def CutModel {V:Type}(H:SimpleGraph V):Prop:=
 ∃ i j k : ℕ, i ≤ j ∧ k ≤ j ∧ ∃ e : Role i j k ≃ V,
 (∀a a':Fin i,¬H.Adj (e (left a)) (e (left a')))∧
 (∀b b':Fin j,¬H.Adj (e (mid b)) (e (mid b')))∧
 (∀c c':Fin k,¬H.Adj (e (right c)) (e (right c')))∧
 ∃p:ℚ,
 (∀a:Fin i,(∑b:Fin j,EVal H (e (left a)) (e (mid b)))+
           (∑c:Fin k,EVal H (e (left a)) (e (right c)))=((j:ℚ)+k)*p) ∧
 (∀b:Fin j,∑a:Fin i,EVal H (e (left a)) (e (mid b))=(i:ℚ)*p) ∧
 (∀c:Fin k,∑a:Fin i,EVal H (e (left a)) (e (right c))=(i:ℚ)*p)
theorem natural {V:Type}[Fintype V](H:SimpleGraph V) (tri:H.CliqueFree 3) (model:CutModel H):
 ∃S:Finset V,S.card=Fintype.card V/2∧50*(H.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 obtain ⟨i,j,k,hij,hkj,e,hi,hj,hk,p,ar,ac,cc⟩:=model
 let X:=fun a:Fin i=> fun b:Fin j=> EVal H (e (left a)) (e (mid b))
 let Y:=fun a:Fin i=> fun c:Fin k=> EVal H (e (left a)) (e (right c))
 let Z:=fun b:Fin j=> fun c:Fin k=> EVal H (e (mid b)) (e (right c))
 have nt(a:Fin i) (b:Fin j) (c:Fin k):X a b*Y a c*Z b c=0:=by
  unfold X Y Z EVal
  split_ifs with h1 h2 h3
  all_goals first | exact (H.isIndepSet_neighborSet_of_triangleFree tri (e (left a)) h1 h2 h3.ne h3).elim | norm_num
 obtain ⟨f,g,h,fb,gb,hb,hm,price⟩:=UnequalNatJan2.weights i j k hij hkj X Y Z p ar ac cc (fun _ _=> EValBit _ _ _) (fun _ _=> EValBit _ _ _) (fun _ _=> EValBit _ _ _) nt
 let P:=plan f g h
 let x:V→ℚ:=fun v=> P (e.symm v)
 have xeq(s:Role i j k):x (e s)=P s:=by simp[x]
 have pb(s:Role i j k):0≤ P s∧P s≤1:=by rcases s with a|(b|c);exact fb a;exact gb b;exact hb c
 have xb(v:V):0≤ x v∧x v≤1:=pb _
 have n:Fintype.card V=i+j+k:=by rw[←Fintype.card_congr e];simp[Role,add_assoc]
 have nq:(Fintype.card V:ℚ)=(i:ℚ)+j+k:=by exact_mod_cast n
 have s1:(∑v:V,x v)=∑s:Role i j k,P s:=by rw[←Equiv.sum_comp e x];simp only[xeq]
 have sm:(Fintype.card V:ℚ)/2≤∑v,x v:=by rw[s1,nq];simpa only[P,plan,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,add_assoc]using hm
 have blockEq(s v:Role i j k):EVal H (e s) (e v)=block X Z Y s v:=by
  rcases s with a|(b|c) <;> rcases v with a'|(b'|c')
  all_goals first | exact if_neg (hi a a') | exact if_neg (hj b b') | exact if_neg (hk c c') | rfl | exact EValSym H _ _
 have en:(∑v:V,∑w:V,if H.Adj v w then x v*x w else 0)=2*(bill X f g+bill Z g h+bill Y f h):=by
  have eq(v w:V):(if H.Adj v w then x v*x w else 0)=EVal H v w*x v*x w:=by unfold EVal;split_ifs <;> ring
  simp_rw[eq];rw[←Equiv.sum_comp e (fun v=>∑w:V,EVal H v w*x v*x w)]
  calc _ = ∑s:Role i j k,∑v:Role i j k,EVal H (e s) (e v)*x (e s)*x (e v):=by
         apply sum_congr rfl;intro s _;rw[Equiv.sum_comp e (fun w:V=> EVal H (e s) w*x (e s)*x w)]
       _ = _:=by simp_rw[xeq,blockEq];exact blockBill X Z Y f g h
 change bill X f g+bill Y f h+bill Z g h≤((i:ℚ)+j+k)^2/50 at price
 have price0:bill X f g+bill Z g h+bill Y f h≤(Fintype.card V:ℚ)^2/50:=by rw[nq];linarith
 obtain ⟨S,hs,cost⟩:=BalancedPentagonCoreRound29.round_to H x ((Fintype.card V:ℚ)^2/50) (by positivity) xb sm (by rw[en];linarith)
 refine ⟨S,hs,?_⟩
 exact_mod_cast (show (50:ℚ)*(H.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V:ℚ)^2 by linarith)
theorem dominated {V:Type}[Fintype V](G H:SimpleGraph V) (tri:H.CliqueFree 3) (model:CutModel H) (sub:G≤ H):
 ∃S:Set V,2*S.ncard+1≥ Fintype.card V∧50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2:=by
 obtain ⟨S,c,price⟩:=natural H tri model
 have sub':G.induce (S:Set V)≤ H.induce (S:Set V):=fun _ _ h=> sub h
 have m:=Set.ncard_le_ncard (SimpleGraph.edgeSet_mono sub')
 exact ⟨(S:Set V),by rw[Set.ncard_coe_finset,c];omega,by omega⟩
end
end UnequalGraphJan2
end

open Finset SimpleGraph UnequalGraphJan2
open scoped Classical
noncomputable section
/-- The cut between A and B∪C is biregular. Only B is required to be a largest colour class; A can have any size no greater than B, independently of C. No individual A-to-colour regularity. -/
theorem nonlargestEquitableCut_half {V:Type}[Fintype V](H:SimpleGraph V)(tri:H.CliqueFree 3)
 (i j k:ℕ)(ij:i≤ j)(kj:k≤ j)(p:ℚ)(e:Fin i ⊕ (Fin j ⊕ Fin k) ≃ V)
 (hi:∀a a':Fin i,¬H.Adj (e (Sum.inl a)) (e (Sum.inl a')))
 (hj:∀b b':Fin j,¬H.Adj (e (Sum.inr (Sum.inl b))) (e (Sum.inr (Sum.inl b'))))
 (hk:∀c c':Fin k,¬H.Adj (e (Sum.inr (Sum.inr c))) (e (Sum.inr (Sum.inr c'))))
 (ar:∀a:Fin i,(∑b:Fin j,if H.Adj (e (Sum.inl a)) (e (Sum.inr (Sum.inl b))) then (1:ℚ) else 0)+
                 (∑c:Fin k,if H.Adj (e (Sum.inl a)) (e (Sum.inr (Sum.inr c))) then (1:ℚ) else 0)=((j:ℚ)+k)*p)
 (ac:∀b:Fin j,(∑a:Fin i,if H.Adj (e (Sum.inl a)) (e (Sum.inr (Sum.inl b))) then (1:ℚ) else 0)=(i:ℚ)*p)
 (cc:∀c:Fin k,(∑a:Fin i,if H.Adj (e (Sum.inl a)) (e (Sum.inr (Sum.inr c))) then (1:ℚ) else 0)=(i:ℚ)*p):
 ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(H.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=
 UnequalGraphJan2.natural H tri ⟨i,j,k,ij,kj,e,hi,hj,hk,p,ar,ac,cc⟩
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
 ∃p:ℚ,
 (∀a:Fin i,(∑b:Fin j,EVal H (e (left a)) (e (mid b)))+
           (∑c:Fin k,EVal H (e (left a)) (e (right c)))=((j:ℚ)+k)*p) ∧
 (∀b:Fin j,∑a:Fin i,EVal H (e (left a)) (e (mid b))=(i:ℚ)*p) ∧
 (∀c:Fin k,∑a:Fin i,EVal H (e (left a)) (e (right c))=(i:ℚ)*p)

private def Inherited {V:Type}[Fintype V](G:SimpleGraph V):Prop:=
 ∃ H:SimpleGraph V,H.CliqueFree 3 ∧ OldModel H ∧ 10000*(G\H).edgeSet.ncard≤(Fintype.card V)^2
private def Dominated {V:Type}(G:SimpleGraph V)(P:SimpleGraph V→ Prop):Prop:=
 ∃ H:SimpleGraph V,H.CliqueFree 3 ∧ P H ∧ G≤ H
def H1 : Prop :=
 ∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3 → G.Colorable 3 →
   ¬Inherited G → ¬Dominated G CutModel →
   Dominated G AnyCut →
   ∃ S:Set V,2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2
def H2 : Prop :=
 ∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3 → G.Colorable 3 →
   ¬Inherited G → ¬Dominated G CutModel →
   ¬Dominated G AnyCut →
   ∃ S:Set V,2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R21.H1 :=by
 classical
 intro reg far V _ G tri col old
 by_cases cover:Dominated G CutModel
 · obtain ⟨F,ft,m,subset⟩:=cover
   exact UnequalGraphJan2.dominated G F ft m subset
 · by_cases wider:Dominated G AnyCut
   · exact reg V G tri col old cover wider
   · exact far V G tri col old cover wider
end
end OMA.R_Erdos128_erdos_128_R21_H1_R2
