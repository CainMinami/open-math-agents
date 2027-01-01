import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1
import Mathlib
/-
Exact high-independence profile reduction for the 3-colourable fourteen-site
host (code 468884201944595128743211008). A strict bad profile may be perturbed
without losing any inherited cap, with positive support preserved, to avoid
all half-mask ties and the ties of its 35 maximal independent masks. A
powers-of-two direction and compactness prove this rigorously. Every one of
16384 masks is checked by explicit bit operations in sixteen kernel blocks;
the actual finite automorphisms reduce all maximal independent masks to the
15 canonical representatives in the conventional chart. All original profile
inequalities are transported without weakening. Four groups of representative
charts are the remaining proof obligations, including the small 357-cell
10400 chart separately. The prior 65966-leaf computer-assisted proof by
@damred is not assumed as a theorem. Javier Nunez Gallego-Albertos supplies
the published spectral-class framework and prior structural work is credited
in the parent. This is not a full spectral or unrestricted #128 solution.
-/
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1
namespace H14Moment
open Finset
variable {n:ℕ}
private abbrev Vec(n:ℕ):=Fin n→ℤ
private abbrev Mat(n:ℕ):=Fin n→ Fin n→ℤ
private abbrev Wt(n:ℕ):=Fin n→ℝ
private abbrev totalW(w:Wt n):ℝ:=∑i,w i
private def lval(a:Vec n)(w:Fin n→ℝ):ℝ:=∑i,(a i:ℝ)*w i
private def qval(A:Mat n)(w:Fin n→ℝ):ℝ:=∑i,∑j,(A i j:ℝ)*w i*w j
private def indicator(S:Finset (Fin n)):Vec n:=fun i=> if i∈S then 1 else 0
end H14Moment
namespace ErdosPhysicalShrink25
open H14Moment
variable {n:ℕ}
private abbrev Sol(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i)∧totalW x=totalW w/2∧25*qval A x≤(totalW w)^2
end ErdosPhysicalShrink25
namespace HostPhysical29
open Finset H14Moment ErdosPhysicalShrink25
variable {n:ℕ}
private abbrev W := Wt n
private def sites (s:ℕ) : Finset (Fin n):=univ.filter (fun i=> s.testBit i.val)
private def vmask(s:ℕ):Vec n:=indicator (sites s)
private def one : Vec n:=fun _=>1
private def getrow(a:Array ℤ):Vec n:=fun i=> a[i.val]?.getD 0
private def mass(s:ℕ)(w:Wt n):ℝ:=lval (vmask s) w
theorem massEq(s:ℕ)(w:Wt n):mass s w=∑i∈sites s,w i:=by
 unfold mass vmask lval indicator
 simp only[ite_mul,Int.cast_ite,Int.cast_one,Int.cast_zero,one_mul,zero_mul,←sum_filter]
 congr 1;ext i;simp
theorem lvalOne(w:Wt n):lval one w=totalW w:=by simp[lval,one,totalW]
theorem maskNonneg(s:ℕ)(w:Wt n)(nn:∀i,0≤ w i):0≤ mass s w:=by
 rw[massEq];exact sum_nonneg fun i _=> nn i
theorem subsetMass(s t:ℕ)(w:Wt n)(nn:∀i,0≤ w i)(sub:(sites s:Finset (Fin n))⊆sites t):mass s w≤ mass t w:=by
 rw[massEq,massEq];exact sum_le_sum_of_subset_of_nonneg sub fun i _ _=> nn i
theorem lvale (v:Vec n)(w:Wt n):lval v w=∑i,(v i:ℝ)*w i:=rfl
theorem lAdd (a b:Vec n)(w:Wt n):lval (fun i=> a i+b i) w=lval a w+lval b w:=by simp[lval,add_mul,sum_add_distrib]
theorem lScale (a:ℤ)(v:Vec n)(w:Wt n):lval (fun i=> a*v i) w=(a:ℝ)*lval v w:=by simp[lval,mul_sum,mul_assoc]
end HostPhysical29

/- Real-weight transport along finite graph homomorphisms. Adjacencies at zero-mass
sites may be arbitrary; no regularity, surjectivity or positive-fibre assumption is needed. -/
namespace ErdosWeightedHom
open Finset H14Moment
private abbrev Sol {n:ℕ}(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2
private def All {n:ℕ}(A:Mat n):Prop:=∀w:Wt n,(∀i,0≤ w i)→ Sol A w
variable {n m:ℕ}
private def push(f:Fin n→ Fin m)(w:Wt n)(t:Fin m):ℝ:=∑i,if f i=t then w i else 0
theorem total(f:Fin n→ Fin m)(w:Wt n):totalW (push f w)=totalW w:=by
 unfold totalW push;rw[sum_comm];simp
theorem positive(f:Fin n→ Fin m)(w:Wt n)(hw:∀i,0≤ w i)(t:Fin m):0≤ push f w t:=by
 apply sum_nonneg;intro i _;split <;> simp_all
theorem gather(f:Fin n→ Fin m)(u:Wt n)(v:Wt m):
 (∑i,u i*v (f i))=∑j,push f u j*v j:=by
 unfold push;simp_rw[sum_mul];rw[sum_comm]
 apply sum_congr rfl;intro i _
 simp only[ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
theorem times(f:Fin n→ Fin m)(w:Wt n)(v:Wt m)(j:Fin m):
 push f (fun i=> w i*v (f i)) j=push f w j*v j:=by
 unfold push;rw[sum_mul];apply sum_congr rfl;intro i _
 by_cases e:f i=j <;> simp[e]
theorem qpull(f:Fin n→ Fin m)(B:Mat m)(x:Wt n):
 qval (fun i j=> B (f i) (f j)) x=qval B (push f x):=by
 calc
  _=∑i,x i*∑j,x j*(B (f i) (f j):ℝ):=by
    unfold qval;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
  _=∑i,x i*∑s,push f x s*(B (f i) s:ℝ):=by
    apply sum_congr rfl;intro i _;rw[gather f x (fun s=>(B (f i) s:ℝ))]
  _=∑t,push f x t*∑s,push f x s*(B t s:ℝ):=gather f x (fun t=>∑s,push f x s*(B t s:ℝ))
  _=_:=by
    unfold qval;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
theorem transfer(A:Mat n)(B:Mat m)(f:Fin n→ Fin m)(w:Wt n)(hw:∀i,0≤ w i)
 (morph:∀i j,w i≠0→ w j≠0→ A i j≤ B (f i) (f j))(good:Sol B (push f w)):Sol A w:=by
 classical
 obtain ⟨y,cap,sz,cost⟩:=good
 let u:=push f w
 let r:Wt m:=fun j=> if u j=0 then 0 else y j/u j
 have b(j):0≤ r j ∧ r j≤1:=by
  unfold r;split
  · norm_num
  · rename_i h;have pos:=lt_of_le_of_ne (positive f w hw j) (Ne.symm h)
    exact ⟨div_nonneg (cap j).1 pos.le,(div_le_one₀ pos).mpr (cap j).2⟩
 let x:Wt n:=fun i=> w i*r (f i)
 have xc(i):0≤ x i ∧ x i≤ w i:=⟨mul_nonneg (hw i) (b _).1,by simpa [x] using mul_le_mul_of_nonneg_left (b (f i)).2 (hw i)⟩
 have grouped:push f x=y:=by
   funext j;change push f (fun i=> w i*r (f i)) j=y j;rw[times]
   change u j*r j=y j
   by_cases z:u j=0
   · have yz:y j=0:=le_antisymm ((cap j).2.trans_eq z) (cap j).1
     simp[z,yz]
   · simp only[r,if_neg z];field_simp
 have sq:qval A x≤ qval (fun i j=> B (f i) (f j)) x:=by
  unfold qval;apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
  by_cases h:w i=0
  · simp[x,h]
  by_cases k:w j=0
  · simp[x,k]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast morph i j h k) (xc i).1) (xc j).1
 rw[qpull f B x,grouped]at sq;rw[total]at sz cost
 refine ⟨x,xc,?_,by linarith⟩
 rw[←total f x,grouped,sz]
end ErdosWeightedHom

namespace FourteenProfile41
open Finset H14Moment ErdosWeightedHom
private abbrev Site:=Fin 14
private abbrev W:=Wt 14
private def rows (g:Bool):Array Nat:=if g then #[14848,14592,13824,13568,10432,9408,4656,4400,650,325,2092,1043,207,63] else #[12608,10432,12576,10400,1920,1100,547,4122,2069,14416,14384,1802,1669,1551]
private def adj(g:Bool)(i j:Site):Bool:=((rows g)[i.val]?.getD 0).testBit j.val
private def mat(g:Bool)(i j:Site):Int:=if adj g i j then 1 else 0
private def Indep(g:Bool)(I:Finset Site):Prop:=∀i∈I,∀j∈I,adj g i j=false
private def nbr(g:Bool)(I:Finset Site):Finset Site:=univ.filter (fun j=>∃i∈I,adj g i j=true)
private def cutMat(g:Bool)(I:Finset Site)(i j:Site):Int:=if adj g i j=true∧(i∈I↔j∈I) then 1 else 0
private def defectMat(g:Bool)(C:Site→ Fin 5)(i j:Site):Int:=if adj g i j=true∧(((C i).val+1)%5==(C j).val || ((C j).val+1)%5==(C i).val)=false then 1 else 0
private def Profile(g:Bool)(w:W):Prop:=
 (∀i,0≤ w i)∧0< totalW w∧(∀i,5*w i< totalW w)∧
 (∀I:Finset Site,Indep g I→5*(∑i∈I,w i)<2*totalW w)∧
 (∀I:Finset Site,Indep g I→0<(∑i∈I,w i)→23*(∑i∈I,w i)+2*totalW w<25*(∑j∈nbr g I,w j))∧
 (∀I:Finset Site,3*(totalW w)^2<50*qval (cutMat g I) w)∧
 (∀C:Site→ Fin 5,(totalW w)^2<1000*qval (defectMat g C) w)∧
 (∀e:Fin 5→ Site,(∀i j,adj g (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image e,w i)<17*totalW w)
private def High:Prop:=∀w:W,Profile false w→(∀i,0< w i)→(∃I:Finset Site,Indep false I∧9*totalW w<25*(∑i∈I,w i))→ ErdosPhysicalShrink25.Sol (mat false) w
end FourteenProfile41

namespace Low36Certificate42
open Finset H14Moment HostPhysical29 FourteenProfile41
private def indepMasks:List Nat:=[31, 51, 92, 547, 673, 802, 928, 1100, 1220, 1352, 1472, 1551, 1669, 1802, 1920, 2069, 2097, 2132, 2181, 2209, 2244, 4122, 4146, 4184, 4362, 4386, 4424, 8608, 8640, 10400, 10432, 12576, 12608, 14384, 14416]
-- The complete mask list is filled with all 35 independent maximal masks,
-- not merely the 15 representatives used by the high-independent chart.

instance(g:Bool)(I:Finset (Fin 14)):Decidable (Indep g I):=by unfold Indep;infer_instance
end Low36Certificate42

namespace ConeLinear40
open Finset H14Moment HostPhysical29
variable {n:ℕ}
private def guard(s:Nat):Vec n:=fun i=>1-2*vmask s i
lemma guardVal(w:Wt n)(s:Nat):lval (guard s) w=totalW w-2*mass s w:=by
 have e:guard (n:=n) s=fun i=> HostPhysical29.one i+(-2)*vmask s i:=by funext i;unfold guard HostPhysical29.one;ring
 rw[e,lAdd,lScale,lvalOne];change totalW w+(-2:ℤ)*mass s w=totalW w-2*mass s w;norm_num;ring

end ConeLinear40

/- Density of the genuinely generic strict weighted spectral profile.
The perturbation only removes ties; it cannot change a strict cap or an
actual strict counterexample to the weighted sparse-half inequality. -/
namespace FourteenGeneric42
open Finset Set Filter Topology H14Moment HostPhysical29 FourteenProfile41
private abbrev W:=Wt 14
private abbrev Site:=Fin 14
variable {n:ℕ}
private def box (n:ℕ)(R:ℝ):Set (Wt n):=Set.Icc (fun _=>0) (fun _=> R)
theorem continuousT:Continuous (totalW (n:=n)):=by unfold totalW;fun_prop
theorem continuousQ (A:Mat n):Continuous (qval A):=by unfold qval;fun_prop
theorem continuousL (a:Vec n):Continuous (lval a):=by unfold lval;fun_prop
-- Arbitrary bounded boxes rather than normalizing the input capacities.
theorem boundedClosed(A:Mat n)(R:ℝ):IsClosed (box n R ∩ {w:Wt n | ErdosPhysicalShrink25.Sol A w}):=by
 let K:=box n R
 have comp:IsCompact K:=by exact isCompact_Icc
 let Dom:Set (Wt n × Wt n):={p|(∀i,p.2 i≤ p.1 i) ∧ totalW p.2=totalW p.1/2 ∧ 25*qval A p.2≤(totalW p.1)^2}
 have cl:IsClosed Dom:=by
  have eq:Dom=((⋂i:Fin n,{p:Wt n × Wt n|p.2 i≤ p.1 i}) ∩ {p|totalW p.2=totalW p.1/2} ∩ {p|25*qval A p.2≤(totalW p.1)^2}):=by ext v;simp [Dom,and_assoc]
  rw[eq]
  exact ((isClosed_iInter fun i=> isClosed_le ((continuous_apply i).comp continuous_snd) ((continuous_apply i).comp continuous_fst)).inter
       (isClosed_eq (continuousT.comp continuous_snd) ((continuousT.comp continuous_fst).div_const 2))).inter
       (isClosed_le (continuous_const.mul ((continuousQ A).comp continuous_snd)) ((continuousT.comp continuous_fst).pow 2))
 have pr:=((comp.prod comp).inter_right cl).image continuous_fst
 have eq:(box n R ∩ {w:Wt n | ErdosPhysicalShrink25.Sol A w})=Prod.fst '' ((K ×ˢ K) ∩ Dom):=by
  ext w;constructor
  · rintro ⟨wb,x,cap,sz,cost⟩
    refine ⟨(w,x),⟨⟨wb,⟨fun i=>(cap i).1,fun i=>(cap i).2.trans (wb.2 i)⟩⟩,fun i=>(cap i).2,sz,cost⟩,rfl⟩
  · rintro ⟨⟨w,x⟩,⟨⟨wb,xb⟩,clip,sz,cost⟩,rfl⟩;exact ⟨wb,x,fun i=>⟨xb.1 i,clip i⟩,sz,cost⟩
 rw[eq];exact pr.isClosed

private def mix (t:ℝ)(w u:Wt n):Wt n:=fun i=>(1-t)*w i+t*u i
lemma towards (w u:Wt n):Tendsto (fun t:ℝ=> mix t w u) (𝓝[>]0) (𝓝 w):=by
 have c:Continuous (fun t:ℝ=> mix t w u):=continuous_pi fun i=> by unfold mix;fun_prop
 have z:mix 0 w u=w:=by funext i;simp [mix]
 have h:Tendsto (fun t:ℝ=> mix t w u) (𝓝[>]0) (𝓝 (mix 0 w u)):=c.continuousAt.continuousWithinAt
 simpa only[z] using h
lemma strictEventually(w u:Wt n)(f g:Wt n→ℝ)(fc:Continuous f)(gc:Continuous g)(h:f w< g w):
 ∀ᶠ t:ℝ in 𝓝[>]0,f (mix t w u)< g (mix t w u):=
 ((fc.continuousAt.tendsto.comp (towards w u))).eventually_lt ((gc.continuousAt.tendsto.comp (towards w u))) h
lemma avoidOne (a:Vec n)(w u:Wt n)(hu:lval a u≠0):∀ᶠ t:ℝ in 𝓝[>]0,lval a (mix t w u)≠0:=by
 by_cases hw:lval a w=0
 · filter_upwards [(self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>]0)] with t ht
   have eq:lval a (mix t w u)=(1-t)*lval a w+t*lval a u:=by
    simp only[lval,mix,Finset.mul_sum,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _;ring
   rw[eq,hw,mul_zero,zero_add];exact mul_ne_zero (ne_of_gt ht) hu
 · exact ((continuousL a).continuousAt.tendsto.comp (towards w u)).eventually_ne hw
lemma profileEventually(g:Bool)(w u:W)(h:Profile g w)(wp:∀i,0< w i):∀ᶠ t:ℝ in 𝓝[>]0,Profile g (mix t w u)∧(∀i,0< mix t w u i):=by
 have epos:∀ᶠ t:ℝ in 𝓝[>]0,∀i:Site,0< mix t w u i:=eventually_all.mpr fun i=> strictEventually w u (fun _=>0) (fun v=> v i) continuous_const (continuous_apply i) (wp i)
 have et:∀ᶠ t:ℝ in 𝓝[>]0,0< totalW (mix t w u):=strictEventually w u (fun _=>0) totalW continuous_const continuousT h.2.1
 have ea:∀ᶠ t:ℝ in 𝓝[>]0,∀i:Site,5*mix t w u i< totalW (mix t w u):=eventually_all.mpr fun i=> strictEventually w u (fun v=>5*v i) totalW (by fun_prop) continuousT (h.2.2.1 i)
 have ei:∀ᶠ t:ℝ in 𝓝[>]0,∀I:Finset Site,Indep g I→5*(∑i∈I,mix t w u i)<2*totalW (mix t w u):=by
  apply eventually_all.mpr;intro I
  by_cases a:Indep g I
  · apply (strictEventually w u (fun v=>5*(∑i∈I,v i)) (fun v=>2*totalW v) (by fun_prop) (by unfold totalW;fun_prop) (h.2.2.2.1 I a)).mono
    intro t ht _;exact ht
  · exact Eventually.of_forall (fun _ p=> False.elim (a p))
 have eg:∀ᶠ t:ℝ in 𝓝[>]0,∀I:Finset Site,Indep g I→0<(∑i∈I,mix t w u i)→23*(∑i∈I,mix t w u i)+2*totalW (mix t w u)<25*(∑j∈nbr g I,mix t w u j):=by
  apply eventually_all.mpr;intro I
  by_cases a:Indep g I∧I.Nonempty
  · have p:0<(∑i∈I,w i):=sum_pos (fun i _=> wp i) a.2
    apply (strictEventually w u (fun v=>23*(∑i∈I,v i)+2*totalW v) (fun v=>25*(∑j∈nbr g I,v j)) (by unfold totalW;fun_prop) (by fun_prop) (h.2.2.2.2.1 I a.1 p)).mono
    intro t ht _ _;exact ht
  · apply Eventually.of_forall;intro t ai nz
    exact False.elim (a ⟨ai,by by_contra! empt;rw[empt,sum_empty]at nz;exact (lt_irrefl _ nz)⟩)
 have ec:∀ᶠ t:ℝ in 𝓝[>]0,∀I:Finset Site,3*(totalW (mix t w u))^2<50*qval (cutMat g I) (mix t w u):=by
  apply eventually_all.mpr;intro I;exact strictEventually w u (fun v=>3*(totalW v)^2) (fun v=>50*qval (cutMat g I) v) (by unfold totalW;fun_prop) (by unfold qval;fun_prop) (h.2.2.2.2.2.1 I)
 have ed:∀ᶠ t:ℝ in 𝓝[>]0,∀C:Site→ Fin 5,(totalW (mix t w u))^2<1000*qval (defectMat g C) (mix t w u):=by
  apply eventually_all.mpr;intro C;exact strictEventually w u (fun v=>(totalW v)^2) (fun v=>1000*qval (defectMat g C) v) (by unfold totalW;fun_prop) (by unfold qval;fun_prop) (h.2.2.2.2.2.2.1 C)
 have ep:∀ᶠ t:ℝ in 𝓝[>]0,∀e:Fin 5→ Site,(∀i j,adj g (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val))→20*(∑i∈univ.image e,mix t w u i)<17*totalW (mix t w u):=by
  apply eventually_all.mpr;intro e
  by_cases a:∀i j,adj g (e i) (e j)=((i.val+1)%5==j.val || (j.val+1)%5==i.val)
  · apply (strictEventually w u (fun v=>20*(∑i∈univ.image e,v i)) (fun v=>17*totalW v) (by fun_prop) (by unfold totalW;fun_prop) (h.2.2.2.2.2.2.2 e a)).mono
    intro t ht _;exact ht
  · exact Eventually.of_forall (fun _ p=> False.elim (a p))
 filter_upwards [epos,et,ea,ei,eg,ec,ed,ep] with t hp ht ha hi hg hc hd hpent
 exact ⟨⟨fun i=>(hp i).le,ht,ha,hi,hg,hc,hd,hpent⟩,hp⟩
lemma badEventually(A:Mat n)(w u:Wt n)(wn:∀i,0≤ w i)(un:∀i,0≤ u i)(bad:¬ErdosPhysicalShrink25.Sol A w):
 ∀ᶠ t:ℝ in 𝓝[>]0,¬ErdosPhysicalShrink25.Sol A (mix t w u):=by
 let R:=max (totalW w) (totalW u)
 have wb:w∈box n R:=⟨wn,fun i=>(single_le_sum (fun j _=> wn j) (mem_univ i)).trans (le_max_left _ _)⟩
 have ub:u∈box n R:=⟨un,fun i=>(single_le_sum (fun j _=> un j) (mem_univ i)).trans (le_max_right _ _)⟩
 have ne:w∈(box n R ∩ {v:Wt n|ErdosPhysicalShrink25.Sol A v})ᶜ:=fun p=> bad p.2
 have e:= (towards w u).eventually_mem ((boundedClosed A R).isOpen_compl.mem_nhds ne)
 have lo:∀ᶠ t:ℝ in 𝓝[>]0,0< t:=(self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>]0)
 have hi:∀ᶠ t:ℝ in 𝓝[>]0,t<1:=eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
 filter_upwards [e,lo,hi] with t nt tl th hgood
 apply nt;refine ⟨?_,hgood⟩
 refine ⟨fun i=>?_,fun i=>?_⟩
 · unfold mix;positivity [wn i,un i]
 · unfold mix;have p:=mul_le_mul_of_nonneg_left (wb.2 i) (sub_nonneg.mpr th.le);have q:=mul_le_mul_of_nonneg_left (ub.2 i) tl.le;linarith only[p,q]
end FourteenGeneric42

namespace FourteenNoTies42
open Finset Filter Topology H14Moment HostPhysical29 FourteenProfile41 FourteenGeneric42 ConeLinear40
private abbrev W:=Wt 14
private abbrev Site:=Fin 14
private abbrev MaxMasks:=Low36Certificate42.indepMasks
private def pwN(i:Site):Nat:=2^i.val
private def pw:W:=fun i=> pwN i
private def massN(m:Nat):Nat:=∑i:Site,if m.testBit i.val then pwN i else 0
lemma massNat(m:Nat):mass m pw=(massN m:ℝ):=by
 rw[massEq];unfold sites massN pw;rw[sum_filter];push_cast;apply sum_congr rfl;intro i _;split <;> simp_all
lemma totalNat:(∑i:Site,pwN i)=16383:=by decide +kernel
lemma totalPow:totalW pw=16383:=by unfold totalW pw;exact_mod_cast totalNat
lemma maskPow:∀m∈MaxMasks,massN m=m:=by decide +kernel
lemma halfNonzero(m:Nat):lval (guard m) pw≠0:=by
 rw[guardVal,massNat,totalPow];intro h
 have p:(2:ℕ)*massN m=16383:=by exact_mod_cast (show (2:ℝ)*(massN m:ℝ)=16383 by linarith)
 omega

private def NoHalf(w:W):Prop:=∀m:Fin 16384,2*mass m.val w≠totalW w
private def Distinct(w:W):Prop:=∀a∈MaxMasks,∀b∈MaxMasks,a≠b→ mass a w≠mass b w
lemma halfEventually(w:W):∀ᶠ t:ℝ in 𝓝[>]0,NoHalf (mix t w pw):=by
 apply eventually_all.mpr;intro m
 apply (avoidOne (guard m.val) w pw (halfNonzero m.val)).mono
 intro t ht h;apply ht;rw[guardVal,h,sub_self]
private def diff(a b:Nat):Vec 14:=fun i=> vmask a i-vmask b i
lemma diffVal(a b:Nat)(w:W):lval (diff a b) w=mass a w-mass b w:=by
 have e:diff a b=fun i=> vmask a i+(-1)*vmask b i:=by funext i;unfold diff;ring
 rw[e,lAdd,lScale];unfold mass;norm_num;ring
lemma distinctEventually(w:W):∀ᶠ t:ℝ in 𝓝[>]0,Distinct (mix t w pw):=by
 apply (eventually_all_finite (List.finite_toSet MaxMasks)).mpr;intro a ha
 apply (eventually_all_finite (List.finite_toSet MaxMasks)).mpr;intro b hb
 by_cases e:a=b
 · exact Eventually.of_forall (fun _ z=> False.elim (z e))
 · have ne:lval (diff a b) pw≠0:=by
    rw[diffVal,massNat,massNat,maskPow a ha,maskPow b hb]
    intro ht;apply e;exact_mod_cast (show (a:ℝ)=b by linarith)
   apply (avoidOne (diff a b) w pw ne).mono
   intro t ht _ h;apply ht;rw[diffVal,h,sub_self]
/- It is enough to verify the high-independence profile off all half-mask
 hyperplanes and off all ties between the 35 maximal independent masks.
 No good or bad limiting case is dropped: strict violations are open. -/
theorem high(chart:∀w:W,Profile false w→(∀i,0< w i)→(∃I:Finset Site,Indep false I∧9*totalW w<25*(∑i∈I,w i))→ NoHalf w→ Distinct w→ ErdosPhysicalShrink25.Sol (mat false) w):FourteenProfile41.High:=by
 intro w h wp hh
 by_contra bad
 obtain ⟨I,ind,big⟩:=hh
 have ehi:=strictEventually w pw (fun v=>9*totalW v) (fun v=>25*(∑i∈I,v i)) (by unfold totalW;fun_prop) (by fun_prop) big
 have hbad:=badEventually (mat false) w pw h.1 (fun i=> by unfold pw;positivity) bad
 have all:∀ᶠ t:ℝ in 𝓝[>]0,False:=by
  filter_upwards [profileEventually false w pw h wp,ehi,hbad,halfEventually w,distinctEventually w] with t hp hi hb hn hd
  exact hb (chart (mix t w pw) hp.1 hp.2 ⟨I,ind,hi⟩ hn hd)
 obtain ⟨_,f⟩:=all.exists;exact f
end FourteenNoTies42

namespace FourteenOrbitCore42
open Finset H14Moment HostPhysical29 FourteenProfile41 FourteenNoTies42 ErdosWeightedHom
private abbrev W:=Wt 14
private abbrev Site:=Fin 14
private abbrev M:=Low36Certificate42.indepMasks
private def reps:List Nat:=[31,51,547,673,928,1551,1669,1920,2069,2097,2181,2209,8608,10400,14384]
private def foldMask(xs:List Site):Nat:=xs.foldr (fun i a=>2^i.val ||| a) 0
private def encode(I:Finset Site):Nat:=foldMask ((List.finRange 14).filter (fun j=> decide (j∈I)))
lemma foldBits(xs:List Site)(j:Site):(foldMask xs).testBit j.val=decide (j∈xs):=by
 induction xs with
 | nil=> simp[foldMask]
 | cons i r ih=>
  simp only[foldMask,List.foldr_cons,Nat.testBit_lor,Nat.testBit_two_pow]
  change (decide (i.val=j.val) || (foldMask r).testBit j.val)=_
  rw[ih];by_cases e:i=j
  · subst i;simp
  · have ne:i.val≠j.val:=fun h=> e (Fin.ext h);simp[ne,Ne.symm e]
lemma foldBound(xs:List Site):foldMask xs<2^14:=by
 induction xs with
 | nil=> decide
 | cons i r ih=>
  apply Nat.or_lt_two_pow _ ih
  exact Nat.pow_lt_pow_right (by decide) i.isLt
lemma encodeBound(I:Finset Site):encode I<16384:=foldBound _
lemma decode(I:Finset Site):sites (encode I)=I:=by
 ext j;unfold encode sites;rw[mem_filter];simp [foldBits,List.mem_finRange]
private def chooseMask(m:Nat):Nat:=(M.find? (fun j=> m&&&j==m)).getD 0
private def CoverAt(m:Nat):Prop:=Indep false (sites m)→ chooseMask m∈M∧(sites m:Finset Site)⊆sites (chooseMask m)
instance(m:Nat):Decidable (CoverAt m):=by unfold CoverAt;infer_instance

private def permutations:Array (Array Nat):=#[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13],#[1,0,3,2,4,5,6,8,7,9,10,12,11,13],#[2,3,0,1,4,6,5,7,8,10,9,11,12,13],#[3,2,1,0,4,6,5,8,7,10,9,12,11,13]]
private def perm(p:Fin 4)(i:Site):Site:=⟨((((permutations[p.val]?.getD #[])[i.val]?.getD 0)%14)),Nat.mod_lt _ (by decide)⟩
lemma inv:∀p:Fin 4,∀i:Site,perm p (perm p i)=i:=by decide +kernel
lemma inj(p:Fin 4):Function.Injective (perm p):=by intro i j h;have q:=congrArg (perm p) h;rw[inv,inv]at q;exact q
lemma auto:∀p:Fin 4,∀i j:Site,adj false (perm p i) (perm p j)=adj false i j:=by decide +kernel
lemma morph(p:Fin 4)(i j:Site):mat false i j=mat false (perm p i) (perm p j):=by unfold mat;rw[auto]
private def imageMask(p:Fin 4)(m:Nat):Nat:=encode ((sites m:Finset Site).image (perm p))
lemma imageCheck:∀p:Fin 4,∀m∈M,imageMask p m∈M:=by decide +kernel
-- Every orbit has its explicitly verified canonical representative.
-- Finite indices avoid an unbounded Nat existential in the kernel check.
private def repAt(i:Fin 15):Nat:=reps[i.val]?.getD 0
lemma repsCheck:∀m∈M,∃p:Fin 4,∃i:Fin 15,imageMask p (repAt i)=m:=by decide +kernel
lemma repMem:∀i:Fin 15,repAt i∈reps∧repAt i∈M:=by decide +kernel
lemma imageEq(p:Fin 4)(m:Nat):sites (imageMask p m)=(sites m:Finset Site).image (perm p):=decode _
lemma maskInject(m n:Nat)(hm:m<16384)(hn:n<16384)(eq:(sites m:Finset Site)=sites n):m=n:=by
 apply Nat.eq_of_testBit_eq;intro i
 by_cases e:i<14
 · have h:=congrArg (fun I:Finset Site=>⟨i,e⟩∈I) eq
   change ((⟨i,e⟩:Site)∈sites m)=((⟨i,e⟩:Site)∈sites n) at h
   simp only[sites,mem_filter,mem_univ,true_and]at h
   cases hm0:m.testBit i <;> cases hn0:n.testBit i <;> simp_all
 · have hi:14 ≤ i:=by omega
   have hpow:16384 ≤ 2^i:=Nat.pow_le_pow_right Nat.zero_lt_two hi
   have h1:m.testBit i=false:=Nat.testBit_eq_false_of_lt (hm.trans_le hpow)
   have h2:n.testBit i=false:=Nat.testBit_eq_false_of_lt (hn.trans_le hpow)
   rw[h1,h2]
lemma allBound:∀m∈M,m<16384:=by decide +kernel
lemma imageDistinct(p:Fin 4)(a b:Nat)(ha:a∈M)(hb:b∈M)(ne:a≠b):imageMask p a≠imageMask p b:=by
 intro h;apply ne
 have q:(sites a:Finset Site).image (perm p)=(sites b).image (perm p):=by rw[←imageEq,←imageEq,h]
 have e:=image_injective (inj p) q
 exact maskInject a b (allBound a ha) (allBound b hb) e

private def move(p:Fin 4)(w:W):W:=fun i=> w (perm p i)
lemma pushEq(p:Fin 4)(w:W):push (perm p) w=move p w:=by
 funext t;unfold push move;rw[sum_eq_single (perm p t)]
 · simp[inv]
 · intro i _ ne;have q:perm p i≠t:=fun e=> ne (by have z:=congrArg (perm p) e;simpa only[inv] using z);simp[q]
 · simp
lemma moveTotal(p:Fin 4)(w:W):totalW (move p w)=totalW w:=by rw[←pushEq,ErdosWeightedHom.total]
lemma massImage(p:Fin 4)(w:W)(I:Finset Site):(∑i∈I.image (perm p),w i)=∑j∈I,move p w j:=sum_image (inj p).injOn
lemma massMove(p:Fin 4)(w:W)(m:Nat):mass m (move p w)=mass (imageMask p m) w:=by rw[massEq,massEq,imageEq,massImage]
lemma hoodImage(p:Fin 4)(I:Finset Site):nbr false (I.image (perm p))=(nbr false I).image (perm p):=by
 classical
 ext j;constructor
 · intro h;obtain ⟨i,hi,e⟩:=(mem_filter.mp h).2;obtain ⟨k,hk,rfl⟩:=mem_image.mp hi
   refine mem_image.mpr ⟨perm p j,mem_filter.mpr ⟨mem_univ _,k,hk,?_⟩,inv p j⟩
   have q:=auto p k (perm p j);rw[inv,e]at q;exact q.symm
 · intro h;obtain ⟨k,hk,rfl⟩:=mem_image.mp h;obtain ⟨i,hi,e⟩:=(mem_filter.mp hk).2
   exact mem_filter.mpr ⟨mem_univ _,perm p i,mem_image.mpr ⟨i,hi,rfl⟩,by rwa[auto]⟩
lemma independentImage(p:Fin 4)(I:Finset Site)(hi:Indep false I):Indep false (I.image (perm p)):=by
 intro i hi0 j hj;obtain ⟨a,ha,rfl⟩:=mem_image.mp hi0;obtain ⟨b,hb,rfl⟩:=mem_image.mp hj;rw[auto];exact hi a ha b hb
lemma qtransport(p:Fin 4)(w:W)(F B:Mat 14)(eq:∀i j:Site,F (perm p i) (perm p j)=B i j):qval F w=qval B (move p w):=by
 rw[←pushEq,←qpull (perm p) B];congr 1;funext i j;have e:=eq (perm p i) (perm p j);rw[inv,inv]at e;exact e
lemma memImage(p:Fin 4)(I:Finset Site)(i:Site):perm p i∈I.image (perm p)↔i∈I:=by
 constructor
 · intro h;obtain ⟨j,hj,e⟩:=mem_image.mp h;have q:=inj p e;simpa[q]using hj
 · intro h;exact mem_image.mpr ⟨i,h,rfl⟩
theorem profileMove(p:Fin 4)(w:W)(h:Profile false w):Profile false (move p w):=by
 classical
 refine ⟨fun i=> h.1 _,by rw[moveTotal];exact h.2.1,fun i=>?_,?_,?_,?_,?_,?_⟩
 · rw[moveTotal];exact h.2.2.1 _
 · intro I a;have q:=h.2.2.2.1 (I.image (perm p)) (independentImage p I a);rw[massImage]at q;rw[moveTotal];exact q
 · intro I a nz;have q:=h.2.2.2.2.1 (I.image (perm p)) (independentImage p I a) (by rwa[massImage]);rw[hoodImage,massImage,massImage]at q;rw[moveTotal];exact q
 · intro I
   let F:=cutMat false (I.image (perm p))
   have eq:∀i j:Site,F (perm p i) (perm p j)=cutMat false I i j:=by intro i j;unfold F cutMat;simp only[auto,memImage]
   have q:=h.2.2.2.2.2.1 (I.image (perm p));change 3*(totalW w)^2<50*qval F w at q
   rw[qtransport p w F (cutMat false I) eq,←moveTotal p w]at q;exact q
 · intro C
   let E:Site→ Fin 5:=fun i=> C (perm p i)
   let F:=defectMat false E
   have eq:∀i j:Site,F (perm p i) (perm p j)=defectMat false C i j:=by intro i j;unfold F E defectMat;simp only[auto,inv]
   have q:=h.2.2.2.2.2.2.1 E;change (totalW w)^2<1000*qval F w at q
   rw[qtransport p w F (defectMat false C) eq,←moveTotal p w]at q;exact q
 · intro e eh
   have q:=h.2.2.2.2.2.2.2 (fun i=> perm p (e i)) (by intro i j;rw[auto];exact eh i j)
   have z:univ.image (fun i=> perm p (e i))=(univ.image e).image (perm p):=by rw[image_image];rfl
   rw[z,massImage]at q;rw[moveTotal];exact q
lemma noHalfMove(p:Fin 4)(w:W)(h:NoHalf w):NoHalf (move p w):=by
 intro m;rw[massMove,moveTotal];exact h ⟨imageMask p m.val,encodeBound _⟩
lemma solMove(p:Fin 4)(w:W)(wn:∀i,0≤ w i)(good:ErdosPhysicalShrink25.Sol (mat false) (move p w)):ErdosPhysicalShrink25.Sol (mat false) w:=by
 rw[←pushEq]at good
 exact transfer (mat false) (mat false) (perm p) w wn (fun i j _ _=>(morph p i j).le) good

private def Region(m:Nat)(w:W):Prop:=Profile false w∧(∀i,0< w i)∧NoHalf w∧9*totalW w<25*mass m w∧∀j∈M,j≠m→ mass j w< mass m w
lemma maxChoice(covered:∀I:Finset Site,Indep false I→∃m∈M,I⊆sites m)(w:W)(nn:∀i,0≤ w i)(high:∃I:Finset Site,Indep false I∧9*totalW w<25*(∑i∈I,w i)):
 ∃m∈M,9*totalW w<25*mass m w∧∀j∈M,mass j w≤ mass m w:=by
 classical
 have ne:(M.toFinset:Finset Nat).Nonempty:=by decide +kernel
 obtain ⟨m,hm,p⟩:=exists_max_image M.toFinset (fun m=> mass m w) ne
 obtain ⟨I,ind,big⟩:=high;obtain ⟨j,hj,ss⟩:=covered I ind
 have e:(∑i∈I,w i)≤ mass j w:=by rw[massEq];exact sum_le_sum_of_subset_of_nonneg ss (fun i _ _=> nn i)
 exact ⟨m,List.mem_toFinset.mp hm,by have q:=p j (List.mem_toFinset.mpr hj);linarith only[big,e,q],fun j hj=> p j (List.mem_toFinset.mpr hj)⟩

theorem high(covered:∀I:Finset Site,Indep false I→∃m∈M,I⊆sites m)(chart:∀m∈reps,∀w:W,Region m w→ ErdosPhysicalShrink25.Sol (mat false) w):FourteenProfile41.High:=by
 apply FourteenNoTies42.high;intro w pr wp high nt ds
 obtain ⟨m,hm,hbig,hmax⟩:=maxChoice covered w pr.1 high
 obtain ⟨p,i,eq⟩:=repsCheck m hm
 let a:=repAt i
 have ar:a∈reps:=(repMem i).1
 have am:a∈M:=(repMem i).2
 apply solMove p w pr.1
 apply chart a ar
 refine ⟨profileMove p w pr,fun i=> wp _,noHalfMove p w nt,?_,?_⟩
 · rw[moveTotal,massMove];change 9*totalW w<25*mass (imageMask p a) w;rw[show imageMask p a=m from eq];exact hbig
 · intro j hj ne;rw[massMove,massMove,show imageMask p a=m from eq]
   have jm:=imageCheck p j hj
   have jne:imageMask p j≠m:=by rw[←eq];exact imageDistinct p j a hj am ne
   exact lt_of_le_of_ne (hmax _ jm) (ds _ jm _ hm jne)
end FourteenOrbitCore42

namespace FourteenOrbitBits43
open Finset H14Moment HostPhysical29 FourteenProfile41 FourteenOrbitCore42
private abbrev Site:=Fin 14
private abbrev M:=Low36Certificate42.indepMasks
private def rowNat(i:Site):Nat:=(rows false)[i.val]?.getD 0
lemma rowBound:∀i:Site,rowNat i<16384:=by decide +kernel
private def indB(m:Nat):Bool:=(List.finRange 14).all (fun i=>!(m.testBit i.val) || ((rowNat i &&& m)==0))
lemma indSound(m:Nat)(h:Indep false (sites m)):indB m=true:=by
 apply List.all_eq_true.mpr;intro i _
 by_cases hi:m.testBit i.val=true
 · have zero:rowNat i &&& m=0:=by
    apply Nat.eq_of_testBit_eq;intro k
    rw[Nat.testBit_land];simp only[Nat.zero_testBit]
    by_cases hk:k<14
    · by_cases hj:m.testBit k=true
      · let j:Site:=⟨k,hk⟩
        have im:i∈sites m:=by simp[sites,hi]
        have jm:j∈sites m:=by simp[sites,j,hj]
        have e:=h i im j jm
        change (rowNat i).testBit k=false at e
        simp[e]
      · rw[Bool.eq_false_of_not_eq_true hj];simp
    · have hk0:14 ≤ k:=by omega
      have hpow:16384≤2^k:=Nat.pow_le_pow_right Nat.zero_lt_two hk0
      have e:Nat.testBit (rowNat i) k=false:=Nat.testBit_eq_false_of_lt ((rowBound i).trans_le hpow)
      simp[e]
   simp[hi,zero]
 · simp[Bool.eq_false_of_not_eq_true hi]
private def FastAt(m:Nat):Prop:=indB m=true→ chooseMask m∈M∧m&&&chooseMask m=m
instance(m:Nat):Decidable (FastAt m):=by unfold FastAt;infer_instance
lemma fromFast(m:Nat)(h:FastAt m):CoverAt m:=by
 intro ind
 have q:=h (indSound m ind)
 refine ⟨q.1,?_⟩
 intro i hi
 have e:=congrArg (fun n:Nat=> n.testBit i.val) q.2
 rw[Nat.testBit_land]at e
 have b:m.testBit i.val=true:=by simpa[sites]using hi
 rw[b,Bool.true_and]at e
 simpa[sites]using e
end FourteenOrbitBits43

namespace FourteenOrbitBlock43_00
open FourteenOrbitBits43
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked:∀m:Fin 1024,FastAt (0*1024+m.val):=by decide +kernel
end FourteenOrbitBlock43_00

namespace FourteenOrbitBlock43_01
open FourteenOrbitBits43
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked:∀m:Fin 1024,FastAt (1*1024+m.val):=by decide +kernel
end FourteenOrbitBlock43_01

namespace FourteenOrbitBlock43_02
open FourteenOrbitBits43
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked:∀m:Fin 1024,FastAt (2*1024+m.val):=by decide +kernel
end FourteenOrbitBlock43_02

namespace FourteenOrbitBlock43_03
open FourteenOrbitBits43
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked:∀m:Fin 1024,FastAt (3*1024+m.val):=by decide +kernel
end FourteenOrbitBlock43_03

namespace FourteenOrbitBlock43_04
open FourteenOrbitBits43
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked:∀m:Fin 1024,FastAt (4*1024+m.val):=by decide +kernel
end FourteenOrbitBlock43_04

namespace FourteenOrbitBlock43_05
open FourteenOrbitBits43
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked:∀m:Fin 1024,FastAt (5*1024+m.val):=by decide +kernel
end FourteenOrbitBlock43_05

namespace FourteenOrbitBlock43_06
open FourteenOrbitBits43
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked:∀m:Fin 1024,FastAt (6*1024+m.val):=by decide +kernel
end FourteenOrbitBlock43_06

namespace FourteenOrbitBlock43_07
open FourteenOrbitBits43
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked:∀m:Fin 1024,FastAt (7*1024+m.val):=by decide +kernel
end FourteenOrbitBlock43_07

namespace FourteenOrbitBlock43_08
open FourteenOrbitBits43
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked:∀m:Fin 1024,FastAt (8*1024+m.val):=by decide +kernel
end FourteenOrbitBlock43_08

namespace FourteenOrbitBlock43_09
open FourteenOrbitBits43
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked:∀m:Fin 1024,FastAt (9*1024+m.val):=by decide +kernel
end FourteenOrbitBlock43_09

namespace FourteenOrbitBlock43_10
open FourteenOrbitBits43
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked:∀m:Fin 1024,FastAt (10*1024+m.val):=by decide +kernel
end FourteenOrbitBlock43_10

namespace FourteenOrbitBlock43_11
open FourteenOrbitBits43
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked:∀m:Fin 1024,FastAt (11*1024+m.val):=by decide +kernel
end FourteenOrbitBlock43_11

namespace FourteenOrbitBlock43_12
open FourteenOrbitBits43
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked:∀m:Fin 1024,FastAt (12*1024+m.val):=by decide +kernel
end FourteenOrbitBlock43_12

namespace FourteenOrbitBlock43_13
open FourteenOrbitBits43
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked:∀m:Fin 1024,FastAt (13*1024+m.val):=by decide +kernel
end FourteenOrbitBlock43_13

namespace FourteenOrbitBlock43_14
open FourteenOrbitBits43
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked:∀m:Fin 1024,FastAt (14*1024+m.val):=by decide +kernel
end FourteenOrbitBlock43_14

namespace FourteenOrbitBlock43_15
open FourteenOrbitBits43
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem checked:∀m:Fin 1024,FastAt (15*1024+m.val):=by decide +kernel
end FourteenOrbitBlock43_15

namespace FourteenOrbitCoverageFast43
open Finset H14Moment HostPhysical29 FourteenProfile41 FourteenOrbitCore42 FourteenOrbitBits43
set_option maxRecDepth 8192 in
lemma blockJoin(k:Fin 16)(r:Fin 1024):FastAt (k.val*1024+r.val):=by
 fin_cases k
 · exact FourteenOrbitBlock43_00.checked r
 · exact FourteenOrbitBlock43_01.checked r
 · exact FourteenOrbitBlock43_02.checked r
 · exact FourteenOrbitBlock43_03.checked r
 · exact FourteenOrbitBlock43_04.checked r
 · exact FourteenOrbitBlock43_05.checked r
 · exact FourteenOrbitBlock43_06.checked r
 · exact FourteenOrbitBlock43_07.checked r
 · exact FourteenOrbitBlock43_08.checked r
 · exact FourteenOrbitBlock43_09.checked r
 · exact FourteenOrbitBlock43_10.checked r
 · exact FourteenOrbitBlock43_11.checked r
 · exact FourteenOrbitBlock43_12.checked r
 · exact FourteenOrbitBlock43_13.checked r
 · exact FourteenOrbitBlock43_14.checked r
 · exact FourteenOrbitBlock43_15.checked r
lemma fastCheck(m:Fin 16384):FastAt m.val:=by
 let k:Fin 16:=⟨m.val/1024,by omega⟩
 let r:Fin 1024:=⟨m.val%1024,by omega⟩
 have e:k.val*1024+r.val=m.val:=by dsimp only[k,r];omega
 rw[←e]
 exact blockJoin k r
lemma cover(I:Finset (Fin 14))(a:Indep false I):∃m∈Low36Certificate42.indepMasks,I⊆sites m:=by
 have e:=fromFast (encode I) (fastCheck ⟨encode I,encodeBound I⟩) (by rw[decode];exact a)
 exact ⟨chooseMask (encode I),e.1,by simpa only[decode] using e.2⟩
theorem high(chart:∀m∈reps,∀w:FourteenOrbitCore42.W,Region m w→ ErdosPhysicalShrink25.Sol (mat false) w):FourteenProfile41.High:=FourteenOrbitCore42.high cover chart
end FourteenOrbitCoverageFast43

namespace FourteenHighSplit43
open H14Moment FourteenProfile41 FourteenOrbitCore42
private abbrev W:=Wt 14
private def Case(xs:List Nat):Prop:=∀m∈xs,∀w:W,Region m w→ ErdosPhysicalShrink25.Sol (mat false) w
private def group1:List Nat:=[10400]
private def group2:List Nat:=[8608,673,2181,2097,2069,547,51,1920]
private def group3:List Nat:=[31,2209,1669,928]
private def group4:List Nat:=[14384,1551]
lemma partition:∀m∈reps,m∈group1∨m∈group2∨m∈group3∨m∈group4:=by decide +kernel
/- The actual high-independence profile reduces to exactly the fifteen
 representative masks in the previously complete conventional chart. The
 357-cell chart is separated from the larger groups for prompt closure. -/
theorem all(c1:Case group1)(c2:Case group2)(c3:Case group3)(c4:Case group4):FourteenProfile41.High:=by
 apply FourteenOrbitCoverageFast43.high
 intro m hm w h
 rcases partition m hm with a|a|a|a
 · exact c1 m a w h
 · exact c2 m a w h
 · exact c3 m a w h
 · exact c4 m a w h
end FourteenHighSplit43

open Finset H14Moment FourteenHighSplit43

def H1 : Prop := FourteenHighSplit43.Case FourteenHighSplit43.group1
def H2 : Prop := FourteenHighSplit43.Case FourteenHighSplit43.group2
def H3 : Prop := FourteenHighSplit43.Case FourteenHighSplit43.group3
def H4 : Prop := FourteenHighSplit43.Case FourteenHighSplit43.group4

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1.H3:=by
 intro h1 h2 h3 h4
 exact FourteenHighSplit43.all h1 h2 h3 h4
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R2_H3_R1_H3_R1
