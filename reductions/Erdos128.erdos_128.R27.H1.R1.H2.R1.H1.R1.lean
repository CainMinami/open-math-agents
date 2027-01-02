import OMAReductions.R_Erdos128_erdos_128_R27_H1_R1_H2_R1
import Mathlib
/-
An eleven-site terminal for the saturated subquartic host family. Reduce all finite graph
homomorphic preimages, allowing arbitrary unequal and empty fibres and missing edges,
to two certified positive-weight reservoir price choices. The independent set of seed
680 and its three covering prices give an exhaustive disjunction; the third price is
discharged in this file by fourteen integer certificates, not assumed as a child.
The independent-mass >=2/5 boundary, near-pentagon cases, four-element automorphism
normalization, compact extension over zero fibres, and actual finite graph rounding are
proved. The other two price regions remain. This is not a full solution of Erdos #128.
Credit: Javier Núñez Gallego-Albertos, small host results for order <=11, and
Alexander Razborov, continuous two-fifths sparse-half bound. @DonnieFi and @adammcarter
for the merged Vega foundations; @bigdegenenergy and @damred for merged sparse-half
rounding and pentagon foundations (including #260573). @damred for the independent
eleven-site reservoir certificate, positivity extension, and graph transfer.
Bispo, Mendonça, Mota and Parente, LAWCG 2024, announced related vertex-deleted Vega cases.
No claim of mathematical priority for this eleven-vertex family.
-/
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R27_H1_R1_H2_R1_H1_R1
/- Exact fractional-knapsack dual witness, used only for the proof of
sparse halves. No optimization theorem or external calculation is assumed. -/
namespace SparseReservoirDual29
open Finset
variable {ι:Type} [Fintype ι]
theorem cutoff (w c:ι→ℝ)(_nn:∀i,0≤ w i)(t:ℝ)(tp:0< t)(cap:t≤∑i,w i):
 ∃j:ι,(∑i∈univ.filter (fun i=>c i< c j),w i)≤ t ∧ t≤∑i∈univ.filter (fun i=>c i≤ c j),w i:=by
 classical
 have un:(univ:Finset ι).Nonempty:=by
  by_contra! h;have hz:univ=(∅:Finset ι):=h
  rw[hz,sum_empty]at cap;linarith
 obtain ⟨k,_,hk⟩:=exists_max_image univ c un
 let Q:=univ.filter fun j=>t≤∑i∈univ.filter (fun i=>c i≤ c j),w i
 have qn:Q.Nonempty:=by
  refine ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  have all:univ.filter (fun i=>c i≤ c k)=(univ:Finset ι):=by ext i; simp[hk i (mem_univ _)]
  rwa[all]
 obtain ⟨j,hj,hmin⟩:=exists_min_image Q c qn
 have hcap: t≤∑i∈univ.filter (fun i=>c i≤ c j),w i:=(mem_filter.mp hj).2
 refine ⟨j,?_,hcap⟩
 by_contra! h
 let L:=univ.filter fun i=>c i< c j
 have ln:L.Nonempty:=by
  by_contra! e;have hz:L=∅:=e
  change t<(∑i∈L,w i)at h;rw[hz,sum_empty]at h;linarith
 obtain ⟨u,hu,huMax⟩:=exists_max_image L c ln
 have lu:c u< c j:=(mem_filter.mp hu).2
 have eq:univ.filter (fun i=>c i≤ c u)=L:=by
  ext i;unfold L;simp only[mem_filter,mem_univ,true_and]
  exact ⟨fun z=>lt_of_le_of_lt z lu,fun z=>huMax i (mem_filter.mpr ⟨mem_univ _,z⟩)⟩
 have uq:u∈Q:=by
  apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩;rw[eq];exact h.le
 exact (not_le_of_gt lu) (hmin u uq)

theorem optimum (w c:ι→ℝ)(nn:∀i,0≤ w i)(t:ℝ)(tp:0< t)(cap:t≤∑i,w i):
 ∃j:ι,∃x:ι→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=t ∧
  (∑i,c i*x i)=c j*t-∑i,max (c j-c i) 0*w i:=by
 classical
 obtain ⟨j,lo,hi⟩:=cutoff w c nn t tp cap
 let L:=univ.filter fun i=>c i< c j
 let E:=univ.filter fun i=>c i=c j
 let a:ℝ:=∑i∈L,w i
 let b:ℝ:=∑i∈E,w i
 have bn:0≤ b:=sum_nonneg (fun i _=>nn i)
 have hd:Disjoint L E:=by
  apply disjoint_left.mpr;intro i il ie
  exact ((mem_filter.mp il).2.ne) (mem_filter.mp ie).2
 have hu:L∪E=univ.filter (fun i=>c i≤ c j):=by
  ext i;simp only[L,E,mem_union,mem_filter,mem_univ,true_and,le_iff_lt_or_eq]
 have rb:t-a≤ b:=by
  rw[←hu,sum_union hd]at hi;change t≤ a+b at hi;linarith
 have rn:0≤ t-a:=sub_nonneg.mpr lo
 let r:ℝ:=if b=0 then 0 else (t-a)/b
 have rbd:0≤ r∧r≤1:=by
  unfold r;split
  · norm_num
  · rename_i h;have bp:0< b:=lt_of_le_of_ne bn (Ne.symm h)
    exact ⟨div_nonneg rn bp.le,(div_le_one₀ bp).mpr rb⟩
 have req:r*b=t-a:=by
  by_cases z:b=0
  · have rz:t-a=0:=le_antisymm (rb.trans_eq z) rn; simp[r,z,rz]
  · simp only[r,if_neg z];field_simp
 let x:ι→ℝ:=fun i=>if c i< c j then w i else if c i=c j then r*w i else 0
 have xb:∀i,0≤ x i∧x i≤ w i:=by
  intro i;unfold x;split
  · exact ⟨nn i,le_rfl⟩
  · split
    · exact ⟨mul_nonneg rbd.1 (nn i),by simpa only[one_mul] using mul_le_mul_of_nonneg_right rbd.2 (nn i)⟩
    · exact ⟨le_rfl,nn i⟩
 have xe:(∑i,x i)=a+r*b:=by
  unfold a b L E;rw[sum_filter,sum_filter,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i _;unfold x
  by_cases h:c i< c j
  · simp[h,h.ne]
  · by_cases eq:c i=c j <;> simp[h,eq]
 have xs:(∑i,x i)=t:=by rw[xe,req];ring
 have pay:(∑i,(c j*x i-c i*x i))=∑i,max (c j-c i) 0*w i:=by
  apply sum_congr rfl;intro i _
  by_cases h:c i< c j
  · simp only[x,if_pos h,max_eq_left (sub_nonneg.mpr h.le)];ring
  · have ge:c j≤ c i:=le_of_not_gt h
    rw[max_eq_right (sub_nonpos.mpr ge),zero_mul]
    by_cases q:c i=c j <;> simp[x,h,q]
 rw[sum_sub_distrib,←mul_sum,xs]at pay
 exact ⟨j,x,xb,xs,by linarith⟩

theorem fail (w c:ι→ℝ)(nn:∀i,0≤ w i)(t T:ℝ)(tp:0< t)
 (bad:∀x:ι→ℝ,(∀i,0≤ x i∧x i≤ w i)→(∑i,x i)=t→ T^2<50*(∑i,c i*x i)):
 (∑i,w i)< t ∨ ∃j:ι,T^2<50*(c j*t-∑i,max (c j-c i) 0*w i):=by
 by_cases h:t≤∑i,w i
 · right;obtain ⟨j,x,xb,xs,pay⟩:=optimum w c nn t tp h
   exact ⟨j,by rw[←pay];exact bad x xb xs⟩
 · exact Or.inl (lt_of_not_ge h)
end SparseReservoirDual29

namespace ReservoirOptimumCut39
open Finset
variable {ι:Type} [Fintype ι]
theorem optimumCut (w c:ι→ℝ)(nn:∀i,0≤ w i)(t:ℝ)(tp:0≤ t)(cap:t≤∑i,w i)(hn:Nonempty ι):
 ∃j:ι,(∑i∈univ.filter (fun i=>c i< c j),w i)≤ t ∧ t≤∑i∈univ.filter (fun i=>c i≤ c j),w i ∧ ∃x:ι→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=t ∧
  (∑i,c i*x i)=c j*t-∑i,max (c j-c i) 0*w i:=by
 classical
 letI : Nonempty ι:=hn
 by_cases zero:t=0
 · have un:(univ:Finset ι).Nonempty:=univ_nonempty
   obtain ⟨j,_,hj⟩:=exists_min_image univ c un
   refine ⟨j,?_,?_,fun _=>0,fun i=>⟨le_rfl,nn i⟩,by simp[zero],?_⟩
   · have em:univ.filter (fun i=>c i< c j)=(∅:Finset ι):=by ext i; simp[not_lt_of_ge (hj i (mem_univ _))]
     simp[zero,em]
   · rw[zero];exact sum_nonneg fun i _=>nn i
   · have h:∀i,max (c j-c i) 0=0:=fun i=>max_eq_right (sub_nonpos.mpr (hj i (mem_univ _)))
     simp[zero,h]
 have tpos:0< t:=lt_of_le_of_ne tp (Ne.symm zero)
 obtain ⟨j,lo,hi⟩:=SparseReservoirDual29.cutoff w c nn t tpos cap
 let L:=univ.filter fun i=>c i< c j
 let E:=univ.filter fun i=>c i=c j
 let a:ℝ:=∑i∈L,w i
 let b:ℝ:=∑i∈E,w i
 have bn:0≤ b:=sum_nonneg (fun i _=>nn i)
 have hd:Disjoint L E:=by
  apply disjoint_left.mpr;intro i il ie
  exact ((mem_filter.mp il).2.ne) (mem_filter.mp ie).2
 have hu:L∪E=univ.filter (fun i=>c i≤ c j):=by
  ext i;simp only[L,E,mem_union,mem_filter,mem_univ,true_and,le_iff_lt_or_eq]
 have rb:t-a≤ b:=by
  rw[←hu,sum_union hd]at hi;change t≤ a+b at hi;linarith
 have rn:0≤ t-a:=sub_nonneg.mpr lo
 let r:ℝ:=if b=0 then 0 else (t-a)/b
 have rbd:0≤ r∧r≤1:=by
  unfold r;split
  · norm_num
  · rename_i h;have bp:0< b:=lt_of_le_of_ne bn (Ne.symm h)
    exact ⟨div_nonneg rn bp.le,(div_le_one₀ bp).mpr rb⟩
 have req:r*b=t-a:=by
  by_cases z:b=0
  · have rz:t-a=0:=le_antisymm (rb.trans_eq z) rn; simp[r,z,rz]
  · simp only[r,if_neg z];field_simp
 let x:ι→ℝ:=fun i=>if c i< c j then w i else if c i=c j then r*w i else 0
 have xb:∀i,0≤ x i∧x i≤ w i:=by
  intro i;unfold x;split
  · exact ⟨nn i,le_rfl⟩
  · split
    · exact ⟨mul_nonneg rbd.1 (nn i),by simpa only[one_mul] using mul_le_mul_of_nonneg_right rbd.2 (nn i)⟩
    · exact ⟨le_rfl,nn i⟩
 have xe:(∑i,x i)=a+r*b:=by
  unfold a b L E;rw[sum_filter,sum_filter,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i _;unfold x
  by_cases h:c i< c j
  · simp[h,h.ne]
  · by_cases eq:c i=c j <;> simp[h,eq]
 have xs:(∑i,x i)=t:=by rw[xe,req];ring
 have pay:(∑i,(c j*x i-c i*x i))=∑i,max (c j-c i) 0*w i:=by
  apply sum_congr rfl;intro i _
  by_cases h:c i< c j
  · simp only[x,if_pos h,max_eq_left (sub_nonneg.mpr h.le)];ring
  · have ge:c j≤ c i:=le_of_not_gt h
    rw[max_eq_right (sub_nonpos.mpr ge),zero_mul]
    by_cases q:c i=c j <;> simp[x,h,q]
 rw[sum_sub_distrib,←mul_sum,xs]at pay
 exact ⟨j,lo,hi,x,xb,xs,by linarith⟩

end ReservoirOptimumCut39

namespace WideReservoirPhysical39
open Finset
variable {V:Type} [Fintype V] [DecidableEq V]
private def mass (S:Finset V)(w:V→ℝ):ℝ:=∑i∈S,w i
private def contact (A:V→ V→ Bool)(S:Finset V)(j:V):Finset V:=S.filter fun i=>A i j=true
private def price(A:V→ V→ Bool)(S:Finset V)(w:V→ℝ)(j:V):ℝ:=mass (contact A S j) w
private def seed(S:Finset V)(w:V→ℝ)(i:V):ℝ:=if i∈S then w i else 0
private def cost(A:V→ V→ Bool)(x:V→ℝ):ℝ:=∑i,∑j,if A i j then x i*x j else 0
private abbrev Sol(A:V→ V→ Bool)(w:V→ℝ):Prop:=∃x:V→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧25*cost A x≤(∑i,w i)^2
private abbrev RType(S:Finset V):Type:={i:V//i∈S}
private noncomputable instance (S:Finset V):Fintype (RType S):=Fintype.ofFinite _
lemma rsum(S:Finset V)(f:V→ℝ):(∑i:RType S,f i.val)=∑i∈S,f i:=by
 classical
 have q:(univ:Finset (RType S))=(univ:Finset V).subtype (fun i=>i∈S):=by ext i;simp
 rw[q,sum_subtype_eq_sum_filter];simp

private def ext(S:Finset V)(v:RType S→ℝ)(i:V):ℝ:=if h:i∈S then v ⟨i,h⟩ else 0
lemma extSum(S:Finset V)(v:RType S→ℝ)(f:V→ℝ):
 (∑i:V,f i*ext S v i)=∑i:RType S,f i.val*v i:=by
 classical
 let g:V→ℝ:=fun i=>f i*ext S v i
 have q:(∑i:RType S,g i.val)=∑i∈S,g i:=rsum S g
 have q1:(∑i:RType S,g i.val)=∑i:RType S,f i.val*v i:=by
  apply sum_congr rfl;intro i _;simp only[g,ext,dif_pos i.property]
 have q2:(∑i∈S,g i)=∑i:V,f i*ext S v i:=by
  have qS:(univ:Finset V).filter (fun i=>i∈S)=S:=by ext i;simp
  calc
   (∑i∈S,g i)=(∑i∈univ.filter (fun i=>i∈S),g i):=congrArg (fun s:Finset V=>∑i∈s,g i) qS.symm
   _=_:=by rw[sum_filter];apply sum_congr rfl;intro i _;by_cases h:i∈S <;> simp[g,ext,h]
 exact (q1.symm.trans (q.trans q2)).symm
/-- The seed may have edges. Only the disjoint filling reservoir must be
 independent; exact internal seed energy is charged before the price sum. -/
theorem fillCost(A:V→ V→ Bool)(sy:∀i j,A i j=A j i)(S R:Finset V)(ri:∀i∈R,∀j∈R,A i j=false)(dj:Disjoint S R)
 (w:V→ℝ)(nn:∀i,0≤ w i)(v:RType R→ℝ)(bd:∀i,0≤ v i∧v i≤ w i.val)
 (sz:(∑i,v i)=(∑i,w i)/2-mass S w):
 ∃x:V→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=(∑i,w i)/2∧cost A x=cost A (seed S w)+2*(∑i:RType R,price A S w i.val*v i):=by
 classical
 let a:=seed S w
 let y:=ext R v
 let x:V→ℝ:=fun i=>a i+y i
 have xb:∀i,0≤ x i∧x i≤ w i:=by
  intro i;unfold x a seed y ext
  by_cases h:i∈S
  · have rr:¬i∈R:=fun rr=>disjoint_left.mp dj h rr
    rw[if_pos h,dif_neg rr,add_zero];exact ⟨nn i,le_rfl⟩
  · rw[if_neg h,zero_add];split
    · rename_i hi;exact bd ⟨i,hi⟩
    · exact ⟨le_rfl,nn i⟩
 have asz:(∑i,a i)=mass S w:=by unfold a seed mass;rw[←sum_filter];simp
 have ysz:(∑i,y i)=∑i,v i:=by simpa only[one_mul,y]using extSum R v (fun _=>1)
 have xsz:(∑i,x i)=(∑i,w i)/2:=by unfold x;rw[sum_add_distrib,asz,ysz,sz];ring
 have yz:cost A y=0:=by
  unfold cost;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
  by_cases hi:i∈R <;> by_cases hj:j∈R
  · simp[ri i hi j hj]
  all_goals simp[y,ext,hi,hj]
 have cross:(∑i:V,∑j:V,if A i j then a i*y j else 0)=∑j:V,price A S w j*y j:=by
  rw[sum_comm];apply sum_congr rfl;intro j _
  have pp:price A S w j=∑i:V,if i∈S ∧ A i j=true then w i else 0:=by
   unfold price mass contact;rw[←sum_filter];congr 1;ext i;simp
  rw[pp,sum_mul];apply sum_congr rfl;intro i _
  by_cases hi:i∈S <;> by_cases hj:A i j=true <;> simp[a,seed,hi,hj]
 have rev:(∑i:V,∑j:V,if A i j then y i*a j else 0)=∑j:V,price A S w j*y j:=by
  rw[←cross,sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  rw[sy i j,mul_comm]
 have eQ:cost A x=cost A a+cost A y+
  (∑i:V,∑j:V,if A i j then a i*y j else 0)+(∑i:V,∑j:V,if A i j then y i*a j else 0):=by
  unfold cost;simp only[←sum_add_distrib];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  unfold x;split_ifs <;> ring
 refine ⟨x,xb,xsz,?_⟩
 rw[eQ,yz,cross,rev,add_zero]
 have c:∑j:V,price A S w j*y j=∑i:RType R,price A S w i.val*v i:=extSum R v (price A S w)
 rw[c];ring
/-- Exact guarded pivot disjunction, charging the arbitrary fixed seed and
 using all subset price bounds. Zero gap is admitted explicitly. -/
theorem witness(A:V→ V→ Bool)(sy:∀i j,A i j=A j i)(S R:Finset V)(ri:∀i∈R,∀j∈R,A i j=false)(dj:Disjoint S R)(rne:R.Nonempty)
 (w:V→ℝ)(nn:∀i,0< w i)(lo:2*mass S w≤∑i,w i)(hi:(∑i,w i)≤2*(mass S w+mass R w))(bad:¬Sol A w):
 ∃p∈R, 2*(mass S w+mass (R.filter fun j=>contact A S j⊂contact A S p) w)≤(∑i,w i) ∧
  (∑i,w i)≤2*(mass S w+mass (R.filter fun j=>¬(contact A S p⊂contact A S j)) w) ∧
  ∀J:Finset V,J⊆R→(∑i,w i)^2<25*cost A (seed S w)+50*(price A S w p*((∑i,w i)/2-mass S w)-∑j∈J,(price A S w p-price A S w j)*w j):=by
 classical
 let wr:RType R→ℝ:=fun i=>w i.val
 let cr:RType R→ℝ:=fun i=>price A S w i.val
 let t:ℝ:=(∑i,w i)/2-mass S w
 have tp:0≤ t:=by unfold t;linarith only[lo]
 have hc:t≤∑i,wr i:=by unfold wr t;rw[rsum];change _≤ mass R w;linarith only[hi]
 have hne:Nonempty (RType R):=by obtain ⟨i,hi⟩:=rne;exact ⟨⟨i,hi⟩⟩
 obtain ⟨p,hlo,hhi,v,bd,sz,pay⟩:=ReservoirOptimumCut39.optimumCut wr cr (fun i=>(nn i.val).le) t tp hc hne
 let P:V:=p.val
 have cp(i j:V)(h:contact A S i⊂contact A S j):price A S w i< price A S w j:=by
  have sub:contact A S i⊆contact A S j:=h.le
  obtain ⟨k,ki,kj⟩:=Finset.exists_of_ssubset h
  unfold price mass
  exact sum_lt_sum_of_subset sub ki kj (nn k) (fun u _ _=>(nn u).le)
 have rlo:(∑i∈R.filter (fun i=>price A S w i< price A S w P),w i)≤ t:=by
  have eq:(∑i∈univ.filter (fun i:RType R=>cr i< cr p),wr i)=∑i∈R.filter (fun i=>price A S w i< price A S w P),w i:=by
   rw[sum_filter];change (∑i:RType R,if price A S w i.val< price A S w P then w i.val else 0)=_
   rw[rsum R (fun i:V=>if price A S w i< price A S w P then w i else 0),sum_filter]
  rwa[eq]at hlo
 have rhi:t≤∑i∈R.filter (fun i=>price A S w i≤ price A S w P),w i:=by
  have eq:(∑i∈univ.filter (fun i:RType R=>cr i≤ cr p),wr i)=∑i∈R.filter (fun i=>price A S w i≤ price A S w P),w i:=by
   rw[sum_filter];change (∑i:RType R,if price A S w i.val≤ price A S w P then w i.val else 0)=_
   rw[rsum R (fun i:V=>if price A S w i≤ price A S w P then w i else 0),sum_filter]
  rwa[eq]at hhi
 have L:mass (R.filter fun j=>contact A S j⊂contact A S P) w≤ t:=by
  apply le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _=>(nn i).le)) rlo
  intro i hi;have hh:=mem_filter.mp hi;exact mem_filter.mpr ⟨hh.1,cp _ _ hh.2⟩
 have H:t≤ mass (R.filter fun j=>¬(contact A S P⊂contact A S j)) w:=by
  apply le_trans rhi (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _=>(nn i).le))
  intro i hi;have hh:=mem_filter.mp hi;exact mem_filter.mpr ⟨hh.1,fun k=>not_lt_of_ge hh.2 (cp _ _ k)⟩
 obtain ⟨x,xb,xsz,e⟩:=fillCost A sy S R ri dj w (fun i=>(nn i).le) v bd sz
 have no:(∑i,w i)^2<25*cost A x:=lt_of_not_ge (fun h=>bad ⟨x,xb,xsz,h⟩)
 rw[e]at no
 change (∑i,w i)^2<25*(cost A (seed S w)+2*(∑i:RType R,cr i*v i))at no
 rw[pay]at no
 have eq:(∑i:RType R,max (cr p-cr i) 0*wr i)=∑i∈R,max (price A S w P-price A S w i) 0*w i:=rsum R (fun i:V=>max (price A S w P-price A S w i) 0*w i)
 rw[eq]at no
 refine ⟨P,p.property,by unfold t at L;linarith only[L],by unfold t at H;linarith only[H],?_⟩
 intro J jsub
 have small:(∑j∈J,(price A S w P-price A S w j)*w j)≤∑i∈R,max (price A S w P-price A S w i) 0*w i:=by
  apply le_trans (sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (le_max_left _ _) (nn j).le))
  exact sum_le_sum_of_subset_of_nonneg jsub (fun j _ _=>mul_nonneg (le_max_right _ _) (nn j).le)
 change (∑i,w i)^2<25*cost A (seed S w)+50*(price A S w P*t-∑j∈J,(price A S w P-price A S w j)*w j)
 change (∑i,w i)^2<25*(cost A (seed S w)+2*(price A S w P*t-∑i∈R,max (price A S w P-price A S w i) 0*w i))at no
 linarith only[small,no]
end WideReservoirPhysical39

/- An integer coefficient checker can certify nonnegative quadratic inequalities on a simplex.
Arrays below use twice the symmetric polynomial matrix, avoiding any division in coefficient tests. -/
namespace H14Moment
open Finset
variable {n:ℕ}
private abbrev Vec (n:ℕ):=Fin n→ℤ
private abbrev Mat (n:ℕ):=Fin n→ Fin n→ℤ
private def lval (a:Vec n)(w:Fin n→ℝ):ℝ:=∑i,(a i:ℝ)*w i
private def qval (A:Mat n)(w:Fin n→ℝ):ℝ:=∑i,∑j,(A i j:ℝ)*w i*w j
private def out (a b:Vec n):Mat n:=fun i j=>a i*b j
private def sym (a b:Vec n):Mat n:=fun i j=>a i*b j+a j*b i
theorem valAdd (A B:Mat n)(w:Fin n→ℝ):
 qval (fun i j=>A i j+B i j) w=qval A w+qval B w:=by
 simp [qval,add_mul,sum_add_distrib]
theorem valScale (a:ℤ)(A:Mat n)(w:Fin n→ℝ):
 qval (fun i j=>a*A i j) w=(a:ℝ)*qval A w:=by
 simp only [qval,Int.cast_mul,Finset.mul_sum]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
theorem valOut (a b:Vec n)(w:Fin n→ℝ):qval (out a b) w=lval a w*lval b w:=by
 unfold qval out lval
 rw[Finset.sum_mul]
 apply sum_congr rfl;intro i _;rw[Finset.mul_sum];apply sum_congr rfl;intro j _;push_cast;ring
theorem valSym (a b:Vec n)(w:Fin n→ℝ):
 qval (sym a b) w=2*lval a w*lval b w:=by
 have h:sym a b=fun i j=>out a b i j+out b a i j:=by funext i j;simp [out,sym,mul_comm]
 rw[h,valAdd,valOut,valOut];ring
theorem valMono (A B:Mat n)(w:Fin n→ℝ)(h:∀i j,A i j≤ B i j)(hw:∀i,0≤ w i):
 qval A w≤ qval B w:=by
 apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h i j) (hw i)) (hw j)
private def lsum {K:Type} (t:List K)(g:K→ Vec n):Vec n:=fun i=>(t.map (fun k=>g k i)).sum
private def qsum {K:Type} (t:List K)(g:K→ Mat n):Mat n:=fun i j=>(t.map (fun k=>g k i j)).sum
theorem qsumEval {K:Type}(t:List K)(g:K→ Mat n)(w:Fin n→ℝ):
 qval (qsum t g) w=(t.map fun k=>qval (g k) w).sum:=by
 induction t with
 | nil =>simp [qsum,qval]
 | cons x t ih =>
   have h:qsum (x::t) g=fun i j=>g x i j+qsum t g i j:=by rfl
   rw[h,valAdd,ih];rfl
theorem lsumEval {K:Type}(t:List K)(g:K→ Vec n)(w:Fin n→ℝ):
 lval (lsum t g) w=(t.map fun k=>lval (g k) w).sum:=by
 induction t with
 | nil =>simp [lsum,lval]
 | cons x t ih =>
   have h:lval (lsum (x::t) g) w=lval (g x) w+lval (lsum t g) w:=by
    simp [lsum,lval,add_mul,sum_add_distrib]
   rw[h,ih];rfl
theorem capProof (D:ℕ)(d0:0< D)(S U:Vec n)(w:Fin n→ℝ)(hw:∀i,0≤ w i)
 (U0:0≤ lval U w)(h:∀i,2*((D:ℤ)*S i+U i)≤ D):
 2*lval S w ≤ ∑i,w i:=by
 have pt(i):2*((D:ℝ)*(S i:ℝ)+U i)*w i≤(D:ℝ)*w i:=by
  apply mul_le_mul_of_nonneg_right _ (hw i);exact_mod_cast h i
 have su:=sum_le_sum (s:=univ) (fun i _=>pt i)
 have eq: (∑i,2*((D:ℝ)*(S i:ℝ)+U i)*w i)=2*D*lval S w+2*lval U w:=by
  simp only [lval,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
 rw[eq,←mul_sum] at su
 have pos:0<(D:ℝ):=by exact_mod_cast d0
 by_contra! bad;nlinarith [mul_pos pos (sub_pos.mpr bad)]
end H14Moment

namespace H14Moment
open Finset
variable {n:ℕ}
private abbrev Wt (n:ℕ):=Fin n→ℝ
private def form (A:Mat n)(x y:Wt n):ℝ:=∑i,∑j,(A i j:ℝ)*x i*y j
private def dotA (A:Mat n)(k:Fin n)(x:Wt n):ℝ:=∑j,(A k j:ℝ)*x j
private def spike (k:Fin n)(t:ℝ):Wt n:=fun i=>if i=k then t else 0
theorem formSwap (A:Mat n)(s:∀i j,A i j=A j i)(x y:Wt n):form A x y=form A y x:=by
 unfold form;rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw[s j i];ring
theorem formAddL (A:Mat n)(x y z:Wt n):form A (fun i=>x i+y i) z=form A x z+form A y z:=by
 simp [form,mul_add,add_mul,sum_add_distrib]
theorem formAddR (A:Mat n)(x y z:Wt n):form A x (fun i=>y i+z i)=form A x y+form A x z:=by
 simp [form,mul_add,sum_add_distrib]
theorem formSpike (A:Mat n)(k:Fin n)(t:ℝ)(y:Wt n):form A (spike k t) y=t*dotA A k y:=by
 unfold form spike dotA
 rw[Finset.sum_eq_single k]
 · simp only[ite_true,mul_sum];apply sum_congr rfl;intro j _;ring
 · intro i _ ne;simp [ne]
 · simp
theorem dotSpike (A:Mat n)(k:Fin n)(t:ℝ):dotA A k (spike k t)=(A k k:ℝ)*t:=by
 simp [dotA,spike,mul_ite]
theorem quadraticFill (A:Mat n)(sy:∀i j,A i j=A j i)(k:Fin n)(kk:A k k=0)(t:ℝ)(x:Wt n):
 qval A (fun i=>x i+spike k t i)=qval A x+2*t*dotA A k x:=by
 change form A (fun i=>x i+spike k t i) (fun i=>x i+spike k t i)=form A x x+_
 rw[formAddL,formAddR,formAddR,formSwap A sy x (spike k t),formSpike,formSpike,dotSpike,kk]
 simp;ring
private def indicator (S:Finset (Fin n)):Vec n:=fun i=>if i∈S then 1 else 0
private def restrict (S:Finset (Fin n))(w:Wt n):Wt n:=fun i=>if i∈S then w i else 0
lemma indicatorL (S:Finset (Fin n))(w:Wt n):
 lval (indicator S) w=∑i,restrict S w i:=by simp [lval,indicator,restrict,ite_mul]
private def masked (A:Mat n)(S:Finset (Fin n)):Mat n:=fun i j=>if i∈S ∧ j∈S then A i j else 0
lemma maskQ (A:Mat n)(S:Finset (Fin n))(w:Wt n):qval (masked A S) w=qval A (restrict S w):=by
 unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 by_cases a:i∈S <;> by_cases b:j∈S <;> simp [masked,restrict,a,b]
private def nbrMask (A:Mat n)(k:Fin n)(S:Finset (Fin n)):Vec n:=fun j=>if j∈S then A k j else 0
lemma nbrL (A:Mat n)(k:Fin n)(S:Finset (Fin n))(w:Wt n):
 lval (nbrMask A k S) w=dotA A k (restrict S w):=by
 unfold lval dotA;apply sum_congr rfl;intro j _;by_cases b:j∈S <;> simp [nbrMask,restrict,b]
private def cand (A:Mat n)(k:Fin n)(S:Finset (Fin n)):Mat n:=
 fun i j=> 2*masked A S i j+sym (fun _=>1) (nbrMask A k S) i j+(-2)*sym (indicator S) (nbrMask A k S) i j
private noncomputable def fillWeight (k:Fin n)(S:Finset (Fin n))(w:Wt n):Wt n:=
 fun i=>restrict S w i+spike k ((∑j,w j)/2-lval (indicator S) w) i
theorem costFill (A:Mat n)(sy:∀i j,A i j=A j i)(k:Fin n)(hkk:A k k=0)(S:Finset (Fin n))(w:Wt n):
 qval (cand A k S) w=2*qval A (fillWeight k S w):=by
 unfold cand fillWeight
 rw[valAdd,valAdd,valScale,valScale,valSym,valSym,maskQ,nbrL,quadraticFill A sy k hkk]
 simp only[lval,Int.cast_one,one_mul,Int.cast_ofNat,Int.cast_neg];ring
theorem capsFill (k:Fin n)(S:Finset (Fin n))(notin:k∉S)(w:Wt n)(w0:∀i,0≤ w i)
 (lo:2*lval (indicator S) w≤∑i,w i)(hi:(∑i,w i)≤2*(lval (indicator S) w+w k)):
 (∀i,0≤ fillWeight k S w i ∧ fillWeight k S w i≤ w i) ∧ (∑i,fillWeight k S w i)=(∑i,w i)/2:=by
 constructor
 · intro i;by_cases e:i=k
   · subst i;simp [fillWeight,restrict,spike,notin];constructor <;> linarith
   · by_cases s:i∈S <;> simp [fillWeight,restrict,spike,e,s,w0]
 · simp only[fillWeight,sum_add_distrib,spike,Finset.sum_ite_eq',Finset.mem_univ,if_true]
   rw[←indicatorL];ring
end H14Moment

namespace H14Moment
open Finset
variable {n:ℕ}
private abbrev totalW (w:Wt n):ℝ:=∑i,w i
private def normMat (n:ℕ):Mat n:=fun _ _=>1
theorem valNorm (w:Wt n):qval (normMat n) w=(totalW w)^2:=by
 have eq:normMat n=out (fun _=>1) (fun _=>1):=by funext i j;rfl
 rw[eq,valOut];simp [lval,pow_two]
theorem cubeContradiction {g:Vec n}(w:Wt n)(hw:∀i,0≤ w i)(pos:0< lval g w)(neg:∀i,g i≤0):False:=by
 have h:lval g w≤0:=by apply sum_nonpos;intro i _;exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg i) (hw i)
 exact (not_lt_of_ge h) pos
private structure Pivot (n:ℕ) where
 s:Finset (Fin n)
 k:Fin n
 m:ℕ
private def feasible (w:Wt n)(p:Pivot n):Prop:=p.k∉p.s ∧ 2*lval (indicator p.s) w≤ totalW w ∧ totalW w≤2*(lval (indicator p.s) w + w p.k)
private def folded (A:Mat n)(l:List (Pivot n))(P:Mat n):Mat n:=fun i j=>qsum l (fun p u v=>(p.m:ℤ)*cand A p.k p.s u v) i j+P i j
theorem pivSum (A:Mat n)(w:Wt n)(l:List (Pivot n)):
 qval (qsum l (fun p u v=>(p.m:ℤ)*cand A p.k p.s u v)) w=
 (l.map fun p=>(p.m:ℝ)*qval (cand A p.k p.s) w).sum:=by
 rw[qsumEval];congr 1;apply List.map_congr_left;intro p _;rw[valScale];norm_cast
lemma sumBelow (F:Pivot n→ℝ)(l:List (Pivot n))(t:ℝ)
 (ne:l≠[])(mp:∀p∈l,0< p.m)(hs:∀p∈l,t< F p):
 ((l.map Pivot.m).sum:ℝ)*t < (l.map (fun p=>(p.m:ℝ)*F p)).sum:=by
 induction l with
 | nil =>exact False.elim (ne rfl)
 | cons p l ih =>
  have hp:(p.m:ℝ)*t< p.m*F p:=mul_lt_mul_of_pos_left (hs p (by simp)) (by exact_mod_cast mp p (by simp))
  cases l with
  | nil =>simpa using hp
  | cons q l =>
    have tail:=ih (by simp) (fun x mem=>mp x (List.mem_cons_of_mem _ mem)) (fun x mem=>hs x (List.mem_cons_of_mem _ mem))
    simp only[List.map_cons,List.sum_cons,Nat.cast_add]at *;nlinarith
theorem leafSound (A:Mat n)(symm:∀i j,A i j=A j i)(loop:∀i,A i i=0)(w:Wt n)(hw:∀i,0≤ w i)
 (l:List (Pivot n))(P:Mat n)(ok:∀p∈l,feasible w p)(Ppos:0≤ qval P w)(ne:l≠[])(mp:∀p∈l,0< p.m)
 (lim:∀i j,25*folded A l P i j ≤ (2*((l.map Pivot.m).sum:ℤ))*normMat n i j):
 ∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2:=by
 have cert:=valMono (fun i j=>25*folded A l P i j) (fun i j=>(2*((l.map Pivot.m).sum:ℤ))*normMat n i j) w lim hw
 rw[valScale,valScale,valNorm]at cert;unfold folded at cert;rw[valAdd,pivSum]at cert
 by_contra! h
 have bad (p)(mem:p∈l): (totalW w)^2/25*2< qval (cand A p.k p.s) w:=by
   obtain ⟨ni,lo,hi⟩:=ok p mem
   obtain ⟨caps,sz⟩:=capsFill p.k p.s ni w hw lo hi
   have u:=h _ caps sz
   rw[costFill A symm _ (loop _)];linarith
 have u:=sumBelow (fun p=>qval (cand A p.k p.s) w) l ((totalW w)^2/25*2) ne mp bad
 simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at cert
 nlinarith only [cert,u,Ppos]
end H14Moment

/- A physical subset containing at least half the total load can be scaled
without changing relative weights. Its exact homogeneous margin is the
'dilated half' row in the old finite-host certificate banks. -/
namespace ErdosPhysicalShrink25
open Finset H14Moment
variable {n:ℕ}
private abbrev Sol(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2
theorem scaleQ(A:Mat n)(x:Wt n)(t:ℝ):qval A (fun i=>t*x i)=t^2*qval A x:=by
 unfold qval;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
/-- The selected vector need not be the indicator of a single subset; the
maximum allowed load and the cost may be any actual fractional vector. -/
theorem scaleDown(A:Mat n)(w y:Wt n)(nn:∀i,0≤ w i)(box:∀i,0≤ y i ∧ y i≤ w i)
 (big:totalW w≤2*totalW y)(afford:25*qval A y≤4*(totalW y)^2):Sol A w:=by
 have wp:0≤ totalW w:=sum_nonneg fun i _=>nn i
 by_cases zero:totalW y=0
 · have wz:totalW w=0:=by linarith
   refine ⟨fun _=>0,fun i=>⟨le_rfl,nn i⟩,?_,?_⟩ <;> simp [wz,totalW,qval]
 · have yp:0< totalW y:=lt_of_le_of_ne (sum_nonneg (s:=univ) (f:=y) fun i _=>(box i).1) (Ne.symm zero)
   let t:=totalW w/(2*totalW y)
   have tp:0≤ t:=div_nonneg wp (by positivity)
   have tt:t≤1:=by unfold t;exact (div_le_one₀ (by positivity)).mpr big
   have mul:t*(2*totalW y)=totalW w:=by unfold t;field_simp
   refine ⟨fun i=>t*y i,fun i=>⟨mul_nonneg tp (box i).1,(mul_le_of_le_one_left (box i).1 tt).trans (box i).2⟩,?_,?_⟩
   · unfold totalW;rw[←mul_sum];linarith only[mul]
   · rw[scaleQ];have h:=mul_le_mul_of_nonneg_left afford (sq_nonneg t)
     calc 25*(t^2*qval A y) = t^2*(25*qval A y) :=by ring
          _ ≤ t^2*(4*(totalW y)^2):=h
          _ = (t*(2*totalW y))^2:=by ring
          _ = (totalW w)^2:=by rw[mul]
theorem dilated(A:Mat n)(w:Wt n)(S:Finset (Fin n))(nn:∀i,0≤ w i)
 (big:totalW w≤2*lval (indicator S) w)(no:¬Sol A w):
 4*(lval (indicator S) w)^2<25*qval (masked A S) w:=by
 by_contra! h;apply no
 have mass : totalW (H14Moment.restrict S w)=lval (indicator S) w := (indicatorL S w).symm
 apply scaleDown A w (H14Moment.restrict S w) nn
 · intro i;by_cases mem:i∈S <;> simp [H14Moment.restrict,mem,nn]
 · rw[mass];exact big
 · rw[mass,←maskQ];exact h
end ErdosPhysicalShrink25

/- Weighted sparse-half necessity from any two fractional, mutually compatible
independent reservoirs. Homogeneous in the original weights, evaluated on the
actual physical adjacency rather than only on a numerical surrogate. -/
namespace ErdosPhysicalTangent25
open Finset H14Moment ErdosPhysicalShrink25
variable {n:ℕ}
private theorem scaledLeft(A:Mat n)(x y:Wt n)(t:ℝ):form A (fun i=>t*x i) y=t*form A x y:=by
 unfold form;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
private theorem scaledRight(A:Mat n)(x y:Wt n)(t:ℝ):form A x (fun i=>t*y i)=t*form A x y:=by
 unfold form;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
private theorem mixed(A:Mat n)(sy:∀i j,A i j=A j i)(x y:Wt n)(t:ℝ):
 qval A (fun i=>x i+t*y i)=qval A x+2*t*form A x y+t^2*qval A y:=by
 change form A (fun i=>x i+t*y i) (fun i=>x i+t*y i)=form A x x+2*t*form A x y+t^2*form A y y
 rw[formAddL,formAddR,formAddR,scaledRight,scaledRight,scaledLeft,scaledLeft,formSwap A sy y x];ring
theorem product(A:Mat n)(sy:∀i j,A i j=A j i)(w u v:Wt n)(wn:∀i,0≤ w i)(un:∀i,0≤ u i)(vn:∀i,0≤ v i)
 (box:∀i,u i+v i≤ w i)(zeroU:qval A u=0)(zeroV:qval A v=0)(big:totalW w≤2*(totalW u+totalW v))(no:¬Sol A w):
 2*totalW u< totalW w ∧ 2*(totalW v)*(totalW w)^2<(50*totalW w-100*totalW u)*form A u v:=by
 have ux:∀i,0≤ u i ∧ u i≤ w i:=fun i=>⟨un i,by linarith only[box i,vn i]⟩
 have small:2*totalW u< totalW w:=by
  by_contra! h;apply no;apply scaleDown A w u wn ux h;rw[zeroU,mul_zero];exact mul_nonneg (by norm_num) (sq_nonneg _)
 have pos:0< totalW v:=by linarith only[small,big]
 let t:ℝ:=(totalW w/2-totalW u)/totalW v
 have tp:0≤ t:=div_nonneg (by linarith only[small]) pos.le
 have tt:t≤1:=by unfold t;apply (div_le_one₀ pos).mpr;linarith only[big]
 have tm:t*totalW v=totalW w/2-totalW u:=div_mul_cancel₀ _ pos.ne'
 have actual:(totalW w)^2<25*qval A (fun i=>u i+t*v i):=by
  apply lt_of_not_ge;intro affordable;apply no
  refine ⟨_,fun i=>⟨add_nonneg (un i) (mul_nonneg tp (vn i)),(add_le_add_right (mul_le_of_le_one_left (vn i) tt) (u i)).trans (box i)⟩,?_,affordable⟩
  simp only[totalW,sum_add_distrib,←mul_sum];linarith only[tm]
 rw[mixed A sy,zeroU,zeroV]at actual
 have h:=mul_lt_mul_of_pos_right actual pos
 have eq:=congrArg (fun q:ℝ=>q*form A u v) tm
 exact ⟨small,by nlinarith only[h,eq]⟩
theorem tangent(A:Mat n)(sy:∀i j,A i j=A j i)(w u v:Wt n)(wn:∀i,0≤ w i)(un:∀i,0≤ u i)(vn:∀i,0≤ v i)
 (box:∀i,u i+v i≤ w i)(zeroU:qval A u=0)(zeroV:qval A v=0)(big:totalW w≤2*(totalW u+totalW v))(no:¬Sol A w)(t:ℝ)(ht:t<50):
 2*totalW v*((50-2*t)*totalW w+100*totalW u)<(50-t)^2*form A u v:=by
 obtain ⟨su,e⟩:=product A sy w u v wn un vn box zeroU zeroV big no
 have vp:0≤ totalW v:=sum_nonneg fun i _=>vn i
 have den:0<50*totalW w-100*totalW u:=by linarith only[su]
 have g:=mul_lt_mul_of_pos_left e (sq_pos_of_pos (sub_pos.mpr ht));have s:=mul_nonneg vp (sq_nonneg (100*totalW u-t*totalW w))
 apply lt_of_mul_lt_mul_left (a:=50*totalW w-100*totalW u) _ den.le
 nlinarith only[g,s]
end ErdosPhysicalTangent25

/- Weighted paired shores for an arbitrary host: independently put the
reservoir site into each shore with fractions q/(p+q) and p/(p+q) so the
two cross energies agree.  No independence of the two outer shores is needed. -/
namespace ErdosPairedShore25
open Finset H14Moment ErdosPhysicalShrink25
variable {n:ℕ}
private noncomputable def share(p q:ℝ):ℝ:=if p+q=0 then 0 else q/(p+q)
theorem shareLaws(p q:ℝ)(hp:0≤ p)(hq:0≤ q)(s:ℝ):
 0≤ share p q ∧ share p q≤1 ∧ share p q*p=(1-share p q)*q ∧
 share p q*p≤ s^2*p+(1-s)^2*q:=by
 by_cases e:p+q=0
 · have p0:p=0:=by linarith only[e,hp,hq]
   have q0:q=0:=by linarith only[e,hp,hq]
   simp [p0,q0,share]
 · have d:0< p+q:=lt_of_le_of_ne (add_nonneg hp hq) (Ne.symm e)
   have frac:share p q*(p+q)=q:=by rw[share,if_neg e];exact div_mul_cancel₀ _ e
   refine ⟨by rw[share,if_neg e];exact div_nonneg hq d.le,by rw[share,if_neg e];apply (div_le_one₀ d).mpr;linarith,by linarith only[frac],?_⟩
   have sq:=sq_nonneg (s*(p+q)-q);have eq:=congrArg (fun z:ℝ=>z*p) frac
   apply le_of_mul_le_mul_left (a:=p+q) _ d;nlinarith only[sq,eq]
private theorem valNonneg(A:Mat n)(nn:∀i j,0≤ A i j)(w:Wt n)(wn:∀i,0≤ w i):0≤ qval A w:=by
 apply sum_nonneg;intro i _;apply sum_nonneg;intro j _;exact mul_nonneg (mul_nonneg (by exact_mod_cast nn i j) (wn i)) (wn j)
private theorem vanishes(A:Mat n)(m x:Wt n)(supp:∀i j,A i j=0 ∨ m i=0 ∨ m j=0)(zero:∀i,m i=0→ x i=0):qval A x=0:=by
 unfold qval;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _;rcases supp i j with h|h|h
 · simp[h]
 · simp[zero i h]
 · simp[zero j h]
private theorem dotSum(A:Mat n)(x y:Wt n):form A x y=∑i,x i*dotA A i y:=by
 unfold form dotA;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
private theorem added(A:Mat n)(sy:∀i j,A i j=A j i)(l m:Wt n):qval A (fun i=>l i+m i)=qval A l+2*form A m l+qval A m:=by
 change form A (fun i=>l i+m i) (fun i=>l i+m i)=form A l l+2*form A m l+form A m m
 rw[formAddL,formAddR,formAddR,formSwap A sy l m];ring
private theorem used(A:Mat n)(w y:Wt n)(nw:∀i,0≤ w i)(box:∀i,0≤ y i ∧ y i≤ w i)(big:totalW w≤2*totalW y)(no:¬Sol A w):
 (totalW w)^2<25*qval A y:=by
 apply lt_of_not_ge;intro afford;apply no;apply scaleDown A w y nw box big
 have wp:0≤ totalW w:=sum_nonneg fun i _=>nw i
 have f:=mul_nonneg (sub_nonneg.mpr big) (by linarith only[wp,big] : 0≤2*totalW y+totalW w);nlinarith only[f,afford]
theorem paired(A:Mat n)(sy:∀i j,A i j=A j i)(an:∀i j,0≤ A i j)(w l r m s:Wt n)(ln:∀i,0≤ l i)(rn:∀i,0≤ r i)(mn:∀i,0≤ m i)
 (partition:∀i,w i=l i+r i+m i)(indep:∀i j,A i j=0 ∨ m i=0 ∨ m j=0)(no:¬Sol A w):
 (totalW w)^2<25*(qval A l+qval A r+2*(∑i,m i*((s i)^2*dotA A i l+(1-s i)^2*dotA A i r))):=by
 let t:Wt n:=fun i=>share (dotA A i l) (dotA A i r)
 let x:Wt n:=fun i=>m i*t i
 let y:Wt n:=fun i=>m i*(1-t i)
 have wn:∀i,0≤ w i:=fun i=>by rw[partition];exact add_nonneg (add_nonneg (ln i) (rn i)) (mn i)
 have dn(i)(g:Wt n)(gn:∀j,0≤ g j):0≤ dotA A i g:=sum_nonneg fun j _=>mul_nonneg (by exact_mod_cast an i j) (gn j)
 have ht(i):0≤ t i ∧ t i≤1 ∧ t i*dotA A i l=(1-t i)*dotA A i r ∧ t i*dotA A i l≤(s i)^2*dotA A i l+(1-s i)^2*dotA A i r:=shareLaws _ _ (dn i l ln) (dn i r rn) _
 have hx(i):0≤ x i ∧ x i≤ m i:=⟨mul_nonneg (mn i) (ht i).1,mul_le_of_le_one_right (mn i) (ht i).2.1⟩
 have hy(i):0≤ y i ∧ y i≤ m i:=⟨mul_nonneg (mn i) (sub_nonneg.mpr (ht i).2.1),mul_le_of_le_one_right (mn i) (by linarith only[(ht i).1])⟩
 have lx:∀i,0≤ l i+x i ∧ l i+x i≤ w i:=fun i=>⟨add_nonneg (ln i) (hx i).1,by linarith only[partition i,(hx i).2,rn i]⟩
 have ry:∀i,0≤ r i+y i ∧ r i+y i≤ w i:=fun i=>⟨add_nonneg (rn i) (hy i).1,by linarith only[partition i,(hy i).2,ln i]⟩
 have split:totalW (fun i=>l i+x i)+totalW (fun i=>r i+y i)=totalW w:=by
  unfold totalW;rw[←sum_add_distrib];apply sum_congr rfl;intro i _;rw[partition];unfold x y;ring
 have ze:qval A x=0:=vanishes A m x indep (fun i e=>by simp [x,e])
 have zf:qval A y=0:=vanishes A m y indep (fun i e=>by simp [y,e])
 have ex(i):x i*dotA A i l=y i*dotA A i r:=by unfold x y;rw[mul_assoc,mul_assoc,(ht i).2.2.1]
 have equal:form A x l=form A y r:=by rw[dotSum,dotSum];apply sum_congr rfl;intro i _;exact ex i
 have h:form A x l≤∑i,m i*((s i)^2*dotA A i l+(1-s i)^2*dotA A i r):=by
  rw[dotSum];apply sum_le_sum;intro i _;unfold x;rw[mul_assoc];exact mul_le_mul_of_nonneg_left (ht i).2.2.2 (mn i)
 by_cases left:totalW w≤2*totalW (fun i=>l i+x i)
 · have hi:=used A w _ wn lx left no;rw[added A sy,ze]at hi;linarith only[hi,h,valNonneg A an r rn]
 · have right:totalW w≤2*totalW (fun i=>r i+y i):=by linarith only[split,left]
   have hi:=used A w _ wn ry right no;rw[added A sy,zf,←equal]at hi;linarith only[hi,h,valNonneg A an l ln]
end ErdosPairedShore25

/- Checkable integer matrix for each recorded paired-shore witness. An arbitrary
real input weighting is interpreted by the graph itself, never by trusting a
precomputed numerical entry. -/
namespace ErdosPairedMatrix25
open Finset H14Moment
variable {n:ℕ}
private def rest(M L:Finset (Fin n)):=univ\(M∪L)
private def cross(A:Mat n)(M L:Finset (Fin n))(t:Vec n):Mat n:=fun i j=>if i∈M ∧ j∈L then (t i)^2*A i j else 0
private theorem crossValue(A:Mat n)(M L:Finset (Fin n))(t:Vec n)(w:Wt n):qval (cross A M L t) w=
 ∑i,H14Moment.restrict M w i*(t i:ℝ)^2*dotA A i (H14Moment.restrict L w):=by
 unfold qval dotA;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _
 by_cases mm:i∈M <;> by_cases ll:j∈L <;> simp [cross,H14Moment.restrict,mm,ll]
 ring

private def margin(A:Mat n)(M L:Finset (Fin n))(t:Vec n):Mat n:=fun i j=>
 10000*(masked A L i j+masked A (rest M L) i j)+2*(cross A M L t i j+cross A M (rest M L) (fun k=>100-t k) i j)+(-400)*normMat n i j

private def Compatible(A:Mat n)(M L:Finset (Fin n)):Prop:=Disjoint M L ∧ ∀i∈M,∀j∈M,A i j=0
private instance (A:Mat n)(M L:Finset (Fin n)):Decidable (Compatible A M L):=by unfold Compatible;infer_instance

theorem necessary(A:Mat n)(sy:∀i j,A i j=A j i)(an:∀i j,0≤ A i j)(M L:Finset (Fin n))(t:Vec n)(c:Compatible A M L)(w:Wt n)(nn:∀i,0≤ w i)(bad:¬ErdosPhysicalShrink25.Sol A w):0< qval (margin A M L t) w:=by
 let R:=rest M L
 have rn(X:Finset (Fin n))(i):0≤ H14Moment.restrict X w i:=by by_cases h:i∈X <;> simp[H14Moment.restrict,h,nn i]
 have partition(i):w i=H14Moment.restrict L w i+H14Moment.restrict R w i+H14Moment.restrict M w i:=by
  by_cases mm:i∈M
  · have ll:i∉L:=Finset.disjoint_left.mp c.1 mm;simp [H14Moment.restrict,R,rest,mm,ll]
  · by_cases ll:i∈L <;> simp [H14Moment.restrict,R,rest,mm,ll]
 have independent(i j):A i j=0 ∨ H14Moment.restrict M w i=0 ∨ H14Moment.restrict M w j=0:=by
  by_cases mi:i∈M
  · by_cases mj:j∈M
    · exact Or.inl (c.2 i mi j mj)
    · exact Or.inr (Or.inr (by simp[H14Moment.restrict,mj]))
  · exact Or.inr (Or.inl (by simp[H14Moment.restrict,mi]))
 have pp:=ErdosPairedShore25.paired A sy an w (H14Moment.restrict L w) (H14Moment.restrict R w) (H14Moment.restrict M w) (fun i=>(t i:ℝ)/100) (rn _) (rn _) (rn _) partition independent bad
 have total:10000*(∑i,H14Moment.restrict M w i*((t i/100:ℝ)^2*dotA A i (H14Moment.restrict L w)+(1-(t i:ℝ)/100)^2*dotA A i (H14Moment.restrict R w)))=
  (∑i,H14Moment.restrict M w i*(t i:ℝ)^2*dotA A i (H14Moment.restrict L w))+(∑i,H14Moment.restrict M w i*((100-t i:ℤ):ℝ)^2*dotA A i (H14Moment.restrict R w)):=by
  rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;push_cast;ring
 dsimp only [R] at pp total
 push_cast at total
 unfold margin;rw[valAdd,valAdd,valScale,valScale,valScale,valAdd,valAdd,maskQ,maskQ,crossValue,crossValue,valNorm];push_cast;nlinarith only[pp,total]
end ErdosPairedMatrix25

namespace HostPhysical29
open Finset H14Moment ErdosPhysicalShrink25
variable {n:ℕ}
private abbrev W := Wt n
private def sites (s:ℕ) : Finset (Fin n):=univ.filter (fun i=>s.testBit i.val)
private def vmask(s:ℕ):Vec n:=indicator (sites s)
private def one : Vec n:=fun _=>1
private def getrow(a:Array ℤ):Vec n:=fun i=>a[i.val]?.getD 0
private def mass(s:ℕ)(w:Wt n):ℝ:=lval (vmask s) w
theorem massEq(s:ℕ)(w:Wt n):mass s w=∑i∈sites s,w i:=by
 unfold mass vmask lval indicator
 simp only[ite_mul,Int.cast_ite,Int.cast_one,Int.cast_zero,one_mul,zero_mul,←sum_filter]
 congr 1;ext i;simp
theorem lvalOne(w:Wt n):lval one w=totalW w:=by simp[lval,one,totalW]
theorem maskNonneg(s:ℕ)(w:Wt n)(nn:∀i,0≤ w i):0≤ mass s w:=by
 rw[massEq];exact sum_nonneg fun i _=>nn i
theorem subsetMass(s t:ℕ)(w:Wt n)(nn:∀i,0≤ w i)(sub:(sites s:Finset (Fin n))⊆sites t):mass s w≤ mass t w:=by
 rw[massEq,massEq];exact sum_le_sum_of_subset_of_nonneg sub fun i _ _=>nn i
theorem lvale (v:Vec n)(w:Wt n):lval v w=∑i,(v i:ℝ)*w i:=rfl
theorem lAdd (a b:Vec n)(w:Wt n):lval (fun i=>a i+b i) w=lval a w+lval b w:=by simp[lval,add_mul,sum_add_distrib]
theorem lScale (a:ℤ)(v:Vec n)(w:Wt n):lval (fun i=>a*v i) w=(a:ℝ)*lval v w:=by simp[lval,mul_sum,mul_assoc]
theorem lMono(a b:Vec n)(w:Wt n)(nn:∀i,0≤ w i)(le:∀i,a i≤ b i):lval a w≤ lval b w:=by
 unfold lval;apply sum_le_sum;intro i _;exact mul_le_mul_of_nonneg_right (by exact_mod_cast le i) (nn i)

theorem productSound (a b:Vec n)(w:Wt n)(pa:0≤ lval a w)(pb:0≤ lval b w):0≤ qval (sym a b) w:=by
 rw[valSym];positivity
theorem strictProduct(a b:Vec n)(w:Wt n)(pa:0< lval a w)(pb:0< lval b w):0< qval (sym a b) w:=by
 rw[valSym];positivity
theorem hallSound(s h:ℕ)(w:Wt n)(nn:∀i,0≤ w i)(gain:0< mass s w→23*mass s w+2*totalW w<25*mass h w):
 0≤ qval (sym (vmask s) (fun i=>25*vmask h i-23*vmask s i-2)) w:=by
 rw[valSym]
 have eq:lval (fun i=>25*vmask h i-23*vmask s i-2) w=25*mass h w-23*mass s w-2*totalW w:=by
  simp only[lval,mass,totalW,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]
 rw[eq];change 0≤2*mass s w*_
 rcases eq_or_lt_of_le (maskNonneg s w nn) with z|p
 · rw[←z];simp
 · have g:=gain p;positivity [show 0≤25*mass h w-23*mass s w-2*totalW w by linarith]
private def pivotRow(A:Mat n)(s:ℕ)(k:Fin n):Mat n:=fun i j=>25*cand A k (sites s) i j+(-2)*normMat n i j
theorem pivotSound(A:Mat n)(sy:∀i j,A i j=A j i)(loop:∀i,A i i=0)
 (w:Wt n)(nn:∀i,0≤ w i)(bad:¬Sol A w)(s:ℕ)(k:Fin n)(ni:k∉sites s)
 (lo:2*mass s w≤ totalW w)(hi:totalW w≤2*(mass s w+w k)):
 0< qval (pivotRow A s k) w:=by
 obtain ⟨caps,sz⟩:=capsFill k (sites s) ni w nn lo hi
 have no: (totalW w)^2<25*qval A (fillWeight k (sites s) w):=
  lt_of_not_ge (fun e=>bad ⟨_,caps,sz,e⟩)
 unfold pivotRow;rw[valAdd,valScale,valScale,costFill A sy k (loop k),valNorm];push_cast;linarith
private def thinRow(A:Mat n)(s:ℕ):Mat n:=fun i j=>25*masked A (sites s) i j+(-2)*sym (vmask s) (vmask s) i j
theorem thinSound(A:Mat n)(w:Wt n)(nn:∀i,0≤ w i)(bad:¬Sol A w)(s:ℕ)(hi:totalW w≤2*mass s w):
 0< qval (thinRow A s) w:=by
 have e:=dilated A w (sites s) nn hi bad
 unfold thinRow;rw[valAdd,valScale,valScale,valSym];simp only[vmask];push_cast;nlinarith only[e]
private def crossMask(A:Mat n)(s t:ℕ):Mat n:=fun i j=>if (i∈sites s ∧ j∈sites t)∨(i∈sites t ∧ j∈sites s) then A i j else 0
theorem crossEval(A:Mat n)(sy:∀i j,A i j=A j i)(s t:ℕ)(dis:Disjoint (sites s:Finset (Fin n)) (sites t))(w:Wt n):
 qval (crossMask A s t) w=2*form A (H14Moment.restrict (sites s) w) (H14Moment.restrict (sites t) w):=by
 have de:crossMask A s t=fun i j=>(if i∈sites s ∧ j∈sites t then A i j else 0)+(if i∈sites t ∧ j∈sites s then A i j else 0):=by
  funext i j
  by_cases a:i∈sites s <;> by_cases b:i∈sites t <;> by_cases c:j∈sites s <;> by_cases d:j∈sites t <;> simp [crossMask,a,b,c,d]
  all_goals exact False.elim (disjoint_left.mp dis a b)
 rw[de,valAdd]
 have h(u v:ℕ):qval (fun i j=>if i∈sites u ∧ j∈sites v then A i j else 0) w=form A (H14Moment.restrict (sites u) w) (H14Moment.restrict (sites v) w):=by
  unfold qval form;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  by_cases a:i∈sites u <;> by_cases b:j∈sites v <;> simp[H14Moment.restrict,a,b]
 rw[h,h,formSwap A sy];ring
theorem indepZero(A:Mat n)(s:ℕ)(w:Wt n)(ind:∀i∈sites s,∀j∈sites s,A i j=0):qval A (H14Moment.restrict (sites s) w)=0:=by
 rw[←maskQ];have e:masked A (sites s)=fun _ _=>0:=by
  funext i j;by_cases a:i∈sites s <;> by_cases b:j∈sites s <;> simp [masked,a,b,ind]
 rw[e];simp[qval]

private def tariffRow(A:Mat n)(s t:ℕ)(r d:ℤ):Mat n:=
 fun i j=>100*r*r*crossMask A s t i j+(-4*r*d)*sym (vmask t) one i j+
   d*d*sym (vmask t) (fun k=>1-2*vmask s k) i j
theorem tariffSound(A:Mat n)(sy:∀i j,A i j=A j i)
 (w:Wt n)(nn:∀i,0≤ w i)(bad:¬Sol A w)(s t:ℕ)(r d:ℤ)(rp:0< r)(_dp:0< d)
 (dis:Disjoint (sites s:Finset (Fin n)) (sites t))
 (ia:∀i∈sites s,∀j∈sites s,A i j=0)(ib:∀i∈sites t,∀j∈sites t,A i j=0)
 (cov:totalW w≤2*(mass s w+mass t w)):0< qval (tariffRow A s t r d) w:=by
 let u:=H14Moment.restrict (sites s) w
 let v:=H14Moment.restrict (sites t) w
 have un:∀i,0≤ u i:=by intro i;by_cases h:i∈sites s <;> simp[u,H14Moment.restrict,h,nn]
 have vn:∀i,0≤ v i:=by intro i;by_cases h:i∈sites t <;> simp[v,H14Moment.restrict,h,nn]
 have box(i):u i+v i≤ w i:=by
  by_cases h:i∈sites s
  · have no:i∉sites t:=fun q=>disjoint_left.mp dis h q
    simp[u,v,H14Moment.restrict,h,no]
  · by_cases j:i∈sites t <;> simp[u,v,H14Moment.restrict,h,j,nn]
 have um:totalW u=mass s w:=(indicatorL (sites s) w).symm
 have vm:totalW v=mass t w:=(indicatorL (sites t) w).symm
 obtain ⟨lo,p⟩:=ErdosPhysicalTangent25.product A sy w u v nn un vn box (indepZero A s w ia) (indepZero A t w ib) (by rwa[um,vm]) bad
 rw[um]at lo
 rw[um,vm]at p
 have ez:form A u v=form A (H14Moment.restrict (sites s) w) (H14Moment.restrict (sites t) w):=rfl
 rw[ez]at p
 have diff:0< totalW w-2*mass s w:=by linarith
 have pos:0<(r:ℝ):=by exact_mod_cast rp
 have b0:=maskNonneg t w nn
 have hA:=mul_lt_mul_of_pos_left p (show 0<(r:ℝ)^2 by positivity)
 have hsq:=mul_nonneg b0 (sq_nonneg ((r:ℝ)*totalW w-(d:ℝ)*(totalW w-2*mass s w)/2))
 have eq:lval (fun k=>1-2*vmask s k) w=totalW w-2*mass s w:=by
  simp only[lval,mass,totalW,Int.cast_sub,Int.cast_one,one_mul,Int.cast_mul,Int.cast_ofNat,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]
 unfold tariffRow;rw[valAdd,valAdd,valScale,valScale,valScale,valSym,valSym,crossEval A sy s t dis,lvalOne,eq]
 push_cast
 change 0<(100*(r:ℝ)*r)*(2*form A _ _)+(-4*(r:ℝ)*d)*(2*mass t w*totalW w)+(d:ℝ)*d*(2*mass t w*(totalW w-2*mass s w))
 by_contra! no
 have ub:=mul_nonpos_of_nonpos_of_nonneg no diff.le
 nlinarith only[hA,hsq,ub]
end HostPhysical29

namespace WideReservoirRow39
open Finset H14Moment
variable {n:ℕ}
private def matrix(A:Fin n→ Fin n→ Bool):Mat n:=fun i j=>if A i j then 1 else 0
private def pvec(A:Fin n→ Fin n→ Bool)(S:Finset (Fin n))(p:Fin n):Vec n:=indicator (WideReservoirPhysical39.contact A S p)
lemma costEq(A:Fin n→ Fin n→ Bool)(x:Wt n):qval (matrix A) x=WideReservoirPhysical39.cost A x:=by
 unfold qval matrix WideReservoirPhysical39.cost;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;split_ifs <;> simp
lemma indEq(S:Finset (Fin n))(w:Wt n):lval (indicator S) w=WideReservoirPhysical39.mass S w:=by
 rw[indicatorL];unfold H14Moment.restrict WideReservoirPhysical39.mass;rw[←sum_filter];simp
lemma priceEq(A:Fin n→ Fin n→ Bool)(S:Finset (Fin n))(p:Fin n)(w:Wt n):lval (pvec A S p) w=WideReservoirPhysical39.price A S w p:=by
 unfold pvec WideReservoirPhysical39.price;rw[indEq]
lemma totalGap(S:Finset (Fin n))(w:Wt n):lval (fun i=>1-2*indicator S i) w=totalW w-2*WideReservoirPhysical39.mass S w:=by
 rw[←indEq];unfold lval;push_cast;simp only[sub_mul,one_mul,sum_sub_distrib,mul_assoc,mul_sum]
lemma ldiff(a b:Vec n)(w:Wt n):lval (fun i=>a i-b i) w=lval a w-lval b w:=by
 unfold lval;push_cast;simp only[sub_mul,sum_sub_distrib]
lemma singleEq(k:Fin n)(w:Wt n):lval (indicator {k}) w=w k:=by rw[indEq];simp[WideReservoirPhysical39.mass]
lemma qvalSum {I:Type}(J:Finset I)(F:I→ Mat n)(w:Wt n):qval (fun i j=>∑k∈J,F k i j) w=∑k∈J,qval (F k) w:=by
 classical
 induction J using Finset.induction_on with
 | empty=>simp[qval]
 | insert a J ha ih=>simp only[sum_insert ha];rw[valAdd,ih]
private def correction(A:Fin n→ Fin n→ Bool)(S J:Finset (Fin n))(p:Fin n):Mat n:=
 fun i j=>∑k∈J,sym (indicator {k}) (fun u=>pvec A S p u-pvec A S k u) i j
lemma corrEval(A:Fin n→ Fin n→ Bool)(S J:Finset (Fin n))(p:Fin n)(w:Wt n):
 qval (correction A S J p) w=2*(∑k∈J,(WideReservoirPhysical39.price A S w p-WideReservoirPhysical39.price A S w k)*w k):=by
 unfold correction;rw[qvalSum];rw[mul_sum];apply sum_congr rfl;intro k _
 rw[valSym,singleEq,ldiff,priceEq,priceEq];ring
/-- Twice-symmetric integer matrix for the generalized price row, with the
 arbitrary seed's entire internal unordered energy explicitly charged. -/
private def row(A:Fin n→ Fin n→ Bool)(S J:Finset (Fin n))(p:Fin n):Mat n:=
 fun i j=>50*masked (matrix A) S i j+25*sym (pvec A S p) (fun k=>1-2*indicator S k) i j+(-2)*normMat n i j+(-50)*correction A S J p i j
lemma rowEval(A:Fin n→ Fin n→ Bool)(S J:Finset (Fin n))(p:Fin n)(w:Wt n):
 qval (row A S J p) w=2*(25*WideReservoirPhysical39.cost A (WideReservoirPhysical39.seed S w)+50*(WideReservoirPhysical39.price A S w p*(totalW w/2-WideReservoirPhysical39.mass S w)-(∑k∈J,(WideReservoirPhysical39.price A S w p-WideReservoirPhysical39.price A S w k)*w k))-(totalW w)^2):=by
 unfold row;rw[valAdd,valAdd,valAdd,valScale,valScale,valScale,valScale,maskQ,costEq,valSym,priceEq,totalGap,valNorm,corrEval]
 have e:WideReservoirPhysical39.seed S w=H14Moment.restrict S w:=rfl
 rw[e];norm_num;ring
/-- The guarded branch covers every bad positive profile, and every indicated
 integer quadratic row for its selected price site is strictly positive. -/
theorem branch(A:Fin n→ Fin n→ Bool)(sy:∀i j,A i j=A j i)(S R:Finset (Fin n))
 (ind:∀i∈R,∀j∈R,A i j=false)(dis:Disjoint S R)(ne:R.Nonempty)(w:Wt n)(nn:∀i,0< w i)
 (lo:2*lval (indicator S) w≤ totalW w)(hi:totalW w≤2*(lval (indicator S) w+lval (indicator R) w))
 (bad:¬ErdosPhysicalShrink25.Sol (matrix A) w):
 ∃p∈R, 2*(lval (indicator S) w+lval (indicator (R.filter fun j=>WideReservoirPhysical39.contact A S j⊂WideReservoirPhysical39.contact A S p)) w)≤ totalW w ∧
  totalW w≤2*(lval (indicator S) w+lval (indicator (R.filter fun j=>¬(WideReservoirPhysical39.contact A S p⊂WideReservoirPhysical39.contact A S j))) w) ∧
  ∀J:Finset (Fin n),J⊆R→0< qval (row A S J p) w:=by
 classical
 have bad0:¬WideReservoirPhysical39.Sol A w:=by
  intro h;obtain ⟨x,bd,sz,pay⟩:=h;exact bad ⟨x,bd,sz,by rwa[costEq]⟩
 simp only[indEq]at lo hi ⊢
 obtain ⟨p,hp,L,H,C⟩:=WideReservoirPhysical39.witness A sy S R ind dis ne w nn lo hi bad0
 refine ⟨p,hp,L,H,?_⟩;intro J sub;have c:=C J sub;rw[rowEval];linarith only[c]
end WideReservoirRow39

namespace ReservoirOptimumStrict39
open Finset
variable {ι:Type} [Fintype ι]
theorem cutoffStrict (w c:ι→ℝ)(_nn:∀i,0≤ w i)(t:ℝ)(tp:0< t)(cap:t≤∑i,w i):
 ∃j:ι,(∑i∈univ.filter (fun i=>c i< c j),w i)< t ∧ t≤∑i∈univ.filter (fun i=>c i≤ c j),w i:=by
 classical
 have un:(univ:Finset ι).Nonempty:=by
  by_contra! h;have hz:univ=(∅:Finset ι):=h
  rw[hz,sum_empty]at cap;linarith
 obtain ⟨k,_,hk⟩:=exists_max_image univ c un
 let Q:=univ.filter fun j=>t≤∑i∈univ.filter (fun i=>c i≤ c j),w i
 have qn:Q.Nonempty:=by
  refine ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  have all:univ.filter (fun i=>c i≤ c k)=(univ:Finset ι):=by ext i; simp[hk i (mem_univ _)]
  rwa[all]
 obtain ⟨j,hj,hmin⟩:=exists_min_image Q c qn
 have hcap: t≤∑i∈univ.filter (fun i=>c i≤ c j),w i:=(mem_filter.mp hj).2
 refine ⟨j,?_,hcap⟩
 by_contra! h
 let L:=univ.filter fun i=>c i< c j
 have ln:L.Nonempty:=by
  by_contra! e;have hz:L=∅:=e
  change t≤(∑i∈L,w i)at h;rw[hz,sum_empty]at h;linarith
 obtain ⟨u,hu,huMax⟩:=exists_max_image L c ln
 have lu:c u< c j:=(mem_filter.mp hu).2
 have eq:univ.filter (fun i=>c i≤ c u)=L:=by
  ext i;unfold L;simp only[mem_filter,mem_univ,true_and]
  exact ⟨fun z=>lt_of_le_of_lt z lu,fun z=>huMax i (mem_filter.mpr ⟨mem_univ _,z⟩)⟩
 have uq:u∈Q:=by
  apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩;rw[eq];exact h
 exact (not_le_of_gt lu) (hmin u uq)

theorem optimumStrict (w c:ι→ℝ)(nn:∀i,0≤ w i)(t:ℝ)(tp:0< t)(cap:t≤∑i,w i):
 ∃j:ι,(∑i∈univ.filter (fun i=>c i< c j),w i)< t ∧ t≤∑i∈univ.filter (fun i=>c i≤ c j),w i ∧ ∃x:ι→ℝ,(∀i,0≤ x i∧x i≤ w i)∧(∑i,x i)=t ∧
  (∑i,c i*x i)=c j*t-∑i,max (c j-c i) 0*w i:=by
 classical
 obtain ⟨j,lo,hi⟩:=cutoffStrict w c nn t tp cap
 let L:=univ.filter fun i=>c i< c j
 let E:=univ.filter fun i=>c i=c j
 let a:ℝ:=∑i∈L,w i
 let b:ℝ:=∑i∈E,w i
 have bn:0≤ b:=sum_nonneg (fun i _=>nn i)
 have hd:Disjoint L E:=by
  apply disjoint_left.mpr;intro i il ie
  exact ((mem_filter.mp il).2.ne) (mem_filter.mp ie).2
 have hu:L∪E=univ.filter (fun i=>c i≤ c j):=by
  ext i;simp only[L,E,mem_union,mem_filter,mem_univ,true_and,le_iff_lt_or_eq]
 have rb:t-a≤ b:=by
  rw[←hu,sum_union hd]at hi;change t≤ a+b at hi;linarith
 have rn:0≤ t-a:=sub_nonneg.mpr lo.le
 let r:ℝ:=if b=0 then 0 else (t-a)/b
 have rbd:0≤ r∧r≤1:=by
  unfold r;split
  · norm_num
  · rename_i h;have bp:0< b:=lt_of_le_of_ne bn (Ne.symm h)
    exact ⟨div_nonneg rn bp.le,(div_le_one₀ bp).mpr rb⟩
 have req:r*b=t-a:=by
  by_cases z:b=0
  · have rz:t-a=0:=le_antisymm (rb.trans_eq z) rn; simp[r,z,rz]
  · simp only[r,if_neg z];field_simp
 let x:ι→ℝ:=fun i=>if c i< c j then w i else if c i=c j then r*w i else 0
 have xb:∀i,0≤ x i∧x i≤ w i:=by
  intro i;unfold x;split
  · exact ⟨nn i,le_rfl⟩
  · split
    · exact ⟨mul_nonneg rbd.1 (nn i),by simpa only[one_mul] using mul_le_mul_of_nonneg_right rbd.2 (nn i)⟩
    · exact ⟨le_rfl,nn i⟩
 have xe:(∑i,x i)=a+r*b:=by
  unfold a b L E;rw[sum_filter,sum_filter,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i _;unfold x
  by_cases h:c i< c j
  · simp[h,h.ne]
  · by_cases eq:c i=c j <;> simp[h,eq]
 have xs:(∑i,x i)=t:=by rw[xe,req];ring
 have pay:(∑i,(c j*x i-c i*x i))=∑i,max (c j-c i) 0*w i:=by
  apply sum_congr rfl;intro i _
  by_cases h:c i< c j
  · simp only[x,if_pos h,max_eq_left (sub_nonneg.mpr h.le)];ring
  · have ge:c j≤ c i:=le_of_not_gt h
    rw[max_eq_right (sub_nonpos.mpr ge),zero_mul]
    by_cases q:c i=c j <;> simp[x,h,q]
 rw[sum_sub_distrib,←mul_sum,xs]at pay
 exact ⟨j,lo,hi,x,xb,xs,by linarith⟩

end ReservoirOptimumStrict39

namespace WideReservoirStrict39
open Finset WideReservoirPhysical39
variable {V:Type} [Fintype V] [DecidableEq V]
theorem witnessStrict(A:V→ V→ Bool)(sy:∀i j,A i j=A j i)(S R:Finset V)(ri:∀i∈R,∀j∈R,A i j=false)(dj:Disjoint S R)(rne:R.Nonempty)
 (w:V→ℝ)(nn:∀i,0< w i)(lo:2*mass S w<∑i,w i)(hi:(∑i,w i)≤2*(mass S w+mass R w))(bad:¬Sol A w):
 ∃p∈R, 2*(mass S w+mass (R.filter fun j=>contact A S j⊂contact A S p) w)<(∑i,w i) ∧
  (∑i,w i)≤2*(mass S w+mass (R.filter fun j=>¬(contact A S p⊂contact A S j)) w) ∧
  ∀J:Finset V,J⊆R→(∑i,w i)^2<25*cost A (seed S w)+50*(price A S w p*((∑i,w i)/2-mass S w)-∑j∈J,(price A S w p-price A S w j)*w j):=by
 classical
 let wr:RType R→ℝ:=fun i=>w i.val
 let cr:RType R→ℝ:=fun i=>price A S w i.val
 let t:ℝ:=(∑i,w i)/2-mass S w
 have tp:0< t:=by unfold t;linarith only[lo]
 have hc:t≤∑i,wr i:=by unfold wr t;rw[rsum];change _≤ mass R w;linarith only[hi]
 have hne:Nonempty (RType R):=by obtain ⟨i,hi⟩:=rne;exact ⟨⟨i,hi⟩⟩
 obtain ⟨p,hlo,hhi,v,bd,sz,pay⟩:=ReservoirOptimumStrict39.optimumStrict wr cr (fun i=>(nn i.val).le) t tp hc
 let P:V:=p.val
 have cp(i j:V)(h:contact A S i⊂contact A S j):price A S w i< price A S w j:=by
  have sub:contact A S i⊆contact A S j:=h.le
  obtain ⟨k,ki,kj⟩:=Finset.exists_of_ssubset h
  unfold price mass
  exact sum_lt_sum_of_subset sub ki kj (nn k) (fun u _ _=>(nn u).le)
 have rlo:(∑i∈R.filter (fun i=>price A S w i< price A S w P),w i)< t:=by
  have eq:(∑i∈univ.filter (fun i:RType R=>cr i< cr p),wr i)=∑i∈R.filter (fun i=>price A S w i< price A S w P),w i:=by
   rw[sum_filter];change (∑i:RType R,if price A S w i.val< price A S w P then w i.val else 0)=_
   rw[rsum R (fun i:V=>if price A S w i< price A S w P then w i else 0),sum_filter]
  rwa[eq]at hlo
 have rhi:t≤∑i∈R.filter (fun i=>price A S w i≤ price A S w P),w i:=by
  have eq:(∑i∈univ.filter (fun i:RType R=>cr i≤ cr p),wr i)=∑i∈R.filter (fun i=>price A S w i≤ price A S w P),w i:=by
   rw[sum_filter];change (∑i:RType R,if price A S w i.val≤ price A S w P then w i.val else 0)=_
   rw[rsum R (fun i:V=>if price A S w i≤ price A S w P then w i else 0),sum_filter]
  rwa[eq]at hhi
 have L:mass (R.filter fun j=>contact A S j⊂contact A S P) w< t:=by
  apply lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _=>(nn i).le)) rlo
  intro i hi;have hh:=mem_filter.mp hi;exact mem_filter.mpr ⟨hh.1,cp _ _ hh.2⟩
 have H:t≤ mass (R.filter fun j=>¬(contact A S P⊂contact A S j)) w:=by
  apply le_trans rhi (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _=>(nn i).le))
  intro i hi;have hh:=mem_filter.mp hi;exact mem_filter.mpr ⟨hh.1,fun k=>not_lt_of_ge hh.2 (cp _ _ k)⟩
 obtain ⟨x,xb,xsz,e⟩:=fillCost A sy S R ri dj w (fun i=>(nn i).le) v bd sz
 have no:(∑i,w i)^2<25*cost A x:=lt_of_not_ge (fun h=>bad ⟨x,xb,xsz,h⟩)
 rw[e]at no
 change (∑i,w i)^2<25*(cost A (seed S w)+2*(∑i:RType R,cr i*v i))at no
 rw[pay]at no
 have eq:(∑i:RType R,max (cr p-cr i) 0*wr i)=∑i∈R,max (price A S w P-price A S w i) 0*w i:=rsum R (fun i:V=>max (price A S w P-price A S w i) 0*w i)
 rw[eq]at no
 refine ⟨P,p.property,by unfold t at L;linarith only[L],by unfold t at H;linarith only[H],?_⟩
 intro J jsub
 have small:(∑j∈J,(price A S w P-price A S w j)*w j)≤∑i∈R,max (price A S w P-price A S w i) 0*w i:=by
  apply le_trans (sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (le_max_left _ _) (nn j).le))
  exact sum_le_sum_of_subset_of_nonneg jsub (fun j _ _=>mul_nonneg (le_max_right _ _) (nn j).le)
 change (∑i,w i)^2<25*cost A (seed S w)+50*(price A S w P*t-∑j∈J,(price A S w P-price A S w j)*w j)
 change (∑i,w i)^2<25*(cost A (seed S w)+2*(price A S w P*t-∑i∈R,max (price A S w P-price A S w i) 0*w i))at no
 linarith only[small,no]
end WideReservoirStrict39

namespace IndependentReservoirTangents39
open Finset WideReservoirPhysical39
variable {V:Type} [Fintype V] [DecidableEq V]
lemma tangent (T a d k:ℝ)(r:0< T/2-a)(h:T^2<50*d*(T/2-a)):
 0<25*k^2*d-(20*k-100)*T-200*a:=by
 by_cases e:k=0
 · simp[e];linarith only[r]
 have p:0< k^2:=sq_pos_of_ne_zero e
 have g:=mul_lt_mul_of_pos_left h (show 0< k^2/2 by positivity)
 have sq:=sq_nonneg (k*T-20*(T/2-a))
 by_contra! no
 have q:=mul_nonpos_of_nonpos_of_nonneg no r.le
 nlinarith only[g,sq,q]
lemma independentCost(A:V→ V→ Bool)(S:Finset V)(ind:∀i∈S,∀j∈S,A i j=false)(w:V→ℝ):cost A (seed S w)=0:=by
 unfold cost;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
 by_cases hi:i∈S <;> by_cases hj:j∈S
 · simp[ind i hi j hj]
 all_goals simp[seed,hi,hj]
/-- The strict-gap independent-seed branch gives the original linear price
 tangents as well as every exact subset quadratic price bound. -/
theorem branch(A:V→ V→ Bool)(sy:∀i j,A i j=A j i)(S R:Finset V)(si:∀i∈S,∀j∈S,A i j=false)(ri:∀i∈R,∀j∈R,A i j=false)(dj:Disjoint S R)(rne:R.Nonempty)
 (w:V→ℝ)(nn:∀i,0< w i)(lo:2*mass S w<∑i,w i)(hi:(∑i,w i)≤2*(mass S w+mass R w))(bad:¬Sol A w):
 ∃p∈R, 2*(mass S w+mass (R.filter fun j=>contact A S j⊂contact A S p) w)<(∑i,w i) ∧
  (∑i,w i)≤2*(mass S w+mass (R.filter fun j=>¬(contact A S p⊂contact A S j)) w) ∧
  (∀k:ℝ,0<25*k^2*price A S w p-(20*k-100)*(∑i,w i)-200*mass S w) ∧
  ∀J:Finset V,J⊆R→(∑i,w i)^2<50*(price A S w p*((∑i,w i)/2-mass S w)-∑j∈J,(price A S w p-price A S w j)*w j):=by
 obtain ⟨p,hp,L,H,C⟩:=WideReservoirStrict39.witnessStrict A sy S R ri dj rne w nn lo hi bad
 have z:=independentCost A S si w
 simp only[z,mul_zero,zero_add]at C
 refine ⟨p,hp,L,H,?_,C⟩
 intro k;apply tangent
 · linarith only[lo]
 · simpa [mul_assoc] using C ∅ (empty_subset R)
end IndependentReservoirTangents39

namespace WideReservoirCompressed39
open Finset H14Moment WideReservoirRow39
variable {n:ℕ}
private abbrev contacts(A:Fin n→ Fin n→ Bool)(S:Finset (Fin n))(j:Fin n):Finset (Fin n):=WideReservoirPhysical39.contact A S j
private def low(A:Fin n→ Fin n→ Bool)(S R:Finset (Fin n))(p:Fin n):Finset (Fin n):=R.filter fun j=>contacts A S j⊂contacts A S p
private def high(A:Fin n→ Fin n→ Bool)(S R:Finset (Fin n))(p:Fin n):Finset (Fin n):=R.filter fun j=>¬(contacts A S p⊂contacts A S j)
private def lowRow(A:Fin n→ Fin n→ Bool)(S R:Finset (Fin n))(p:Fin n):Vec n:=fun i=>1-2*(indicator S i+indicator (low A S R p) i)
private def highRow(A:Fin n→ Fin n→ Bool)(S R:Finset (Fin n))(p:Fin n):Vec n:=fun i=>2*(indicator S i+indicator (high A S R p) i)-1
private def tangentRow(A:Fin n→ Fin n→ Bool)(S:Finset (Fin n))(p:Fin n)(k:ℤ):Vec n:=fun i=>25*k*k*pvec A S p i-(20*k-100)-200*indicator S i
lemma oneEval(w:Wt n):lval (fun _=>1) w=totalW w:=by simp[lval,totalW]
lemma lowEval(A:Fin n→ Fin n→ Bool)(S R:Finset (Fin n))(p:Fin n)(w:Wt n):lval (lowRow A S R p) w=totalW w-2*(WideReservoirPhysical39.mass S w+WideReservoirPhysical39.mass (low A S R p) w):=by
 unfold lowRow;rw[ldiff,oneEval,HostPhysical29.lScale,HostPhysical29.lAdd,indEq,indEq];norm_num
lemma highEval(A:Fin n→ Fin n→ Bool)(S R:Finset (Fin n))(p:Fin n)(w:Wt n):lval (highRow A S R p) w=2*(WideReservoirPhysical39.mass S w+WideReservoirPhysical39.mass (high A S R p) w)-totalW w:=by
 unfold highRow;rw[ldiff,HostPhysical29.lScale,HostPhysical29.lAdd,indEq,indEq,oneEval];norm_num
lemma tangentEval(A:Fin n→ Fin n→ Bool)(S:Finset (Fin n))(p:Fin n)(k:ℤ)(w:Wt n):
 lval (tangentRow A S p k) w=25*(k:ℝ)^2*WideReservoirPhysical39.price A S w p-(20*(k:ℝ)-100)*totalW w-200*WideReservoirPhysical39.mass S w:=by
 rw[←indEq,←priceEq];unfold tangentRow lval;push_cast;simp only[sub_mul,one_mul,mul_assoc,sum_sub_distrib,mul_sum];ring
lemma rowContact(A:Fin n→ Fin n→ Bool)(S J:Finset (Fin n))(p q:Fin n)(eq:contacts A S p=contacts A S q):row A S J p=row A S J q:=by
 have e:pvec A S p=pvec A S q:=by unfold pvec;change WideReservoirPhysical39.contact A S p=WideReservoirPhysical39.contact A S q at eq;rw[eq]
 unfold row correction;simp only[e]
lemma lowContact(A:Fin n→ Fin n→ Bool)(S R:Finset (Fin n))(p q:Fin n)(eq:contacts A S p=contacts A S q):low A S R p=low A S R q:=by unfold low;rw[eq]
lemma highContact(A:Fin n→ Fin n→ Bool)(S R:Finset (Fin n))(p q:Fin n)(eq:contacts A S p=contacts A S q):high A S R p=high A S R q:=by unfold high;rw[eq]
/-- Equal contact sets have identical price rows; one representative per
 distinct contact profile suffices for the exhaustive branch. -/
theorem compressed(A:Fin n→ Fin n→ Bool)(sy:∀i j,A i j=A j i)(S R P:Finset (Fin n))
 (ind:∀i∈R,∀j∈R,A i j=false)(dis:Disjoint S R)(ne:R.Nonempty)(cover:∀p∈R,∃q∈P,contacts A S p=contacts A S q)
 (w:Wt n)(nn:∀i,0< w i)(lo:2*lval (indicator S) w≤ totalW w)(hi:totalW w≤2*(lval (indicator S) w+lval (indicator R) w))(bad:¬ErdosPhysicalShrink25.Sol (matrix A) w):
 ∃q∈P,0≤ lval (lowRow A S R q) w ∧ 0≤ lval (highRow A S R q) w ∧ ∀J:Finset (Fin n),J⊆R→0< qval (row A S J q) w:=by
 obtain ⟨p,hp,L,H,C⟩:=WideReservoirRow39.branch A sy S R ind dis ne w nn lo hi bad
 obtain ⟨q,hq,e⟩:=cover p hp
 change 2*(lval (indicator S) w+lval (indicator (low A S R p)) w)≤ totalW w at L
 change totalW w≤2*(lval (indicator S) w+lval (indicator (high A S R p)) w) at H
 refine ⟨q,hq,?_,?_,?_⟩
 · rw[lowEval,←lowContact A S R p q e];simp only[←indEq];change 0≤ totalW w-2*(lval (indicator S) w+lval (indicator (low A S R p)) w);linarith only[L]
 · rw[highEval,←highContact A S R p q e];simp only[←indEq];change 0≤2*(lval (indicator S) w+lval (indicator (high A S R p)) w)-totalW w;linarith only[H]
 · intro J sub;rw[←rowContact A S J p q e];exact C J sub
/-- The older independent-seed charts retain their strict lower cutoff and
 every affine tangent; no weaker physical assumption is introduced. -/
theorem compressedIndependent(A:Fin n→ Fin n→ Bool)(sy:∀i j,A i j=A j i)(S R P:Finset (Fin n))
 (si:∀i∈S,∀j∈S,A i j=false)(ind:∀i∈R,∀j∈R,A i j=false)(dis:Disjoint S R)(ne:R.Nonempty)(cover:∀p∈R,∃q∈P,contacts A S p=contacts A S q)
 (w:Wt n)(nn:∀i,0< w i)(lo:2*lval (indicator S) w< totalW w)(hi:totalW w≤2*(lval (indicator S) w+lval (indicator R) w))(bad:¬ErdosPhysicalShrink25.Sol (matrix A) w):
 ∃q∈P,0< lval (lowRow A S R q) w ∧ 0≤ lval (highRow A S R q) w ∧ (∀k:ℤ,0< lval (tangentRow A S q k) w) ∧ ∀J:Finset (Fin n),J⊆R→0< qval (row A S J q) w:=by
 have bad0:¬WideReservoirPhysical39.Sol A w:=by intro h;obtain ⟨x,bd,sz,pay⟩:=h;exact bad ⟨x,bd,sz,by rwa[costEq]⟩
 simp only[indEq]at lo hi
 obtain ⟨p,hp,L,H,T,C⟩:=IndependentReservoirTangents39.branch A sy S R si ind dis ne w nn lo hi bad0
 obtain ⟨q,hq,e⟩:=cover p hp
 change 2*(WideReservoirPhysical39.mass S w+WideReservoirPhysical39.mass (low A S R p) w)< totalW w at L
 change totalW w≤2*(WideReservoirPhysical39.mass S w+WideReservoirPhysical39.mass (high A S R p) w) at H
 have priceEq:WideReservoirPhysical39.price A S w p=WideReservoirPhysical39.price A S w q:=by unfold WideReservoirPhysical39.price;change WideReservoirPhysical39.contact A S p=WideReservoirPhysical39.contact A S q at e;rw[e]
 refine ⟨q,hq,?_,?_,?_,?_⟩
 · rw[lowEval,←lowContact A S R p q e];change 0< totalW w-2*(WideReservoirPhysical39.mass S w+WideReservoirPhysical39.mass (low A S R p) w);linarith only[L]
 · rw[highEval,←highContact A S R p q e];change 0≤2*(WideReservoirPhysical39.mass S w+WideReservoirPhysical39.mass (high A S R p) w)-totalW w;linarith only[H]
 · intro k;rw[tangentEval,←priceEq];exact T (k:ℝ)
 · intro J sub;rw[←rowContact A S J p q e,rowEval,IndependentReservoirTangents39.independentCost A S si w];have h:=C J sub;linarith only[h]
end WideReservoirCompressed39

namespace WeightedGapEnvelope40
open Finset H14Moment ErdosPhysicalShrink25
variable {n:ℕ}
lemma formBound(A:Mat n)(an:∀i j,0≤ A i j)(w u v:Wt n)(un:∀i,0≤ u i)(vb:∀i,v i≤ w i)
 (degree:∀i,5*dotA A i w≤2*totalW w):5*form A u v≤2*totalW u*totalW w:=by
 have d(i):dotA A i v≤ dotA A i w:=by
  unfold dotA;apply sum_le_sum;intro j _;exact mul_le_mul_of_nonneg_left (vb j) (by exact_mod_cast an i j)
 have f:form A u v=∑i,u i*dotA A i v:=by unfold form dotA;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
 have e:2*totalW u*totalW w=∑i,u i*(2*totalW w):=by rw[←sum_mul];change 2*totalW u*totalW w=totalW u*(2*totalW w);ring
 rw[f,mul_sum,e];apply sum_le_sum;intro i _
 have k:=mul_le_mul_of_nonneg_left (d i) (un i)
 have q:=mul_le_mul_of_nonneg_left (degree i) (un i)
 nlinarith only[k,q]
/-- A bad weighting is quantitatively separated from every fractional seed
 by the exact maximum weighted-degree bound 2T/5. Not just indicator seeds. -/
theorem gap(A:Mat n)(an:∀i j,0≤ A i j)(sy:∀i j,A i j=A j i)(w f:Wt n)(nn:∀i,0≤ w i)(tp:0< totalW w)
 (fb:∀i,0≤ f i∧f i≤ w i)(degree:∀i,5*dotA A i w≤2*totalW w)(bad:¬Sol A w):
 (totalW w)^2<25*qval A f+20*totalW w*max 0 (totalW w/2-totalW f):=by
 let T:=totalW w
 let s:=totalW f
 have sn:0≤ s:=sum_nonneg fun i _=>(fb i).1
 by_cases big:T/2≤ s
 · have e:4*s^2<25*qval A f:=lt_of_not_ge (fun h=>bad (scaleDown A w f nn fb (by change T≤2*s;linarith only[big]) h))
   have sq:T^2≤4*s^2:=by have b:=mul_nonneg (show 0≤2*s-T by linarith only[big]) (show 0≤2*s+T by linarith only[sn,tp]);nlinarith only[b]
   change T^2<25*qval A f+20*T*max 0 (T/2-s)
   rw[max_eq_left (sub_nonpos.mpr big),mul_zero,add_zero];exact lt_of_le_of_lt sq e
 · have sp:s< T/2:=lt_of_not_ge big
   have den:0< T-s:=by linarith only[sp,tp]
   let r:ℝ:=(T/2-s)/(T-s)
   have rb:0≤ r∧r≤1:=⟨div_nonneg (by linarith only[sp]) den.le,(div_le_one₀ den).mpr (by linarith only[tp])⟩
   let y:Wt n:=fun i=>r*(w i-f i)
   let x:Wt n:=fun i=>f i+y i
   have yn(i):0≤ y i:=mul_nonneg rb.1 (sub_nonneg.mpr (fb i).2)
   have xb(i):0≤ x i∧x i≤ w i:=by
    refine ⟨add_nonneg (fb i).1 (yn i),?_⟩
    have e:=mul_le_of_le_one_left (sub_nonneg.mpr (fb i).2) rb.2
    change f i+r*(w i-f i)≤ w i;linarith only[e]
   have ys:totalW y=T/2-s:=by
    unfold totalW y;rw[←mul_sum,sum_sub_distrib];change r*(T-s)=T/2-s;unfold r;field_simp
   have xs:totalW x=T/2:=by unfold totalW x;rw[sum_add_distrib];change s+totalW y=T/2;rw[ys];ring
   have q:qval A x=qval A f+form A y x+form A f y:=by
    change form A (fun i=>f i+y i) x=form A f f+form A y x+form A f y
    rw[formAddL];change form A f (fun i=>f i+y i)+_ = _;rw[formAddR];ring
   have p1:=formBound A an w y x yn (fun i=>(xb i).2) degree
   have p2:=formBound A an w y f yn (fun i=>(fb i).2) degree
   rw[formSwap A sy y f]at p2
   rw[ys]at p1 p2
   have e:T^2<25*qval A x:=lt_of_not_ge (fun h=>bad ⟨x,xb,xs,h⟩)
   rw[q]at e
   change T^2<25*qval A f+20*T*max 0 (T/2-s)
   rw[max_eq_right (sub_nonneg.mpr sp.le)]
   nlinarith only[e,p1,p2]
/-- The gap bound can be written as a homogeneous quadratic lower bound
 with any positive penalty parameter, suitable for exact certificate rows. -/
theorem envelope(A:Mat n)(an:∀i j,0≤ A i j)(sy:∀i j,A i j=A j i)(w f:Wt n)(nn:∀i,0≤ w i)(tp:0< totalW w)
 (fb:∀i,0≤ f i∧f i≤ w i)(degree:∀i,5*dotA A i w≤2*totalW w)(bad:¬Sol A w)(q:ℝ)(qp:0< q):
 4*q*(totalW w)^2<100*q*qval A f+((2*q+5)*totalW w-4*q*totalW f)^2:=by
 let T:=totalW w;let s:=totalW f
 have h:=gap A an sy w f nn tp fb degree bad
 change T^2<25*qval A f+20*T*max 0 (T/2-s) at h
 change 4*q*T^2<100*q*qval A f+((2*q+5)*T-4*q*s)^2
 by_cases b:T/2≤ s
 · rw[max_eq_left (sub_nonpos.mpr b),mul_zero,add_zero]at h
   have m:=mul_lt_mul_of_pos_left h (show 0<4*q by positivity)
   nlinarith only[m,sq_nonneg ((2*q+5)*T-4*q*s)]
 · have sp:s< T/2:=lt_of_not_ge b
   rw[max_eq_right (sub_nonneg.mpr sp.le)]at h
   have m:=mul_lt_mul_of_pos_left h (show 0<4*q by positivity)
   have e:((2*q+5)*T-4*q*s)^2-(5*T-4*q*(T/2-s))^2=80*q*T*(T/2-s):=by ring
   nlinarith only[m,e,sq_nonneg (5*T-4*q*(T/2-s))]
end WeightedGapEnvelope40

namespace WeightedGapRow40
open Finset H14Moment ErdosPhysicalShrink25 HostPhysical29
variable {n:ℕ}
private def scaleMat(A:Mat n)(F:Vec n):Mat n:=fun i j=>A i j*F i*F j
private def gapVec(d q:ℤ)(F:Vec n):Vec n:=fun i=>(2*q+5)*d-4*q*F i
private def row(A:Mat n)(d q:ℤ)(F:Vec n):Mat n:=fun i j=>200*q*scaleMat A F i j+sym (gapVec d q F) (gapVec d q F) i j+(-4*q*d*d)*sym HostPhysical29.one HostPhysical29.one i j
lemma scaleEval(A:Mat n)(F:Vec n)(w:Wt n)(d:ℝ)(dp:0< d):qval (scaleMat A F) w=d^2*qval A (fun i=>(F i:ℝ)/d*w i):=by
 unfold qval scaleMat;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;push_cast;field_simp <;> ring
lemma massEval(F:Vec n)(w:Wt n)(d:ℝ)(dp:0< d):lval F w=d*totalW (fun i=>(F i:ℝ)/d*w i):=by
 unfold lval totalW;rw[mul_sum];apply sum_congr rfl;intro i _;field_simp
lemma gapEval(d q:ℤ)(F:Vec n)(w:Wt n)(dp:0< d):
 lval (gapVec d q F) w=(d:ℝ)*((2*(q:ℝ)+5)*totalW w-4*(q:ℝ)*totalW (fun i=>(F i:ℝ)/(d:ℝ)*w i)):=by
 have e:gapVec d q F=fun i=>(2*q+5)*d*HostPhysical29.one i+(-4*q)*F i:=by funext i;unfold gapVec HostPhysical29.one;ring
 rw[e,lAdd,lScale,lScale,lvalOne,massEval F w (d:ℝ) (by exact_mod_cast dp)];push_cast;ring
/-- Exact scaled integer row corresponding to the arbitrary-seed quadratic
 envelope. It is positive for every bad weighting with degree ≤2T/5. -/
theorem sound(A:Mat n)(an:∀i j,0≤ A i j)(sy:∀i j,A i j=A j i)(w:Wt n)(nn:∀i,0≤ w i)(tp:0< totalW w)
 (degree:∀i,5*dotA A i w≤2*totalW w)(bad:¬Sol A w)(d q:ℤ)(dp:0< d)(qp:0< q)(F:Vec n)(box:∀i,0≤ F i∧F i≤ d):0< qval (row A d q F) w:=by
 let f:Wt n:=fun i=>(F i:ℝ)/(d:ℝ)*w i
 have pd:0<(d:ℝ):=by exact_mod_cast dp
 have pq:0<(q:ℝ):=by exact_mod_cast qp
 have fb(i):0≤ f i∧f i≤ w i:=by
  have t:0≤(F i:ℝ)∧(F i:ℝ)≤ d:=⟨by exact_mod_cast (box i).1,by exact_mod_cast (box i).2⟩
  exact ⟨mul_nonneg (div_nonneg t.1 pd.le) (nn i),mul_le_of_le_one_left (nn i) ((div_le_one₀ pd).mpr t.2)⟩
 have h:=WeightedGapEnvelope40.envelope A an sy w f nn tp fb degree bad (q:ℝ) pq
 have pos:0<2*(d:ℝ)^2:=by positivity
 have e:=mul_lt_mul_of_pos_left h pos
 unfold row;rw[valAdd,valAdd,valScale,valScale,valSym,valSym,scaleEval A F w (d:ℝ) pd,gapEval d q F w dp,lvalOne];push_cast
 change 0<200*(q:ℝ)*((d:ℝ)^2*qval A f)+2*((d:ℝ)*((2*(q:ℝ)+5)*totalW w-4*(q:ℝ)*totalW f))*((d:ℝ)*((2*(q:ℝ)+5)*totalW w-4*(q:ℝ)*totalW f))+(-4*(q:ℝ)*(d:ℝ)*(d:ℝ))*(2*totalW w*totalW w)
 nlinarith only[e]
end WeightedGapRow40

namespace BalancedPairScalar32
/-- Feasible equalized split of a remaining mass over two arbitrary
capacities; the cross-load imbalance is bounded by an exact square. -/
theorem split(r a b p q l:ℝ)(rn:0≤ r)(an:0≤ a)(bn:0≤ b)(cap:r≤ a+b)(lp:0< l):
 ∃x y:ℝ,0≤ x∧x≤ a∧0≤ y∧y≤ b∧x+y=r∧
 p*x+q*y≤ r*(p+q)/2+(l*(p-q)+(a-b)/l)^2/8∧x*y≤ r^2/4:=by
 let t:ℝ:=(r+a-b)/2
 let x:ℝ:=min r (max 0 t)
 let y:ℝ:=r-x
 have xn:0≤ x:=le_min rn (le_max_left _ _)
 have xr:x≤ r:=min_le_left _ _
 have xa:x≤ a:=le_trans (min_le_right _ _) (max_le an (by dsimp[t];linarith only[cap]))
 have yb:y≤ b:=by
  have d:r-b≤ x:=le_min (by linarith only[bn]) (le_trans (by dsimp[t];linarith only[cap]) (le_max_right _ _))
  unfold y;linarith only[d]
 have yn:0≤ y:=sub_nonneg.mpr xr
 have ms:x+y=r:=by unfold y;ring
 let u:ℝ:=x-r/2
 let α:ℝ:=p-q
 let β:ℝ:=a-b
 have eq:p*x+q*y=r*(p+q)/2+α*u:=by unfold α u y;ring
 have e:(l*α+β/l)^2=(l*α-β/l)^2+4*α*β:=by field_simp [lp.ne'];ring
 have sq:=sq_nonneg (l*α-β/l)
 have cross:α*u≤(l*α+β/l)^2/8:=by
  by_cases hb:0≤β
  · have u0:0≤ u:=by
     have t0:r/2≤ t:=by unfold t β at *;linarith only[hb]
     have zx:r/2≤ x:=le_min (by linarith only[rn]) (le_trans t0 (le_max_right _ _))
     unfold u;linarith only[zx]
    have u1:u≤β/2:=by
     have tn:0≤ t:=by unfold t β at *;linarith only[rn,hb]
     have xt:x≤ t:=by unfold x;rw[max_eq_right tn];exact min_le_right _ _
     unfold u β t at *;linarith only[xt]
    by_cases ha:0≤α
    · have h:=mul_le_mul_of_nonneg_left u1 ha
      rw[e];nlinarith only[h,sq]
    · have h:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) u0
      exact le_trans h (div_nonneg (sq_nonneg _) (by norm_num))
  · have hb':β≤0:=le_of_not_ge hb
    have u0:u≤0:=by
     have tt:t≤ r/2:=by unfold t β at *;linarith only[hb']
     have xx:x≤ r/2:=le_trans (min_le_right _ _) (max_le (by linarith only[rn]) tt)
     unfold u;linarith only[xx]
    have u1:β/2≤ u:=by
     have tr:t≤ r:=by unfold t β at *;linarith only[rn,hb']
     have tx:t≤ x:=le_min tr (le_max_right _ _)
     unfold u β t at *;linarith only[tx]
    by_cases ha:α≤0
    · have h:=mul_le_mul_of_nonpos_left u1 ha
      rw[e];nlinarith only[h,sq]
    · have h:=mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge ha) u0
      exact le_trans h (div_nonneg (sq_nonneg _) (by norm_num))
 refine ⟨x,y,xn,xa,yn,yb,ms,?_,?_⟩
 · rw[eq];change _≤ r*(p+q)/2+(l*α+β/l)^2/8;linarith only[cross]
 · rw[←ms];nlinarith only[sq_nonneg (x-y)]
end BalancedPairScalar32

namespace HostBalancedPair32
open Finset H14Moment HostPhysical29 ErdosPhysicalShrink25
variable {n:ℕ}
private def unitVec(i:Fin n):Vec n:=fun j=>if j=i then 1 else 0
private def remVec(s:Nat):Vec n:=fun j=>1-2*vmask s j
private def loadSum(A:Mat n)(s:Nat)(i j:Fin n):Vec n:=fun k=>nbrMask A i (sites s) k+nbrMask A j (sites s) k
private def imbalance(A:Mat n)(s:Nat)(i j:Fin n):Vec n:=fun k=>nbrMask A i (sites s) k-nbrMask A j (sites s) k+unitVec i k-unitVec j k
lemma unitEval(i:Fin n)(w:Wt n):lval (unitVec i) w=w i:=by simp [lval,unitVec,ite_mul]
lemma remEval(s:Nat)(w:Wt n):lval (remVec s) w=totalW w-2*mass s w:=by
 simp only[lval,remVec,mass,totalW,Int.cast_sub,Int.cast_one,Int.cast_mul,Int.cast_ofNat,sub_mul,one_mul,sum_sub_distrib,mul_assoc,←mul_sum]
lemma loadEval(A:Mat n)(s:Nat)(i j:Fin n)(w:Wt n):
 lval (loadSum A s i j) w=dotA A i (H14Moment.restrict (sites s) w)+dotA A j (H14Moment.restrict (sites s) w):=by
 unfold loadSum;rw[lAdd,nbrL,nbrL]
lemma imbalanceEval(A:Mat n)(s:Nat)(i j:Fin n)(w:Wt n):
 lval (imbalance A s i j) w=dotA A i (H14Moment.restrict (sites s) w)-dotA A j (H14Moment.restrict (sites s) w)+w i-w j:=by
 have e:lval (imbalance A s i j) w=lval (nbrMask A i (sites s)) w-lval (nbrMask A j (sites s)) w+lval (unitVec i) w-lval (unitVec j) w:=by
  simp [lval,imbalance,Int.cast_sub,Int.cast_add,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib]
 rw[e,nbrL,nbrL,unitEval,unitEval]
/-- Twice the natural polynomial row. The sole extra term for an adjacent
pair is the exact universal upper bound on the new internal ordered edge. -/
private def balancedRow(A:Mat n)(s:Nat)(i j:Fin n):Mat n:=fun u v=>
 400*masked A (sites s) u v+100*sym (remVec s) (loadSum A s i j) u v+50*sym (imbalance A s i j) (imbalance A s i j) u v+
 (25*A i j)*sym (remVec s) (remVec s) u v+(-16)*normMat n u v
lemma dotAddSpike(A:Mat n)(i j:Fin n)(t:ℝ)(z:Wt n):dotA A i (fun k=>z k+spike j t k)=dotA A i z+(A i j:ℝ)*t:=by
 simp [dotA,spike,mul_add,sum_add_distrib,mul_ite]
set_option maxHeartbeats 1000000 in
/-- Real soundness of the exact unconditional balanced two-site row. -/
theorem sound(A:Mat n)(sy:∀i j,A i j=A j i)(loop:∀i,A i i=0)(nonneg:∀i j,0≤ A i j)
 (w:Wt n)(nn:∀i,0≤ w i)(bad:¬ErdosPhysicalShrink25.Sol A w)(s:Nat)(i j:Fin n)(ne:i≠j)(hi:i∉sites s)(hj:j∉sites s)
 (lo:2*mass s w≤ totalW w)(up:totalW w≤2*(mass s w+w i+w j)):
 0< qval (balancedRow A s i j) w:=by
 let z:Wt n:=H14Moment.restrict (sites s) w
 let T:=totalW w
 let r:=T/2-mass s w
 let p:=dotA A i z
 let q:=dotA A j z
 obtain ⟨a,b,an,ac,bn,bc,ms,cross,prod⟩:=BalancedPairScalar32.split r (w i) (w j) p q 1 (by unfold r T;linarith only[lo]) (nn i) (nn j) (by unfold r T;linarith only[up]) (by norm_num)
 norm_num at cross
 let x:Wt n:=fun k=>(z k+spike i a k)+spike j b k
 have box(k:Fin n):0≤ x k∧x k≤ w k:=by
  by_cases e:k=i
  · subst k;simp[x,z,H14Moment.restrict,spike,hi,ne,an,ac]
  · by_cases f:k=j
    · subst k;simp[x,z,H14Moment.restrict,spike,hj,ne.symm,bn,bc]
    · by_cases g:k∈sites s <;> simp[x,z,H14Moment.restrict,spike,e,f,g,nn]
 have sz:totalW x=T/2:=by
  unfold totalW x;rw[sum_add_distrib,sum_add_distrib]
  have si:(∑k:Fin n,spike i a k)=a:=by simp[spike]
  have sj:(∑k:Fin n,spike j b k)=b:=by simp[spike]
  rw[si,sj];change (∑k:Fin n,H14Moment.restrict (sites s) w k)+a+b=T/2
  rw[←indicatorL];change mass s w+a+b=T/2
  unfold r at ms;linarith only[ms]
 have exactCost:qval A x=qval A z+2*a*p+2*b*q+2*(A i j:ℝ)*a*b:=by
  unfold x;rw[quadraticFill A sy j (loop j),quadraticFill A sy i (loop i),dotAddSpike,sy j i];unfold p q;ring
 have no:T^2<25*qval A x:=lt_of_not_ge (fun e=>bad ⟨x,box,sz,e⟩)
 have ae:0≤(A i j:ℝ):=by exact_mod_cast nonneg i j
 have prod2:=mul_le_mul_of_nonneg_left prod ae
 unfold balancedRow;rw[valAdd,valAdd,valAdd,valAdd,valScale,valScale,valScale,valScale,valScale,valSym,valSym,valSym,maskQ,remEval,loadEval,imbalanceEval,valNorm]
 push_cast
 change 0<400*qval A z+100*(2*(T-2*mass s w)*(p+q))+50*(2*(p-q+w i-w j)*(p-q+w i-w j))+(25*(A i j:ℝ))*(2*(T-2*mass s w)*(T-2*mass s w))+(-16)*T^2
 unfold r at cross prod2
 nlinarith only[exactCost,no,cross,prod2]
end HostBalancedPair32

namespace HostBalancedPairScaled32
open Finset H14Moment HostPhysical29 HostBalancedPair32 ErdosPhysicalShrink25
variable {n:ℕ}
set_option maxHeartbeats 1000000 in
theorem realBound(A:Mat n)(sy:∀i j,A i j=A j i)(loop:∀i,A i i=0)(nonneg:∀i j,0≤ A i j)
 (w:Wt n)(nn:∀i,0≤ w i)(s:Nat)(i j:Fin n)(ne:i≠j)(hi:i∉sites s)(hj:j∉sites s)
 (lo:2*mass s w≤ totalW w)(up:totalW w≤2*(mass s w+w i+w j))(l:ℝ)(lp:0< l):
 let z:=H14Moment.restrict (sites s) w
 let r:=totalW w/2-mass s w
 let p:=dotA A i z
 let q:=dotA A j z
 ∃x:Wt n,(∀k,0≤ x k∧x k≤ w k)∧totalW x=totalW w/2∧
 qval A x≤ qval A z+r*(p+q)+(l*(p-q)+(w i-w j)/l)^2/4+(A i j:ℝ)*r^2/2:=by
 let z:Wt n:=H14Moment.restrict (sites s) w
 let T:=totalW w
 let r:=T/2-mass s w
 let p:=dotA A i z
 let q:=dotA A j z
 obtain ⟨a,b,an,ac,bn,bc,ms,cross,prod⟩:=BalancedPairScalar32.split r (w i) (w j) p q l (by unfold r T;linarith only[lo]) (nn i) (nn j) (by unfold r T;linarith only[up]) lp
 let x:Wt n:=fun k=>(z k+spike i a k)+spike j b k
 have box(k:Fin n):0≤ x k∧x k≤ w k:=by
  by_cases e:k=i
  · subst k;simp[x,z,H14Moment.restrict,spike,hi,ne,an,ac]
  · by_cases f:k=j
    · subst k;simp[x,z,H14Moment.restrict,spike,hj,ne.symm,bn,bc]
    · by_cases g:k∈sites s <;> simp[x,z,H14Moment.restrict,spike,e,f,g,nn]
 have sz:totalW x=T/2:=by
  unfold totalW x;rw[sum_add_distrib,sum_add_distrib]
  have si:(∑k:Fin n,spike i a k)=a:=by simp[spike]
  have sj:(∑k:Fin n,spike j b k)=b:=by simp[spike]
  rw[si,sj];change (∑k:Fin n,H14Moment.restrict (sites s) w k)+a+b=T/2
  rw[←indicatorL];change mass s w+a+b=T/2
  unfold r at ms;linarith only[ms]
 have exactCost:qval A x=qval A z+2*a*p+2*b*q+2*(A i j:ℝ)*a*b:=by
  unfold x;rw[quadraticFill A sy j (loop j),quadraticFill A sy i (loop i),dotAddSpike,sy j i];unfold p q;ring
 refine ⟨x,box,sz,?_⟩
 change qval A x≤ qval A z+r*(p+q)+(l*(p-q)+(w i-w j)/l)^2/4+(A i j:ℝ)*r^2/2
 have ae:0≤(A i j:ℝ):=by exact_mod_cast nonneg i j
 have prod2:=mul_le_mul_of_nonneg_left prod ae
 nlinarith only[exactCost,cross,prod2]
private def scaledZ(A:Mat n)(s:Nat)(i j:Fin n)(a b:Nat):Vec n:=fun k=>
 (a:ℤ)^2*(nbrMask A i (sites s) k-nbrMask A j (sites s) k)+(b:ℤ)^2*(unitVec i k-unitVec j k)
lemma zEval(A:Mat n)(s:Nat)(i j:Fin n)(a b:Nat)(w:Wt n):
 lval (scaledZ A s i j a b) w=(a:ℝ)^2*(dotA A i (H14Moment.restrict (sites s) w)-dotA A j (H14Moment.restrict (sites s) w))+(b:ℝ)^2*(w i-w j):=by
 have e:lval (scaledZ A s i j a b) w=(a:ℝ)^2*(lval (nbrMask A i (sites s)) w-lval (nbrMask A j (sites s)) w)+(b:ℝ)^2*(lval (unitVec i) w-lval (unitVec j) w):=by
  simp [lval,scaledZ,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,mul_assoc,←mul_sum]
 rw[e,nbrL,nbrL,unitEval,unitEval]
private def scaledRow(A:Mat n)(s:Nat)(i j:Fin n)(a b:Nat):Mat n:=fun u v=>
 ((a:ℤ)^2*(b:ℤ)^2)*(400*masked A (sites s) u v+100*sym (remVec s) (loadSum A s i j) u v+(25*A i j)*sym (remVec s) (remVec s) u v+(-16)*normMat n u v)+
 50*sym (scaledZ A s i j a b) (scaledZ A s i j a b) u v
set_option maxHeartbeats 1000000 in
theorem sound(A:Mat n)(sy:∀i j,A i j=A j i)(loop:∀i,A i i=0)(nonneg:∀i j,0≤ A i j)
 (w:Wt n)(nn:∀i,0≤ w i)(bad:¬ErdosPhysicalShrink25.Sol A w)(s:Nat)(i j:Fin n)(ne:i≠j)(hi:i∉sites s)(hj:j∉sites s)
 (lo:2*mass s w≤ totalW w)(up:totalW w≤2*(mass s w+w i+w j))(a b:Nat)(ap:0< a)(bp:0< b):0< qval (scaledRow A s i j a b) w:=by
 let z:=H14Moment.restrict (sites s) w
 let T:=totalW w
 let r:=T/2-mass s w
 let p:=dotA A i z
 let q:=dotA A j z
 let l:ℝ:=(a:ℝ)/b
 have ar:0<(a:ℝ):=by exact_mod_cast ap
 have br:0<(b:ℝ):=by exact_mod_cast bp
 have lp:0< l:=div_pos ar br
 obtain ⟨x,bd,sz,pay⟩:=realBound A sy loop nonneg w nn s i j ne hi hj lo up l lp
 change qval A x≤ qval A z+r*(p+q)+(l*(p-q)+(w i-w j)/l)^2/4+(A i j:ℝ)*r^2/2 at pay
 have no:T^2<25*qval A x:=lt_of_not_ge (fun e=>bad ⟨x,bd,sz,e⟩)
 have h:T^2<25*(qval A z+r*(p+q)+(l*(p-q)+(w i-w j)/l)^2/4+(A i j:ℝ)*r^2/2):=lt_of_lt_of_le no (mul_le_mul_of_nonneg_left pay (by norm_num))
 have kpos:0<(a:ℝ)^2*(b:ℝ)^2:=by positivity
 have hh:=mul_lt_mul_of_pos_left h kpos
 have e:(a:ℝ)^2*(b:ℝ)^2*(l*(p-q)+(w i-w j)/l)^2=((a:ℝ)^2*(p-q)+(b:ℝ)^2*(w i-w j))^2:=by
  unfold l;field_simp [ar.ne',br.ne']
 unfold scaledRow;rw[valAdd,valScale,valAdd,valAdd,valAdd,valScale,valScale,valScale,valScale,valScale,valSym,valSym,valSym,maskQ,remEval,loadEval,zEval,valNorm]
 push_cast
 change 0<(a:ℝ)^2*(b:ℝ)^2*(400*qval A z+100*(2*(T-2*mass s w)*(p+q))+(25*(A i j:ℝ))*(2*(T-2*mass s w)*(T-2*mass s w))+(-16)*T^2)+50*(2*((a:ℝ)^2*(p-q)+(b:ℝ)^2*(w i-w j))*((a:ℝ)^2*(p-q)+(b:ℝ)^2*(w i-w j)))
 unfold r at hh
 nlinarith only[hh,e]
end HostBalancedPairScaled32

namespace HostBalancedPairAdjacent32
open Finset H14Moment HostPhysical29 HostBalancedPair32 ErdosPhysicalShrink25
variable {n:ℕ}
private def loadDiff(A:Mat n)(s:Nat)(i j:Fin n):Vec n:=fun k=>nbrMask A i (sites s) k-nbrMask A j (sites s) k
lemma diffEval(A:Mat n)(s:Nat)(i j:Fin n)(w:Wt n):lval (loadDiff A s i j) w=dotA A i (H14Moment.restrict (sites s) w)-dotA A j (H14Moment.restrict (sites s) w):=by
 have e:lval (loadDiff A s i j) w=lval (nbrMask A i (sites s)) w-lval (nbrMask A j (sites s)) w:=by simp [lval,loadDiff,Int.cast_sub,sub_mul,sum_sub_distrib]
 rw[e,nbrL,nbrL]
private def adjRow(A:Mat n)(s:Nat)(i j:Fin n):Mat n:=fun u v=>
 400*masked A (sites s) u v+100*sym (remVec s) (loadSum A s i j) u v+25*sym (remVec s) (remVec s) u v+100*sym (loadDiff A s i j) (loadDiff A s i j) u v+(-16)*normMat n u v
set_option maxHeartbeats 1000000 in
theorem sound(A:Mat n)(sy:∀i j,A i j=A j i)(loop:∀i,A i i=0)
 (w:Wt n)(nn:∀i,0≤ w i)(bad:¬ErdosPhysicalShrink25.Sol A w)(s:Nat)(i j:Fin n)(edge:A i j=1)(ne:i≠j)(hi:i∉sites s)(hj:j∉sites s)
 (lo:2*mass s w≤ totalW w)(up:totalW w≤2*(mass s w+w i+w j)):
 0< qval (adjRow A s i j) w:=by
 let z:Wt n:=H14Moment.restrict (sites s) w
 let T:=totalW w
 let r:=T/2-mass s w
 let p:=dotA A i z
 let q:=dotA A j z
 obtain ⟨a,b,an,ac,bn,bc,ms,cross,prod⟩:=BalancedPairScalar32.split r (w i) (w j) p q 1 (by unfold r T;linarith only[lo]) (nn i) (nn j) (by unfold r T;linarith only[up]) (by norm_num)
 norm_num at cross
 let x:Wt n:=fun k=>(z k+spike i a k)+spike j b k
 have box(k:Fin n):0≤ x k∧x k≤ w k:=by
  by_cases e:k=i
  · subst k;simp[x,z,H14Moment.restrict,spike,hi,ne,an,ac]
  · by_cases f:k=j
    · subst k;simp[x,z,H14Moment.restrict,spike,hj,ne.symm,bn,bc]
    · by_cases g:k∈sites s <;> simp[x,z,H14Moment.restrict,spike,e,f,g,nn]
 have sz:totalW x=T/2:=by
  unfold totalW x;rw[sum_add_distrib,sum_add_distrib]
  have si:(∑k:Fin n,spike i a k)=a:=by simp[spike]
  have sj:(∑k:Fin n,spike j b k)=b:=by simp[spike]
  rw[si,sj];change (∑k:Fin n,H14Moment.restrict (sites s) w k)+a+b=T/2
  rw[←indicatorL];change mass s w+a+b=T/2
  unfold r at ms;linarith only[ms]
 have exactCost:qval A x=qval A z+2*a*p+2*b*q+2*(A i j:ℝ)*a*b:=by
  unfold x;rw[quadraticFill A sy j (loop j),quadraticFill A sy i (loop i),dotAddSpike,sy j i];unfold p q;ring
 have no:T^2<25*qval A x:=lt_of_not_ge (fun e=>bad ⟨x,box,sz,e⟩)
 rw[edge]at exactCost;norm_num at exactCost
 have quad:2*a*p+2*b*q+2*a*b≤ r*(p+q)+r^2/2+(p-q)^2/2:=by
  rw[←ms];nlinarith only[sq_nonneg (a-b-(p-q))]
 unfold adjRow;rw[valAdd,valAdd,valAdd,valAdd,valScale,valScale,valScale,valScale,valScale,valSym,valSym,valSym,maskQ,remEval,loadEval,diffEval,valNorm]
 push_cast
 change 0<400*qval A z+100*(2*(T-2*mass s w)*(p+q))+25*(2*(T-2*mass s w)*(T-2*mass s w))+100*(2*(p-q)*(p-q))+(-16)*T^2
 unfold r at quad
 nlinarith only[exactCost,no,quad]
end HostBalancedPairAdjacent32

namespace Ramsey13SimpleFrame29
open Finset
private abbrev Site:=Fin 13
private abbrev P:=Fin 52
private abbrev Mask:=Fin 39
private def adj(i j:Site):Bool:=((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0).testBit j.val
private def mask(k:Mask):ℕ:=(#[85,170,340,581,585,649,680,1097,1105,1161,1162,1169,1170,1298,1360,2069,2193,2194,2210,2322,2324,2338,2340,2565,2596,2689,2720,4138,4386,4388,4420,4644,4648,4676,4680,5130,5192,5378,5440]:Array ℕ)[k.val]?.getD 0
private def seed(b:Bool):ℕ:=if b then 581 else 85
private def mass(m:ℕ)(w:Site→ℝ):ℝ:=∑i∈univ.filter (fun i:Site=>m.testBit i.val=true),w i
end Ramsey13SimpleFrame29

namespace WeightedMantelAnti29
open Finset
variable {V:Type} [Fintype V] [DecidableEq V]
private def qval(A:V→ V→ Bool)(w:V→ℝ):ℝ:=∑i,∑j,if A i j then w i*w j else 0
private def total(w:V→ℝ):ℝ:=∑i,w i
theorem mantle(A:V→ V→ Bool)
 (tri:∀i j k,A i j=true→ A i k=true→ A j k=false)(w:V→ℝ)(nn:∀i,0≤ w i):
 2*qval A w≤(total w)^2:=by
 classical
 by_cases hn:(univ:Finset V).Nonempty
 · let d(i:V):ℝ:=∑j,if A i j then w j else 0
   obtain ⟨k,_,maxi⟩:=univ.exists_max_image d hn
   let S:=univ.filter (fun j=>A k j=true)
   let D:=d k
   have dm:(∑j∈S,w j)=D:=by
    unfold S D d
    rw[sum_filter]
   have co:(∑j∈Sᶜ,w j)=total w-D:=by
    have e:=sum_add_sum_compl S w;rw[dm]at e
    change D+_=total w at e;linarith
   have ind:∀i∈S,∀j∈S,A i j=false:=fun i hi j hj=>tri k i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
   have ds:∀i∈S,d i≤ total w-D:=by
    intro i hi;unfold d
    rw[←sum_add_sum_compl S (fun j=>if A i j then w j else 0),←co]
    have z:(∑j∈S,if A i j then w j else 0)=0:=by
     apply sum_eq_zero;intro j hj;simp[ind i hi j hj]
    rw[z,zero_add];apply sum_le_sum;intro j _
    split <;> simp[nn j]
   have q:qval A w=∑i,w i*d i:=by
    unfold qval d;apply sum_congr rfl;intro i _;rw[mul_sum]
    apply sum_congr rfl;intro j _;split <;> simp
   have f1:(∑i∈S,w i*d i)≤ D*(total w-D):=by
    calc _≤∑i∈S,w i*(total w-D):=sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (ds i hi) (nn i)
         _=_:=by rw[←sum_mul,dm]
   have f2:(∑i∈Sᶜ,w i*d i)≤(total w-D)*D:=by
    calc _≤∑i∈Sᶜ,w i*D:=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (maxi i (mem_univ i)) (nn i)
         _=_:=by rw[←sum_mul,co]
   rw[q,←sum_add_sum_compl S (fun i=>w i*d i)]
   nlinarith only[f1,f2,sq_nonneg (total w-2*D)]
 · have e:(univ:Finset V)=∅:=not_nonempty_iff_eq_empty.mp hn
   simp only[qval,total,e,sum_empty,mul_zero];positivity

private def Sol(A:V→ V→ Bool)(w:V→ℝ):Prop:=∃x:V→ℝ,(∀i,0≤ x i∧x i≤ w i)∧total x=total w/2∧25*qval A x≤(total w)^2

theorem largeAnti(A:V→ V→ Bool)(sy:∀i j,A i j=A j i)
 (tri:∀i j k,A i j=true→ A i k=true→ A j k=false)
 (w:V→ℝ)(nn:∀i,0≤ w i)(tp:0< total w)(bad:¬Sol A w)
 (S N:Finset V)(dis:Disjoint S N)(ind:∀i∈S,∀j∈S,A i j=false)
 (hood:∀i∈S,∀j,A i j=true→ j∈N)
 (large:5*total w≤23*(∑i∈S,w i)):
 total w<2*(∑i∈N,w i):=by
 classical
 let R:Finset V:=(S∪N)ᶜ
 let a:ℝ:=∑i∈S,w i
 let b:ℝ:=∑i∈N,w i
 let c:ℝ:=∑i∈R,w i
 have an:0≤ a:=sum_nonneg (fun i _=>nn i)
 have ac: a+b+c=total w:=by
  dsimp only[a,b,c,R,total];rw[←sum_union dis,sum_add_sum_compl]
 have ca:a< total w/2:=by
  by_contra! h
  have ap:0< a:=by linarith
  let r:=total w/(2*a)
  have f:0≤ r∧r≤1:=⟨div_nonneg tp.le (by positivity),(div_le_one₀ (by positivity)).mpr (by linarith)⟩
  let x:V→ℝ:=fun i=>if i∈S then r*w i else 0
  apply bad;refine ⟨x,?_ ,?_ ,?_⟩
  · intro i;by_cases e:i∈S <;> simp[x,e,nn i,mul_nonneg f.1 (nn i),mul_le_of_le_one_left (nn i) f.2]
  · unfold total x;simp only[←mul_ite_zero];rw[←mul_sum,←sum_filter]
    have eq:univ.filter (fun i:V=>i∈S)=S:=by ext i;simp
    rw[eq];change r*a=total w/2;dsimp only[r];field_simp
  · have z:qval A x=0:=by
     unfold qval;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
     by_cases si:i∈S <;> by_cases sj:j∈S <;> simp[x,si,sj,ind]
    rw[z];nlinarith only[sq_nonneg (total w)]
 by_contra! hc
 let t:=total w/2-a
 have tn:0< t:=by dsimp only[t];linarith
 have tc:t≤ c:=by dsimp only[t];change 2*b≤ total w at hc;linarith
 have cp:0< c:=tn.trans_le tc
 let r:=t/c
 have f:0≤ r∧r≤1:=⟨div_nonneg tn.le cp.le,(div_le_one₀ cp).mpr tc⟩
 let y:V→ℝ:=fun i=>if i∈R then r*w i else 0
 let x:V→ℝ:=fun i=>if i∈S then w i else y i
 have yn:∀i,0≤ y i:=fun i=>by unfold y;split <;> positivity [nn i,f.1]
 have ym:total y=t:=by
  unfold total y;simp only[←mul_ite_zero];rw[←mul_sum,←sum_filter]
  have eq:univ.filter (fun i:V=>i∈R)=R:=by ext i;simp
  rw[eq];change r*c=t;dsimp only[r];field_simp
 have y0(i)(hi:i∈S):y i=0:=by
  have n:i∉R:=by simp[R,hi]
  simp[y,n]
 have q:qval A x=qval A y:=by
  unfold qval
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  by_cases e:A i j=true
  · simp only[e,if_true]
    by_cases si:i∈S
    · have nj:j∈N:=hood i si j e
      have sj:j∉S:=fun h=>Bool.false_ne_true (ind i si j h|>.symm.trans e)
      have nr:j∉R:=by simp[R,nj]
      simp[x,y,si,sj,nr,y0 i si]
    · by_cases sj:j∈S
      · have ni:i∈N:=hood j sj i ((sy j i).trans e)
        have nr:i∉R:=by simp[R,ni]
        simp[x,y,si,sj,nr,y0 j sj]
      · simp[x,si,sj]
  · have ne:A i j=false:=Bool.eq_false_of_not_eq_true e;simp[ne]
 have m:=mantle A tri y yn
 rw[ym]at m
 have tu:t≤13*total w/46:=by change 5*total w≤23*a at large;dsimp only[t];linarith only[large]
 have lim:25*t^2≤2*(total w)^2:=by
  have u:=mul_nonneg (sub_nonneg.mpr tu) (show 0≤13*total w/46+t by positivity)
  nlinarith only[u,sq_nonneg (total w)]
 apply bad;refine ⟨x,?_ ,?_ ,?_⟩
 · intro i
   by_cases e:i∈S
   · simp[x,e,nn i]
   · by_cases g:i∈R <;> simp[x,y,e,g,nn i,mul_nonneg f.1 (nn i),mul_le_of_le_one_left (nn i) f.2]
 · have eq(i:V):x i=(if i∈S then w i else 0)+y i:=by
    by_cases e:i∈S
    · simp[x,e,y0 i e]
    · simp[x,e]
   unfold total;simp_rw[eq];rw[sum_add_distrib,←sum_filter]
   have em:univ.filter (fun i:V=>i∈S)=S:=by ext i;simp
   rw[em];change a+total y=total w/2;rw[ym];dsimp only[t];ring
 · rw[q];linarith only[m,lim]
end WeightedMantelAnti29

namespace HostMaskRows40
open Finset H14Moment HostPhysical29 ErdosPhysicalShrink25
variable {n:ℕ}
private def mantelRow(A:Mat n)(s:Nat):Mat n:=fun i j=>sym (vmask s) (vmask s) i j+(-4)*masked A (sites s) i j
lemma mantelSound(A:Fin n→ Fin n→ Bool)(tri:∀i j k,A i j=true→ A i k=true→ A j k=false)(w:Wt n)(nn:∀i,0≤ w i)(s:Nat):
 0≤ qval (mantelRow (WideReservoirRow39.matrix A) s) w:=by
 let f:=H14Moment.restrict (sites s) w
 have fn(i):0≤ f i:=by by_cases h:i∈sites s <;> simp[f,H14Moment.restrict,h,nn]
 have h:=WeightedMantelAnti29.mantle A tri f fn
 change 2*WideReservoirPhysical39.cost A f≤(totalW f)^2 at h
 rw[←WideReservoirRow39.costEq]at h
 have fm:totalW f=mass s w:=(indicatorL (sites s) w).symm
 rw[fm]at h
 unfold mantelRow;rw[valAdd,valSym,valScale,maskQ]
 change 0≤2*mass s w*mass s w+(-4:ℤ)*qval (WideReservoirRow39.matrix A) f
 norm_num;nlinarith only[h]
private def trimVec(s:Nat)(j:Fin n):Vec n:=fun i=>4-min 4 (4*vmask s i+2*HostBalancedPair32.unitVec j i)
lemma trimBox(s:Nat)(j:Fin n)(i:Fin n):0≤ trimVec s j i∧trimVec s j i≤4:=by
 unfold trimVec vmask indicator HostBalancedPair32.unitVec
 by_cases e:i=j
 · subst i;by_cases h:j∈sites s <;> norm_num[h]
 · by_cases h:i∈sites s <;> norm_num[h,e]
private def scaleThinRow(A:Mat n)(F:Vec n):Mat n:=fun i j=>25*WeightedGapRow40.scaleMat A F i j+(-2)*sym F F i j
/-- Exact thinning of any fractional seed with total at least a half. -/
theorem scaleThin(A:Mat n)(w:Wt n)(nn:∀i,0≤ w i)(bad:¬Sol A w)(d:ℤ)(dp:0< d)(F:Vec n)(box:∀i,0≤ F i∧F i≤ d)
 (big:(d:ℝ)*totalW w≤2*lval F w):0< qval (scaleThinRow A F) w:=by
 let f:Wt n:=fun i=>(F i:ℝ)/(d:ℝ)*w i
 have pd:0<(d:ℝ):=by exact_mod_cast dp
 have bd(i):0≤ f i∧f i≤ w i:=by
  have t:0≤(F i:ℝ)∧(F i:ℝ)≤ d:=⟨by exact_mod_cast (box i).1,by exact_mod_cast (box i).2⟩
  exact ⟨mul_nonneg (div_nonneg t.1 pd.le) (nn i),mul_le_of_le_one_left (nn i) ((div_le_one₀ pd).mpr t.2)⟩
 rw[WeightedGapRow40.massEval F w (d:ℝ) pd]at big
 have b:totalW w≤2*totalW f:=by
  change (d:ℝ)*totalW w≤2*((d:ℝ)*totalW f) at big
  have e:(d:ℝ)*totalW w≤(d:ℝ)*(2*totalW f):=by nlinarith only[big]
  exact le_of_mul_le_mul_left e pd
 have h:4*(totalW f)^2<25*qval A f:=lt_of_not_ge (fun e=>bad (scaleDown A w f nn bd b e))
 have p:=mul_lt_mul_of_pos_left h (sq_pos_of_pos pd)
 unfold scaleThinRow;rw[valAdd,valScale,valScale,valSym,WeightedGapRow40.scaleEval A F w (d:ℝ) pd,WeightedGapRow40.massEval F w (d:ℝ) pd]
 change 0<25*((d:ℝ)^2*qval A f)+(-2:ℤ)*(2*((d:ℝ)*totalW f)*((d:ℝ)*totalW f));norm_num;nlinarith only[p]
/-- Remove an independent seed and half of one capacity. Under the usual
 bad-profile alpha and atom caps, the remainder still contains half mass. -/
theorem trimSound(A:Mat n)(w:Wt n)(nn:∀i,0≤ w i)(bad:¬Sol A w)(s:Nat)(j:Fin n)
 (alpha:5*mass s w≤2*totalW w)(atom:5*w j≤ totalW w):0< qval (scaleThinRow A (trimVec s j)) w:=by
 have pt(i:Fin n):4-4*vmask s i-2*HostBalancedPair32.unitVec j i≤ trimVec s j i:=by unfold trimVec;have h:=min_le_right (4:ℤ) (4*vmask s i+2*HostBalancedPair32.unitVec j i);omega
 have h:=lMono (fun i=>4-4*vmask s i-2*HostBalancedPair32.unitVec j i) (trimVec s j) w nn pt
 have e:lval (fun i=>4-4*vmask s i-2*HostBalancedPair32.unitVec j i) w=4*totalW w-4*mass s w-2*w j:=by
  rw[WideReservoirRow39.ldiff,WideReservoirRow39.ldiff,lScale,lScale,HostBalancedPair32.unitEval]
  have t:lval (fun _:Fin n=>4) w=4*totalW w:=by simp[lval,totalW,←mul_sum]
  rw[t];rfl
 rw[e]at h
 exact scaleThin A w nn bad 4 (by norm_num) (trimVec s j) (trimBox s j) (by norm_num;linarith only[h,alpha,atom])
end HostMaskRows40

namespace ConeLinear40
open Finset H14Moment HostPhysical29
variable {n:ℕ}
private abbrev Row(n:ℕ):=Vec n×Bool
private def zero(n:ℕ):Row n:=(fun _=>0,false)
private def get(B:List (Row n))(i:Nat):Row n:=B[i]?.getD (zero n)
private def Good(w:Wt n)(B:List (Row n)):Prop:=∀r∈B,0≤ lval r.1 w∧(r.2=true→0< lval r.1 w)
lemma getGood(w:Wt n)(B:List (Row n))(g:Good w B)(i:Nat):0≤ lval (get B i).1 w∧((get B i).2=true→0< lval (get B i).1 w):=by
 unfold get;cases h:B[i]? with
 | none=>simp[zero,lval]
 | some r=>exact g r (List.mem_of_getElem? h)
lemma appendGood(w:Wt n)(B C:List (Row n))(g:Good w B)(h:Good w C):Good w (B++C):=by
 intro r hr;rcases List.mem_append.mp hr with hr|hr;exact g r hr;exact h r hr
lemma singletonGood(w:Wt n)(v:Vec n)(sg:Bool)(h:0≤ lval v w)(hs:sg=true→0< lval v w):Good w [(v,sg)]:=by intro r hr;have e:=List.mem_singleton.mp hr;subst r;exact ⟨h,hs⟩
private def guard(s:Nat):Vec n:=fun i=>1-2*vmask s i
lemma guardVal(w:Wt n)(s:Nat):lval (guard s) w=totalW w-2*mass s w:=by
 have e:guard (n:=n) s=fun i=>HostPhysical29.one i+(-2)*vmask s i:=by funext i;unfold guard HostPhysical29.one;ring
 rw[e,lAdd,lScale,lvalOne];change totalW w+(-2:ℤ)*mass s w=totalW w-2*mass s w;norm_num;ring
lemma guardNeg(w:Wt n)(s:Nat):lval (fun i=>-guard s i) w=2*mass s w-totalW w:=by
 have e:lval (fun i:Fin n=>-guard s i) w=(-1:ℝ)*lval (guard s) w:=by simpa using lScale (-1) (guard s) w
 rw[e,guardVal];ring
lemma guardSplit(w:Wt n)(B:List (Row n))(g:Good w B)(s:Nat):
 Good w (B++[(guard s,false)])∨Good w (B++[((fun i=>-guard s i),false)]):=by
 rcases le_total (2*mass s w) (totalW w) with h|h
 · left;apply appendGood w B _ g;apply singletonGood
   · rw[guardVal];linarith only[h]
   · simp
 · right;apply appendGood w B _ g;apply singletonGood
   · rw[guardNeg];linarith only[h]
   · simp
lemma massOne(w:Wt n)(i:Fin n):lval (indicator {i}) w=w i:=by rw[indicatorL];simp[H14Moment.restrict]
private def interval(i:Fin n)(p q:Nat):Vec n:=fun j=>(p:ℤ)-(q:ℤ)*indicator {i} j
lemma intervalVal(w:Wt n)(i:Fin n)(p q:Nat):lval (interval i p q) w=(p:ℝ)*totalW w-q*w i:=by
 have e:interval i p q=fun j=>(p:ℤ)*HostPhysical29.one j+(-(q:ℤ))*indicator {i} j:=by funext j;unfold interval HostPhysical29.one;ring
 rw[e,lAdd,lScale,lScale,lvalOne,massOne];push_cast;ring
lemma intervalSplit(w:Wt n)(B:List (Row n))(g:Good w B)(i:Fin n)(p q:Nat):
 Good w (B++[(interval i p q,false)])∨Good w (B++[((fun j=>-interval i p q j),false)]):=by
 rcases le_total ((q:ℝ)*w i) ((p:ℝ)*totalW w) with h|h
 · left;apply appendGood w B _ g;apply singletonGood
   · rw[intervalVal];linarith only[h]
   · simp
 · right;apply appendGood w B _ g;apply singletonGood
   · have e:lval (fun j:Fin n=>-interval i p q j) w=(-1:ℝ)*lval (interval i p q) w:=by simpa using lScale (-1) (interval i p q) w
     rw[e,intervalVal];linarith only[h]
   · simp
private abbrev Term:=Nat×Nat
private def linSum(B:List (Row n))(ts:List Term):Vec n:=lsum ts (fun p i=>(p.2:ℤ)*(get B p.1).1 i)
private def LinOK(B:List (Row n))(v:Vec n)(D:Nat)(ts:List Term):Prop:=0< D∧∀i,linSum B ts i≤(D:ℤ)*v i
private instance (B:List (Row n))(v:Vec n)(D:Nat)(ts:List Term):Decidable (LinOK B v D ts):=by unfold LinOK;infer_instance
lemma listNonneg {X:Type}(ls:List X)(f:X→ℝ)(h:∀t∈ls,0≤ f t):0≤(ls.map f).sum:=by
 induction ls with
 | nil=>simp
 | cons a ls ih=>simp only[List.map_cons,List.sum_cons];exact add_nonneg (h a (by simp)) (ih (fun u hu=>h u (List.mem_cons_of_mem _ hu)))
lemma linSound(w:Wt n)(nn:∀i,0≤ w i)(B:List (Row n))(g:Good w B)(v:Vec n)(D:Nat)(ts:List Term)(ok:LinOK B v D ts):0≤ lval v w:=by
 have h:=lMono (linSum B ts) (fun i=>(D:ℤ)*v i) w nn ok.2
 rw[lScale]at h
 have expr:lval (linSum B ts) w=(ts.map fun t=>(t.2:ℝ)*lval (get B t.1).1 w).sum:=by
  unfold linSum;rw[lsumEval];congr 1;apply List.map_congr_left;intro t _;rw[lScale];norm_cast
 rw[expr]at h;push_cast at h
 have p:=listNonneg ts (fun t=>(t.2:ℝ)*lval (get B t.1).1 w) (fun t _=>mul_nonneg (by positivity) (getGood w B g t.1).1)
 have dp:0<(D:ℝ):=by exact_mod_cast ok.1
 by_contra! no;have z:=mul_neg_of_pos_of_neg dp no;linarith only[h,p,z]
end ConeLinear40

namespace ErdosGramLanes
open Finset
private def enc {n:ℕ}(b:ℤ)(f:Fin n→ℤ):ℤ:=∑i,f i*b^i.val
theorem encSucc {n:ℕ}(b:ℤ)(f:Fin (n+1)→ℤ):enc b f=f 0+enc b (fun i:Fin n=>f i.succ)*b:=by
 unfold enc
 rw[Fin.sum_univ_succ,sum_mul]
 simp only[Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
 congr 1;apply sum_congr rfl;intro i _;ring
theorem smallDigits {n:ℕ}(b:ℤ)(bp:0< b)(f:Fin n→ℤ)(h:∀i,0≤ f i ∧ f i< b):0≤ enc b f ∧ enc b f< b^n:=by
 induction n with
 | zero=>simp[enc]
 | succ n ih=>
   have t:=ih (fun i:Fin n=>f i.succ) (fun i=>h i.succ)
   rw[encSucc,pow_succ]
   have hh:=h 0
   constructor
   · exact add_nonneg hh.1 (mul_nonneg t.1 bp.le)
   · have k:enc b (fun i:Fin n=>f i.succ)+1≤ b^n:=by omega
     have m:=mul_le_mul_of_nonneg_right k bp.le
     nlinarith only[m,hh.2]
private def allDigits:(n:ℕ)→ℤ→(ℤ→ Bool)→ℤ→ Bool
|0,_,_,_=>true
|n+1,b,P,x=>P (x%b) && allDigits n b P (x/b)
theorem allSound {n:ℕ}(b:ℤ)(bp:0< b)(P:ℤ→ Bool)(f:Fin n→ℤ)(h:∀i,0≤ f i ∧ f i< b)
  (good:allDigits n b P (enc b f)=true):∀i,P (f i)=true:=by
 induction n with
 | zero=>exact fun i=>Fin.elim0 i
 | succ n ih=>
   rw[encSucc]at good
   have h0:=h 0
   simp only[allDigits,Bool.and_eq_true,Int.add_mul_emod_self_right,Int.emod_eq_of_lt h0.1 h0.2,
     Int.add_mul_ediv_right _ _ bp.ne',Int.ediv_eq_zero_of_lt h0.1 h0.2,zero_add]at good
   intro i;exact Fin.cases good.1 (fun j=>ih (fun k:Fin n=>f k.succ) (fun k=>h k.succ) good.2 j) i
private def encMat {n:ℕ}(b:ℤ)(A:Fin n→ Fin n→ℤ):ℤ:=enc (b^n) fun i=>enc b (A i)
private def checkMat(n:ℕ)(b C X:ℤ):Bool:=allDigits n (b^n) (fun row=>allDigits n b (fun z=>decide (z≤ C)) row) X
theorem soundMat {n:ℕ}(b C:ℤ)(bp:0< b)(A:Fin n→ Fin n→ℤ)
 (bound:∀i j,0≤ A i j+C ∧ A i j+C< b)(ok:checkMat n b C (encMat b (fun i j=>A i j+C))=true):∀i j,A i j≤0:=by
 have row:=allSound (b^n) (pow_pos bp _) (fun r=>allDigits n b (fun z=>decide (z≤ C)) r)
  (fun i=>enc b (fun j=>A i j+C)) (fun i=>smallDigits b bp _ (bound i)) ok
 intro i j
 have val:=allSound b bp (fun z=>decide (z≤ C)) (fun j=>A i j+C) (bound i) (row i) j
 have h:A i j+C≤ C:=of_decide_eq_true val
 omega
theorem encAdd {n:ℕ}(b:ℤ)(f g:Fin n→ℤ):enc b (fun i=>f i+g i)=enc b f+enc b g:=by simp[enc,add_mul,sum_add_distrib]
theorem encMul {n:ℕ}(b s:ℤ)(f:Fin n→ℤ):enc b (fun i=>s*f i)=s*enc b f:=by simp[enc,mul_sum,mul_assoc]
theorem matAdd {n:ℕ}(b:ℤ)(A D:Fin n→ Fin n→ℤ):encMat b (fun i j=>A i j+D i j)=encMat b A+encMat b D:=by
 unfold encMat;simp_rw[encAdd]
theorem matMul {n:ℕ}(b s:ℤ)(A:Fin n→ Fin n→ℤ):encMat b (fun i j=>s*A i j)=s*encMat b A:=by
 unfold encMat;simp_rw[encMul]
theorem matOut {n:ℕ}(b:ℤ)(f g:Fin n→ℤ):encMat b (fun i j=>f i*g j)=enc (b^n) f*enc b g:=by
 unfold encMat;simp_rw[encMul];unfold enc;rw[sum_mul];apply sum_congr rfl;intro i _;ring
theorem matSym {n:ℕ}(b:ℤ)(f g:Fin n→ℤ):
 encMat b (fun i j=>f i*g j+g i*f j)=enc (b^n) f*enc b g+enc (b^n) g*enc b f:=by rw[matAdd,matOut,matOut]
end ErdosGramLanes

namespace ConePacked40
open Finset H14Moment HostPhysical29 ConeLinear40 ErdosGramLanes
variable {n:ℕ}
private abbrev QTerm:=Nat×Nat×Nat×Nat
private abbrev Code:=Int×Int
private abbrev PMat(n:ℕ):=Mat n×Bool
private def pGet(P:List (PMat n))(i:Nat):PMat n:=P[i]?.getD (fun _ _=>0,false)
private def sGet(sq:List (Vec n))(i:Nat):Vec n:=sq[i]?.getD (fun _=>0)
private def source(B:List (Row n))(sq:List (Vec n))(P:List (PMat n))(k a b:Nat):Mat n:=
 if k=0 then H14Moment.sym ((ConeLinear40.get B a).1) ((ConeLinear40.get B b).1)
 else if k=1 then H14Moment.sym (sGet sq a) (sGet sq a)
 else if k=2 then (pGet P a).1 else fun _ _=>0
private def qsumTerms(B:List (Row n))(sq:List (Vec n))(P:List (PMat n))(ts:List QTerm):Mat n:=qsum ts (fun t i j=>(t.2.2.2:ℤ)*source B sq P t.1 t.2.1 t.2.2.1 i j)
private def radix:ℤ:=2^256
private def pad:ℤ:=2^255-1
private def maxRow:ℤ:=2^40
private def vecCode(r:Vec n):Code:=(enc (radix^n) r,enc radix r)
private def codeSym(a b:Code):ℤ:=a.1*b.2+b.1*a.2
private def codeGet(B:List Code)(a:Nat):Code:=B[a]?.getD (0,0)
lemma encZero : vecCode (n:=n) (fun _=>0)=(0,0):=by simp[vecCode,enc]
lemma getCode(B:List (Row n))(a:Nat):codeGet (B.map (fun r=>vecCode r.1)) a=vecCode (ConeLinear40.get B a).1:=by
 unfold codeGet ConeLinear40.get;rw[List.getElem?_map];cases B[a]? <;> simp[encZero,ConeLinear40.zero]
lemma sqCode(sq:List (Vec n))(a:Nat):codeGet (sq.map vecCode) a=vecCode (sGet sq a):=by unfold codeGet sGet;rw[List.getElem?_map];cases sq[a]? <;> simp[encZero]
lemma symCode(u v:Vec n):codeSym (vecCode u) (vecCode v)=encMat radix (H14Moment.sym u v):=by
 have e:H14Moment.sym u v=(fun i j=>u i*v j+v i*u j):=by funext i j;unfold H14Moment.sym;ring
 rw[e,matSym];rfl
private def packedSource(B sq:List Code)(P:List ℤ)(k a b:Nat):ℤ:=
 if k=0 then codeSym (codeGet B a) (codeGet B b)
 else if k=1 then codeSym (codeGet sq a) (codeGet sq a)
 else if k=2 then P[a]?.getD 0 else 0
lemma encSource(B:List (Row n))(sq:List (Vec n))(P:List (PMat n))(k a b:Nat):
 packedSource (B.map (fun r=>vecCode r.1)) (sq.map vecCode) (P.map (fun p=>encMat radix p.1)) k a b=encMat radix (source B sq P k a b):=by
 unfold packedSource source
 split
 · rw[getCode,getCode,symCode]
 · split
   · rw[sqCode,symCode]
   · split
     · unfold pGet;rw[List.getElem?_map];cases P[a]? <;> simp[encMat,enc]
     · simp[encMat,enc]
lemma encSum {T:Type}(ls:List T)(f:T→ Mat n):encMat radix (qsum ls f)=(ls.map (fun t=>encMat radix (f t))).sum:=by
 induction ls with
 | nil=>simp[qsum,encMat,enc]
 | cons t ls ih=>
   have e:qsum (t::ls) f=(fun i j=>f t i j+qsum ls f i j):=by funext i j;simp[qsum]
   rw[e,matAdd,ih];rfl
private def packedSum(B:List (Row n))(sq:List (Vec n))(P:List (PMat n))(ts:List QTerm):ℤ:=
 let b:=B.map (fun r=>vecCode r.1)
 let s:=sq.map vecCode
 let p:=P.map (fun r=>encMat radix r.1)
 (ts.map (fun t=>(t.2.2.2:ℤ)*packedSource b s p t.1 t.2.1 t.2.2.1)).sum
lemma packEq(B:List (Row n))(sq:List (Vec n))(P:List (PMat n))(ts:List QTerm):packedSum B sq P ts=encMat radix (qsumTerms B sq P ts):=by
 dsimp only[packedSum];unfold qsumTerms;rw[encSum];congr 1;apply List.map_congr_left;intro t _;rw[encSource,matMul]
private def rowBound(r:Vec n):Prop:=∀i,|r i|≤ maxRow
private instance (r:Vec n):Decidable (rowBound r):=by unfold rowBound;infer_instance
private def matBound(A:Mat n):Prop:=∀i j,|A i j|≤2*maxRow*maxRow
private instance (A:Mat n):Decidable (matBound A):=by unfold matBound;infer_instance
lemma getBound(B:List (Row n))(all:∀r∈B,rowBound r.1)(a:Nat):rowBound (ConeLinear40.get B a).1:=by
 unfold ConeLinear40.get;cases h:B[a]? with
 | none=>simp[rowBound,ConeLinear40.zero,maxRow]
 | some r=>apply all r;exact List.mem_of_getElem? h
lemma sqBound(B:List (Vec n))(all:∀r∈B,rowBound r)(a:Nat):rowBound (sGet B a):=by unfold sGet;cases h:B[a]? with
 | none=>simp[rowBound,maxRow]
 | some r=>apply all r;exact List.mem_of_getElem? h
lemma symBound(u v:Vec n)(a:rowBound u)(b:rowBound v)(i j:Fin n):|H14Moment.sym u v i j|≤2*maxRow*maxRow:=by
 unfold H14Moment.sym
 calc
  _≤ |u i*v j| + |v i*u j| := by simpa[mul_comm]using abs_add_le (u i*v j) (u j*v i)
  _= |u i| * |v j| + |v i| * |u j| := by rw[abs_mul,abs_mul]
  _≤_:=by
    have p:=mul_le_mul (a i) (b j) (abs_nonneg _) (by norm_num[maxRow])
    have q:=mul_le_mul (b i) (a j) (abs_nonneg _) (by norm_num[maxRow])
    linarith
lemma pGetBound(P:List (PMat n))(h:∀p∈P,matBound p.1)(a:Nat):(matBound (pGet P a).1):=by
 unfold pGet;cases b:P[a]? with
 | none=>norm_num[matBound,maxRow]
 | some p=>exact h p (List.mem_of_getElem? b)
lemma sourceBound(B:List (Row n))(sq:List (Vec n))(P:List (PMat n))(hb:∀r∈B,rowBound r.1)(hs:∀r∈sq,rowBound r)(hp:∀p∈P,matBound p.1)(k a b:Nat)(i j:Fin n):
 |source B sq P k a b i j|≤2*maxRow*maxRow:=by
 unfold source;split
 · exact symBound _ _ (getBound B hb a) (getBound B hb b) i j
 · split
   · exact symBound _ _ (sqBound sq hs a) (sqBound sq hs a) i j
   · split
     · exact pGetBound P hp a i j
     · norm_num[maxRow]
lemma sumBound(B:List (Row n))(sq:List (Vec n))(P:List (PMat n))(hb:∀r∈B,rowBound r.1)(hs:∀r∈sq,rowBound r)(hp:∀p∈P,matBound p.1)(ts:List QTerm)(i j:Fin n):
 |qsumTerms B sq P ts i j|≤((ts.map fun t=>(t.2.2.2:ℤ)).sum)*(2*maxRow*maxRow):=by
 induction ts with
 | nil=>simp[qsumTerms,qsum]
 | cons t ts ih=>
   change |(t.2.2.2:ℤ)*source B sq P t.1 t.2.1 t.2.2.1 i j+qsumTerms B sq P ts i j|≤((t.2.2.2:ℤ)+(ts.map fun t=>(t.2.2.2:ℤ)).sum)*(2*maxRow*maxRow)
   have h:=sourceBound B sq P hb hs hp t.1 t.2.1 t.2.2.1 i j
   have p:=mul_le_mul_of_nonneg_left h (show 0≤(t.2.2.2:ℤ) by positivity)
   calc
    _≤ |(t.2.2.2:ℤ)*source B sq P t.1 t.2.1 t.2.2.1 i j| + |qsumTerms B sq P ts i j| := abs_add_le _ _
    _≤_:=by rw[abs_mul,abs_of_nonneg (show 0≤(t.2.2.2:ℤ) by positivity),add_mul];linarith only[p,ih]
private def Check(B:List (Row n))(sq:List (Vec n))(P:List (PMat n))(ts:List QTerm):Prop:=
 (∀r∈B,rowBound r.1)∧(∀r∈sq,rowBound r)∧(∀p∈P,matBound p.1)∧
 ((ts.map fun t=>(t.2.2.2:ℤ)).sum)*(2*maxRow*maxRow)≤ pad∧
 checkMat n radix pad (packedSum B sq P ts+encMat (n:=n) radix (fun _ _=>pad))=true
private instance (B:List (Row n))(sq:List (Vec n))(P:List (PMat n))(ts:List QTerm):Decidable (Check B sq P ts):=by unfold Check;infer_instance
lemma coeff(B:List (Row n))(sq:List (Vec n))(P:List (PMat n))(ts:List QTerm)(ok:Check B sq P ts):∀i j,qsumTerms B sq P ts i j≤0:=by
 obtain ⟨hb,hs,hp,hbound,hnum⟩:=ok
 rw[packEq,←matAdd]at hnum
 have bnd(i j:Fin n):0≤ qsumTerms B sq P ts i j+pad ∧ qsumTerms B sq P ts i j+pad< radix:=by
  have p:=abs_le.mp ((sumBound B sq P hb hs hp ts i j).trans hbound)
  constructor <;> norm_num[pad,radix] at p ⊢ <;> omega
 exact soundMat radix pad (by norm_num[radix]) _ bnd hnum

end ConePacked40

namespace ConeClose40
open Finset H14Moment HostPhysical29 ConeLinear40 ConePacked40
variable {n:ℕ}
private def PGood(w:Wt n)(P:List (PMat n)):Prop:=∀p∈P,0≤ qval p.1 w∧(p.2=true→0< qval p.1 w)
lemma pGood(w:Wt n)(P:List (PMat n))(g:PGood w P)(i:Nat):0≤ qval (pGet P i).1 w∧((pGet P i).2=true→0< qval (pGet P i).1 w):=by
 unfold pGet;cases h:P[i]? with
 | none=>simp[qval]
 | some p=>exact g p (List.mem_of_getElem? h)
private def flag(B:List (Row n))(P:List (PMat n))(k a b:Nat):Bool:=
 if k=0 then (ConeLinear40.get B a).2&&(ConeLinear40.get B b).2 else if k=2 then (pGet P a).2 else false
lemma sourceGood(w:Wt n)(B:List (Row n))(sq:List (Vec n))(P:List (PMat n))(g:Good w B)(pg:PGood w P)(k a b:Nat):
 0≤ qval (source B sq P k a b) w ∧ (flag B P k a b=true→0< qval (source B sq P k a b) w):=by
 by_cases h:k=0
 · simp only[h,source,if_true,flag,Bool.and_eq_true,valSym]
   have l:=getGood w B g a;have r:=getGood w B g b
   refine ⟨mul_nonneg (mul_nonneg (by norm_num) l.1) r.1,?_⟩
   intro h;exact mul_pos (mul_pos (by norm_num) (l.2 h.1)) (r.2 h.2)
 · by_cases q:k=1
   · constructor
     · have e:source B sq P k a b=H14Moment.sym (sGet sq a) (sGet sq a):=by simp[source,h,q]
       rw[e,valSym];nlinarith only[sq_nonneg (lval (sGet sq a) w)]
     · simp[h,q,flag]
   · by_cases z:k=2
     · simp only[h,q,z,source,flag,if_false,if_true];exact pGood w P pg a
     · simp[h,q,z,source,flag,qval]
lemma listPositive{X:Type}(ls:List X)(f:X→ℝ)(nn:∀x∈ls,0≤ f x)(h:∃x∈ls,0< f x):0<(ls.map f).sum:=by
 induction ls with
 | nil=>simp at h
 | cons x xs ih=>
  obtain ⟨y,hy,yp⟩:=h;simp only[List.map_cons,List.sum_cons]
  rcases List.mem_cons.mp hy with e|e
  · subst y;exact add_pos_of_pos_of_nonneg yp (listNonneg xs f (fun u hu=>nn u (List.mem_cons_of_mem _ hu)))
  · exact add_pos_of_nonneg_of_pos (nn x (by simp)) (ih (fun u hu=>nn u (List.mem_cons_of_mem _ hu)) ⟨y,e,yp⟩)
lemma negativeEntry(A:Mat n)(w:Wt n)(wp:∀i,0< w i)(non:∀i j,A i j≤0)(i j:Fin n)(neg:A i j<0):qval A w<0:=by
 unfold qval
 have h(a b:Fin n):(A a b:ℝ)*w a*w b≤0:=mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast non a b) (wp a).le) (wp b).le
 have r(a:Fin n):(∑b:Fin n,(A a b:ℝ)*w a*w b)≤0:=sum_nonpos (fun b _=>h a b)
 have p:(A i j:ℝ)*w i*w j<0:=mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by exact_mod_cast neg) (wp i)) (wp j)
 have e:(∑b:Fin n,(A i b:ℝ)*w i*w b)<∑b:Fin n,(0:ℝ):=sum_lt_sum (fun b _=>h i b) ⟨j,mem_univ _,p⟩
 simp only[sum_const_zero]at e
 have e2:(∑a:Fin n,∑b:Fin n,(A a b:ℝ)*w a*w b)<∑a:Fin n,(0:ℝ):=sum_lt_sum (fun a _=>r a) ⟨i,mem_univ _,e⟩
 simpa using e2
/-- A signed-radix checked polynomial across any dimension either contradicts
 a strict source or contradicts one negative coefficient on positive support. -/
theorem close(w:Wt n)(wp:∀i,0< w i)(B:List (Row n))(sq:List (Vec n))(P:List (PMat n))(ts:List QTerm)
 (g:Good w B)(pg:PGood w P)(ok:Check B sq P ts)
 (ob:(∃t∈ts,0< t.2.2.2∧flag B P t.1 t.2.1 t.2.2.1=true)∨∃i j,qsumTerms B sq P ts i j<0):False:=by
 have c:=coeff B sq P ts ok
 let f:=fun t:QTerm=>(t.2.2.2:ℝ)*qval (source B sq P t.1 t.2.1 t.2.2.1) w
 have eq:qval (qsumTerms B sq P ts) w=(ts.map f).sum:=by
  unfold qsumTerms;rw[qsumEval];congr 1;apply List.map_congr_left;intro t _;rw[valScale];rfl
 have non(t:QTerm)(_ht:t∈ts):0≤ f t:=mul_nonneg (by positivity) (sourceGood w B sq P g pg t.1 t.2.1 t.2.2.1).1
 rcases ob with ⟨t,ht,mp,sp⟩|⟨i,j,h⟩
 · have pos:0< f t:=mul_pos (by exact_mod_cast mp) ((sourceGood w B sq P g pg t.1 t.2.1 t.2.2.1).2 sp)
   have p:=listPositive ts f non ⟨t,ht,pos⟩
   have low:qval (qsumTerms B sq P ts) w≤0:=by
    unfold qval;apply sum_nonpos;intro i _;apply sum_nonpos;intro j _
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast c i j) (wp i).le) (wp j).le
   rw[eq]at low;exact (not_lt_of_ge low) p
 · have e:=negativeEntry _ w wp c i j h
   rw[eq]at e;exact not_lt_of_ge (listNonneg ts f non) e
end ConeClose40

namespace H11CoreJan2
open Finset H14Moment HostPhysical29 ErdosPhysicalShrink25
private abbrev Site:=Fin 11
private abbrev W:=Wt 11
private abbrev Vec11:=Vec 11
private abbrev Mat11:=Mat 11
private abbrev R:=ConeLinear40.Row 11

private def adj(i j:Site):Bool:=((#[1792,1216,1696,1360,680,340,554,278,169,85,15]:Array Nat)[i.val]?.getD 0).testBit j.val
private def mat:Mat11:=WideReservoirRow39.matrix adj
lemma syB:∀i j:Site,adj i j=adj j i:=by decide +kernel
lemma loopB:∀i:Site,adj i i=false:=by decide +kernel
lemma triB:∀i j k:Site,adj i j=true→ adj i k=true→ adj j k=false:=by decide +kernel
lemma sy:∀i j,mat i j=mat j i:=by decide +kernel
lemma loop:∀i,mat i i=0:=by decide +kernel
lemma binary:∀i j,mat i j=0∨mat i j=1:=by decide +kernel
lemma tri:∀i j k,mat i j=1→ mat i k=1→ mat j k=0:=by decide +kernel
lemma nonneg:∀i j,0≤ mat i j:=by decide +kernel

private def Indep(I:Finset Site):Prop:=∀i∈I,∀j∈I,adj i j=false
private instance (I:Finset Site):Decidable (Indep I):=by unfold Indep;infer_instance
private def nbr(I:Finset Site):Finset Site:=univ.filter (fun j=>∃i∈I,adj i j=true)
private def Profile(w:W):Prop:=(∀i,0≤ w i) ∧ 0< totalW w ∧
 (∀I:Finset Site,Indep I → 5*(∑i∈I,w i)<2*totalW w) ∧ w 1 ≤ w 0 ∧ w 3 ≤ w 2
lemma alpha(w:W)(h:Profile w)(m:Nat)(ind:Indep (sites m)):5*mass m w<2*totalW w:=by rw[massEq];exact h.2.2.1 _ ind
lemma smallInd(w:W)(h:Profile w)(m:Nat)(ind:Indep (sites m)):2*mass m w≤ totalW w:=by have z:=alpha w h m ind;linarith only[z,h.2.1]
lemma degree(w:W)(h:Profile w)(i:Site):5*dotA mat i w≤2*totalW w:=by
 let N:=univ.filter fun j:Site=>adj i j=true
 have ind:Indep N:=by intro j hj k hk;exact triB i j k (mem_filter.mp hj).2 (mem_filter.mp hk).2
 have e:dotA mat i w=∑j∈N,w j:=by unfold dotA mat WideReservoirRow39.matrix N;rw[sum_filter];apply sum_congr rfl;intro j _;by_cases g:adj i j=true <;> simp[g]
 rw[e];exact (h.2.2.1 N ind).le

private inductive BaseTag where
 | weight(i:Site)
 | alpha(m:Nat)
 | order(i j:Site)
 deriving DecidableEq
open HostBalancedPair32 (unitVec unitEval)
private def recipe:BaseTag→ R
 | .weight i=>(unitVec i,false)
 | .alpha m=>(fun j=>2*HostPhysical29.one j+(-5)*vmask m j,true)
 | .order i j=>(fun k=>unitVec i k+(-1)*unitVec j k,false)
private def recipeOK:BaseTag→ Prop
 | .weight _=> True
 | .alpha m => Indep (sites m)
 | .order i j => (i=0 ∧ j=1) ∨ (i=2 ∧ j=3)
private instance (r:BaseTag):Decidable (recipeOK r):=by cases r <;> unfold recipeOK <;> infer_instance
lemma recipeSound(w:W)(h:Profile w)(r:BaseTag)(ok:recipeOK r):
 0≤ lval (recipe r).1 w∧((recipe r).2=true→0< lval (recipe r).1 w):=by
 cases r with
 | weight i=> exact ⟨by simpa only[recipe,unitEval] using h.1 i, by simp[recipe]⟩
 | alpha m=>
   have p:=alpha w h m ok
   have z:0< lval (recipe (.alpha m)).1 w:=by
    simp only[recipe,lAdd,lScale,lvalOne];change 0<(2:ℤ)*totalW w+(-5:ℤ)*mass m w;norm_num;linarith only[p]
   exact ⟨z.le,fun _=>z⟩
 | order i j=>
   have p:w j≤ w i:=by rcases ok with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact h.2.2.2.1;exact h.2.2.2.2
   exact ⟨by simp only[recipe,lAdd,lScale,unitEval]; norm_num;linarith only[p],by simp [recipe]⟩
private def baseTags:List BaseTag:=[.weight 0, .weight 1, .weight 2, .weight 3, .weight 4, .weight 5, .weight 6, .weight 7, .weight 8, .weight 9, .weight 10, .alpha 15, .alpha 23, .alpha 43, .alpha 85, .alpha 169, .alpha 193, .alpha 278, .alpha 340, .alpha 554, .alpha 680, .alpha 770, .alpha 1216, .alpha 1360, .alpha 1696, .alpha 1792, .order 0 1, .order 2 3]
private def base:List R:=baseTags.map recipe
lemma baseOK:∀r∈baseTags,recipeOK r:=by decide +kernel
lemma baseGood(w:W)(h:Profile w):ConeLinear40.Good w base:=by
 intro r hr;obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hr;exact recipeSound w h t (baseOK t ht)
end H11CoreJan2

namespace H11PriceJan2
open Finset H14Moment HostPhysical29 ErdosPhysicalShrink25 ConeLinear40 WideReservoirCompressed39
open H11CoreJan2 (Site R adj mat Profile)
private structure Choice where
 a:Nat
 b:Nat
 p:Site
 old:Bool
 deriving DecidableEq

private def pRows(c:Choice):List R:=
 [(lowRow adj (sites c.a) (sites c.b) c.p,c.old),(highRow adj (sites c.a) (sites c.b) c.p,false)]++
 if c.old then (List.range 8).map (fun k=>(tangentRow adj (sites c.a) c.p ((k+2:Nat):ℤ),true)) else []
private def qRow(c:Choice)(J:Nat):Mat 11:=WideReservoirRow39.row adj (sites c.a) (sites J) c.p
private def PriceGood(w:H11CoreJan2.W)(c:Choice):Prop:=Good w (pRows c)∧∀J:Nat,(sites J:Finset Site)⊆sites c.b→0< qval (qRow c J) w
private structure IntGuard where
 i:Site
 p:Nat
 q:Nat
 side:Bool
 deriving DecidableEq
private def intervalRow(g:IntGuard):R:=(if g.side then fun j=>-(ConeLinear40.interval g.i g.p g.q j) else ConeLinear40.interval g.i g.p g.q,false)
private def ctx(path:List Choice)(extra:List Nat)(iv:List IntGuard):List R:=H11CoreJan2.base++(path.flatMap pRows)++extra.map (fun m=>(ConeLinear40.guard m,false))++iv.map intervalRow
private def PathGood(w:H11CoreJan2.W)(path:List Choice):Prop:=∀c∈path,PriceGood w c
private def ExtraGood(w:H11CoreJan2.W)(extra:List Nat):Prop:=∀m∈extra,2*mass m w≤ totalW w
private def IntGood(w:H11CoreJan2.W)(iv:List IntGuard):Prop:=∀g∈iv,0≤ lval (intervalRow g).1 w
lemma ctxGood(w:H11CoreJan2.W)(pr:Profile w)(wp:∀i,0< w i)(path:List Choice)(extra:List Nat)(iv:List IntGuard)(pg:PathGood w path)(eg:ExtraGood w extra)(ig:IntGood w iv):Good w (ctx path extra iv):=by
 unfold ctx;apply appendGood w _ _;apply appendGood w _ _;apply appendGood w _ _
 · exact H11CoreJan2.baseGood w pr
 · intro r hr;obtain ⟨c,hc,hr⟩:=List.mem_flatMap.mp hr;exact (pg c hc).1 r hr
 · intro r hr;obtain ⟨m,hm,rfl⟩:=List.mem_map.mp hr
   refine ⟨?_,by simp⟩;rw[ConeLinear40.guardVal];linarith only[eg m hm]
 · intro r hr;obtain ⟨g,hg,rfl⟩:=List.mem_map.mp hr;exact ⟨ig g hg,by simp[intervalRow]⟩
lemma addPrice(w:H11CoreJan2.W)(path:List Choice)(pg:PathGood w path)(c:Choice)(h:PriceGood w c):PathGood w (path++[c]):=by
 intro r hr;rcases List.mem_append.mp hr with hr|hr;exact pg r hr;rw[List.mem_singleton.mp hr];exact h
lemma addExtra(w:H11CoreJan2.W)(extra:List Nat)(eg:ExtraGood w extra)(m:Nat)(h:2*mass m w≤ totalW w):ExtraGood w (extra++[m]):=by
 intro r hr;rcases List.mem_append.mp hr with hr|hr;exact eg r hr;rw[List.mem_singleton.mp hr];exact h
lemma addInt(w:H11CoreJan2.W)(iv:List IntGuard)(ig:IntGood w iv)(g:IntGuard)(h:0≤ lval (intervalRow g).1 w):IntGood w (iv++[g]):=by
 intro r hr;rcases List.mem_append.mp hr with hr|hr;exact ig r hr;rw[List.mem_singleton.mp hr];exact h

private def cpl(m:Nat):Nat:=2047^^^m
lemma cplBit(m:Nat)(i:Site):(cpl m).testBit i.val=!(m.testBit i.val):=by
 unfold cpl;rw[Nat.testBit_xor];have h:(2047:Nat).testBit i.val=true:=by revert i;decide +kernel
 rw[h];cases m.testBit i.val <;> rfl
lemma massCompl(w:H11CoreJan2.W)(m:Nat):mass (cpl m) w=totalW w-mass m w:=by
 have e:(sites (cpl m):Finset Site)=(sites m)ᶜ:=by ext i;simp only[sites,mem_filter,mem_univ,true_and,mem_compl,cplBit,Bool.not_eq_true];cases m.testBit i.val <;> simp
 rw[massEq,massEq,e];have q:=sum_add_sum_compl (sites m) w;unfold totalW;linarith
lemma massSplit(w:H11CoreJan2.W)(extra:List Nat)(eg:ExtraGood w extra)(m:Nat):ExtraGood w (extra++[m])∨ExtraGood w (extra++[cpl m]):=by
 by_cases h:2*mass m w≤ totalW w
 · left;exact addExtra w extra eg m h
 · right;apply addExtra w extra eg;rw[massCompl];linarith
lemma intSplit(w:H11CoreJan2.W)(iv:List IntGuard)(ig:IntGood w iv)(i:Site)(p q:Nat):
 IntGood w (iv++[⟨i,p,q,false⟩])∨IntGood w (iv++[⟨i,p,q,true⟩]):=by
 rcases le_total (0:ℝ) (lval (ConeLinear40.interval i p q) w) with h|h
 · left;apply addInt w iv ig;exact h
 · right;apply addInt w iv ig
   change 0≤ lval (fun j=>-ConeLinear40.interval i p q j) w
   have e:lval (fun j:Site=>-ConeLinear40.interval i p q j) w=(-1:ℝ)*lval (ConeLinear40.interval i p q) w:=by simpa using lScale (-1) (ConeLinear40.interval i p q) w
   rw[e];linarith only[h]

private def SpecOK(a b:Nat)(ps:List Site)(old:Bool):Prop:=
 Disjoint (sites a:Finset Site) (sites b)∧H11CoreJan2.Indep (sites b)∧(sites b:Finset Site).Nonempty∧
 (∀j∈sites b,∃p∈ps,contacts adj (sites a) j=contacts adj (sites a) p)∧
 (∀p∈ps,p∈sites b)∧(old=true→ H11CoreJan2.Indep (sites a)∧H11CoreJan2.Indep (sites (cpl (a|||b))))
private instance (a b:Nat)(ps:List Site)(old:Bool):Decidable (SpecOK a b ps old):=by unfold SpecOK;infer_instance
lemma unionSites(a b:Nat):(sites (a|||b):Finset Site)=sites a∪sites b:=by ext i;simp[sites,Nat.testBit_or,Bool.or_eq_true]
lemma unionMass(w:H11CoreJan2.W)(a b:Nat)(dis:Disjoint (sites a:Finset Site) (sites b)):mass (a|||b) w=mass a w+mass b w:=by rw[massEq,unionSites,sum_union dis,massEq,massEq]
lemma goodWide(w:H11CoreJan2.W)(a b:Nat)(p:Site)(old:Bool)(L:0≤ lval (lowRow adj (sites a) (sites b) p) w)(H:0≤ lval (highRow adj (sites a) (sites b) p) w)
 (LS:old=true→0< lval (lowRow adj (sites a) (sites b) p) w)(TS:old=true→∀k:ℤ,0< lval (tangentRow adj (sites a) p k) w)
 (Q:∀J:Finset Site,J⊆sites b→0< qval (WideReservoirRow39.row adj (sites a) J p) w):PriceGood w ⟨a,b,p,old⟩:=by
 constructor
 · intro r hr;unfold pRows at hr;rcases List.mem_append.mp hr with hr|hr
   · simp only[List.mem_cons,List.mem_nil_iff,or_false]at hr
     rcases hr with rfl|rfl
     · exact ⟨L,LS⟩
     · exact ⟨H,by simp⟩
   · by_cases e:old=true
     · simp only[e,if_true]at hr;obtain ⟨k,_,rfl⟩:=List.mem_map.mp hr
       have s:=TS e ((k+2:Nat):ℤ);exact ⟨s.le,fun _=>s⟩
     · simp[e]at hr
 · intro J sub;exact Q _ sub
/-- The branch is exhaustive in the current guarded domain. Old three-colour
 price choices retain strict and affine rows. Generalized arbitrary-seed
 choices need only the two exact half-mass guards. -/
theorem branch(w:H11CoreJan2.W)(pr:Profile w)(wp:∀i,0< w i)(bad:¬Sol mat w)(a b:Nat)(ps:List Site)(old:Bool)(spec:SpecOK a b ps old)
 (lo:old=false→2*mass a w≤ totalW w)(hi:old=false→ totalW w≤2*(mass a w+mass b w)):
 ∃p∈ps,PriceGood w ⟨a,b,p,old⟩:=by
 obtain ⟨dis,ind,ne,cover,hp,orig⟩:=spec
 have cov:∀j∈sites b,∃p∈ps.toFinset,contacts adj (sites a) j=contacts adj (sites a) p:=by
  intro j hj;obtain ⟨p,ph,e⟩:=cover j hj;exact ⟨p,by simpa using ph,e⟩
 cases old
 · have l:=lo rfl;have h:=hi rfl
   obtain ⟨p,ph,L,H,Q⟩:=compressed adj H11CoreJan2.syB (sites a) (sites b) ps.toFinset ind dis ne cov w wp l h bad
   exact ⟨p,by simpa using ph,goodWide w a b p false L H (by simp) (by simp) Q⟩
 · obtain ⟨si,ci⟩:=orig rfl
   have l:2*mass a w< totalW w:=by have z:=H11CoreJan2.alpha w pr a si;linarith only[z,pr.2.1]
   have h:totalW w≤2*(mass a w+mass b w):=by
    have z:=H11CoreJan2.alpha w pr (cpl (a|||b)) ci;rw[massCompl,unionMass w a b dis]at z;linarith only[z,pr.2.1]
   obtain ⟨p,ph,L,H,T,Q⟩:=compressedIndependent adj H11CoreJan2.syB (sites a) (sites b) ps.toFinset si ind dis ne cov w wp l h bad
   exact ⟨p,by simpa using ph,goodWide w a b p true L.le H (fun _=>L) (fun _=>T) Q⟩
end H11PriceJan2

namespace H11GuardsJan2
open Finset H14Moment HostPhysical29 ConeLinear40 H11PriceJan2
open H11CoreJan2 (Site R Profile)
private structure GuardProof where
 target:Nat
 source:Nat
 kind:Nat
 den:Nat
 terms:List ConeLinear40.Term
 deriving DecidableEq

private def GuardOK(B:List R)(extra:List Nat)(p:GuardProof):Prop:=
 (sites p.target:Finset Site)⊆sites p.source∧
 if p.kind=0 then H11CoreJan2.Indep (sites p.source)
 else if p.kind=1 then p.source∈extra
 else if p.kind=2 then LinOK B (ConeLinear40.guard p.source) p.den p.terms
 else False
private instance (B:List R)(extra:List Nat)(p:GuardProof):Decidable (GuardOK B extra p):=by unfold GuardOK;infer_instance
lemma guardSound(w:H11CoreJan2.W)(pr:Profile w)(B:List R)(g:Good w B)(extra:List Nat)(eg:ExtraGood w extra)(p:GuardProof)(ok:GuardOK B extra p):2*mass p.target w≤ totalW w:=by
 have sub:=subsetMass p.target p.source w pr.1 ok.1
 have h:2*mass p.source w≤ totalW w:=by
  unfold GuardOK at ok
  by_cases e:p.kind=0
  · simp only[e,if_true]at ok;exact H11CoreJan2.smallInd w pr p.source ok.2
  · by_cases f:p.kind=1
    · simp only[e,f,if_false,if_true]at ok;exact eg _ ok.2
    · by_cases q:p.kind=2
      · simp only[e,f,q,if_false,if_true]at ok
        have z:=linSound w pr.1 B g _ p.den p.terms ok.2;rw[ConeLinear40.guardVal]at z;linarith only[z]
      · simp[e,f,q]at ok
 linarith only[sub,h]
lemma guardTarget(w:H11CoreJan2.W)(pr:Profile w)(B:List R)(g:Good w B)(extra:List Nat)(eg:ExtraGood w extra)(p:GuardProof)(m:Nat)(eq:p.target=m)(ok:GuardOK B extra p):2*mass m w≤ totalW w:=by rw[←eq];exact guardSound w pr B g extra eg p ok
lemma largeTarget(w:H11CoreJan2.W)(pr:Profile w)(B:List R)(g:Good w B)(extra:List Nat)(eg:ExtraGood w extra)(p:GuardProof)(m:Nat)(eq:p.target=cpl m)(ok:GuardOK B extra p):totalW w≤2*mass m w:=by
 have h:=guardTarget w pr B g extra eg p _ eq ok;rw[massCompl]at h;linarith only[h]
lemma pivotFull(w:H11CoreJan2.W)(m:Nat)(i:Site)(ni:i∉sites m):mass (m|||2^i.val) w=mass m w+w i:=by
 have e:(sites (m|||2^i.val):Finset Site)=insert i (sites m):=by
  rw[unionSites];have q:(sites (2^i.val):Finset Site)={i}:=by ext j;simp [sites,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]
  rw[q,union_singleton]
 rw[massEq,e,sum_insert ni,massEq];ring
lemma doubleFull(w:H11CoreJan2.W)(m:Nat)(i j:Site)(ne:i≠j)(hi:i∉sites m)(hj:j∉sites m):mass (m|||2^i.val|||2^j.val) w=mass m w+w i+w j:=by
 have nj:j∉sites (m|||2^i.val):=by
  rw[unionSites]
  have q:(sites (2^i.val):Finset Site)={i}:=by ext k;simp[sites,Nat.testBit_two_pow,Fin.ext_iff,eq_comm]
  simp[q,hj,ne.symm]
 rw[pivotFull w _ j nj,pivotFull w _ i hi]
end H11GuardsJan2

namespace ComplementFill41
open Finset H14Moment HostPhysical29 ErdosPhysicalShrink25
variable {n:ℕ}
lemma mixed(A:Mat n)(sy:∀i j,A i j=A j i)(u v:Wt n)(t:ℝ):qval A (fun i=>u i+t*v i)=qval A u+2*t*form A u v+t^2*qval A v:=by
 have sl(x y:Wt n):form A (fun i=>t*x i) y=t*form A x y:=by unfold form;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
 have sr(x y:Wt n):form A x (fun i=>t*y i)=t*form A x y:=by unfold form;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
 change form A (fun i=>u i+t*v i) (fun i=>u i+t*v i)=form A u u+2*t*form A u v+t^2*form A v v
 rw[formAddL,formAddR,formAddR,sr,sr,sl,sl,formSwap A sy v u];ring
/-- The two complementary fill trials charge every edge incident to the
 remaining mass exactly once after multiplying by opposite fill ratios. -/
theorem product(A:Mat n)(sy:∀i j,A i j=A j i)(w u v y:Wt n)(nn:∀i,0≤ w i)
 (un:∀i,0≤ u i)(vn:∀i,0≤ v i)(yn:∀i,0≤ y i)(part:∀i,u i+v i+y i=w i)
 (zu:qval A u=0)(zv:qval A v=0)(su:2*totalW u< totalW w)(sv:2*totalW v< totalW w)(bad:¬Sol A w):
 (totalW y)^2*(totalW w)^2<50*(totalW w/2-totalW u)*(totalW w/2-totalW v)*(form A u y+form A v y+qval A y/2):=by
 let T:=totalW w;let a:=totalW u;let b:=totalW v;let d:=totalW y
 let r:=T/2-a;let s:=T/2-b
 have mass:a+b+d=T:=by unfold a b d T totalW;rw[←sum_add_distrib,←sum_add_distrib];apply sum_congr rfl;intro i _;exact part i
 have rp:0< r:=by unfold r;linarith only[su]
 have sp:0< s:=by unfold s;linarith only[sv]
 have gap:r+s=d:=by unfold r s;linarith only[mass]
 have dp:0< d:=by linarith only[rp,sp,gap]
 let t:=r/d;let z:=s/d
 have tp:0< t:=div_pos rp dp
 have zp:0< z:=div_pos sp dp
 have td:t*d=r:=div_mul_cancel₀ _ dp.ne'
 have zd:z*d=s:=div_mul_cancel₀ _ dp.ne'
 have tz:t+z=1:=by unfold t z;rw[←add_div,gap,div_self dp.ne']
 have tb:t≤1:=by linarith only[tz,zp]
 have zb:z≤1:=by linarith only[tz,tp]
 let x:Wt n:=fun i=>u i+t*y i
 let x':Wt n:=fun i=>v i+z*y i
 have xb(i):0≤ x i∧x i≤ w i:=by
  refine ⟨add_nonneg (un i) (mul_nonneg tp.le (yn i)),?_⟩
  have q:=mul_le_of_le_one_left (yn i) tb
  change u i+t*y i≤ w i;linarith only[q,part i,vn i]
 have x'b(i):0≤ x' i∧x' i≤ w i:=by
  refine ⟨add_nonneg (vn i) (mul_nonneg zp.le (yn i)),?_⟩
  have q:=mul_le_of_le_one_left (yn i) zb
  change v i+z*y i≤ w i;linarith only[q,part i,un i]
 have xm:totalW x=T/2:=by unfold totalW x;rw[sum_add_distrib,←mul_sum];change a+t*d=T/2;rw[td];unfold r;ring
 have x'm:totalW x'=T/2:=by unfold totalW x';rw[sum_add_distrib,←mul_sum];change b+z*d=T/2;rw[zd];unfold s;ring
 have h:T^2<25*qval A x:=lt_of_not_ge (fun e=>bad ⟨x,xb,xm,e⟩)
 have h':T^2<25*qval A x':=lt_of_not_ge (fun e=>bad ⟨x',x'b,x'm,e⟩)
 have ex:qval A x=2*t*form A u y+t^2*qval A y:=by unfold x;rw[mixed A sy,zu,zero_add]
 have ex':qval A x'=2*z*form A v y+z^2*qval A y:=by unfold x';rw[mixed A sy,zv,zero_add]
 have h1:=mul_lt_mul_of_pos_left h zp
 have h2:=mul_lt_mul_of_pos_left h' tp
 have eq:z*(25*qval A x)+t*(25*qval A x')=50*t*z*(form A u y+form A v y+qval A y/2):=by
  rw[ex,ex']
  calc _=50*t*z*(form A u y+form A v y)+25*t*z*(t+z)*qval A y:=by ring
       _=_:=by rw[tz];ring
 have q:T^2<50*t*z*(form A u y+form A v y+qval A y/2):=by
  have p:=add_lt_add h1 h2
  rw[eq]at p
  have e:z*T^2+t*T^2=T^2:=by rw[←add_mul,add_comm z t,tz,one_mul]
  rwa[e]at p
 have f:=mul_lt_mul_of_pos_left q (sq_pos_of_pos dp)
 have e:d^2*(50*t*z*(form A u y+form A v y+qval A y/2))=50*r*s*(form A u y+form A v y+qval A y/2):=by
  calc _=50*(t*d)*(z*d)*(form A u y+form A v y+qval A y/2):=by ring
       _=_:=by rw[td,zd]
 rw[e]at f;exact f
/-- The product bound is stronger than the uniform two-fill threshold. The
 imbalance of the two independent masses gives a genuine quadratic bonus. -/
theorem sharpen(T a b d m c:ℝ)(tp:0< T)(ac:a< T/2)(bc:b< T/2)(dm:d=T-a-b)(cp:0< c)(dc:d≤ c*T)
 (h:d^2*T^2<50*(T/2-a)*(T/2-b)*m):4*c^2*T^2+4*(a-b)^2<50*c^2*m:=by
 let r:=T/2-a;let s:=T/2-b
 have rp:0< r:=by unfold r;linarith
 have sp:0< s:=by unfold s;linarith
 have dd:r+s=d:=by unfold r s;linarith only[dm]
 have dp:0< d:=by linarith only[dd,rp,sp]
 have prod:0< r*s:=mul_pos rp sp
 have d2:d^2≤ c^2*T^2:=by have z:=mul_nonneg (sub_nonneg.mpr dc) (show 0≤ c*T+d by positivity);nlinarith only[z]
 have rs:4*r*s≤ d^2:=by rw[←dd];nlinarith only[sq_nonneg (r-s)]
 have k:=mul_le_mul_of_nonneg_right (rs.trans d2) (sq_nonneg (a-b))
 have eq:d^2-4*r*s=(a-b)^2:=by rw[←dd];unfold r s;ring
 change d^2*T^2<50*r*s*m at h
 have p:=mul_lt_mul_of_pos_left h (sq_pos_of_pos cp)
 have e:0< r*s*(50*c^2*m-4*c^2*T^2-4*(a-b)^2):=by
  have q:=congrArg (fun x:ℝ=>c^2*T^2*x) eq
  nlinarith only[p,q,k]
 by_contra! no
 have z:50*c^2*m-4*c^2*T^2-4*(a-b)^2≤0:=by linarith only[no]
 exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos prod.le z)) e
end ComplementFill41

namespace ComplementMask41
open Finset H14Moment HostPhysical29 ErdosPhysicalShrink25
variable {n:ℕ}
private def incident(A:Mat n)(D:Finset (Fin n)):Mat n:=fun i j=>if i∈D∨j∈D then A i j else 0
lemma incidentEval(A:Mat n)(sy:∀i j,A i j=A j i)(S R:Finset (Fin n))(dis:Disjoint S R)(w:Wt n):
 let D:=(S∪R)ᶜ
 let u:=H14Moment.restrict S w
 let v:=H14Moment.restrict R w
 let y:=H14Moment.restrict D w
 qval (incident A D) w=2*(form A u y+form A v y)+qval A y:=by
 let D:Finset (Fin n):=(S∪R)ᶜ
 let u:=H14Moment.restrict S w
 let v:=H14Moment.restrict R w
 let y:=H14Moment.restrict D w
 let z:Wt n:=fun i=>u i+v i
 have ze(i):z i=if i∈D then 0 else w i:=by
  by_cases a:i∈S
  · have b:i∉R:=fun b=>disjoint_left.mp dis a b
    simp[z,u,v,D,H14Moment.restrict,a,b]
  · by_cases b:i∈R <;> simp[z,u,v,D,H14Moment.restrict,a,b]
 have e(i j:Fin n):((incident A D i j:ℤ):ℝ)*w i*w j=
   (A i j:ℝ)*y i*y j+(A i j:ℝ)*z i*y j+(A i j:ℝ)*y i*z j:=by
  by_cases a:i∈D <;> by_cases b:j∈D <;> simp[incident,y,H14Moment.restrict,a,b,ze]
 change qval (incident A D) w=2*(form A u y+form A v y)+qval A y
 unfold qval;simp_rw[e,sum_add_distrib]
 change form A y y+form A z y+form A y z=2*(form A u y+form A v y)+form A y y
 rw[formSwap A sy y z];unfold z;rw[formAddL];ring
lemma massR(S:Finset (Fin n))(w:Wt n):totalW (H14Moment.restrict S w)=∑i∈S,w i:=by simp[totalW,H14Moment.restrict]
/-- The imbalance-refined incident energy bound for any two disjoint
 independent seeds, whenever their remainder mass is at most cT. -/
theorem bound(A:Mat n)(sy:∀i j,A i j=A j i)(w:Wt n)(nn:∀i,0≤ w i)(tp:0< totalW w)(bad:¬Sol A w)
 (S R:Finset (Fin n))(dis:Disjoint S R)(si:∀i∈S,∀j∈S,A i j=0)(ri:∀i∈R,∀j∈R,A i j=0)
 (sa:2*(∑i∈S,w i)< totalW w)(ra:2*(∑i∈R,w i)< totalW w)(c:ℝ)(cp:0< c)(dc:(∑i∈(S∪R)ᶜ,w i)≤ c*totalW w):
 4*c^2*(totalW w)^2+4*((∑i∈S,w i)-(∑i∈R,w i))^2<25*c^2*qval (incident A (S∪R)ᶜ) w:=by
 let D:Finset (Fin n):=(S∪R)ᶜ
 let u:=H14Moment.restrict S w
 let v:=H14Moment.restrict R w
 let y:=H14Moment.restrict D w
 let T:=totalW w;let a:=∑i∈S,w i;let b:=∑i∈R,w i;let d:=∑i∈D,w i
 have un(i):0≤ u i:=by by_cases h:i∈S <;> simp[u,H14Moment.restrict,h,nn]
 have vn(i):0≤ v i:=by by_cases h:i∈R <;> simp[v,H14Moment.restrict,h,nn]
 have yn(i):0≤ y i:=by by_cases h:i∈D <;> simp[y,H14Moment.restrict,h,nn]
 have part(i):u i+v i+y i=w i:=by
  by_cases h:i∈S
  · have z:i∉R:=fun z=>disjoint_left.mp dis h z
    simp[u,v,y,D,H14Moment.restrict,h,z]
  · by_cases z:i∈R <;> simp[u,v,y,D,H14Moment.restrict,h,z]
 have zu:qval A u=0:=by unfold qval;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _;by_cases h:i∈S <;> by_cases k:j∈S <;> simp[u,H14Moment.restrict,h,k,si]
 have zv:qval A v=0:=by unfold qval;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _;by_cases h:i∈R <;> by_cases k:j∈R <;> simp[v,H14Moment.restrict,h,k,ri]
 have um:totalW u=a:=massR S w
 have vm:totalW v=b:=massR R w
 have ym:totalW y=d:=massR D w
 have h:=ComplementFill41.product A sy w u v y nn un vn yn part zu zv (by rwa[um]) (by rwa[vm]) bad
 rw[um,vm,ym]at h
 have dm:d=T-a-b:=by have z:=sum_add_sum_compl (S∪R) w;rw[sum_union dis]at z;change a+b+d=T at z;linarith only[z]
 have e:=incidentEval A sy S R dis w
 change qval (incident A D) w=2*(form A u y+form A v y)+qval A y at e
 have h0:=ComplementFill41.sharpen T a b d (form A u y+form A v y+qval A y/2) c tp (by linarith only[sa]) (by linarith only[ra]) dm cp dc h
 change 4*c^2*T^2+4*(a-b)^2<25*c^2*qval (incident A D) w
 rw[e];nlinarith only[h0]
private def dif(S R:Finset (Fin n)):Vec n:=fun i=>indicator S i-indicator R i
private def row(A:Mat n)(S R D:Finset (Fin n))(p q:ℤ):Mat n:=fun i j=>50*p*p*incident A D i j+(-4*p*p)*sym one one i j+(-4*q*q)*sym (dif S R) (dif S R) i j
lemma difEval(S R:Finset (Fin n))(w:Wt n):lval (dif S R) w=(∑i∈S,w i)-(∑i∈R,w i):=by
 unfold dif;rw[WideReservoirRow39.ldiff,indicatorL,indicatorL];change totalW (H14Moment.restrict S w)-totalW (H14Moment.restrict R w)=_;rw[massR,massR]
/-- Exact integer twice-symmetric incident quadratic. p/q is an upper
 bound on the remaining weighted mass fraction. -/
theorem sound(A:Mat n)(sy:∀i j,A i j=A j i)(w:Wt n)(nn:∀i,0≤ w i)(tp:0< totalW w)(bad:¬Sol A w)
 (S R D:Finset (Fin n))(dis:Disjoint S R)(de:D=(S∪R)ᶜ)(si:∀i∈S,∀j∈S,A i j=0)(ri:∀i∈R,∀j∈R,A i j=0)
 (sa:2*(∑i∈S,w i)< totalW w)(ra:2*(∑i∈R,w i)< totalW w)(p q:ℤ)(pp:0< p)(qp:0< q)
 (dc:(q:ℝ)*(∑i∈D,w i)≤(p:ℝ)*totalW w):0< qval (row A S R D p q) w:=by
 have pr:0<(p:ℝ):=by exact_mod_cast pp
 have qr:0<(q:ℝ):=by exact_mod_cast qp
 let c:ℝ:=(p:ℝ)/(q:ℝ)
 have cp:0< c:=div_pos pr qr
 have dr:(∑i∈(S∪R)ᶜ,w i)≤ c*totalW w:=by
  rw[←de];unfold c
  rw[show (p:ℝ)/(q:ℝ)*totalW w=(p:ℝ)*totalW w/q by ring]
  apply (le_div_iff₀ qr).mpr;nlinarith only[dc]
 have h:=bound A sy w nn tp bad S R dis si ri sa ra c cp dr
 rw[←de]at h
 have eq:(q:ℝ)^2*c^2=(p:ℝ)^2:=by unfold c;field_simp
 have t:=mul_lt_mul_of_pos_left h (sq_pos_of_pos qr)
 have L:(q:ℝ)^2*(4*c^2*(totalW w)^2+4*((∑i∈S,w i)-(∑i∈R,w i))^2)=4*(p:ℝ)^2*(totalW w)^2+4*(q:ℝ)^2*((∑i∈S,w i)-(∑i∈R,w i))^2:=by
  calc _=4*((q:ℝ)^2*c^2)*(totalW w)^2+4*(q:ℝ)^2*((∑i∈S,w i)-(∑i∈R,w i))^2:=by ring
       _=_:=by rw[eq]
 have H:(q:ℝ)^2*(25*c^2*qval (incident A D) w)=25*(p:ℝ)^2*qval (incident A D) w:=by
  calc _=25*((q:ℝ)^2*c^2)*qval (incident A D) w:=by ring
       _=_:=by rw[eq]
 rw[L,H]at t
 unfold row;rw[valAdd,valAdd,valScale,valScale,valScale,valSym,valSym,lvalOne,difEval];push_cast
 nlinarith only[t]
end ComplementMask41

namespace H11PhysicalJan2
open Finset H14Moment HostPhysical29 ErdosPhysicalShrink25 ConeLinear40 ConePacked40 ConeClose40 H11PriceJan2 H11GuardsJan2
open H11CoreJan2 (Site R Profile adj mat sy loop tri binary nonneg)

private inductive Rest where
 | whole | one | two (k l:Nat) | half(g:GuardProof)
 deriving DecidableEq
private def pq:Rest → Int × Int
 | .whole=>(1,1) | .one=>(2,5) | .two _ _=>(4,5) | .half _=>(1,2)
private def rests(B:List R)(extra:List Nat)(m:Nat):Rest→ Prop
 | .whole=>True
 | .one=>H11CoreJan2.Indep (sites m)
 | .two k l=>H11CoreJan2.Indep (sites k) ∧ H11CoreJan2.Indep (sites l) ∧
    Disjoint (sites k:Finset Site) (sites l) ∧ (sites m:Finset Site)=sites k∪sites l
 | .half h=>h.target=m ∧ GuardOK B extra h
private instance (B:List R)(extra:List Nat)(m:Nat)(r:Rest):Decidable (rests B extra m r):=by cases r <;> unfold rests <;> infer_instance
lemma restBound(w:H11CoreJan2.W)(pr:Profile w)(B:List R)(g:Good w B)(extra:List Nat)(eg:ExtraGood w extra)(m:Nat)(r:Rest)(v:rests B extra m r):
 ((pq r).2:ℝ)*(∑i∈sites m,w i)≤((pq r).1:ℝ)*totalW w:=by
 cases r with
 | whole=>
   have b:(∑i∈sites m,w i)≤∑i,w i:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>pr.1 i)
   simpa [pq,totalW] using b
 | one=>have h:=H11CoreJan2.alpha w pr m v;rw[massEq]at h;simpa[pq] using h.le
 | two k l=>
   obtain ⟨sk,sl,ds,eq⟩:=v;have a:=H11CoreJan2.alpha w pr k sk;have b:=H11CoreJan2.alpha w pr l sl
   rw[massEq]at a b;rw[eq,sum_union ds];norm_num[pq];linarith only[a,b]
 | half h=>
   have a:=guardTarget w pr B g extra eg h m v.1 v.2;rw[massEq]at a;simpa [pq] using a
private inductive Phys where
 | gf08(d q:Nat)(f:Array ℤ)
 | pivot(m:Nat)(i:Site)(lo hi:GuardProof)
 | thin(m:Nat)(hi:GuardProof)
 | price(c:Choice)(J:Nat)
 | balance(m:Nat)(i j:Site)(a b:Nat)(lo hi:GuardProof)
 | inc (a b m:Nat)(r:Rest)
 deriving DecidableEq
private def pmat:Phys→ PMat 11
 | .gf08 d q f=>(WeightedGapRow40.row mat d q (getrow f),true)
 | .pivot m i _ _=>(pivotRow mat m i,true)
 | .thin m _=>(thinRow mat m,true)
 | .price c J=>(qRow c J,true)
 | .balance m i j a b _ _=>(if a=0∧b=0 then HostBalancedPairAdjacent32.adjRow mat m i j else HostBalancedPairScaled32.scaledRow mat m i j a b,true)
 | .inc a b m r=>(ComplementMask41.row mat (sites a) (sites b) (sites m) (pq r).1 (pq r).2,true)
private def valid(B:List R)(path:List Choice)(extra:List Nat):Phys→ Prop
 | .gf08 d q f=>0< d∧0< q∧∀i:Site,0≤ getrow f i∧getrow f i≤(d:ℤ)
 | .pivot m i lo hi=>i∉sites m∧lo.target=m∧hi.target=cpl (m|||2^i.val)∧GuardOK B extra lo∧GuardOK B extra hi
 | .thin m hi=>hi.target=cpl m∧GuardOK B extra hi
 | .price c J=>c∈path∧(sites J:Finset Site)⊆sites c.b
 | .balance m i j a b lo hi=>i≠j∧i∉sites m∧j∉sites m∧((a=0∧b=0∧mat i j=1)∨(0< a∧0< b))∧lo.target=m∧hi.target=cpl (m|||2^i.val|||2^j.val)∧GuardOK B extra lo∧GuardOK B extra hi
 | .inc a b m r=> Disjoint (sites a:Finset Site) (sites b) ∧ (sites m:Finset Site)=(sites a∪sites b)ᶜ ∧ H11CoreJan2.Indep (sites a) ∧ H11CoreJan2.Indep (sites b) ∧ rests B extra m r
private instance (B:List R)(path:List Choice)(extra:List Nat)(p:Phys):Decidable (valid B path extra p):=by cases p <;> unfold valid <;> infer_instance
lemma physical(w:H11CoreJan2.W)(pr:Profile w)(wp:∀i,0< w i)(bad:¬Sol mat w)(B:List R)(g:Good w B)(path:List Choice)(pg:PathGood w path)(extra:List Nat)(eg:ExtraGood w extra)(p:Phys)(v:valid B path extra p):
 0≤ qval (pmat p).1 w∧((pmat p).2=true→0< qval (pmat p).1 w):=by
 cases p with
 | gf08 d q f=>
   obtain ⟨dp,qp,box⟩:=v
   have h:=WeightedGapRow40.sound mat nonneg sy w pr.1 pr.2.1 (H11CoreJan2.degree w pr) bad d q (by exact_mod_cast dp) (by exact_mod_cast qp) (getrow f) box
   exact ⟨h.le,fun _=>h⟩
 | pivot m i lo hi=>
   obtain ⟨ni,eL,eH,l,h⟩:=v
   have a:=guardTarget w pr B g extra eg lo m eL l
   have b:=largeTarget w pr B g extra eg hi _ eH h
   rw[pivotFull w m i ni]at b
   have k:=pivotSound mat sy loop w pr.1 bad m i ni a b
   exact ⟨k.le,fun _=>k⟩
 | thin m hi=>
   obtain ⟨e,h⟩:=v;have b:=largeTarget w pr B g extra eg hi m e h
   have k:=thinSound mat w pr.1 bad m b;exact ⟨k.le,fun _=>k⟩
 | price c J=>obtain ⟨hc,sub⟩:=v;have k:0< qval (qRow c J) w:=(pg c hc).2 J sub;exact ⟨k.le,fun _=>k⟩
 | balance m i j a b lo hi=>
   obtain ⟨ne,ni,nj,caseAB,eL,eH,l,h⟩:=v
   have z:=guardTarget w pr B g extra eg lo m eL l
   have t:=largeTarget w pr B g extra eg hi _ eH h
   rw[doubleFull w m i j ne ni nj]at t
   rcases caseAB with ⟨rfl,rfl,edge⟩|⟨ap,bp⟩
   · have k:=HostBalancedPairAdjacent32.sound mat sy loop w pr.1 bad m i j edge ne ni nj z t
     simpa [pmat] using And.intro k.le k
   · have k:=HostBalancedPairScaled32.sound mat sy loop nonneg w pr.1 bad m i j ne ni nj z t a b ap bp
     have e:¬(a=0∧b=0):=by omega
     simpa [pmat,e] using And.intro k.le k
 | inc a b m r=>
   obtain ⟨dis,eq,sa,sb,rr⟩:=v
   have si(S:Finset Site)(hi:H11CoreJan2.Indep S):∀i∈S,∀j∈S,mat i j=0:=by
     intro i iS j jS; simp[mat,WideReservoirRow39.matrix,hi i iS j jS]
   have aa:=H11CoreJan2.alpha w pr a sa;have bb:=H11CoreJan2.alpha w pr b sb
   rw[massEq]at aa bb
   have pp:0<(pq r).1:=by cases r <;> norm_num [pq]
   have qq:0<(pq r).2:=by cases r <;> norm_num [pq]
   have h:=ComplementMask41.sound mat sy w pr.1 pr.2.1 bad _ _ _ dis eq (si _ sa) (si _ sb)
     (by linarith only[aa,pr.2.1]) (by linarith only[bb,pr.2.1]) _ _ pp qq (restBound w pr B g extra eg m r rr)
   exact ⟨h.le,fun _=>h⟩
lemma physicalGood(w:H11CoreJan2.W)(pr:Profile w)(wp:∀i,0< w i)(bad:¬Sol mat w)(B:List R)(g:Good w B)(path:List Choice)(pg:PathGood w path)(extra:List Nat)(eg:ExtraGood w extra)(P:List Phys)(ok:∀p∈P,valid B path extra p):
 PGood w (P.map pmat):=by intro r hr;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hr;exact physical w pr wp bad B g path pg extra eg p (ok p hp)
end H11PhysicalJan2

namespace H11TapeJan2
open Finset H14Moment HostPhysical29 ErdosPhysicalShrink25 ConeLinear40 ConePacked40 ConeClose40 H11PriceJan2 H11GuardsJan2 H11PhysicalJan2
open H11CoreJan2 (R W Profile mat Site)
private abbrev Closed(path:List Choice)(x:List Nat)(iv:List IntGuard):Prop:=
 ∀w:H11CoreJan2.W, Profile w → (∀i,0< w i) → ¬Sol mat w → PathGood w path → ExtraGood w x → IntGood w iv → False
private def ds(t:Nat):QTerm:=(t%4,(t/4)%256,(t/1024)%256,t/262144)
private inductive Mark
 | t(i:Nat)
 | n(i j:Site)
 deriving DecidableEq
private structure Tape where
 sq:List (Array ℤ)
 ph:List Phys
 enc:List Nat
 mark:Mark
private def myTerms(t:Tape):List QTerm:=t.enc.map ds
private def sh(t:Tape):List (Vec 11):=t.sq.map getrow
private def pm(t:Tape):List (PMat 11):=t.ph.map pmat
private def cur (t:Tape) (i:Nat) : QTerm := (myTerms t)[i]?.getD (0,0,0,0)
private def marks (B : List R) (t : Tape) : Prop :=
  match t.mark with
  | .t i =>
    i < (myTerms t).length ∧ 0 < (cur t i).2.2.2 ∧
      flag B (pm t) (cur t i).1 (cur t i).2.1 (cur t i).2.2.1 = true
  | .n i j => qsumTerms B (sh t) (pm t) (myTerms t) i j < 0
private instance (B : List R) (t : Tape) : Decidable (marks B t) := by
  unfold marks; split <;> infer_instance
private def ValidTape(path:List Choice)(x:List Nat)(iv:List IntGuard)(t:Tape):Prop:=
 let B:=ctx path x iv
 (∀p∈t.ph,valid B path x p)∧Check B (sh t) (pm t) (myTerms t)∧marks B t
private instance (path:List Choice)(x:List Nat)(iv:List IntGuard)(t:Tape):Decidable (ValidTape path x iv t):=by unfold ValidTape;infer_instance
theorem sound(path:List Choice)(x:List Nat)(iv:List IntGuard)(t:Tape)(v:ValidTape path x iv t):Closed path x iv:=by
 intro w pr wp bad pg eg ig
 let B:=ctx path x iv
 obtain ⟨phy,chk,ms⟩:=v
 have g:Good w B:=ctxGood w pr wp path x iv pg eg ig
 have pp:=physicalGood w pr wp bad B g path pg x eg t.ph phy
 apply ConeClose40.close w wp B (sh t) (pm t) (myTerms t) g pp chk
 cases em:t.mark with
 | t i=>
   simp only[marks,em]at ms
   obtain ⟨hi,hp,hf⟩:=ms
   have e:cur t i=(myTerms t)[i]:=by simp[cur,hi]
   refine Or.inl ⟨_,?_,hp,hf⟩
   rw[e];exact List.getElem_mem (l:=myTerms t) hi
 | n i j=>simp only[marks,em]at ms;exact Or.inr ⟨i,j,ms⟩
end H11TapeJan2

namespace H11CompactJan2_B2
open Finset H14Moment HostPhysical29 ErdosPhysicalShrink25 ConeLinear40 ConePacked40 ConeClose40 H11PriceJan2 H11GuardsJan2 H11PhysicalJan2 H11TapeJan2
open H11CoreJan2 (Site R Profile mat)

private def i0:List IntGuard:=[]
private def p1:List Choice:=[]
private def x2:List Nat:=[]
private def p3:List Choice:=p1++[⟨680, 7, 2, true⟩]
private def x4:List Nat:=x2++[1302]
private def x5:List Nat:=x2++[745]
private def p6:List Choice:=p3++[⟨340, 11, 0, true⟩]
private def p7:List Choice:=p3++[⟨340, 11, 1, true⟩]
private def p8:List Choice:=p3++[⟨340, 11, 3, true⟩]
private def p9:List Choice:=p6++[⟨1664, 340, 2, true⟩]
private def p10:List Choice:=p6++[⟨1664, 340, 4, true⟩]
private def p11:List Choice:=p6++[⟨1664, 340, 6, true⟩]
private def p12:List Choice:=p6++[⟨1664, 340, 8, true⟩]
private def p13:List Choice:=p12++[⟨680, 1344, 10, true⟩]
private def p14:List Choice:=p12++[⟨680, 1344, 6, true⟩]
private def p15:List Choice:=p12++[⟨680, 1344, 8, true⟩]
private def p16:List Choice:=p14++[⟨1344, 680, 3, true⟩]
private def p17:List Choice:=p14++[⟨1344, 680, 5, true⟩]
private def p18:List Choice:=p14++[⟨1344, 680, 7, true⟩]
private def p19:List Choice:=p14++[⟨1344, 680, 9, true⟩]
private def p20:List Choice:=p15++[⟨1360, 672, 5, true⟩]
private def p21:List Choice:=p15++[⟨1360, 672, 7, true⟩]
private def p22:List Choice:=p15++[⟨1360, 672, 9, true⟩]
private def d0:Tape:=⟨[],[.pivot 15 5 ⟨15, 15, 0, 1, []⟩ ⟨2000, 2000, 2, 1, [⟨48, 1⟩]⟩, .pivot 340 10 ⟨340, 340, 0, 1, []⟩ ⟨683, 683, 2, 1, [⟨28, 1⟩]⟩],[1059884,2115628,1067080,1859628,286768,286772,286784,1597512,548944,286804,811104,811100,524290,524294],.t 0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l0:Closed p9 x2 i0:=sound _ _ _ d0 (by decide +kernel)
private def d1:Tape:=⟨[#[0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0], #[0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0]],[.price ⟨340, 11, 0, true⟩ 3, .price ⟨1664, 340, 4, true⟩ 336, .pivot 47 4 ⟨47, 47, 2, 1, [⟨49, 1⟩]⟩ ⟨1984, 1984, 2, 1, [⟨48, 1⟩]⟩, .pivot 340 10 ⟨340, 340, 0, 1, []⟩ ⟨683, 683, 2, 1, [⟨28, 1⟩]⟩, .pivot 683 10 ⟨683, 683, 2, 1, [⟨28, 1⟩]⟩ ⟨340, 340, 0, 1, []⟩, .inc 15 1792 240 (.half ⟨240, 756, 2, 50, [⟨24, 20⟩, ⟨28, 50⟩, ⟨40, 1⟩]⟩)],[15443951627268,5033793961004,427504453692,9022891640900,3775817336904,2977431575564,3957954993200,28966492593212,7915909962820,48887234584580,11458838552600,11618222104620,8185813426236,9840676069444,1576009753660,2766982374468,139269242908696,11383603228716,72416231452732,22767206428740,558681333764,148871618596,197897789484,342569821208,599638713404,46124279832,70885048369156,40910192689212,18178375730200,55733649458236,23413653554244,8740719820802,4187278540806,36427530240001,75827773440005,22767206426724,10042212376672,23302399615068,2406010060810,4682730700814,2276720640018,2276720640022,6588334129344,30075125810332,52340981809264,30331109425248,15507652657252,393991988320,59744714780768,2635374752,1038916042912],.t 1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l1:Closed p10 x2 i0:=sound _ _ _ d1 (by decide +kernel)
private def d2:Tape:=⟨[#[0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0], #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1)], #[1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0]],[.price ⟨340, 11, 0, true⟩ 3, .price ⟨340, 11, 0, true⟩ 1, .inc 85 1696 266 (.two 8 258), .pivot 63 6 ⟨63, 63, 2, 1, [⟨49, 1⟩]⟩ ⟨1920, 1920, 2, 100, [⟨25, 80⟩, ⟨28, 200⟩, ⟨40, 2⟩, ⟨52, 1⟩]⟩, .pivot 340 10 ⟨340, 340, 0, 1, []⟩ ⟨683, 683, 2, 1, [⟨28, 1⟩]⟩, .pivot 683 10 ⟨683, 683, 2, 1, [⟨28, 1⟩]⟩ ⟨340, 340, 0, 1, []⟩, .pivot 1360 2 ⟨1360, 1360, 0, 1, []⟩ ⟨683, 683, 2, 1, [⟨28, 1⟩]⟩, .thin 1984 ⟨63, 63, 2, 1, [⟨49, 1⟩]⟩],[270584103578668,938920221096976,865757854451756,1349175035840584,336120502049836,492652650847292,2456065618763796,111621869428784,256198123216960,144576253812804,197231514771528,528188042141776,121196081340500,2378790862873624,98011269063724,171032465925168,265125814625332,344187018961980,85323824522308,294354189050952,241243353277516,239422417167444,55849569511484,3325496105398316,2801738684854320,2343309724905532,7525498908740,3431082596790344,1347497151721548,1697586085916752,1536690408691756,139623923751940,376984594062380,55849569524792,15957019894788,88413034292248,8566416648252,351054436811844,220488951448648,8297650375736,10003475386376,27068899053588,28100634923040,2000695119916,201224933432,1590071185472,5920174952524,241140293959682,319697573642246,5248238747648001,387164405760005,678173343744009,1196776488970,174830198482012,59714421417056,83375428730894,281805958676498,51062463528982,484917714616346,1275153874944030],.t 0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l2:Closed p11 x2 i0:=sound _ _ _ d2 (by decide +kernel)
private def d3:Tape:=⟨[#[0, 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0], #[1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0], #[1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0]],[.pivot 15 4 ⟨15, 15, 0, 1, []⟩ ⟨2016, 2016, 2, 1, [⟨68, 1⟩]⟩, .pivot 23 3 ⟨23, 23, 0, 1, []⟩ ⟨2016, 2016, 2, 1, [⟨68, 1⟩]⟩, .pivot 23 8 ⟨23, 23, 0, 1, []⟩ ⟨1768, 1768, 2, 200, [⟨11, 40⟩, ⟨27, 200⟩, ⟨39, 100⟩, ⟨42, 1⟩, ⟨68, 200⟩]⟩, .pivot 27 2 ⟨27, 63, 2, 1, [⟨49, 1⟩]⟩ ⟨2016, 2016, 2, 1, [⟨68, 1⟩]⟩, .pivot 47 7 ⟨47, 63, 2, 1, [⟨49, 1⟩]⟩ ⟨1872, 1904, 2, 200, [⟨23, 80⟩, ⟨28, 200⟩, ⟨40, 2⟩, ⟨49, 100⟩, ⟨52, 1⟩, ⟨68, 200⟩]⟩, .pivot 139 2 ⟨139, 683, 2, 1, [⟨28, 1⟩]⟩ ⟨1904, 1904, 2, 200, [⟨23, 80⟩, ⟨28, 200⟩, ⟨40, 2⟩, ⟨49, 100⟩, ⟨52, 1⟩, ⟨68, 200⟩]⟩, .pivot 171 2 ⟨171, 683, 2, 1, [⟨28, 1⟩]⟩ ⟨1872, 1904, 2, 200, [⟨23, 80⟩, ⟨28, 200⟩, ⟨40, 2⟩, ⟨49, 100⟩, ⟨52, 1⟩, ⟨68, 200⟩]⟩, .pivot 263 4 ⟨263, 359, 2, 5, [⟨11, 4⟩, ⟨14, 2⟩, ⟨17, 2⟩, ⟨23, 2⟩, ⟨28, 5⟩, ⟨49, 5⟩, ⟨68, 15⟩]⟩ ⟨1768, 1768, 2, 200, [⟨11, 40⟩, ⟨27, 200⟩, ⟨39, 100⟩, ⟨42, 1⟩, ⟨68, 200⟩]⟩, .pivot 278 0 ⟨278, 278, 0, 1, []⟩ ⟨1768, 1768, 2, 200, [⟨11, 40⟩, ⟨27, 200⟩, ⟨39, 100⟩, ⟨42, 1⟩, ⟨68, 200⟩]⟩, .pivot 340 10 ⟨340, 340, 0, 1, []⟩ ⟨683, 683, 2, 1, [⟨28, 1⟩]⟩, .pivot 681 10 ⟨681, 683, 2, 1, [⟨28, 1⟩]⟩ ⟨342, 374, 2, 500, [⟨11, 200⟩, ⟨17, 200⟩, ⟨23, 200⟩, ⟨28, 500⟩, ⟨40, 1⟩, ⟨41, 4⟩, ⟨49, 500⟩, ⟨68, 1000⟩]⟩, .pivot 1360 2 ⟨1360, 1360, 0, 1, []⟩ ⟨683, 683, 2, 1, [⟨28, 1⟩]⟩, .pivot 1872 7 ⟨1872, 1904, 2, 200, [⟨23, 80⟩, ⟨28, 200⟩, ⟨40, 2⟩, ⟨49, 100⟩, ⟨52, 1⟩, ⟨68, 200⟩]⟩ ⟨47, 63, 2, 1, [⟨49, 1⟩]⟩],[483377823804,255153685548,77324895300,26628868140,127406458948,841258651692,50493149264,277750766640,90627662920,20498052049932,24571266493456,1022862847008,1996724137012,1883094936640,1207969541196,2388846210132,2748610604,4488013323268,167940234304,17883766784,16541589588,66615813148,62694138916,4869628980,21528880192,5412791380,179264341044,8747797504,27097353252,3089419340,919393348,11736498376704,228767633488,1035834560596,1517579403265,5934945140741,1713720814680,1615454011401,30481987665933,409172466780,405362704386,700731097094,357612912650,1761177501710,20822884370,221775134742,50265587738,310854025246,406986424354,198289915942,377677938730,282261717038,386715615282],.t 0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l3:Closed p16 x2 i0:=sound _ _ _ d3 (by decide +kernel)
private def d4:Tape:=⟨[],[],[1360920,2671656,331832,331836,331844,331856,331860],.t 2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l4:Closed p17 x2 i0:=sound _ _ _ d4 (by decide +kernel)
private def d5:Tape:=⟨[],[.price ⟨340, 11, 0, true⟩ 3, .price ⟨1344, 680, 7, true⟩ 640, .pivot 342 10 ⟨342, 342, 2, 100, [⟨17, 40⟩, ⟨28, 100⟩, ⟨40, 1⟩, ⟨70, 1⟩]⟩ ⟨681, 745, 1, 1, []⟩, .pivot 681 10 ⟨681, 745, 1, 1, []⟩ ⟨342, 342, 2, 100, [⟨17, 40⟩, ⟨28, 100⟩, ⟨40, 1⟩, ⟨70, 1⟩]⟩, .pivot 1760 8 ⟨1760, 1760, 2, 100, [⟨24, 40⟩, ⟨28, 100⟩, ⟨40, 1⟩, ⟨70, 1⟩]⟩ ⟨31, 63, 2, 1, [⟨69, 1⟩]⟩, .inc 15 1792 240 (.two 80 160)],[13383342500884,9546560973868,12387153361964,3182050688056,376101037687824,16643417719876,37861982226448,85571309422652,128572194839576,15757926751276,9686325681200,7572396465220,20532481253436,119813544371216,2071084426300,2113929241672,1414999572508696,66390825398316,240814391324732,18930991132740,474598384684,639432917042200,535333751852,169114391576,7955126741052,109452531772,231435213868,3223096204348,20363319785516,92440467945532,35771551580162,16727974871046,48431628315748,33330812706912,6096043401308,18714502128732,23557664931850,4843162828814,22171625717778,302697676822,3281875133540,46786255337572,398159553632,435068410976,58746942287968],.t 1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l5:Closed p18 x5 i0:=sound _ _ _ d5 (by decide +kernel)
private def d6:Tape:=⟨[#[0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, 0], #[0, 0, 0, 1, 0, 0, (-1), 0, 0, 0, 0], #[1, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0], #[1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0]],[.price ⟨340, 11, 0, true⟩ 3, .price ⟨1664, 340, 8, true⟩ 256, .price ⟨680, 1344, 6, true⟩ 1088, .price ⟨1344, 680, 7, true⟩ 640, .pivot 63 7 ⟨63, 63, 2, 1, [⟨69, 1⟩]⟩ ⟨1856, 1856, 2, 100, [⟨25, 40⟩, ⟨28, 100⟩, ⟨40, 1⟩, ⟨70, 1⟩]⟩, .pivot 87 8 ⟨87, 87, 2, 100, [⟨12, 40⟩, ⟨28, 100⟩, ⟨40, 1⟩, ⟨70, 1⟩]⟩ ⟨1704, 1704, 2, 1, [⟨58, 1⟩]⟩, .pivot 340 10 ⟨340, 340, 0, 1, []⟩ ⟨683, 683, 2, 1, [⟨28, 1⟩]⟩, .pivot 342 10 ⟨342, 342, 2, 100, [⟨17, 40⟩, ⟨28, 100⟩, ⟨40, 1⟩, ⟨70, 1⟩]⟩ ⟨681, 683, 2, 1, [⟨28, 1⟩]⟩, .pivot 683 10 ⟨683, 683, 2, 1, [⟨28, 1⟩]⟩ ⟨340, 340, 0, 1, []⟩, .pivot 1360 2 ⟨1360, 1360, 0, 1, []⟩ ⟨683, 683, 2, 1, [⟨28, 1⟩]⟩, .pivot 1704 0 ⟨1704, 1704, 2, 1, [⟨58, 1⟩]⟩ ⟨342, 342, 2, 100, [⟨17, 40⟩, ⟨28, 100⟩, ⟨40, 1⟩, ⟨70, 1⟩]⟩, .pivot 1760 8 ⟨1760, 1760, 2, 100, [⟨24, 40⟩, ⟨28, 100⟩, ⟨40, 1⟩, ⟨70, 1⟩]⟩ ⟨31, 63, 2, 1, [⟨69, 1⟩]⟩],[238366186924944428,280613243794242576,30334782820858924,193844766813731896,241104711162282000,364798413006456848,709073686306506796,746900801097582652,331239569982769224,11077040870545464,507178883932511276,23074893044146224,48220942232477748,128634632798232636,256456386402082884,50889667347767376,120837405147161616,14069008317834284,2154078991836220,90770405956019284,1034908484501532696,2367296190152732716,443990541074460720,2475733778510671932,266404401564905540,445349180971446344,656379064929513552,9285975340523540,15290252730082328,121650020394032,2215408174156860,9403119616708632,1205523555864620,138463010934860,1995658079031376,18598355533883436,416177742571169852,17378574408760,16265617474657340,916689530650703888,220785242931279904,947709040394319912,449173817340803116,408833907176323124,326814924118505528,195421798190364736,118515319203430402,2769260217630726,48220942232453130,192730259007733774,3037752956289024001,1248271906373632005,2252482643755008009,1122767629451264013,397431602099022944,24519905168588818,44249501359144982,128072088409866266,59980044409241630,31688272102031394,93367451370127398,24680984587796522,104405371380039726],.t 0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l6:Closed p18 x4 i0:=sound _ _ _ d6 (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l7:Closed p18 x2 i0:=by
 intro w pr wp bad pg eg ig
 rcases massSplit w x2 eg 745 with h|h
 · exact l5 w pr wp bad pg h ig
 · exact l6 w pr wp bad pg h ig
private def d8:Tape:=⟨[#[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1)]],[.price ⟨340, 11, 0, true⟩ 1, .price ⟨1664, 340, 8, true⟩ 320, .price ⟨1664, 340, 8, true⟩ 256, .price ⟨680, 1344, 6, true⟩ 1088, .price ⟨1344, 680, 9, true⟩ 512, .pivot 63 8 ⟨63, 63, 2, 1, [⟨69, 1⟩]⟩ ⟨1728, 1728, 2, 100, [⟨22, 20⟩, ⟨23, 20⟩, ⟨28, 100⟩, ⟨40, 1⟩, ⟨50, 1⟩]⟩, .pivot 683 8 ⟨683, 683, 2, 1, [⟨28, 1⟩]⟩ ⟨1108, 1620, 2, 100, [⟨25, 40⟩, ⟨42, 1⟩]⟩, .pivot 1108 8 ⟨1108, 1620, 2, 100, [⟨25, 40⟩, ⟨42, 1⟩]⟩ ⟨683, 683, 2, 1, [⟨28, 1⟩]⟩, .thin 343 ⟨1704, 1704, 2, 1, [⟨58, 1⟩]⟩],[111502439444,25953060908,46784071748,1662275628,349491453972,655360026628,94351943736,36720109632,599070370828,2537126916096,24877232148,29509225836568,2476285390876,39558707965984,16230284029992,74524684372,594972285964,13732455424,30889255940,3408438280,274328495128,16062391324,355164005408,20353688612,125374342184,7659365460,2451875876,109357108,214739004,53782592,20779156496,20779156500,162319420,6096998436,2976193544,248508914712,314172578848,13505469480,11894332464,314121272,3683458124,14348524624,2369068116,63384920104,1184964656,81338452,170509205506,8377335814,19257360394,1826357262,229287133202,32842186753,105609980004,12812550166,5062787098,14048821278,42876272674],.t 1⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l8:Closed p19 x2 i0:=sound _ _ _ d8 (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l9:Closed p14 x2 i0:=by
 intro w pr wp bad pg eg ig
 have sp:SpecOK 1344 680 [3, 5, 7, 9] true:=by decide +kernel
 obtain ⟨p,hp,h⟩:=branch w pr wp bad 1344 680 [3, 5, 7, 9] true sp (by intro e; contradiction) (by intro e; contradiction)
 simp only[List.mem_cons,List.mem_nil_iff,or_false]at hp
 rcases hp with rfl|rfl|rfl|rfl
 · exact l3 w pr wp bad (addPrice w p14 pg _ h) eg ig
 · exact l4 w pr wp bad (addPrice w p14 pg _ h) eg ig
 · exact l7 w pr wp bad (addPrice w p14 pg _ h) eg ig
 · exact l8 w pr wp bad (addPrice w p14 pg _ h) eg ig
private def d10:Tape:=⟨[],[],[1360924,2671656,331832,331836,331848,331852,331860],.t 2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l10:Closed p20 x2 i0:=sound _ _ _ d10 (by decide +kernel)
private def d11:Tape:=⟨[],[.price ⟨340, 11, 0, true⟩ 3, .price ⟨1360, 672, 7, true⟩ 640, .pivot 31 8 ⟨31, 63, 2, 1, [⟨49, 1⟩]⟩ ⟨1760, 1760, 2, 100, [⟨24, 40⟩, ⟨28, 100⟩, ⟨40, 1⟩, ⟨70, 1⟩]⟩, .pivot 63 7 ⟨63, 63, 2, 1, [⟨49, 1⟩]⟩ ⟨1856, 1856, 2, 100, [⟨25, 40⟩, ⟨28, 100⟩, ⟨40, 1⟩, ⟨70, 1⟩]⟩, .pivot 342 10 ⟨342, 342, 2, 100, [⟨17, 40⟩, ⟨28, 100⟩, ⟨40, 1⟩, ⟨70, 1⟩]⟩ ⟨681, 683, 2, 1, [⟨28, 1⟩]⟩, .pivot 681 10 ⟨681, 683, 2, 1, [⟨28, 1⟩]⟩ ⟨342, 342, 2, 100, [⟨17, 40⟩, ⟨28, 100⟩, ⟨40, 1⟩, ⟨70, 1⟩]⟩, .pivot 1704 0 ⟨1704, 1704, 2, 1, [⟨58, 1⟩]⟩ ⟨342, 342, 2, 100, [⟨17, 40⟩, ⟨28, 100⟩, ⟨40, 1⟩, ⟨70, 1⟩]⟩, .pivot 1856 7 ⟨1856, 1856, 2, 100, [⟨25, 40⟩, ⟨28, 100⟩, ⟨40, 1⟩, ⟨70, 1⟩]⟩ ⟨63, 63, 2, 1, [⟨49, 1⟩]⟩],[338794916908,49828343852,17458804780,146014223404,101355371576,336435627020,172700484624,18874385476,59690207248,110509443116,447967414332,167462848580,6417307708,134574267440,298356595772,98571410500,610302713900,17458815028,84934680632,61268320316,17458815040,18260975696,169255920712,51338306644,3822059548688,7226523676696,382088015916,1847145295932,292080873540,30399569936,1887478828,6004188220,1283509308,85170645052,17553233944,10395655228,228993269762,229299978246,336435637348,84226893920,304868253792,33077355612,16680222730,16963338254,9437184018,50677678102,16609443866,7809269790],.t 0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l11:Closed p21 x2 i0:=sound _ _ _ d11 (by decide +kernel)
private def d12:Tape:=⟨[#[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1)]],[.price ⟨340, 11, 0, true⟩ 1, .price ⟨1664, 340, 8, true⟩ 256, .price ⟨680, 1344, 8, true⟩ 1344, .pivot 63 8 ⟨63, 63, 2, 1, [⟨49, 1⟩]⟩ ⟨1728, 1728, 2, 100, [⟨22, 20⟩, ⟨23, 20⟩, ⟨28, 100⟩, ⟨40, 1⟩, ⟨50, 1⟩]⟩, .pivot 683 8 ⟨683, 683, 2, 1, [⟨28, 1⟩]⟩ ⟨1108, 1620, 2, 100, [⟨25, 40⟩, ⟨42, 1⟩]⟩, .pivot 1108 8 ⟨1108, 1620, 2, 100, [⟨25, 40⟩, ⟨42, 1⟩]⟩ ⟨683, 683, 2, 1, [⟨28, 1⟩]⟩, .thin 343 ⟨1704, 1704, 2, 1, [⟨58, 1⟩]⟩],[19735786516,81740708880,2766421036,37676402732,11615619140,35890679824,7649644608,1928091724,246467026964,716399208452,10301237304,108563032128,428785036300,1817745321984,14913964896264,257727426580,480839757848,2159237689372,29161077895200,16943601971240,113546391628,46019670100,419065535500,138453036,15200199680,21059380228,15902483484,283633034272,17518339108,168405017640,156279872,7179904084,175111972872,35956788,839952444,165455952,8792622124,6433067044,36230192,114088004,137215153172,293442493448,267522219040,177577466920,909974584,3452247116,1265704016,2537626708,87892032,190917640194,24768151558,11692408842,4714621566977,34581015656,107465435236,20282109024,2766430296,19234291726,4539285522,877233700886,9463398426],.t 2⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l12:Closed p22 x2 i0:=sound _ _ _ d12 (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l13:Closed p15 x2 i0:=by
 intro w pr wp bad pg eg ig
 have sp:SpecOK 1360 672 [5, 7, 9] true:=by decide +kernel
 obtain ⟨p,hp,h⟩:=branch w pr wp bad 1360 672 [5, 7, 9] true sp (by intro e; contradiction) (by intro e; contradiction)
 simp only[List.mem_cons,List.mem_nil_iff,or_false]at hp
 rcases hp with rfl|rfl|rfl
 · exact l10 w pr wp bad (addPrice w p15 pg _ h) eg ig
 · exact l11 w pr wp bad (addPrice w p15 pg _ h) eg ig
 · exact l12 w pr wp bad (addPrice w p15 pg _ h) eg ig
private def d14:Tape:=⟨[],[.pivot 1360 2 ⟨1360, 1360, 0, 1, []⟩ ⟨683, 683, 2, 1, [⟨28, 1⟩]⟩, .pivot 1696 3 ⟨1696, 1696, 0, 1, []⟩ ⟨343, 343, 2, 1, [⟨59, 1⟩]⟩],[535596,1072172,1073196,1339436,1349676,548960,547932,1073244,262146,262150],.t 0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l14:Closed p13 x2 i0:=sound _ _ _ d14 (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l15:Closed p12 x2 i0:=by
 intro w pr wp bad pg eg ig
 have sp:SpecOK 680 1344 [6, 8, 10] true:=by decide +kernel
 obtain ⟨p,hp,h⟩:=branch w pr wp bad 680 1344 [6, 8, 10] true sp (by intro e; contradiction) (by intro e; contradiction)
 simp only[List.mem_cons,List.mem_nil_iff,or_false]at hp
 rcases hp with rfl|rfl|rfl
 · exact l9 w pr wp bad (addPrice w p12 pg _ h) eg ig
 · exact l13 w pr wp bad (addPrice w p12 pg _ h) eg ig
 · exact l14 w pr wp bad (addPrice w p12 pg _ h) eg ig
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l16:Closed p6 x2 i0:=by
 intro w pr wp bad pg eg ig
 have sp:SpecOK 1664 340 [2, 4, 6, 8] true:=by decide +kernel
 obtain ⟨p,hp,h⟩:=branch w pr wp bad 1664 340 [2, 4, 6, 8] true sp (by intro e; contradiction) (by intro e; contradiction)
 simp only[List.mem_cons,List.mem_nil_iff,or_false]at hp
 rcases hp with rfl|rfl|rfl|rfl
 · exact l0 w pr wp bad (addPrice w p6 pg _ h) eg ig
 · exact l1 w pr wp bad (addPrice w p6 pg _ h) eg ig
 · exact l2 w pr wp bad (addPrice w p6 pg _ h) eg ig
 · exact l15 w pr wp bad (addPrice w p6 pg _ h) eg ig
private def d17:Tape:=⟨[#[0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1)]],[.price ⟨680, 7, 2, true⟩ 7, .price ⟨340, 11, 1, true⟩ 3, .pivot 1360 2 ⟨1360, 1360, 0, 1, []⟩ ⟨683, 683, 2, 1, [⟨28, 1⟩]⟩, .thin 343 ⟨1704, 1704, 2, 1, [⟨39, 1⟩]⟩, .inc 15 1344 688 (.half ⟨688, 948, 2, 50, [⟨24, 20⟩, ⟨28, 50⟩, ⟨40, 1⟩]⟩), .inc 15 1696 336 .one, .balance 85 1 8 1 1 ⟨85, 85, 0, 1, []⟩ ⟨1704, 1704, 2, 1, [⟨39, 1⟩]⟩],[21053148507180,2130771456044,4868643238956,1039858153516,4426039310388,10777492731960,68208484698128,66337064901676,879302302772,6177635195960,5905603644,24832588667980,51264401465388,442603954224,4868643250228,2943577251908,25018255827016,58873243265032,22130196506676,27557321795644,155130242035756,2213019676724,50533792510016,5783829901380,63597224947784,102437680607308,5798593851472,17911819835436,63569841396740,6615817296968,442603971604,247858242636,210236909644,469395046402,4911203876870,6135899750401,9403157708805,55928841858152,49687518275684,40926187642976,40702878702684,87075273597020,16417208425560,23278647246858,25675694080014,1743624601618,615278182422,2102559287400,247858242648,78433528936,30880201470040,37485124022364,203743140278368,1867671142426],.t 0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l17:Closed p7 x2 i0:=sound _ _ _ d17 (by decide +kernel)
private def d18:Tape:=⟨[],[.pivot 1360 2 ⟨1360, 1360, 0, 1, []⟩ ⟨683, 683, 2, 1, [⟨28, 1⟩]⟩, .pivot 1696 3 ⟨1696, 1696, 0, 1, []⟩ ⟨343, 343, 2, 1, [⟨38, 1⟩]⟩],[1059884,1067052,1596460,1597484,2650156,548960,547932,1073244,262146,262150],.t 0⟩
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l18:Closed p8 x2 i0:=sound _ _ _ d18 (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem l19:Closed p3 x2 i0:=by
 intro w pr wp bad pg eg ig
 have sp:SpecOK 340 11 [0, 1, 3] true:=by decide +kernel
 obtain ⟨p,hp,h⟩:=branch w pr wp bad 340 11 [0, 1, 3] true sp (by intro e; contradiction) (by intro e; contradiction)
 simp only[List.mem_cons,List.mem_nil_iff,or_false]at hp
 rcases hp with rfl|rfl|rfl
 · exact l16 w pr wp bad (addPrice w p3 pg _ h) eg ig
 · exact l17 w pr wp bad (addPrice w p3 pg _ h) eg ig
 · exact l18 w pr wp bad (addPrice w p3 pg _ h) eg ig
theorem closed:Closed p3 x2 i0:=l19
end H11CompactJan2_B2

namespace R27HighAlphaJan2
open Finset
open scoped Classical
noncomputable section
private theorem indep_ge_half_sparse {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (I : Finset V) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y) (hIw : 1 / 2 ≤ ∑ z ∈ I, w z) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) ≤ 1 := by
  set α := ∑ z ∈ I, w z
  have hα_pos : 0 < α := by linarith
  have hc0 : 0 ≤ 1 / (2 * α) := by positivity
  have hc1 : 1 / (2 * α) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  refine ⟨fun z => if z ∈ I then (1 / (2 * α)) * w z else 0, ?_, ?_, ?_⟩
  · intro z; dsimp only; split_ifs
    · exact ⟨mul_nonneg hc0 (hw0 z), by nlinarith [hw0 z]⟩
    · exact ⟨le_refl 0, hw0 z⟩
  · rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun z => z ∈ I) = I := by ext z; simp
    rw [hfilt, ← Finset.mul_sum]
    change (1 / (2 * α)) * α = 1 / 2
    have hα_ne : α ≠ 0 := ne_of_gt hα_pos
    field_simp
  · have hzero : (∑ x : V, ∑ y : V,
        if R x y then (if x ∈ I then (1 / (2 * α)) * w x else 0) *
          (if y ∈ I then (1 / (2 * α)) * w y else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hR hx hy
      · exact False.elim (hI x hx y hy hR)
      · ring
      · ring
      · ring
      · rfl
    rw [hzero]; norm_num

theorem continuous_razborov_two_fifths {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z) (hwsum : (∑ z, w z) = 1)
    (I₀ : Finset V) (hI₀ : ∀ x ∈ I₀, ∀ y ∈ I₀, ¬ R x y) (hI₀w : 2 / 5 ≤ ∑ z ∈ I₀, w z) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) ≤ 1 := by
  let indepSet : Finset (Finset V) :=
    Finset.univ.filter (fun S : Finset V => ∀ x ∈ S, ∀ y ∈ S, ¬ R x y)
  have hI₀_mem : I₀ ∈ indepSet := by
    simp only [indepSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hI₀
  obtain ⟨I, hI_mem, hI_max⟩ :=
    Finset.exists_max_image indepSet (fun S => ∑ z ∈ S, w z) ⟨I₀, hI₀_mem⟩
  have hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y := (Finset.mem_filter.mp hI_mem).2
  have hα_max : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ R x y) → (∑ z ∈ S, w z) ≤ ∑ z ∈ I, w z := by
    intro S hS
    exact hI_max S (by simp only [indepSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hS)
  set α := ∑ z ∈ I, w z
  have hα_ge : 2 / 5 ≤ α := le_trans hI₀w (hα_max I₀ hI₀)
  by_cases hα_half : 1 / 2 ≤ α
  · exact indep_ge_half_sparse R w hw0 I hI hα_half
  push Not at hα_half
  set r := 1 / 2 - α with hr_def
  have hr_pos : 0 < r := by linarith
  have h25αr : 25 * (α * r) ≤ 1 := by
    have hsq : 0 ≤ (α - 2 / 5) * (α - 1 / 10) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  let degA : Finset V → V → ℝ := fun A v => ∑ x ∈ A, if R v x then w x else 0
  let R1 : Finset V := (Finset.univ \ I).filter (fun v => α < 2 * degA I v)
  let R0 : Finset V := (Finset.univ \ I).filter (fun v => ¬ (α < 2 * degA I v))
  have hR1_sub : R1 ⊆ Finset.univ \ I := Finset.filter_subset _ _
  have hR0_sub : R0 ⊆ Finset.univ \ I := Finset.filter_subset _ _
  have hdisj_IR1 : Disjoint I R1 :=
    Finset.disjoint_left.mpr fun x hxI hxR1 => (Finset.mem_sdiff.mp (hR1_sub hxR1)).2 hxI
  have hdisj_IR0 : Disjoint I R0 :=
    Finset.disjoint_left.mpr fun x hxI hxR0 => (Finset.mem_sdiff.mp (hR0_sub hxR0)).2 hxI
  have hdisj_R1R0 : Disjoint R1 R0 :=
    Finset.disjoint_left.mpr fun x hx1 hx0 => (Finset.mem_filter.mp hx0).2 (Finset.mem_filter.mp hx1).2
  have hunion_R : R1 ∪ R0 = Finset.univ \ I := by
    ext x; simp only [R1, R0, Finset.mem_union, Finset.mem_filter]; tauto
  have hR1_indep : ∀ u ∈ R1, ∀ v ∈ R1, ¬ R u v := by
    intro u hu v hv huv
    have hu' : α < 2 * degA I u := (Finset.mem_filter.mp hu).2
    have hv' : α < 2 * degA I v := (Finset.mem_filter.mp hv).2
    have hsum_le : degA I u + degA I v ≤ α := by
      dsimp only [degA, α]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hux hvx
      · exact False.elim (hTF u x v hux (hSymm v x hvx) huv)
      · linarith [hw0 x]
      · linarith [hw0 x]
      · linarith [hw0 x]
    linarith
  set m1 := ∑ z ∈ R1, w z
  set m0 := ∑ z ∈ R0, w z
  have hm1_le : m1 ≤ α := hα_max R1 hR1_indep
  set r1 := 1 / 2 - m1 with hr1_def
  have hr1_ge : r ≤ r1 := by linarith
  have hr1_pos : 0 < r1 := by linarith
  have hpart : α + m1 + m0 = 1 := by
    have h1 : m1 + m0 = ∑ z ∈ Finset.univ \ I, w z := by
      rw [← Finset.sum_union hdisj_R1R0, hunion_R]
    have h2 : α + ∑ z ∈ Finset.univ \ I, w z = ∑ z : V, w z := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ I)]
    linarith
  have hm0_eq : m0 = r + r1 := by linarith
  have hm0_pos : 0 < m0 := by linarith
  have hr_le_m0 : r ≤ m0 := by linarith
  have hr1_le_m0 : r1 ≤ m0 := by linarith
  have hmix : ∀ (A B : Finset V), Disjoint A B → (∀ x ∈ A, ∀ y ∈ A, ¬ R x y) →
      ∀ (c : ℝ), 0 ≤ c → c ≤ 1 →
      (∑ z ∈ A, w z) + c * (∑ z ∈ B, w z) = 1 / 2 →
      2 * c * (∑ v ∈ B, w v * degA A v) +
        c ^ 2 * (∑ u ∈ B, ∑ v ∈ B, if R u v then w u * w v else 0) ≤ α * r →
      ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
        25 * (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) ≤ 1 := by
    intro A B hAB hA c hc0 hc1 hsum hcost
    let s : V → ℝ := fun z => if z ∈ A then w z else if z ∈ B then c * w z else 0
    refine ⟨s, ?_, ?_, ?_⟩
    · intro z; dsimp only [s]; split_ifs
      · exact ⟨hw0 z, le_refl _⟩
      · exact ⟨mul_nonneg hc0 (hw0 z), by nlinarith [hw0 z]⟩
      · exact ⟨le_refl 0, hw0 z⟩
    · have hs_supp : ∑ z : V, s z = ∑ z ∈ A ∪ B, s z := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        simp only [Finset.mem_union, not_or] at hz; simp only [s, if_neg hz.1, if_neg hz.2]
      rw [hs_supp, Finset.sum_union hAB]
      have hSA : ∑ z ∈ A, s z = ∑ z ∈ A, w z := Finset.sum_congr rfl fun z hz => by simp only [s, if_pos hz]
      have hSB : ∑ z ∈ B, s z = c * ∑ z ∈ B, w z := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz => ?_
        have hzA : z ∉ A := Finset.disjoint_right.mp hAB hz
        simp only [s, if_neg hzA, if_pos hz]
      rw [hSA, hSB, hsum]
    · have hQ_eq : (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) =
          2 * c * (∑ v ∈ B, w v * degA A v) +
            c ^ 2 * (∑ u ∈ B, ∑ v ∈ B, if R u v then w u * w v else 0) := by
        have hsupp_xy : (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) =
            ∑ x ∈ A ∪ B, ∑ y ∈ A ∪ B, if R x y then s x * s y else 0 := by
          symm; refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
          · intro x hx
            have hx' : x ∉ A ∧ x ∉ B := by simpa [Finset.mem_sdiff, Finset.mem_union, not_or] using hx
            refine Finset.sum_eq_zero fun y _ => by simp only [s, if_neg hx'.1, if_neg hx'.2, zero_mul, ite_self]
          · intro x _
            refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
            simp only [Finset.mem_union, not_or] at hy
            simp only [s, if_neg hy.1, if_neg hy.2, mul_zero, ite_self]
        rw [hsupp_xy, Finset.sum_union hAB]; simp_rw [Finset.sum_union hAB]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hAA : (∑ x ∈ A, ∑ y ∈ A, if R x y then s x * s y else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hA x hx y hy)
        have hBA : (∑ v ∈ B, ∑ x ∈ A, if R v x then s v * s x else 0) =
            c * (∑ v ∈ B, w v * degA A v) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv => ?_
          have hvA : v ∉ A := Finset.disjoint_right.mp hAB hv
          dsimp only [degA]; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [s, if_neg hvA, if_pos hv, if_pos hx]; split_ifs <;> ring
        have hAB_term : (∑ x ∈ A, ∑ v ∈ B, if R x v then s x * s v else 0) =
            c * (∑ v ∈ B, w v * degA A v) := by
          rw [Finset.sum_comm, ← hBA]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => ?_
          by_cases h : R x v
          · rw [if_pos h, if_pos (hSymm x v h), mul_comm]
          · rw [if_neg h, if_neg (fun h' => h (hSymm v x h'))]
        have hBB : (∑ u ∈ B, ∑ v ∈ B, if R u v then s u * s v else 0) =
            c ^ 2 * (∑ u ∈ B, ∑ v ∈ B, if R u v then w u * w v else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv => ?_
          have huA : u ∉ A := Finset.disjoint_right.mp hAB hu
          have hvA : v ∉ A := Finset.disjoint_right.mp hAB hv
          simp only [s, if_neg huA, if_pos hu, if_neg hvA, if_pos hv]; split_ifs <;> ring
        rw [hAA, hAB_term, hBA, hBB]; ring
      rw [hQ_eq]; linarith
  let indepR0 : Finset (Finset V) :=
    R0.powerset.filter (fun S : Finset V => ∀ x ∈ S, ∀ y ∈ S, ¬ R x y)
  have hempty_mem : (∅ : Finset V) ∈ indepR0 := by
    simp only [indepR0, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset _, by simp⟩
  obtain ⟨J, hJ_mem, hJ_max⟩ :=
    Finset.exists_max_image indepR0 (fun S => ∑ z ∈ S, w z) ⟨∅, hempty_mem⟩
  have hJ_sub : J ⊆ R0 := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
  have hJ_indep : ∀ x ∈ J, ∀ y ∈ J, ¬ R x y := (Finset.mem_filter.mp hJ_mem).2
  set β := ∑ z ∈ J, w z
  by_cases hrβ : r ≤ β
  · have hβ_pos : 0 < β := by linarith
    have hc0 : 0 ≤ r / β := div_nonneg (le_of_lt hr_pos) (le_of_lt hβ_pos)
    have hc1 : r / β ≤ 1 := (div_le_one hβ_pos).mpr hrβ
    have hdisj_IJ : Disjoint I J := Finset.disjoint_of_subset_right hJ_sub hdisj_IR0
    have hsum_IJ : α + (r / β) * β = 1 / 2 := by
      have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos; field_simp; linarith
    have hJJ_zero : (∑ u ∈ J, ∑ v ∈ J, if R u v then w u * w v else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => if_neg (hJ_indep u hu v hv)
    have hIJ_cost : 2 * (r / β) * (∑ v ∈ J, w v * degA I v) +
        (r / β) ^ 2 * (∑ u ∈ J, ∑ v ∈ J, if R u v then w u * w v else 0) ≤ α * r := by
      rw [hJJ_zero, mul_zero, add_zero]
      have hdeg_le : 2 * (∑ v ∈ J, w v * degA I v) ≤ β * α := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun v hv => ?_
        have h2d : 2 * degA I v ≤ α := by have := (Finset.mem_filter.mp (hJ_sub hv)).2; linarith
        nlinarith [hw0 v]
      have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
      have h1 : 2 * (r / β) * (∑ v ∈ J, w v * degA I v) = (r / β) * (2 * (∑ v ∈ J, w v * degA I v)) := by ring
      rw [h1]
      calc (r / β) * (2 * (∑ v ∈ J, w v * degA I v))
          ≤ (r / β) * (β * α) := mul_le_mul_of_nonneg_left hdeg_le hc0
        _ = α * r := by field_simp
    exact hmix I J hdisj_IJ hI (r / β) hc0 hc1 hsum_IJ hIJ_cost
  · push Not at hrβ
    set e1 := ∑ v ∈ R0, w v * degA I v
    set e2 := ∑ v ∈ R0, w v * degA R1 v
    set d0 := ∑ u ∈ R0, ∑ v ∈ R0, if R u v then w u * w v else 0
    have hF1 : e1 + e2 + d0 ≤ m0 * α := by
      have hd0_eq : d0 = ∑ v ∈ R0, w v * degA R0 v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [degA]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_; split_ifs <;> ring
      rw [hd0_eq]; dsimp only [e1, e2, m0]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun v _ => ?_
      have htot : degA I v + degA R1 v + degA R0 v ≤ α := by
        dsimp only [degA]
        rw [add_assoc, ← Finset.sum_union hdisj_R1R0, hunion_R,
            ← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.subset_univ I), ← Finset.sum_filter]
        refine hα_max (Finset.univ.filter (R v)) fun x hx y hy hxy => ?_
        exact hTF x v y (hSymm v x (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hy).2 hxy
      nlinarith [hw0 v]
    have hF2 : e1 ≤ α * r := by
      have he1_swap : e1 = ∑ x ∈ I, w x * (∑ v ∈ R0.filter (R x), w v) := by
        dsimp only [e1, degA]
        have h1 : (∑ v ∈ R0, w v * ∑ x ∈ I, if R v x then w x else 0) =
            ∑ v ∈ R0, ∑ x ∈ I, if R v x then w v * w x else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring
        rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter (s := R0)]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : R v x
        · rw [if_pos h, if_pos (hSymm v x h), mul_comm]
        · rw [if_neg h, if_neg (fun h' => h (hSymm x v h'))]
      rw [he1_swap]; dsimp only [α]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      have hNx_mem : R0.filter (R x) ∈ indepR0 := by
        simp only [indepR0, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.filter_subset _ _, fun u hu v hv huv => ?_⟩
        exact hTF u x v (hSymm x u hu.2) hv.2 huv
      have hNx_le : (∑ v ∈ R0.filter (R x), w v) ≤ r := le_trans (hJ_max _ hNx_mem) (le_of_lt hrβ)
      exact mul_le_mul_of_nonneg_left hNx_le (hw0 x)
    by_cases hcost1 : 2 * (r / m0) * e1 + (r / m0) ^ 2 * d0 ≤ α * r
    · have hsum1 : α + (r / m0) * m0 = 1 / 2 := by have hm0_ne : m0 ≠ 0 := ne_of_gt hm0_pos; field_simp; linarith
      exact hmix I R0 hdisj_IR0 hI (r / m0) (div_nonneg (le_of_lt hr_pos) (le_of_lt hm0_pos))
        ((div_le_one hm0_pos).mpr hr_le_m0) hsum1 hcost1
    by_cases hcost2 : 2 * (r1 / m0) * e2 + (r1 / m0) ^ 2 * d0 ≤ α * r
    · have hsum2 : m1 + (r1 / m0) * m0 = 1 / 2 := by have hm0_ne : m0 ≠ 0 := ne_of_gt hm0_pos; field_simp; linarith
      exact hmix R1 R0 hdisj_R1R0 hR1_indep (r1 / m0) (div_nonneg (le_of_lt hr1_pos) (le_of_lt hm0_pos))
        ((div_le_one hm0_pos).mpr hr1_le_m0) hsum2 hcost2
    push Not at hcost1 hcost2
    have hm0_ne : m0 ≠ 0 := ne_of_gt hm0_pos
    have hF3 : α * m0 ^ 2 < 2 * m0 * e1 + r * d0 := by
      have hm : α * r * m0 ^ 2 < (2 * (r / m0) * e1 + (r / m0) ^ 2 * d0) * m0 ^ 2 :=
        mul_lt_mul_of_pos_right hcost1 (pow_pos hm0_pos 2)
      have hsimp : (2 * (r / m0) * e1 + (r / m0) ^ 2 * d0) * m0 ^ 2 = r * (2 * m0 * e1 + r * d0) := by field_simp
      rw [hsimp] at hm; nlinarith
    have hF4 : α * r * m0 ^ 2 < 2 * r1 * m0 * e2 + r1 ^ 2 * d0 := by
      have hm : α * r * m0 ^ 2 < (2 * (r1 / m0) * e2 + (r1 / m0) ^ 2 * d0) * m0 ^ 2 :=
        mul_lt_mul_of_pos_right hcost2 (pow_pos hm0_pos 2)
      have hsimp : (2 * (r1 / m0) * e2 + (r1 / m0) ^ 2 * d0) * m0 ^ 2 = 2 * r1 * m0 * e2 + r1 ^ 2 * d0 := by field_simp
      linarith
    have hcomb :
        (r1 * (2 * r + r1)) * (2 * m0 * e1 + r * d0 - α * m0 ^ 2) +
        r * (2 * r1 * m0 * e2 + r1 ^ 2 * d0 - α * r * m0 ^ 2) +
        (2 * r * r1 * m0) * (m0 * α - e1 - e2 - d0) +
        (2 * r1 * m0 ^ 2) * (α * r - e1) =
        -(α * m0 ^ 2 * (r1 - r) ^ 2) := by rw [hm0_eq]; ring
    have ht1 : 0 < (r1 * (2 * r + r1)) * (2 * m0 * e1 + r * d0 - α * m0 ^ 2) :=
      mul_pos (mul_pos hr1_pos (add_pos (mul_pos zero_lt_two hr_pos) hr1_pos)) (sub_pos.mpr hF3)
    have ht2 : 0 < r * (2 * r1 * m0 * e2 + r1 ^ 2 * d0 - α * r * m0 ^ 2) :=
      mul_pos hr_pos (sub_pos.mpr hF4)
    have ht3 : 0 ≤ (2 * r * r1 * m0) * (m0 * α - e1 - e2 - d0) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_of_lt hr_pos)) (le_of_lt hr1_pos)) (le_of_lt hm0_pos)) (by linarith [hF1])
    have ht4 : 0 ≤ (2 * r1 * m0 ^ 2) * (α * r - e1) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_of_lt hr1_pos)) (sq_nonneg m0)) (sub_nonneg.mpr hF2)
    have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) hα_ge
    have hrhs : -(α * m0 ^ 2 * (r1 - r) ^ 2) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg (mul_nonneg (le_of_lt hα_pos) (sq_nonneg m0)) (sq_nonneg (r1 - r)))
    linarith [hcomb, ht1, ht2, ht3, ht4, hrhs]


end
end R27HighAlphaJan2

namespace HalfContinuityJan2
open Finset Filter Topology
variable {ι : Type} [Fintype ι]
private def total (w : ι → ℝ) : ℝ := ∑ i, w i
private def energy (A : ι → ι → ℤ) (w : ι → ℝ) : ℝ := ∑ i, ∑ j, (A i j : ℝ) * w i * w j
private def feasible (A : ι → ι → ℤ) (w : ι → ℝ) : Prop :=
  ∃ x : ι → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧ total x = total w / 2 ∧
   25 * energy A x ≤ (total w)^2
/-- Homogeneous weighted halves extend to arbitrary zero fibres by compactness;
the matrix need not be symmetric.  The subsequence is used only to prove
existence, not to assert an approximate numerical certificate. -/
theorem of_positive (A : ι → ι → ℤ)
 (h : ∀ w : ι → ℝ, (∀ i, 0 < w i) → feasible A w)
 (w : ι → ℝ) (nn : ∀ i, 0 ≤ w i) : feasible A w := by
 classical
 let u (k : ℕ) (i : ι) : ℝ := w i + 1 / ((k : ℝ) + 1)
 have up (k : ℕ) (i : ι) : 0 < u k i := add_pos_of_nonneg_of_pos (nn i) (by positivity)
 choose x box sz pay using fun k => h (u k) (up k)
 let B : Set (ι → ℝ) := Set.Icc (fun _ => 0) (fun i => w i + 1)
 have mem (k : ℕ) : x k ∈ B := by
  constructor
  · intro j; exact (box k j).1
  · intro j; refine (box k j).2.trans ?_; dsimp [u]
    have q : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
 obtain ⟨y, ym, φ, strict, lim⟩ := (isCompact_Icc : IsCompact B).tendsto_subseq mem
 have eps : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat
 have ul : Tendsto (u ∘ φ) atTop (𝓝 w) := by
  apply tendsto_pi_nhds.mpr; intro i
  have t := (tendsto_const_nhds (x := w i)).add (eps.comp strict.tendsto_atTop)
  simpa [u, Function.comp_def] using t
 have ct : Continuous (total (ι:=ι)) := by unfold total; fun_prop
 have ce : Continuous (energy A) := by unfold energy; fun_prop
 have tl := ct.continuousAt.tendsto.comp lim
 have tr := ct.continuousAt.tendsto.comp ul
 refine ⟨y, ?_, ?_, ?_⟩
 · intro i
   exact ⟨ym.1 i, le_of_tendsto_of_tendsto' ((tendsto_pi_nhds.mp lim) i)
     ((tendsto_pi_nhds.mp ul) i) (fun k => (box (φ k) i).2)⟩
 · apply le_antisymm
   · exact le_of_tendsto_of_tendsto' tl (tr.div_const 2) (fun k => (sz (φ k)).le)
   · exact le_of_tendsto_of_tendsto' (tr.div_const 2) tl (fun k => (sz (φ k)).ge)
 · exact le_of_tendsto_of_tendsto' ((ce.continuousAt.tendsto.comp lim).const_mul 25)
    (tr.pow 2) (fun k => pay (φ k))
end HalfContinuityJan2

/- Real-valued extension of merged @bigdegenenergy/#260573 rounding,
 adapted from the Apache-2.0 OMA pentagon-edit proof. -/
namespace ErdosRealHalfRound29
open Finset SimpleGraph
open scoped Classical
section Count
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Twice the number of edges of the induced graph on S is the sum of degrees inside S.
omit [Fintype V] [DecidableEq V] in
lemma two_mul_induce (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
  classical
  set H := G.induce (S : Set V)
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun v => ?_
  simp only [Equiv.refl_apply]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype] at hw
    exact mem_filter.mpr ⟨by simp, hw⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    refine ⟨⟨w, by simp [hwS]⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj
end Count
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) {a b : V} (hab : a ≠ b) (t : ℝ) :
    let xt : V → ℝ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℝ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℝ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℝ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℝ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℝ) = (k : ℝ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℝ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℝ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℝ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℝ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℝ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℝ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℝ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) < (1 : ℝ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℝ := min (x a) (1 - x b)
      let d2 : ℝ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℝ → (V → ℝ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℝ, ∑ v : V, step t v = (k : ℝ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℝ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℝ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℝ → ℝ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℝ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℝ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (L:ℝ) (hL:0≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℝ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤ L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℝ)*((Fintype.card V/2:ℕ):ℝ)≤(Fintype.card V:ℝ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℝ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=two_mul_induce G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℝ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℝ := (k : ℝ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℝ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℝ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℝ)*((G.induce (S:Set V)).edgeSet.ncard:ℝ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ):=by
      exact_mod_cast two_mul_induce G S
    linarith [hSQ,hy_edge,hedge]

end ErdosRealHalfRound29

namespace ErdosRealGraphTemplate29
open Finset SimpleGraph
open scoped Classical
variable {V W:Type} [Fintype V] [Fintype W] [DecidableEq W]
private noncomputable def fibreMass(C:V→ W)(f:V→ℝ)(i:W):ℝ:=∑v:V,if C v=i then f v else 0
lemma massSum(C:V→ W)(f:V→ℝ):∑i:W,fibreMass C f i=∑v:V,f v:=by unfold fibreMass;rw[sum_comm];simp
lemma modelFubini(near:W→ W→ Bool)(C:V→ W)(f:V→ℝ):
 (∑u:V,∑v:V,if near (C u) (C v)=true then f u*f v else 0)=∑i:W,∑j:W,if near i j=true then fibreMass C f i*fibreMass C f j else 0:=by
 have one(u:V):(∑v:V,if near (C u) (C v)=true then f u*f v else 0)=∑j:W,if near (C u) j=true then f u*fibreMass C f j else 0:=by
  have t(v:V):(if near (C u) (C v)=true then f u*f v else 0)=∑j:W,if C v=j then (if near (C u) j=true then f u*f v else 0) else 0:=by simp
  simp_rw[t];rw[sum_comm];apply sum_congr rfl;intro j _;unfold fibreMass
  by_cases e:near (C u) j=true
  · simp only[e,if_true,mul_sum];apply sum_congr rfl;intro v _;by_cases he:C v=j <;> simp[he]
  · simp[e]
 simp_rw[one];rw[sum_comm]
 have two(j:W):(∑u:V,if near (C u) j=true then f u*fibreMass C f j else 0)=∑i:W,if near i j=true then fibreMass C f i*fibreMass C f j else 0:=by
  have t(u:V):(if near (C u) j=true then f u*fibreMass C f j else 0)=∑i:W,if C u=i then (if near i j=true then f u*fibreMass C f j else 0) else 0:=by simp
  simp_rw[t];rw[sum_comm];apply sum_congr rfl;intro i _;unfold fibreMass
  by_cases e:near i j=true
  · simp only[e,if_true,sum_mul];apply sum_congr rfl;intro u _;by_cases he:C u=i <;> simp[he]
  · simp[e]
 simp_rw[two];rw[sum_comm]

private noncomputable def weights(C:V→ W)(i:W):ℝ:=((univ.filter fun v=>C v=i).card:ℝ)
omit [Fintype W] in
lemma weightsEq(C:V→ W)(i:W):weights C i=fibreMass C (fun _=>1) i:=by unfold weights fibreMass;rw[←sum_filter];simp
omit [Fintype W] in
lemma weightsNN(C:V→ W)(i:W):0≤ weights C i:=Nat.cast_nonneg _
lemma weightsTotal(C:V→ W):(∑i,weights C i)=Fintype.card V:=by simp_rw[weightsEq];rw[massSum];simp
omit [Fintype W] in
lemma weightsPos(C:V→ W)(v:V):0< weights C (C v):=by
 unfold weights;exact_mod_cast (Finset.card_pos.mpr ⟨v,by simp⟩)

private def goal(G:SimpleGraph V):Prop:=∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2
set_option maxHeartbeats 3000000 in
theorem realize(G:SimpleGraph V)(C:V→ W)(H:W→ W→ Bool)
 (map:∀u v,G.Adj u v→ H (C u) (C v)=true)(x:W→ℝ)(box:∀i,0≤ x i∧x i≤ weights C i)
 (sz:∑i,x i=(∑i,weights C i)/2)
 (cost:25*(∑i,∑j,if H i j=true then x i*x j else 0)≤(∑i,weights C i)^2):goal G:=by
 classical
 let f:V→ℝ:=fun v=>x (C v)/weights C (C v)
 have fb(v:V):0≤ f v∧f v≤1:=⟨div_nonneg (box _).1 (weightsNN C _),(div_le_one₀ (weightsPos C v)).mpr (box _).2⟩
 have fm(i:W):fibreMass C f i=x i:=by
  unfold fibreMass f;have e(v:V):(if C v=i then x (C v)/weights C (C v) else 0)=(if C v=i then x i/weights C i else 0):=by split_ifs with h <;> simp[h]
  simp_rw[e];rw[←sum_filter,sum_const,nsmul_eq_mul];change weights C i*(x i/weights C i)=x i
  by_cases z:weights C i=0
  · have x0:x i=0:=le_antisymm (z ▸ (box i).2) (box i).1;simp[z,x0]
  · field_simp
 have mass:(∑v,f v)=(Fintype.card V:ℝ)/2:=by rw[←massSum C f];simp_rw[fm];rw[sz,weightsTotal]
 have cost' : (∑u:V,∑v:V,if G.Adj u v then f u*f v else 0)≤(Fintype.card V:ℝ)^2/25:=by
  have t(u v:V):(if G.Adj u v then f u*f v else 0)≤(if H (C u) (C v)=true then f u*f v else 0):=by
   by_cases e:G.Adj u v
   · rw[if_pos e,if_pos (map u v e)]
   · rw[if_neg e];split_ifs
     · exact mul_nonneg (fb u).1 (fb v).1
     · exact le_rfl
  have le:=sum_le_sum (fun u (_:u∈(univ:Finset V))=>sum_le_sum (fun v (_:v∈(univ:Finset V))=>t u v))
  rw[modelFubini H C f]at le;simp_rw[fm]at le;rw[weightsTotal]at cost;linarith only[le,cost]
 obtain ⟨S,hs,he⟩:=ErdosRealHalfRound29.round_to G f ((Fintype.card V:ℝ)^2/50) (by positivity) fb mass.ge (by linarith only[cost'])
 refine ⟨S,hs,?_⟩;have c:(50:ℝ)*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V:ℝ)^2:=by linarith only[he]
 exact_mod_cast c
end ErdosRealGraphTemplate29

namespace H11ModelJan2
open Finset SimpleGraph H14Moment ErdosPhysicalShrink25 H11CoreJan2
open scoped Classical
lemma qeq (x:W) : qval mat x=∑i,∑j,if adj i j=true then x i*x j else 0:=by
 unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 cases e:adj i j <;> simp [mat,WideReservoirRow39.matrix,e]
lemma scaled (x:W)(t:ℝ):qval mat (fun i=>t*x i)=t^2*qval mat x:=by
 unfold qval;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
theorem big (w:W)(nn:∀i,0≤ w i)(tp:0< totalW w)(I:Finset Site)(ind:Indep I)
 (cap:2*totalW w ≤ 5*(∑i∈I,w i)):Sol mat w:=by
 let T:=totalW w
 let y:W:=fun i=> w i / T
 have yn(i:Site):0≤ y i:=div_nonneg (nn i) tp.le
 have ys:(∑i,y i)=1:=by unfold y;rw[←sum_div];exact div_self tp.ne'
 have ic: (2:ℝ)/5 ≤∑i∈I,y i:=by unfold y;rw[←sum_div];apply (le_div_iff₀ tp).mpr;linarith
 let R:Site→ Site→ Prop:=fun i j=>adj i j=true
 have sy':∀i j,R i j→ R j i:=by intro i j h; change adj j i=true;rw[syB];exact h
 have tri':∀i j k,R i j→ R j k→¬R i k:=by
  intro i j k ij jk ik
  have ji : adj j i=true := sy' i j ij
  have e:=triB j i k ji jk
  change adj i k=true at ik
  rw[e]at ik;contradiction
 have si:∀i∈I,∀j∈I,¬R i j:=by intro i hi j hj;change ¬adj i j=true;rw[ind i hi j hj];decide
 obtain ⟨x,box,mass,cost⟩:=R27HighAlphaJan2.continuous_razborov_two_fifths R sy' tri' y yn ys I si ic
 refine ⟨fun i=>T*x i,?_,?_,?_⟩
 · intro i;refine ⟨mul_nonneg tp.le (box i).1,?_⟩
   have h:= (le_div_iff₀ tp).mp (box i).2
   simpa [mul_comm] using h
 · unfold totalW;rw[←mul_sum,mass];change T*(1/2)=T/2;ring
 · rw[scaled];have p:25*qval mat x≤1:=by rw[qeq];exact cost
   nlinarith only[mul_le_mul_of_nonneg_left p (sq_nonneg T)]
private def permCode(p:Fin 4)(i:Site):Site:=((#[
  #[0,1,2,3,4,5,6,7,8,9,10],
  #[0,1,3,2,5,4,7,6,9,8,10],
  #[1,0,2,3,4,5,8,9,6,7,10],
  #[1,0,3,2,5,4,9,8,7,6,10]]:Array (Array Site))[p.val]?.getD #[])[i.val]?.getD 0
lemma inv:∀p i,permCode p (permCode p i)=i:=by decide +kernel
lemma au:∀p i j,adj (permCode p i) (permCode p j)=adj i j:=by decide +kernel
private def equiv (p:Fin 4):Equiv.Perm Site:=⟨permCode p,permCode p,inv p,inv p⟩
lemma massEquiv(p:Fin 4)(x:W):totalW (fun i=>x (equiv p i))=totalW x := Equiv.sum_comp (equiv p) x
lemma costEquiv(p:Fin 4)(x:W):qval mat (fun i=>x (equiv p i))=qval mat x:=by
 rw[qeq,qeq]
 conv_rhs => rw[←Equiv.sum_comp (equiv p) (fun i=>∑j,if adj i j=true then x i*x j else 0)]
 apply sum_congr rfl;intro i _
 conv_rhs=>rw[←Equiv.sum_comp (equiv p) (fun j=>if adj (equiv p i) j=true then x (equiv p i)*x j else 0)]
 apply sum_congr rfl;intro j _;change _=(if adj (permCode p i) (permCode p j)=true then _ else _);rw[au]
lemma back(p:Fin 4)(w:W)(h:Sol mat (fun i=>w (equiv p i))):Sol mat w:=by
 obtain ⟨x,b,m,e⟩:=h;refine ⟨fun i=>x (equiv p i),?_,?_,?_⟩
 · intro i; have k:=b (equiv p i);change 0≤ x (permCode p i) ∧ x (permCode p i)≤ w (permCode p (permCode p i)) at k;rw[inv]at k;exact k
 · rw[massEquiv,m,massEquiv]
 · rw[costEquiv];rwa[massEquiv]at e
theorem all
 (atlas:∀w:W,Profile w → (∀i,0< w i) → Sol mat w) (w:W)(nn:∀i,0≤ w i):Sol mat w:=by
 apply HalfContinuityJan2.of_positive mat _ w nn
 intro z zp
 have ordered:∃p:Fin 4,z (equiv p 1)≤ z (equiv p 0) ∧ z (equiv p 3)≤ z (equiv p 2):=by
  rcases le_total (z 1) (z 0) with a|a <;> rcases le_total (z 3) (z 2) with b|b
  · exact ⟨0,a,b⟩
  · exact ⟨1,a,b⟩
  · exact ⟨2,a,b⟩
  · exact ⟨3,a,b⟩
 obtain ⟨p,h1,h2⟩:=ordered
 apply back p
 let u:W:=fun i=>z (equiv p i)
 have up(i:Site):0< u i:=zp _
 have tp:0< totalW u:=sum_pos (fun i _=>up i) univ_nonempty
 by_contra bad
 have cap(I:Finset Site)(ii:Indep I):5*(∑i∈I,u i)<2*totalW u:=by
  by_contra! oo;exact bad (big u (fun i=>(up i).le) tp I ii oo)
 exact bad (atlas u ⟨fun i=>(up i).le,tp,cap,h1,h2⟩ up)
theorem finite (atlas:∀w:W,Profile w → (∀i,0< w i) → Sol mat w)
 {V:Type} [Fintype V] (G:SimpleGraph V)(c:V→ Site)(hm:∀u v,G.Adj u v → adj (c u) (c v)=true):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 let w:=ErdosRealGraphTemplate29.weights c
 obtain ⟨x,b,s,e⟩:=all atlas w (ErdosRealGraphTemplate29.weightsNN c)
 rw[qeq]at e
 exact ErdosRealGraphTemplate29.realize G c adj hm x b s e
end H11ModelJan2

namespace HalfContinuityJan2
open Finset Filter Topology
variable {ι:Type} [Fintype ι]
theorem of_positive_open (A : ι → ι → ℤ)
 (O : Set (ι → ℝ)) (op : IsOpen O)
 (h : ∀ w : ι → ℝ, (∀ i, 0 < w i) → w ∈ O → feasible A w)
 (w : ι → ℝ) (nn : ∀ i, 0 ≤ w i) (hw : w ∈ O) : feasible A w := by
 classical
 let v (k : ℕ) (i : ι) : ℝ := w i + 1 / ((k : ℝ) + 1)
 have eps : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat
 have vl : Tendsto v atTop (𝓝 w) := by
  apply tendsto_pi_nhds.mpr; intro i
  simpa [v] using (tendsto_const_nhds (x := w i)).add eps
 obtain ⟨K,hK⟩:=eventually_atTop.1 (vl.eventually (op.mem_nhds hw))
 let u (k : ℕ) := v (k+K)
 have up (k : ℕ) (i : ι) : 0 < u k i := add_pos_of_nonneg_of_pos (nn i) (by positivity)
 choose x box sz pay using fun k => h (u k) (up k) (hK (k+K) (by omega))
 let B : Set (ι → ℝ) := Set.Icc (fun _ => 0) (fun i => w i + 1)
 have mem (k : ℕ) : x k ∈ B := by
  constructor
  · intro j; exact (box k j).1
  · intro j; refine (box k j).2.trans ?_; dsimp only [u,v]
    have q : 1 / (((k+K : ℕ) : ℝ) + 1) ≤ 1 := (div_le_one₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (k+K)])
    linarith
 obtain ⟨y, ym, φ, strict, lim⟩ := (isCompact_Icc : IsCompact B).tendsto_subseq mem
 have ul : Tendsto (u ∘ φ) atTop (𝓝 w) := by
  have shift : Tendsto (fun k : ℕ => k+K) atTop atTop := by
   apply tendsto_atTop.2; intro n; filter_upwards [eventually_ge_atTop n] with k hk; omega
  exact vl.comp (shift.comp strict.tendsto_atTop)
 have ct : Continuous (total (ι:=ι)) := by unfold total; fun_prop
 have ce : Continuous (energy A) := by unfold energy; fun_prop
 have tl := ct.continuousAt.tendsto.comp lim
 have tr := ct.continuousAt.tendsto.comp ul
 refine ⟨y, ?_, ?_, ?_⟩
 · intro i
   exact ⟨ym.1 i, le_of_tendsto_of_tendsto' ((tendsto_pi_nhds.mp lim) i)
     ((tendsto_pi_nhds.mp ul) i) (fun k => (box (φ k) i).2)⟩
 · apply le_antisymm
   · exact le_of_tendsto_of_tendsto' tl (tr.div_const 2) (fun k => (sz (φ k)).le)
   · exact le_of_tendsto_of_tendsto' (tr.div_const 2) tl (fun k => (sz (φ k)).ge)
 · exact le_of_tendsto_of_tendsto' ((ce.continuousAt.tendsto.comp lim).const_mul 25)
    (tr.pow 2) (fun k => pay (φ k))
end HalfContinuityJan2

namespace H11PentSourceJan2
open Finset SimpleGraph
open scoped Classical
section Count
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Twice the number of edges of the induced graph on S is the sum of degrees inside S.
lemma two_mul_induce (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
  classical
  set H := G.induce (S : Set V)
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun v => ?_
  simp only [Equiv.refl_apply]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype] at hw
    exact mem_filter.mpr ⟨by simp, hw⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    refine ⟨⟨w, by simp [hwS]⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj
end Count
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) {a b : V} (hab : a ≠ b) (t : ℚ) :
    let xt : V → ℚ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℚ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℚ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℚ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℚ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℚ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℚ) = (k : ℚ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℚ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℚ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℚ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℚ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℚ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℚ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℚ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℚ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℚ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℚ) < (1 : ℚ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℚ := min (x a) (1 - x b)
      let d2 : ℚ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℚ → (V → ℚ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℚ, ∑ v : V, step t v = (k : ℚ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℚ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℚ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℚ → ℚ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℚ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℚ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℚ) (L:ℚ) (hL:0≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℚ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℚ)*((Fintype.card V/2:ℕ):ℚ)≤(Fintype.card V:ℚ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℚ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=two_mul_induce G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℚ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℚ := (k : ℚ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℚ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℚ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℚ)*((G.induce (S:Set V)).edgeSet.ncard:ℚ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℚ):=by
      exact_mod_cast two_mul_induce G S
    linarith [hSQ,hy_edge,hedge]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sum_guard {V:Type} [Fintype V] [DecidableEq V] (S:Finset V)(f:V→ℚ):
    (∑x:V,if x∈S then f x else 0)=∑x∈S,f x :=by
  simpa only [filter_mem_eq_inter,univ_inter] using (sum_filter (s:=(univ:Finset V)) (fun x=>x∈S) f).symm

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sum_mark :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := by
  intro mark
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @H11PentSourceJan2.sum_guard
  have sum_mark {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) : (∑x:V,mark S x)=(S.card:ℚ) :=by
    rw[show (∑x:V,mark S x)=(∑x:V,if x∈S then (1:ℚ) else 0) by rfl,sum_guard];simp
  exact @sum_mark

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem symmetric :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := by
  intro energy
  have symmetric {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ):
      energy G f g=energy G g f:=by
    unfold energy;rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e,e.symm,mul_comm]
    · have ne:¬G.Adj y x:=fun h=>e h.symm
      simp[e,ne]
  exact @symmetric

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem linR :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := by
  intro energy
  have linR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g h:V→ℚ)(s:ℚ):
      energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h :=by
    unfold energy;rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro x _
    rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e];ring
    · simp[e]
  exact @linR

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem quadratic :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
    energy G f f+2*s*energy G f g+s^2*energy G g g := by
  intro energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @H11PentSourceJan2.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @H11PentSourceJan2.linR
  have quadratic {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
    energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
      energy G f f+2*s*energy G f g+s^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>f x+s*g x) h=energy G f h+s*energy G g h:=by
      calc _=energy G h (fun x=>f x+s*g x):=symmetric G _ _
           _=_:=by rw[linR,symmetric G h f,symmetric G h g]
    rw[linR,left f,left g,symmetric G g f];ring
  exact @quadratic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem count :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := by
  intro mark energy
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @H11PentSourceJan2.sum_guard
  have count {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
      energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) :=by
    have one (x:V):(∑y:V,if G.Adj x y then mark T y else 0)=(#(T.filter (G.Adj x)):ℚ):=by
      calc _ = ∑y:V,if y∈T then (if G.Adj x y then (1:ℚ) else 0) else 0 := by
            apply sum_congr rfl;intro y _;by_cases e:G.Adj x y <;> by_cases k:y∈T <;> simp[e,k,mark]
           _ = _ := by rw[sum_guard,←sum_filter];simp
    unfold energy
    calc _ = ∑x:V,if x∈S then (#(T.filter (G.Adj x)):ℚ) else 0 :=by
            apply sum_congr rfl;intro x _
            by_cases h:x∈S
            · simp only[h,mark,↓reduceIte,one_mul];simpa [mark] using one x
            · simp [mark,h]
         _ = _ :=by rw[sum_guard,Nat.cast_sum]
  exact @count

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem no_edges :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @H11PentSourceJan2.count
  have no_edges {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V)
      (h:∀x∈S,∀y∈T,¬G.Adj x y): energy G (mark S) (mark T)=0:=by
    rw[count];have hh:(∑x∈S,#(T.filter (G.Adj x)))=0:=by
      apply sum_eq_zero;intro x hx
      apply card_eq_zero.mpr;exact filter_eq_empty_iff.mpr (h x hx)
    rw[hh];simp
  exact @no_edges

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem scaleR :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := by
  intro energy
  have scaleR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
      energy G f (fun x=>s*g x)=s*energy G f g:=by
    unfold energy;rw[mul_sum];apply sum_congr rfl;intro x _;rw[mul_sum];apply sum_congr rfl;intro y _
    by_cases adj:G.Adj x y
    · simp[adj];ring
    · simp[adj]
  exact @scaleR

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mixCost :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
    s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := by
  intro energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @H11PentSourceJan2.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @H11PentSourceJan2.linR
  have scaleR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := @H11PentSourceJan2.scaleR
  have mixCost {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s t:ℚ):
    energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
      s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>s*f x+t*g x) h=s*energy G f h+t*energy G g h:=by
      calc _ = energy G h (fun x=>s*f x+t*g x):=symmetric G _ _
           _ = _ :=by rw[linR,scaleR,symmetric G h f,symmetric G h g]
    rw[linR,scaleR,left f,left g,symmetric G g f];ring
  exact @mixCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mono_plan :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := by
  intro energy halfPlan
  have mono_plan {V:Type} [Fintype V] {G:SimpleGraph V}[DecidableRel G.Adj]{n l m:ℚ}(h:halfPlan G n l)(hm:l≤ m):halfPlan G n m:=by
    obtain ⟨p,hb,hs,hq⟩:=h;exact ⟨p,hb,hs,hq.trans hm⟩
  exact @mono_plan

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem partCount :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @H11PentSourceJan2.count
  have partCount {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V):
   energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
   rw[count,←two_mul_induce];push_cast;rfl
  exact @partCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem highIndependent {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (B:Finset V){u v:V}(hu:B.card<2*(B.filter (G.Adj u)).card)(hv:B.card<2*(B.filter (G.Adj v)).card):¬G.Adj u v:=by
 intro uv
 have dis:Disjoint (B.filter (G.Adj u)) (B.filter (G.Adj v)):=by
   apply Finset.disjoint_left.mpr
   intro w hwu hwv
   exact tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,(mem_filter.mp hwu).2,(mem_filter.mp hwv).2⟩)
 have size:=card_le_card (union_subset (filter_subset (G.Adj u) B) (filter_subset (G.Adj v) B))
 rw[card_union_of_disjoint dis]at size;omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem twoShoreExact :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := by
  intro mark energy halfPlan
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @H11PentSourceJan2.sum_mark
  have mixCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
        s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := @H11PentSourceJan2.mixCost
  have twoShoreExact {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A B:Finset V)(disj:Disjoint A B)(u v:ℚ)(u0:0≤ u)(u1:u≤1)(v0:0≤ v)(v1:v≤1)
   (mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2):
   halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)):=by
   let f:=fun x:V=>u*mark A x+v*mark B x
   have box (x:V):0≤ f x ∧ f x≤1:=by
     by_cases xa:x∈A
     · have xb:x∉B:=fun h=>Finset.disjoint_left.mp disj xa h
       simpa[f,mark,xa,xb] using And.intro u0 u1
     · by_cases xb:x∈B
       · simpa[f,mark,xa,xb] using And.intro v0 v1
       · simp[f,mark,xa,xb]
   refine ⟨f,box,?_,?_⟩
   · dsimp[f];rw[sum_add_distrib,←mul_sum,←mul_sum,sum_mark,sum_mark];exact mass
   · dsimp[f];rw[mixCost];apply le_of_eq;ring
  exact @twoShoreExact

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem lowTraffic :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @H11PentSourceJan2.count
  have lowTraffic {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](L B:Finset V)
   (low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card):
   2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card:=by
   rw[count];exact_mod_cast (show 2*(∑x∈L,(B.filter (G.Adj x)).card)≤ L.card*B.card by
     rw[mul_sum]
     calc _ ≤ ∑_x∈L,B.card:=Finset.sum_le_sum low
          _ = _:=by simp)
  exact @lowTraffic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem markPairCap :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @H11PentSourceJan2.count
  have markPairCap {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
   energy G (mark S) (mark T)≤(S.card:ℚ)*T.card:=by
   rw[count]
   have h:(∑x∈S,(T.filter (G.Adj x)).card)≤ S.card*T.card:=by
     calc _ ≤ ∑_x∈S,T.card:=by apply sum_le_sum;intro x _;exact card_le_card (filter_subset _ _)
          _ = _:=by simp
   exact_mod_cast h
  exact @markPairCap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem markJoin :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := by
  intro mark
  have markJoin {V:Type}[DecidableEq V](E B:Finset V)(d:Disjoint E B):
   mark (E∪B) = fun v=>mark E v+1*mark B v:=by
   funext v
   by_cases e:v∈E
   · have b:v∉B:=fun b=>Finset.disjoint_left.mp d e b
     simp[mark,e,b]
   · by_cases b:v∈B <;> simp[mark,e,b]
  exact @markJoin

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sharpNeighborFill :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g< L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := by
  intro mark energy halfPlan
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @H11PentSourceJan2.linR
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @H11PentSourceJan2.quadratic
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @H11PentSourceJan2.no_edges
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @H11PentSourceJan2.mono_plan
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @H11PentSourceJan2.partCount
  have twoShoreExact : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := @H11PentSourceJan2.twoShoreExact
  have lowTraffic : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := @H11PentSourceJan2.lowTraffic
  have markPairCap : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := @H11PentSourceJan2.markPairCap
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @H11PentSourceJan2.markJoin
  have sharpNeighborFill {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (L B E:Finset V)(dj:Disjoint L B)(sub:E⊆L)(ind:∀u∈E,∀v∈E,¬G.Adj u v)
   (low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card)(g:ℚ)(g0:0≤ g)(lg:g< L.card)
   (save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B))(mass:g+B.card=(Fintype.card V:ℚ)/2):
   halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)):=by
   let e:ℚ:=E.card;let b:ℚ:=B.card;let y:ℚ:=(G.induce (B:Set V)).edgeSet.ncard
   have z:=no_edges G E E ind
   have EB:Disjoint E B:=Disjoint.mono_left sub dj
   have cl:2*energy G (mark E) (mark B)≤ e*b:=lowTraffic G E B (fun w h=>low w (sub h))
   by_cases enough:g≤ e
   · by_cases ez:e=0
     · have gz:g=0:=by linarith only[enough,ez,g0]
       have p:=twoShoreExact G E B EB 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only[gz,mass])
       rw[partCount G B]at p
       apply mono_plan p;rw[gz];ring_nf;rfl
     have ep:0< e:=lt_of_le_of_ne (by dsimp[e];positivity) (Ne.symm ez)
     let u:=g/e
     have u0:0≤ u:=div_nonneg g0 ep.le
     have ue:u*e=g:=div_mul_cancel₀ _ ez
     have p:=twoShoreExact G E B EB u 1 u0 ((div_le_one ep).2 enough) (by norm_num) (by norm_num) (by change u*e+1*b=_;linarith only[ue,mass])
     rw[z,partCount G B]at p
     apply mono_plan p
     change _ ≤ y+g*(b/2)
     change _ ≤ e*b at cl
     have bound:=mul_le_mul_of_nonneg_left cl u0
     rw[←ue];dsimp[y];nlinarith only[bound]
   · let F:=L\E;let f:ℚ:=F.card
     have length:F.card+E.card=L.card:=by dsimp[F];exact card_sdiff_add_card_eq_card sub
     have len:f+e=(L.card:ℚ):=by dsimp[f,e];exact_mod_cast length
     have ep:e< g:=lt_of_not_ge enough
     have fp:0< f:=by linarith only[len,ep,lg]
     let u:=(g-e)/f
     have u0:0≤ u:=div_nonneg (sub_nonneg.mpr ep.le) fp.le
     have u1:u≤1:=(div_le_one fp).2 (by linarith only[lg,len])
     have uf:u*f=g-e:=div_mul_cancel₀ _ fp.ne'
     have Fs:F⊆L:=sdiff_subset
     have fE:Disjoint F E:=Finset.disjoint_left.mpr (fun _ hx he=>(mem_sdiff.mp hx).2 he)
     have fB:Disjoint F B:=Disjoint.mono_left Fs dj
     have fU:Disjoint F (E∪B):=Finset.disjoint_union_right.mpr ⟨fE,fB⟩
     have qu:(↑((E∪B).card):ℚ)=e+b:=by rw[card_union_of_disjoint EB];dsimp[e,b];push_cast;rfl
     have p:=twoShoreExact G F (E∪B) fU u 1 u0 u1 (by norm_num) (by norm_num) (by change u*f+1*_=_;rw[qu];linarith only[mass,uf])
     rw[markJoin E B EB,quadratic,linR,z,partCount G B]at p
     have FF:energy G (mark F) (mark F)≤ f*f:=markPairCap G F F
     have FE:energy G (mark F) (mark E)≤ f*e:=markPairCap G F E
     have FB:2*energy G (mark F) (mark B)≤ f*b:=lowTraffic G F B (fun w h=>low w (Fs h))
     have ff:=mul_le_mul_of_nonneg_left FF (sq_nonneg u);have fe:=mul_le_mul_of_nonneg_left FE u0;have fb:=mul_le_mul_of_nonneg_left FB u0
     have ge:g=u*f+e:=by linarith only[uf]
     change g*(g-e)≤ e*(b/2)-energy G (mark E) (mark B) at save
     apply mono_plan p
     change _≤ y+g*(b/2)
     rw[ge]at save ⊢
     dsimp[y];nlinarith only[ff,fe,fb,save,sq_nonneg (u*f)]
  exact @sharpNeighborFill

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem insertInduced :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (B:Finset V) (v:V) (_out:v∉B), ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=(G.induce (B:Set V)).edgeSet.ncard+(B.filter (G.Adj v)).card := by
  intro mark energy
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @H11PentSourceJan2.quadratic
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @H11PentSourceJan2.count
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @H11PentSourceJan2.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @H11PentSourceJan2.partCount
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @H11PentSourceJan2.markJoin
  have insertInduced {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (B:Finset V)(v:V)(out:v∉B):
   ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=(G.induce (B:Set V)).edgeSet.ncard+(B.filter (G.Adj v)).card:=by
   have form:insert v B=({v}:Finset V)∪B:=by simp
   have dj:Disjoint ({v}:Finset V) B:=by simpa using out
   have z:energy G (mark {v}) (mark {v})=0:=no_edges G _ _ (by intro x hx y hy;simp_all)
   have c:energy G (mark {v}) (mark B)=((B.filter (G.Adj v)).card:ℚ):=by simp[count]
   have h:=partCount G (insert v B)
   have u:mark (insert v B)=fun x=>mark {v} x+1*mark B x:=by rw[form,markJoin _ _ dj]
   rw[u,quadratic,z,c,partCount G B]at h
   change ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=_
   linarith only[h]
  exact @insertInduced

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem growSeed {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (S:Finset V)(k:ℕ)(start:S.card≤ k)(g:ℚ):
 ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
 ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
 (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)):=by
 classical
 let P(T:Finset V):Prop:=S⊆T ∧ T.card≤ k ∧
   ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((T.card:ℚ)-S.card)
 let F:Finset (Finset V):=univ.filter P
 have non:F.Nonempty:=by refine ⟨S,mem_filter.mpr ⟨mem_univ _,?_⟩⟩;simpa [P] using start
 obtain ⟨B,hB,best⟩:=exists_max_image F (fun T=>T.card) non
 obtain ⟨ss,sz,cost⟩:= (show P B from (mem_filter.mp hB).2)
 refine ⟨B,ss,sz,cost,?_⟩
 by_cases full:B.card=k
 · exact Or.inl full
 · right;intro w out;by_contra! h
   have newSize:(insert w B).card=B.card+1:=card_insert_of_notMem out
   have nq:((insert w B).card:ℚ)=(B.card:ℚ)+1:=by exact_mod_cast newSize
   have inc:=insertInduced G B w out
   have ins:P (insert w B):=by
     refine ⟨ss.trans (subset_insert _ _),by omega,?_⟩
     rw[nq];linarith only[cost,h,inc]
   have large:=best (insert w B) (mem_filter.mpr ⟨mem_univ _,ins⟩)
   change (insert w B).card≤ B.card at large;omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem swapNeighborWeights {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (L B:Finset V)(f:V→ℚ):
 (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w:=by
 simp_rw[sum_filter];rw[sum_comm];apply sum_congr rfl;intro w _
 calc (∑ v∈B, if G.Adj v w then f w else 0)=∑v∈B, if G.Adj w v then f w else 0:=by
        apply sum_congr rfl;intro v _;by_cases e:G.Adj v w
        · simp[e,e.symm]
        · have e2:¬ G.Adj w v:=fun h=>e h.symm
          simp[e,e2]
      _= _:=by rw[←sum_filter];simp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem gainWitness :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @H11PentSourceJan2.count
  have swapNeighborWeights : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (f:V→ℚ), (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w := @H11PentSourceJan2.swapNeighborWeights
  have gainWitness {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (L B:Finset V)(g:ℚ)(g0:0≤ g)(many:2*g≤ L.card)(bp:B.Nonempty)
   (upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card)(lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)):
   ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B):=by
   let d(w:V):ℚ:=(B.filter (G.Adj w)).card
   let E(v:V):=L.filter (G.Adj v)
   let b:ℚ:=B.card;let l:ℚ:=L.card
   have b0:0≤ b:=by dsimp[b];positivity
   have recover(v:V):∑w∈E v,(b/2-d w)=(E v).card*(b/2)-energy G (mark (E v)) (mark B):=by
     rw[sum_sub_distrib,count,Nat.cast_sum];simp[d]
   have sumE:(∑v∈B,((E v).card:ℚ))=∑w∈L,d w:=by
     simpa [E,d] using swapNeighborWeights G L B (fun _=>1)
   have total:(∑v∈B,∑w∈E v,(b/2-d w))=∑w∈L,d w*(b/2-d w):=swapNeighborWeights G L B _
   have lo:g*(l*(b/2)-∑w∈L,d w)≤∑w∈L,d w*(b/2-d w):=by
     have h:=sum_le_sum (s:=L) (fun w hw=>mul_le_mul_of_nonneg_right (lower w hw) (show 0≤ b/2-d w by
       have hh:2*d w≤ b:=by dsimp[b,d];exact_mod_cast upper w hw
       linarith only[hh]))
     rw[←mul_sum,sum_sub_distrib]at h;simpa [l]using h
   have left:(∑v∈B,g*(g-(E v).card))=b*g^2-g*(∑w∈L,d w):=by
     rw[←mul_sum,sum_sub_distrib,sumE];simp only[sum_const,nsmul_eq_mul];dsimp[b];ring
   by_contra! h
   have ht:=sum_lt_sum_of_nonempty bp (fun v hv=>show (∑w∈E v,(b/2-d w))< g*(g-(E v).card) by
     rw[recover];exact lt_of_not_ge (h v hv))
   rw[total,left]at ht
   have mn:=mul_le_mul_of_nonneg_right many (mul_nonneg g0 b0)
   change 2*g*(g*b)≤ l*(g*b) at mn
   linarith only[lo,ht,mn]
  exact @gainWitness

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedExtend :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→ J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
    (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := by
  intro mark energy halfPlan
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @H11PentSourceJan2.mono_plan
  have highIndependent : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (B:Finset V) {u v:V} (_hu:B.card<2*(B.filter (G.Adj u)).card) (_hv:B.card<2*(B.filter (G.Adj v)).card), ¬G.Adj u v := @H11PentSourceJan2.highIndependent
  have sharpNeighborFill : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g< L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := @H11PentSourceJan2.sharpNeighborFill
  have growSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (k:ℕ) (_start:S.card≤ k) (g:ℚ), ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
     ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
     (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)) := @H11PentSourceJan2.growSeed
  have gainWitness : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := @H11PentSourceJan2.gainWitness
  have seedExtend {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (S:Finset V)(low:3*Fintype.card V≤8*S.card)(small:S.card≤ Fintype.card V/2)
   (maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→ J.card≤ S.card):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
      (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2:=by
   classical
   let n:ℚ:=Fintype.card V;let s:ℚ:=S.card;let r:=n/2-s
   let y0:ℚ:=(G.induce (S:Set V)).edgeSet.ncard
   have sn0:0≤ s:=by dsimp[s];positivity
   have smallN:2*S.card≤ Fintype.card V:=by omega
   have sn:2*s≤ n:=by dsimp only[s,n];exact_mod_cast smallN
   have lower:3*n≤8*s:=by dsimp only[s,n];exact_mod_cast low
   have r0:0≤ r:=by dsimp[r];linarith only[sn]
   obtain ⟨B,sub,sz,cost,stop⟩:=growSeed G S (Fintype.card V/2) small r
   let b:ℚ:=B.card;let y:ℚ:=(G.induce (B:Set V)).edgeSet.ncard;let g:=n/2-b
   have bs:s≤ b:=by dsimp[s,b];exact_mod_cast card_le_card sub
   have szN:2*B.card≤ Fintype.card V:=by omega
   have bn:2*b≤ n:=by dsimp[b,n];exact_mod_cast szN
   have g0:0≤ g:=by dsimp[g];linarith only[bn]
   have gr:g≤ r:=by dsimp[g,r];linarith only[bs]
   change y≤ y0+r*(b-s) at cost
   by_cases full:B.card=Fintype.card V/2
   · refine ⟨B,full,?_⟩
     have m:=mul_nonneg r0 (show 0≤ s/2-(b-s) by linarith only[bn,lower,sn0])
     change y≤ y0+s*r/2;linarith only[cost,m]
   have stable:=stop.resolve_left full
   have gpN:2*B.card< Fintype.card V:=by omega
   have gp:0< g:=by
     have h:2*b< n:=by dsimp only[b,n];exact_mod_cast gpN
     dsimp[g];linarith only[h]
   let A:=Bᶜ
   let L:=A.filter (fun w=>2*(B.filter (G.Adj w)).card≤ B.card)
   let J:=A\L
   have cardA:A.card+B.card=Fintype.card V:=card_compl_add_card B
   have cardJ:J.card+L.card=A.card:=card_sdiff_add_card_eq_card (filter_subset _ A)
   have indJ:∀u∈J,∀v∈J,¬G.Adj u v:=by
     intro u hu v hv
     have huA: u∈A :=(mem_sdiff.mp hu).1;have hvA:v∈A:=(mem_sdiff.mp hv).1
     have huL:u∉L:=(mem_sdiff.mp hu).2;have hvL:v∉L:=(mem_sdiff.mp hv).2
     apply highIndependent G tri B
     · exact lt_of_not_ge (fun h=>huL (mem_filter.mpr ⟨huA,h⟩))
     · exact lt_of_not_ge (fun h=>hvL (mem_filter.mpr ⟨hvA,h⟩))
   have cap:=maximum J indJ
   have manyN:Fintype.card V≤2*B.card+L.card:=by have h:=card_le_card sub;omega
   have many:2*g≤ L.card:=by
     have h:n≤2*b+L.card:=by dsimp only[n,b];exact_mod_cast manyN
     dsimp[g];linarith only[h]
   have lowL(w:V)(hw:w∈L):2*(B.filter (G.Adj w)).card≤ B.card:=(mem_filter.mp hw).2
   have lowerL(w:V)(hw:w∈L):g≤((B.filter (G.Adj w)).card:ℚ):=by
     have ha:w∈A:=(mem_filter.mp hw).1
     have hn:w∉B:=mem_compl.mp ha
     exact gr.trans (stable w hn).le
   have nonB:B.Nonempty:=card_pos.mp (by have h:=card_le_card sub;omega)
   obtain ⟨v,hv,save⟩:=gainWitness G L B g g0 many nonB lowL lowerL
   let E:=L.filter (G.Adj v)
   have ed:Disjoint L B:=Finset.disjoint_left.mpr (fun x hx hb=>mem_compl.mp (show x∈A from (mem_filter.mp hx).1) hb)
   have indE:∀x∈E,∀w∈E,¬G.Adj x w:=by
     intro x hx w hw he
     exact tri {v,x,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hw).2,he⟩)
   have pl:=sharpNeighborFill G L B E ed (filter_subset _ _) indE lowL g g0 (by linarith only[gp,many]) save
        (by change g+b=n/2;dsimp[g];ring)
   have m:=mul_nonneg (sub_nonneg.mpr bs) (show 0≤ b-3*r by dsimp[r];linarith only[bs,lower])
   have endp:y+g*(b/2)≤ y0+s*r/2:=by dsimp[r,g]at *;linarith only[cost,m]
   have ans:=mono_plan pl endp
   obtain ⟨w,box,mass,bound⟩:=ans
   have elem:0≤ y0+s*r/2:=by dsimp[y0];positivity
   obtain ⟨T,eq,le⟩:=round_to G w (y0+s*r/2)
      elem box mass.ge (show energy G w w≤2*(y0+s*r/2) by linarith)
   exact ⟨T,eq,le⟩
  exact @seedExtend

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem independentFloor :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @H11PentSourceJan2.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @H11PentSourceJan2.partCount
  have independentFloor {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (J:Finset V)(ind:∀u∈J,∀v∈J,¬G.Adj u v)(big:Fintype.card V/2≤ J.card):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   obtain ⟨T,sub,sz⟩:=Finset.exists_subset_card_eq big
   have h:=no_edges G T T (fun x hx y hy=>ind x (sub hx) y (sub hy))
   rw[partCount G T]at h
   have hz:(G.induce (T:Set V)).edgeSet.ncard=0:=by exact_mod_cast (show ((G.induce (T:Set V)).edgeSet.ncard:ℚ)=0 by linarith)
   exact ⟨T,sz,by rw[hz,Nat.mul_zero];exact Nat.zero_le _⟩
  exact @independentFloor

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem robustSparseSeed :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_lo:2*Fintype.card V≤5*S.card) (_small:S.card≤ Fintype.card V/2) (_seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @H11PentSourceJan2.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @H11PentSourceJan2.partCount
  have seedExtend : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→ J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
        (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := @H11PentSourceJan2.seedExtend
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @H11PentSourceJan2.independentFloor
  have robustSparseSeed {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (S:Finset V)(lo:2*Fintype.card V≤5*S.card)(small:S.card≤ Fintype.card V/2)
   (seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let P(T:Finset V):Prop:=∀u∈T,∀v∈T,¬G.Adj u v
   let F:Finset (Finset V):=univ.filter P
   have non:F.Nonempty:=by refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩;simp[P]
   obtain ⟨J,hJ,best⟩:=exists_max_image F (fun T=>T.card) non
   have independent:P J:=(mem_filter.mp hJ).2
   have universal:∀T:Finset V,P T→ T.card≤ J.card:=fun T h=>best T (mem_filter.mpr ⟨mem_univ _,h⟩)
   have out (T:Finset V)(size:T.card=Fintype.card V/2)(cost:((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2/50):
       ∃A:Finset V,A.card=Fintype.card V/2 ∧ 50*(G.induce (A:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
     exact ⟨T,size,by exact_mod_cast (show 50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2 by linarith)⟩
   by_cases bigger:J.card≤ S.card
   · obtain ⟨T,sz,le⟩:=seedExtend G tri S (by omega) small (fun A h=>(universal A h).trans bigger)
     exact out T sz (le.trans seed)
   by_cases big:Fintype.card V/2≤ J.card
   · exact independentFloor G J independent big
   have smallJ:J.card≤ Fintype.card V/2:=le_of_not_ge big
   obtain ⟨T,sz,le⟩:=seedExtend G tri J (by omega) smallJ universal
   have hz:=no_edges G J J independent
   rw[partCount G J]at hz
   have l:2*(Fintype.card V:ℚ)≤5*(J.card:ℚ):=by exact_mod_cast (show 2*Fintype.card V≤5*J.card by omega)
   have n0:0≤(Fintype.card V:ℚ):=by positivity
   have z:=mul_nonneg (show 0≤(J.card:ℚ)-(2/5)*(Fintype.card V:ℚ) by linarith only[l])
          (show 0≤(J.card:ℚ)-(1/10)*(Fintype.card V:ℚ) by linarith only[l,n0])
   exact out T sz (by linarith only[hz,z,le])
  exact @robustSparseSeed

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cyclLoop :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀i:Fin 5,pentCycle i i=false :=by
  intro pentCycle
  have cyclLoop:∀i:Fin 5,pentCycle i i=false:=by decide +kernel
  exact @cyclLoop

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cyclSym :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀i j:Fin 5,pentCycle i j=pentCycle j i :=by
  intro pentCycle
  have cyclSym:∀i j:Fin 5,pentCycle i j=pentCycle j i:=by decide +kernel
  exact @cyclSym

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem commonCyclic :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀i j:Fin 5,(∑h:Fin 5,if pentCycle i h=true ∧ pentCycle j h=true then 1 else 0)=
   (if i=j then 2 else if pentCycle i j then 0 else 1) :=by
  intro pentCycle
  have commonCyclic:∀i j:Fin 5,(∑h:Fin 5,if pentCycle i h=true ∧ pentCycle j h=true then 1 else 0)=
   (if i=j then 2 else if pentCycle i j then 0 else 1):=by decide +kernel
  exact @commonCyclic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem defectSym :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u :=by
  intro pentCycle defect
  have cyclSym : ∀i j:Fin 5,pentCycle i j=pentCycle j i := @H11PentSourceJan2.cyclSym
  have defectSym {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):
   defect G C u v=defect G C v u:=by
   by_cases ed:G.Adj u v
   · simp[defect,ed,ed.symm,cyclSym (C u) (C v)]
   · have neg:¬G.Adj v u:=fun e=>ed e.symm
     simp[defect,ed,neg]
  exact @defectSym

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem witnessPoint :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u v w:V), witness G C u v w≤
   defect G C u v*(missing G C u w+missing G C v w) :=by
  intro pentCycle defect missing witness
  have witnessPoint {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(u v w:V):witness G C u v w≤
   defect G C u v*(missing G C u w+missing G C v w):=by
   have nt:G.Adj u v → G.Adj u w → ¬G.Adj v w:=fun e f g=>tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e,f,g⟩)
   by_cases a:G.Adj u v <;> by_cases b:G.Adj u w <;> by_cases c:G.Adj v w <;>
    by_cases x:pentCycle (C u) (C w)=true <;> by_cases y:pentCycle (C v) (C w)=true <;> by_cases z:pentCycle (C u) (C v)=true <;>
    first | exact False.elim (nt a b c) | norm_num [witness,defect,missing,a,b,c,x,y,z]
  exact @witnessPoint

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem defectRow :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ) :=by
  intro mark pentCycle defect
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @H11PentSourceJan2.sum_mark
  have defectRow {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V):
   (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ):=by
   classical
   let A:Finset V:=univ.filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false
   have eh(v:V):defect G C u v=mark A v:=by simp[defect,mark,A]
   simp_rw[eh];exact sum_mark A
  exact @defectRow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem classFub :
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i :=by
  intro wsum
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @H11PentSourceJan2.sum_guard
  have classFub {V:Type}[Fintype V](C:V→ Fin 5)(f:Fin 5→ ℚ):
   (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i:=by
   classical
   have pickv(v:V):f (C v)=∑j:Fin 5,if C v=j then f j else 0:=by simp
   calc (∑v:V,f (C v))=∑v:V,∑j:Fin 5,if C v=j then f j else 0:=by apply sum_congr rfl;intro v _;exact pickv v
        _=∑j:Fin 5,∑v:V,if C v=j then f j else 0:=sum_comm
        _=∑i:Fin 5,wsum C i*f i:=by
          apply sum_congr rfl;intro j _
          let S:Finset V:=univ.filter fun v=>C v=j
          have mh(v:V):v∈S ↔ C v=j:=by simp[S]
          simp_rw[←mh];rw[sum_guard S (fun _=>f j)];simp only[sum_const,nsmul_eq_mul];rfl
  exact @classFub

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem totalWeights :
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V :=by
  intro wsum
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @H11PentSourceJan2.classFub
  have totalWeights {V:Type}[Fintype V](C:V→ Fin 5):∑i:Fin 5,wsum C i=Fintype.card V:=by
   simpa using (classFub C (fun _=>1)).symm
  exact @totalWeights

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem adaptMono :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀ (t:Fin 5×Bool) (r s:ℚ) (_h:r≤ s) (j:Fin 5), aw t r j≤ aw t s j :=by
  intro ptr pick aw
  have adaptMono(t:Fin 5×Bool)(r s:ℚ)(h:r≤ s)(j:Fin 5):aw t r j≤ aw t s j:=by
   by_cases hj:j=ptr t <;> simp[aw,hj,h]
  exact @adaptMono

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem adaptNonneg :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j :=by
  intro ptr pick aw
  have adaptNonneg(t:Fin 5×Bool)(r:ℚ)(h:0≤ r)(j:Fin 5):0≤ aw t r j:=by
   by_cases hj:j=ptr t <;> by_cases hj':pick t j=true <;> simp[aw,hj,hj',h]
  exact @adaptNonneg

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem adaptCap :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀ (t:Fin 5×Bool) (r:ℚ) (_h:r≤1) (j:Fin 5), aw t r j≤1 :=by
  intro ptr pick aw
  have adaptCap(t:Fin 5×Bool)(r:ℚ)(h:r≤1)(j:Fin 5):aw t r j≤1:=by
   by_cases hj:j=ptr t <;> by_cases hj':pick t j=true <;> simp[aw,hj,hj',h]
  exact @adaptCap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairGap :
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (j:Fin 5), (∑i:Fin 5,q i)-q j=pm q (j+1)+pm q (j+2) ∧
   (∑i:Fin 5,q i)+q j=pm q j+pm q (j+3)+pm q (j+4) :=by
  intro pm
  have pairGap(q:Fin 5→ℚ)(j:Fin 5):
   (∑i:Fin 5,q i)-q j=pm q (j+1)+pm q (j+2) ∧
   (∑i:Fin 5,q i)+q j=pm q j+pm q (j+3)+pm q (j+4):=by
   simp only[Fin.sum_univ_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
   fin_cases j
   · change (q 0+(q 1+(q 2+(q 3+(q 4)))))-q 0=(q 1+q 3)+(q 2+q 4) ∧ (q 0+(q 1+(q 2+(q 3+(q 4)))))+q 0=(q 0+q 2)+(q 3+q 0)+(q 4+q 1)
     constructor <;> ring
   · change (q 0+(q 1+(q 2+(q 3+(q 4)))))-q 1=(q 2+q 4)+(q 3+q 0) ∧ (q 0+(q 1+(q 2+(q 3+(q 4)))))+q 1=(q 1+q 3)+(q 4+q 1)+(q 0+q 2)
     constructor <;> ring
   · change (q 0+(q 1+(q 2+(q 3+(q 4)))))-q 2=(q 3+q 0)+(q 4+q 1) ∧ (q 0+(q 1+(q 2+(q 3+(q 4)))))+q 2=(q 2+q 4)+(q 0+q 2)+(q 1+q 3)
     constructor <;> ring
   · change (q 0+(q 1+(q 2+(q 3+(q 4)))))-q 3=(q 4+q 1)+(q 0+q 2) ∧ (q 0+(q 1+(q 2+(q 3+(q 4)))))+q 3=(q 3+q 0)+(q 1+q 3)+(q 2+q 4)
     constructor <;> ring
   · change (q 0+(q 1+(q 2+(q 3+(q 4)))))-q 4=(q 0+q 2)+(q 1+q 3) ∧ (q 0+(q 1+(q 2+(q 3+(q 4)))))+q 4=(q 4+q 1)+(q 2+q 4)+(q 3+q 0)
     constructor <;> ring
  exact @pairGap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem partGap :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let opp(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+4 else t.1+1;
  ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool), pm q t.1+q (ptr t)+pm q (opp t)=∑j:Fin 5,q j :=by
  intro ptr pm opp
  have partGap(q:Fin 5→ℚ)(t:Fin 5×Bool):
   pm q t.1+q (ptr t)+pm q (opp t)=∑j:Fin 5,q j:=by
   simp only[Fin.sum_univ_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
   obtain ⟨i,b⟩:=t;fin_cases i <;> cases b
   · change (q 0+q 2)+q 4+(q 1+q 3)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 0+q 2)+q 3+(q 4+q 1)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 1+q 3)+q 0+(q 2+q 4)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 1+q 3)+q 4+(q 0+q 2)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 2+q 4)+q 1+(q 3+q 0)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 2+q 4)+q 0+(q 1+q 3)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 3+q 0)+q 2+(q 4+q 1)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 3+q 0)+q 1+(q 2+q 4)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 4+q 1)+q 3+(q 0+q 2)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
   · change (q 4+q 1)+q 2+(q 3+q 0)=(q 0+(q 1+(q 2+(q 3+(q 4)))))
     ring
  exact @partGap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sumPair :
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ), (∑i:Fin 5,pm q i)=2*(∑i:Fin 5,q i) :=by
  intro pm
  have sumPair(q:Fin 5→ℚ):(∑i:Fin 5,pm q i)=2*(∑i:Fin 5,q i):=by
   simp only[Fin.sum_univ_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
   change (q 0+q 2)+((q 1+q 3)+((q 2+q 4)+((q 3+q 0)+((q 4+q 1)))))=2*(q 0+(q 1+(q 2+(q 3+(q 4)))))
   ring
  exact @sumPair

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem adaptMass :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,q i*aw t r i)=pm q t.1+r*q (ptr t) :=by
  intro ptr pick aw pm
  have adaptMass(q:Fin 5→ℚ)(t:Fin 5×Bool)(r:ℚ):
   (∑i:Fin 5,q i*aw t r i)=pm q t.1+r*q (ptr t):=by
   simp only[Fin.sum_univ_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
   obtain ⟨i,b⟩:=t;fin_cases i <;> cases b
   · change q 0*1+(q 1*0+(q 2*1+(q 3*0+(q 4*r))))=(q 0+q 2)+r*q 4
     ring
   · change q 0*1+(q 1*0+(q 2*1+(q 3*r+(q 4*0))))=(q 0+q 2)+r*q 3
     ring
   · change q 0*r+(q 1*1+(q 2*0+(q 3*1+(q 4*0))))=(q 1+q 3)+r*q 0
     ring
   · change q 0*0+(q 1*1+(q 2*0+(q 3*1+(q 4*r))))=(q 1+q 3)+r*q 4
     ring
   · change q 0*0+(q 1*r+(q 2*1+(q 3*0+(q 4*1))))=(q 2+q 4)+r*q 1
     ring
   · change q 0*r+(q 1*0+(q 2*1+(q 3*0+(q 4*1))))=(q 2+q 4)+r*q 0
     ring
   · change q 0*1+(q 1*0+(q 2*r+(q 3*1+(q 4*0))))=(q 3+q 0)+r*q 2
     ring
   · change q 0*1+(q 1*r+(q 2*0+(q 3*1+(q 4*0))))=(q 3+q 0)+r*q 1
     ring
   · change q 0*0+(q 1*1+(q 2*0+(q 3*r+(q 4*1))))=(q 4+q 1)+r*q 3
     ring
   · change q 0*0+(q 1*1+(q 2*r+(q 3*0+(q 4*1))))=(q 4+q 1)+r*q 2
     ring
  exact @adaptMass

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem adaptTemplate :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let nbr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+2 else t.1;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t r i*aw t r j) else 0)=2*(r*q (ptr t))*q (nbr t) :=by
  intro pentCycle ptr nbr pick aw
  have adaptTemplate(q:Fin 5→ℚ)(t:Fin 5×Bool)(r:ℚ):
   (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t r i*aw t r j) else 0)=2*(r*q (ptr t))*q (nbr t):=by
   simp only[Fin.sum_univ_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
   obtain ⟨i,b⟩:=t;fin_cases i <;> cases b
   · change (0+(q 0*q 1*(1*0)+(0+(0+(q 0*q 4*(1*r))))))+((q 1*q 0*(0*1)+(0+(q 1*q 2*(0*1)+(0+(0)))))+((0+(q 2*q 1*(1*0)+(0+(q 2*q 3*(1*0)+(0)))))+((0+(0+(q 3*q 2*(0*1)+(0+(q 3*q 4*(0*r))))))+((q 4*q 0*(r*1)+(0+(0+(q 4*q 3*(r*0)+(0)))))))))=2*(r*q 4)*q 0
     ring
   · change (0+(q 0*q 1*(1*0)+(0+(0+(q 0*q 4*(1*0))))))+((q 1*q 0*(0*1)+(0+(q 1*q 2*(0*1)+(0+(0)))))+((0+(q 2*q 1*(1*0)+(0+(q 2*q 3*(1*r)+(0)))))+((0+(0+(q 3*q 2*(r*1)+(0+(q 3*q 4*(r*0))))))+((q 4*q 0*(0*1)+(0+(0+(q 4*q 3*(0*r)+(0)))))))))=2*(r*q 3)*q 2
     ring
   · change (0+(q 0*q 1*(r*1)+(0+(0+(q 0*q 4*(r*0))))))+((q 1*q 0*(1*r)+(0+(q 1*q 2*(1*0)+(0+(0)))))+((0+(q 2*q 1*(0*1)+(0+(q 2*q 3*(0*1)+(0)))))+((0+(0+(q 3*q 2*(1*0)+(0+(q 3*q 4*(1*0))))))+((q 4*q 0*(0*r)+(0+(0+(q 4*q 3*(0*1)+(0)))))))))=2*(r*q 0)*q 1
     ring
   · change (0+(q 0*q 1*(0*1)+(0+(0+(q 0*q 4*(0*r))))))+((q 1*q 0*(1*0)+(0+(q 1*q 2*(1*0)+(0+(0)))))+((0+(q 2*q 1*(0*1)+(0+(q 2*q 3*(0*1)+(0)))))+((0+(0+(q 3*q 2*(1*0)+(0+(q 3*q 4*(1*r))))))+((q 4*q 0*(r*0)+(0+(0+(q 4*q 3*(r*1)+(0)))))))))=2*(r*q 4)*q 3
     ring
   · change (0+(q 0*q 1*(0*r)+(0+(0+(q 0*q 4*(0*1))))))+((q 1*q 0*(r*0)+(0+(q 1*q 2*(r*1)+(0+(0)))))+((0+(q 2*q 1*(1*r)+(0+(q 2*q 3*(1*0)+(0)))))+((0+(0+(q 3*q 2*(0*1)+(0+(q 3*q 4*(0*1))))))+((q 4*q 0*(1*0)+(0+(0+(q 4*q 3*(1*0)+(0)))))))))=2*(r*q 1)*q 2
     ring
   · change (0+(q 0*q 1*(r*0)+(0+(0+(q 0*q 4*(r*1))))))+((q 1*q 0*(0*r)+(0+(q 1*q 2*(0*1)+(0+(0)))))+((0+(q 2*q 1*(1*0)+(0+(q 2*q 3*(1*0)+(0)))))+((0+(0+(q 3*q 2*(0*1)+(0+(q 3*q 4*(0*1))))))+((q 4*q 0*(1*r)+(0+(0+(q 4*q 3*(1*0)+(0)))))))))=2*(r*q 0)*q 4
     ring
   · change (0+(q 0*q 1*(1*0)+(0+(0+(q 0*q 4*(1*0))))))+((q 1*q 0*(0*1)+(0+(q 1*q 2*(0*r)+(0+(0)))))+((0+(q 2*q 1*(r*0)+(0+(q 2*q 3*(r*1)+(0)))))+((0+(0+(q 3*q 2*(1*r)+(0+(q 3*q 4*(1*0))))))+((q 4*q 0*(0*1)+(0+(0+(q 4*q 3*(0*1)+(0)))))))))=2*(r*q 2)*q 3
     ring
   · change (0+(q 0*q 1*(1*r)+(0+(0+(q 0*q 4*(1*0))))))+((q 1*q 0*(r*1)+(0+(q 1*q 2*(r*0)+(0+(0)))))+((0+(q 2*q 1*(0*r)+(0+(q 2*q 3*(0*1)+(0)))))+((0+(0+(q 3*q 2*(1*0)+(0+(q 3*q 4*(1*0))))))+((q 4*q 0*(0*1)+(0+(0+(q 4*q 3*(0*1)+(0)))))))))=2*(r*q 1)*q 0
     ring
   · change (0+(q 0*q 1*(0*1)+(0+(0+(q 0*q 4*(0*1))))))+((q 1*q 0*(1*0)+(0+(q 1*q 2*(1*0)+(0+(0)))))+((0+(q 2*q 1*(0*1)+(0+(q 2*q 3*(0*r)+(0)))))+((0+(0+(q 3*q 2*(r*0)+(0+(q 3*q 4*(r*1))))))+((q 4*q 0*(1*0)+(0+(0+(q 4*q 3*(1*r)+(0)))))))))=2*(r*q 3)*q 4
     ring
   · change (0+(q 0*q 1*(0*1)+(0+(0+(q 0*q 4*(0*1))))))+((q 1*q 0*(1*0)+(0+(q 1*q 2*(1*r)+(0+(0)))))+((0+(q 2*q 1*(r*1)+(0+(q 2*q 3*(r*0)+(0)))))+((0+(0+(q 3*q 2*(0*r)+(0+(q 3*q 4*(0*1))))))+((q 4*q 0*(1*0)+(0+(0+(q 4*q 3*(1*0)+(0)))))))))=2*(r*q 2)*q 1
     ring
  exact @adaptTemplate

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem tenCost :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let nbr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+2 else t.1;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (r:(Fin 5×Bool)→ℚ) (_reach:∀t,r t*q (ptr t)=n/2-pm q t.1), (∑t:Fin 5×Bool,∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t (r t) i*aw t (r t) j) else 0)
   ≤2*n^2/5 :=by
  intro pentCycle ptr nbr pick aw pm
  have sumPair : ∀ (q:Fin 5→ℚ), (∑i:Fin 5,pm q i)=2*(∑i:Fin 5,q i) := @H11PentSourceJan2.sumPair
  have adaptTemplate : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t r i*aw t r j) else 0)=2*(r*q (ptr t))*q (nbr t) := @H11PentSourceJan2.adaptTemplate
  have tenCost(q:Fin 5→ℚ)(n:ℚ)(total:∑i:Fin 5,q i=n)(r:(Fin 5×Bool)→ℚ)
   (reach:∀t,r t*q (ptr t)=n/2-pm q t.1):
   (∑t:Fin 5×Bool,∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t (r t) i*aw t (r t) j) else 0)
   ≤2*n^2/5:=by
   simp_rw[adaptTemplate,reach];rw[Fintype.sum_prod_type]
   have sumB(i:Fin 5):(∑b:Bool,2*(n/2-pm q ((i,b):(Fin 5×Bool)).1)*q (nbr (i,b)))=
       -2*(pm q i-2*n/5)^2-(3*n/5)*pm q i+(8/25)*n^2:=by
     rw[Fintype.sum_bool];dsimp[nbr,pm];ring
   simp_rw[sumB];simp only[sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
   have h:=sumPair q;rw[total]at h;rw[h]
   have z:0≤∑i:Fin 5,(pm q i-2*n/5)^2:=sum_nonneg fun i _=>sq_nonneg _
   linarith only[z]
  exact @tenCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairClassFub :
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ Fin 5→ ℚ), (∑u:V,∑v:V,f (C u) (C v))=∑i:Fin 5,∑j:Fin 5,wsum C i*wsum C j*f i j :=by
  intro wsum
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @H11PentSourceJan2.classFub
  have pairClassFub {V:Type}[Fintype V](C:V→ Fin 5)(f:Fin 5→ Fin 5→ ℚ):
   (∑u:V,∑v:V,f (C u) (C v))=∑i:Fin 5,∑j:Fin 5,wsum C i*wsum C j*f i j:=by
   have a(u:V):(∑v:V,f (C u) (C v))=∑j:Fin 5,wsum C j*f (C u) j:=classFub C (f (C u))
   simp_rw[a]
   rw[classFub C (fun i=>∑j:Fin 5,wsum C j*f i j)]
   apply sum_congr rfl;intro i _;rw[mul_sum]
   apply sum_congr rfl;intro j _;ring
  exact @pairClassFub

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem tripleSwap {T V:Type}[Fintype T][Fintype V](f:T→ V→ V→ ℚ):
 (∑t:T,∑u:V,∑v:V,f t u v)=∑u:V,∑v:V,∑t:T,f t u v:=by
 calc (∑t:T,∑u:V,∑v:V,f t u v)=∑u:V,∑t:T,∑v:V,f t u v:=sum_comm
      _=∑u:V,∑v:V,∑t:T,f t u v:=sum_congr rfl (fun u _=>sum_comm)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem witnessLower :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:ℚ) (_nn:0≤ b) (_each:∀j,b≤ wsum C j) (u v:V), b*(defect G C u v+diagonalDefect G C u v)≤∑w:V,witness G C u v w :=by
  intro pentCycle defect diagonalDefect witness wsum
  have cyclLoop : ∀i:Fin 5,pentCycle i i=false := @H11PentSourceJan2.cyclLoop
  have commonCyclic : ∀i j:Fin 5,(∑h:Fin 5,if pentCycle i h=true ∧ pentCycle j h=true then 1 else 0)=
     (if i=j then 2 else if pentCycle i j then 0 else 1) := @H11PentSourceJan2.commonCyclic
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @H11PentSourceJan2.classFub
  have witnessLower {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(b:ℚ)(nn:0≤ b)(each:∀j,b≤ wsum C j)(u v:V):
   b*(defect G C u v+diagonalDefect G C u v)≤∑w:V,witness G C u v w:=by
   unfold witness;rw[←mul_sum]
   have h:=classFub C (fun j=>if pentCycle (C u) j=true ∧ pentCycle (C v) j=true then (1:ℚ) else 0)
   rw[h]
   let both(j:Fin 5):ℚ:=if pentCycle (C u) j=true ∧ pentCycle (C v) j=true then 1 else 0
   have ct: (∑j:Fin 5,both j)=(if C u=C v then (2:ℚ) else if pentCycle (C u) (C v) then 0 else 1):=by
     dsimp only[both];exact_mod_cast commonCyclic (C u) (C v)
   have localB:b*(∑j:Fin 5,both j)≤∑j:Fin 5,wsum C j*both j:=by
     rw[mul_sum];apply sum_le_sum;intro j _
     exact mul_le_mul_of_nonneg_right (each j) (by dsimp[both];split <;> norm_num)
   rw[ct]at localB
   change _≤ defect G C u v*(∑j:Fin 5,wsum C j*both j)
   by_cases ed:G.Adj u v
   · by_cases sm:C u=C v
     · have cc:pentCycle (C u) (C v)=false:=by rw[sm,cyclLoop]
       rw[if_pos sm]at localB
       have de:defect G C u v=1:=if_pos ⟨ed,cc⟩
       have di:diagonalDefect G C u v=1:=if_pos ⟨ed,sm⟩
       rw[de,di];linarith only[localB]
     · by_cases ca:pentCycle (C u) (C v)=true
       · simp[defect,diagonalDefect,ed,sm,ca]
       · have cc:pentCycle (C u) (C v)=false:=by simpa using ca
         simpa[defect,diagonalDefect,ed,sm,cc] using localB
   · simp[defect,diagonalDefect,ed]
  exact @witnessLower

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairSitesMass :
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let pairSites {V:Type}[Fintype V](C:V→ Fin 5)(i:Fin 5):Finset V:=
   (univ.filter fun v=>C v=i)∪(univ.filter fun v=>C v=i+2);
  ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (i:Fin 5), ((pairSites C i).card:ℚ)=pm (wsum C) i :=by
  intro pm wsum pairSites
  have pairSitesMass {V:Type}[Fintype V](C:V→ Fin 5)(i:Fin 5):
   ((pairSites C i).card:ℚ)=pm (wsum C) i:=by
   have ne:∀i:Fin 5,i≠i+2:=by decide +kernel
   have dj:Disjoint (univ.filter fun v=>C v=i) (univ.filter fun v=>C v=i+2):=by
     rw[Finset.disjoint_left];intro v hv hw;exact ne i (((mem_filter.mp hv).2).symm.trans (mem_filter.mp hw).2)
   dsimp only[pairSites,pm,wsum];rw[card_union_of_disjoint dj];push_cast;rfl
  exact @pairSitesMass

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairDead :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀i j k:Fin 5,(j=i ∨ j=i+2) → (k=i ∨ k=i+2) → pentCycle j k=false :=by
  intro pentCycle
  have pairDead:∀i j k:Fin 5,(j=i ∨ j=i+2) → (k=i ∨ k=i+2) → pentCycle j k=false:=by decide +kernel
  exact @pairDead

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem missingSym :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), missing G C u v=missing G C v u :=by
  intro pentCycle missing
  have cyclSym : ∀i j:Fin 5,pentCycle i j=pentCycle j i := @H11PentSourceJan2.cyclSym
  have missingSym {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):
   missing G C u v=missing G C v u:=by
   by_cases ed:G.Adj u v
   · simp[missing,ed,ed.symm]
   · have ne:¬G.Adj v u:=fun e=>ed e.symm
     simp[missing,ed,ne,cyclSym (C u) (C v)]
  exact @missingSym

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem gramHigh48 :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀i j:Fin 5,(∑t:Fin 5×Bool,aw t (23/31) i*aw t (23/31) j)≤
        (if i=j then (216:ℚ)/31 else (108:ℚ)/31) :=by
  intro ptr pick aw
  have gramHigh48:∀i j:Fin 5,(∑t:Fin 5×Bool,aw t (23/31) i*aw t (23/31) j)≤
        (if i=j then (216:ℚ)/31 else (108:ℚ)/31):=by decide +kernel
  exact @gramHigh48

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem orderedTrials :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let nbr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+2 else t.1;
  ∀i j:Fin 5,pentCycle i j=true → ∃ t u:Fin 5×Bool, t≠u ∧ ptr t=i ∧ nbr t=j ∧ ptr u=j ∧ nbr u=i :=by
  intro pentCycle ptr nbr
  have orderedTrials :∀i j:Fin 5,pentCycle i j=true → ∃ t u:Fin 5×Bool, t≠u ∧ ptr t=i ∧ nbr t=j ∧ ptr u=j ∧ nbr u=i:=by decide +kernel
  exact @orderedTrials

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem partFriend :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let nbr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+2 else t.1;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  ∀t:Fin 5×Bool,ptr t≠nbr t ∧ pick t (nbr t)=true :=by
  intro ptr nbr pick
  have partFriend :∀t:Fin 5×Bool,ptr t≠nbr t ∧ pick t (nbr t)=true:=by decide +kernel
  exact @partFriend

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem gram48 :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let nbr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+2 else t.1;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0< q j) (_lo:∀t,0≤ r t) (_hi:∀t,r t≤(23:ℚ)/31) (_fill:∀t,4*n/55≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (4*n/55)*(1/q i+1/q j)≤(∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)) ∧
   (∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)≤(if i=j then (216:ℚ)/31 else (108:ℚ)/31) :=by
  intro pentCycle ptr nbr pick aw
  have adaptMono : ∀ (t:Fin 5×Bool) (r s:ℚ) (_h:r≤ s) (j:Fin 5), aw t r j≤ aw t s j := @H11PentSourceJan2.adaptMono
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @H11PentSourceJan2.adaptNonneg
  have gramHigh48 : ∀i j:Fin 5,(∑t:Fin 5×Bool,aw t (23/31) i*aw t (23/31) j)≤
          (if i=j then (216:ℚ)/31 else (108:ℚ)/31) := @H11PentSourceJan2.gramHigh48
  have orderedTrials : ∀i j:Fin 5,pentCycle i j=true → ∃ t u:Fin 5×Bool, t≠u ∧ ptr t=i ∧ nbr t=j ∧ ptr u=j ∧ nbr u=i := @H11PentSourceJan2.orderedTrials
  have partFriend : ∀t:Fin 5×Bool,ptr t≠nbr t ∧ pick t (nbr t)=true := @H11PentSourceJan2.partFriend
  have gram48(q:Fin 5→ℚ)(n:ℚ)(r:(Fin 5×Bool)→ℚ)(pos:∀j,0< q j)
   (lo:∀t,0≤ r t)(hi:∀t,r t≤(23:ℚ)/31)(fill:∀t,4*n/55≤ r t*q (ptr t))(i j:Fin 5):
   (pentCycle i j=true → (4*n/55)*(1/q i+1/q j)≤(∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)) ∧
   (∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)≤(if i=j then (216:ℚ)/31 else (108:ℚ)/31):=by
   constructor
   · intro e;obtain ⟨t,u,ne,ti,tj,uj,ui⟩:=orderedTrials i j e
     have p(v:Fin 5×Bool):aw v (r v) (ptr v)=r v:=by simp[aw]
     have b(v:Fin 5×Bool):aw v (r v) (nbr v)=1:=by simp[aw,(partFriend v).1.symm,(partFriend v).2]
     have h₁:aw t (r t) i*aw t (r t) j=r t:=by rw[←ti,←tj,p,b,mul_one]
     have h₂:aw u (r u) i*aw u (r u) j=r u:=by rw[←ui,←uj,b,p,one_mul]
     have lowT:(4*n/55)/q i≤ r t:=by apply (div_le_iff₀ (pos i)).mpr;rw[←ti];exact fill t
     have lowU:(4*n/55)/q j≤ r u:=by apply (div_le_iff₀ (pos j)).mpr;rw[←uj];exact fill u
     have sub:({t,u}:Finset (Fin 5×Bool))⊆univ:=subset_univ _
     have top:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun v:Fin 5×Bool=>aw v (r v) i*aw v (r v) j) sub
          (fun v _ _=>mul_nonneg (adaptNonneg v _ (lo v) i) (adaptNonneg v _ (lo v) j))
     simp only[Finset.sum_pair ne,h₁,h₂]at top
     calc (4*n/55)*(1/q i+1/q j)=(4*n/55)/q i+(4*n/55)/q j:=by ring
          _≤ r t+r u:=add_le_add lowT lowU
          _≤_:=top
   · apply le_trans _ (gramHigh48 i j);apply sum_le_sum;intro t _
     exact mul_le_mul (adaptMono t _ _ (hi t) i) (adaptMono t _ _ (hi t) j)
        (adaptNonneg t _ (lo t) j) (adaptNonneg t _ (by norm_num) i)
  exact @gram48

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem removeLabelRow :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), optDef G C=(∑v∈univ.erase u,∑w∈univ.erase u,defect G C v w)+2*(∑w:V,defect G C u w) :=by
  intro pentCycle defect optDef
  have defectSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u := @H11PentSourceJan2.defectSym
  have removeLabelRow {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(u:V):optDef G C=(∑v∈univ.erase u,∑w∈univ.erase u,defect G C v w)+2*(∑w:V,defect G C u w):=by
   have de(v:V):(∑w:V,defect G C v w)=(∑w∈univ.erase u,defect G C v w)+defect G C v u:=
      (Finset.sum_erase_add _ _ (mem_univ u)).symm
   have di:defect G C u u=0:=by simp[defect]
   have sy:(∑v∈univ.erase u,defect G C v u)=∑w:V,defect G C u w:=by
     rw[de u,di,add_zero];apply sum_congr rfl;intro w _;exact defectSym G C w u
   dsimp only[optDef]
   rw[←Finset.sum_erase_add _ _ (mem_univ u)]
   have core: (∑v∈univ.erase u,∑w:V,defect G C v w)=
      (∑v∈univ.erase u,∑w∈univ.erase u,defect G C v w)+(∑v∈univ.erase u,defect G C v u):=by
     rw[←sum_add_distrib];apply sum_congr rfl;intro v _;exact de v
   rw[core,sy];ring
  exact @removeLabelRow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem betterRow :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (_optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C') (u:V) (j:Fin 5), (∑w:V,defect G C u w)≤∑w:V,if G.Adj u w ∧ pentCycle j (C w)=false then (1:ℚ) else 0 :=by
  intro pentCycle defect optDef
  have removeLabelRow : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), optDef G C=(∑v∈univ.erase u,∑w∈univ.erase u,defect G C v w)+2*(∑w:V,defect G C u w) := @H11PentSourceJan2.removeLabelRow
  have betterRow {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C')(u:V)(j:Fin 5):
   (∑w:V,defect G C u w)≤∑w:V,if G.Adj u w ∧ pentCycle j (C w)=false then (1:ℚ) else 0:=by
   let C':V→ Fin 5:=Function.update C u j
   have best:=optimal C';rw[removeLabelRow G C u,removeLabelRow G C' u]at best
   have old(v:V)(ne:v≠u):C' v=C v:=by simp[C',ne]
   have atU:C' u=j:=by simp[C']
   have same:(∑v∈univ.erase u,∑w∈univ.erase u,defect G C' v w)=(∑v∈univ.erase u,∑w∈univ.erase u,defect G C v w):=by
     apply sum_congr rfl;intro v hv;apply sum_congr rfl;intro w hw
     simp only[defect,old v (mem_erase.mp hv).1,old w (mem_erase.mp hw).1]
   have row:(∑w:V,defect G C' u w)=∑w:V,if G.Adj u w ∧ pentCycle j (C w)=false then (1:ℚ) else 0:=by
     apply sum_congr rfl;intro w _;by_cases eq:w=u
     · subst w;simp[defect]
     · simp only[defect,atU,old w eq]
   rw[same,row]at best;linarith only[best]
  exact @betterRow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pickLabel :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5), ∃C':V→ Fin 5,optDef G C'≤ optDef G C ∧ ∀K:V→ Fin 5,optDef G C'≤ optDef G K :=by
  intro pentCycle defect optDef
  have pickLabel {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):
   ∃C':V→ Fin 5,optDef G C'≤ optDef G C ∧ ∀K:V→ Fin 5,optDef G C'≤ optDef G K:=by
   obtain ⟨K,_,least⟩:=Finset.exists_min_image (univ:Finset (V→ Fin 5)) (optDef G) univ_nonempty
   exact ⟨K,least C (mem_univ _),fun f=>least f (mem_univ _)⟩
  exact @pickLabel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cyclicRowCost :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (i:Fin 5), (∑j:Fin 5,q j*(if pentCycle (i+1) j=false then 1 else 0))=(∑j:Fin 5,q j)-pm q i :=by
  intro pentCycle pm
  have cyclicRowCost(q:Fin 5→ℚ)(i:Fin 5):
   (∑j:Fin 5,q j*(if pentCycle (i+1) j=false then 1 else 0))=(∑j:Fin 5,q j)-pm q i:=by
   simp only[Fin.sum_univ_succ,univ_unique,Fin.default_eq_zero,sum_singleton]
   fin_cases i
   · change (q 0*0+(q 1*1+(q 2*0+(q 3*1+(q 4*1)))))=(q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 0+q 2)
     ring
   · change (q 0*1+(q 1*0+(q 2*1+(q 3*0+(q 4*1)))))=(q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 1+q 3)
     ring
   · change (q 0*1+(q 1*1+(q 2*0+(q 3*1+(q 4*0)))))=(q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 2+q 4)
     ring
   · change (q 0*0+(q 1*1+(q 2*1+(q 3*0+(q 4*1)))))=(q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 3+q 0)
     ring
   · change (q 0*1+(q 1*0+(q 2*1+(q 3*1+(q 4*0)))))=(q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 4+q 1)
     ring
  exact @cyclicRowCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem nFub :
  let nMass {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V)(j:Fin 5):ℚ:=
   ((univ:Finset V).filter fun w=>G.Adj u w ∧ C w=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V) (f:Fin 5→ℚ), (∑w:V,if G.Adj u w then f (C w) else 0)=∑j:Fin 5,nMass G C u j*f j :=by
  intro nMass
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @H11PentSourceJan2.sum_guard
  have nFub {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V)(f:Fin 5→ℚ):
   (∑w:V,if G.Adj u w then f (C w) else 0)=∑j:Fin 5,nMass G C u j*f j:=by
   classical
   have pickv(w:V):(if G.Adj u w then f (C w) else 0)=∑j:Fin 5,if G.Adj u w ∧ C w=j then f j else 0:=by
     by_cases e:G.Adj u w <;> simp[e]
   simp_rw[pickv];rw[sum_comm];apply sum_congr rfl;intro j _
   let S:Finset V:=univ.filter fun w=>G.Adj u w ∧ C w=j
   have mh(w:V):w∈S ↔ G.Adj u w ∧ C w=j:=by simp[S]
   simp_rw[←mh];rw[sum_guard S (fun _=>f j)];simp only[sum_const,nsmul_eq_mul];rfl
  exact @nFub

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem nPair :
  let nMass {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V)(j:Fin 5):ℚ:=
   ((univ:Finset V).filter fun w=>G.Adj u w ∧ C w=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V) (f:Fin 5→ Fin 5→ℚ), (∑v:V,if G.Adj u v then (∑w:V,if G.Adj u w then f (C v) (C w) else 0) else 0)=
   ∑i:Fin 5,∑j:Fin 5,nMass G C u i*nMass G C u j*f i j :=by
  intro nMass
  have nFub : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V) (f:Fin 5→ℚ), (∑w:V,if G.Adj u w then f (C w) else 0)=∑j:Fin 5,nMass G C u j*f j := @H11PentSourceJan2.nFub
  have nPair {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V)(f:Fin 5→ Fin 5→ℚ):
   (∑v:V,if G.Adj u v then (∑w:V,if G.Adj u w then f (C v) (C w) else 0) else 0)=
   ∑i:Fin 5,∑j:Fin 5,nMass G C u i*nMass G C u j*f i j:=by
   have inn(v:V):(∑w:V,if G.Adj u w then f (C v) (C w) else 0)=∑j:Fin 5,nMass G C u j*f (C v) j:=nFub G C u _
   simp_rw[inn];rw[nFub G C u (fun i=>∑j:Fin 5,nMass G C u j*f i j)]
   apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
  exact @nPair

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem nCost :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let nMass {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V)(j:Fin 5):ℚ:=
   ((univ:Finset V).filter fun w=>G.Adj u w ∧ C w=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u:V), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then nMass G C u i*nMass G C u j else 0)≤∑v:V,∑w:V,missing G C v w :=by
  intro pentCycle missing nMass
  have nPair : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V) (f:Fin 5→ Fin 5→ℚ), (∑v:V,if G.Adj u v then (∑w:V,if G.Adj u w then f (C v) (C w) else 0) else 0)=
     ∑i:Fin 5,∑j:Fin 5,nMass G C u i*nMass G C u j*f i j := @H11PentSourceJan2.nPair
  have nCost {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(u:V):
   (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then nMass G C u i*nMass G C u j else 0)≤∑v:V,∑w:V,missing G C v w:=by
   let W(i j:Fin 5):ℚ:=if pentCycle i j then 1 else 0
   have sw(i j:Fin 5):(if pentCycle i j then nMass G C u i*nMass G C u j else 0)=nMass G C u i*nMass G C u j*W i j:=by
     cases e:pentCycle i j <;> simp[W,e]
   simp_rw[sw];rw[←nPair G C u W];apply sum_le_sum;intro v _
   have n0(w:V):0≤ missing G C v w:=by dsimp[missing];split <;> norm_num
   by_cases e:G.Adj u v
   · rw[if_pos e];apply sum_le_sum;intro w _
     by_cases f:G.Adj u w
     · have no:¬G.Adj v w:=fun g=>tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e,f,g⟩)
       rw[if_pos f];by_cases cy:pentCycle (C v) (C w)=true <;> simp[W,missing,no,cy]
     · rw[if_neg f];exact n0 w
   · rw[if_neg e];exact sum_nonneg fun w _=>n0 w
  exact @nCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairOptEdges :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let pairSites {V:Type}[Fintype V](C:V→ Fin 5)(i:Fin 5):Finset V:=
   (univ.filter fun v=>C v=i)∪(univ.filter fun v=>C v=i+2);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (i:Fin 5) (S:Finset V) (_sub:S⊆pairSites C i), 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ optDef G C :=by
  intro pentCycle defect pairSites optDef
  have defectRow : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ) := @H11PentSourceJan2.defectRow
  have pairDead : ∀i j k:Fin 5,(j=i ∨ j=i+2) → (k=i ∨ k=i+2) → pentCycle j k=false := @H11PentSourceJan2.pairDead
  have pairOptEdges {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(i:Fin 5)(S:Finset V)(sub:S⊆pairSites C i):
   2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ optDef G C:=by
   have nom(v:V)(hv:v∈S):C v=i ∨ C v=i+2:=by simpa[pairSites] using sub hv
   have row(u:V)(hu:u∈S):((S.filter (G.Adj u)).card:ℚ)≤∑v:V,defect G C u v:=by
     rw[defectRow];apply Nat.cast_le.mpr;apply card_le_card;intro v hv
     exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2,pairDead i _ _ (nom u hu) (nom v (mem_filter.mp hv).1)⟩
   have num:2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)=∑u∈S,((S.filter (G.Adj u)).card:ℚ):=by
     exact_mod_cast two_mul_induce G S
   rw[num];apply le_trans (sum_le_sum row)
   apply Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
   intro u _ _;exact sum_nonneg fun v _=>by dsimp[defect];split <;> norm_num
  exact @pairOptEdges

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem legalCycleLabel :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀i j:Fin 5,i+1=j ∨ j+1=i → pentCycle i j=true :=by
  intro pentCycle
  have legalCycleLabel :∀i j:Fin 5,i+1=j ∨ j+1=i → pentCycle i j=true:=by decide +kernel
  exact @legalCycleLabel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem countGlobalEdits :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (F:Finset (Sym2 V)) (_cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u), (∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card)≤2*F.card :=by
  intro pentCycle
  have cyclSym : ∀i j:Fin 5,pentCycle i j=pentCycle j i := @H11PentSourceJan2.cyclSym
  have legalCycleLabel : ∀i j:Fin 5,i+1=j ∨ j+1=i → pentCycle i j=true := @H11PentSourceJan2.legalCycleLabel
  have countGlobalEdits {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(F:Finset (Sym2 V))
   (cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u):
   (∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card)≤2*F.card:=by
   classical
   let B:SimpleGraph V:=
     { Adj:=fun u v=>G.Adj u v ∧ pentCycle (C u) (C v)=false
       symm:=⟨fun u v h=>⟨h.1.symm,(cyclSym (C v) (C u)).trans h.2⟩⟩
       loopless:=⟨fun u h=>G.loopless.irrefl u h.1⟩ }
   have eq(u:V):((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card=B.degree u:=by
     rw[←SimpleGraph.card_neighborFinset_eq_degree,B.neighborFinset_eq_filter]
   have sub:B.edgeFinset⊆F:=by
     intro e
     induction e using Sym2.inductionOn with
     | hf u v =>
       intro hv
       have edge:B.Adj u v:=(B.mem_edgeSet).mp ((B.mem_edgeFinset).mp hv)
       change G.Adj u v ∧ pentCycle (C u) (C v)=false at edge
       rcases cover u v edge.1 with h|law
       · exact h
       · have no:=legalCycleLabel _ _ law
         rw[edge.2]at no;contradiction
   simp_rw[eq];rw[B.sum_degrees_eq_twice_card_edges];exact Nat.mul_le_mul_left 2 (card_le_card sub)
  exact @countGlobalEdits

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sortedCoverNumbers(r s t:ℚ)(nn:0≤ t)(a:t≤ r)(b:t≤ s):
 5*(r+s+t)^2≤9*(r^2+s^2+r*s+t*(r+s)):=by
 nlinarith only[sq_nonneg (r-t),sq_nonneg (s-t),sq_nonneg (r-s),
      mul_nonneg nn (sub_nonneg.mpr a),mul_nonneg nn (sub_nonneg.mpr b)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sharpCoverNumbers(A B x y z:ℚ)(px:0≤ x)(py:0≤ y)(pz:0≤ z)
 (a:z≤ A)(b:y≤ B)(c:x+y≤ A+B)(d:x+z≤ A+B):
 5*(x+y+z)^2≤9*(x*(A+B)+y*B+y*z+z*A):=by
 by_cases xy:x≤ y
 · by_cases xz:x≤ z
   · have h:=sortedCoverNumbers y z x px xy xz
     nlinarith only[h,mul_nonneg px (sub_nonneg.mpr a),mul_nonneg px (sub_nonneg.mpr b),
       mul_nonneg py (sub_nonneg.mpr b),mul_nonneg pz (sub_nonneg.mpr a)]
   · have zx:=le_of_lt (lt_of_not_ge xz);have zy:=zx.trans xy
     have h:=sortedCoverNumbers x y z pz zx zy
     nlinarith only[h,mul_nonneg px (sub_nonneg.mpr c),mul_nonneg pz (sub_nonneg.mpr c),
       mul_nonneg (sub_nonneg.mpr zy) (sub_nonneg.mpr b)]
 · have yx:=le_of_lt (lt_of_not_ge xy)
   by_cases yz:y≤ z
   · have h:=sortedCoverNumbers x z y py yx yz
     nlinarith only[h,mul_nonneg px (sub_nonneg.mpr d),mul_nonneg py (sub_nonneg.mpr d),
        mul_nonneg (sub_nonneg.mpr yz) (sub_nonneg.mpr a)]
   · have zy:=le_of_lt (lt_of_not_ge yz);have zx:=zy.trans yx
     have h:=sortedCoverNumbers x y z pz zx zy
     nlinarith only[h,mul_nonneg px (sub_nonneg.mpr c),mul_nonneg pz (sub_nonneg.mpr c),
       mul_nonneg (sub_nonneg.mpr zy) (sub_nonneg.mpr b)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sharpFiveCover :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (_pos:∀j,0≤ q j) (i:Fin 5) (_maxi:∀j,pm q j≤ pm q i), 10*((∑j:Fin 5,q j)-pm q i)^2≤9*(∑j:Fin 5,∑k:Fin 5,if pentCycle j k then q j*q k else 0) :=by
  intro pentCycle pm
  have sharpCoverNumbers : ∀ (A B x y z:ℚ) (_px:0≤ x) (_py:0≤ y) (_pz:0≤ z) (_a:z≤ A) (_b:y≤ B) (_c:x+y≤ A+B) (_d:x+z≤ A+B), 5*(x+y+z)^2≤9*(x*(A+B)+y*B+y*z+z*A) := @H11PentSourceJan2.sharpCoverNumbers
  have sharpFiveCover(q:Fin 5→ℚ)(pos:∀j,0≤ q j)(i:Fin 5)(maxi:∀j,pm q j≤ pm q i):
   10*((∑j:Fin 5,q j)-pm q i)^2≤9*(∑j:Fin 5,∑k:Fin 5,if pentCycle j k then q j*q k else 0):=by
   simp only[Fin.sum_univ_succ,univ_unique,Fin.default_eq_zero,sum_singleton]
   fin_cases i
   · have h₁:=maxi 2;have h₂:=maxi 3;have h₃:=maxi 1;have h₄:=maxi 4
     change q 2+q 4≤(q 0+q 2) at h₁
     change q 3+q 0≤(q 0+q 2) at h₂
     change q 1+q 3≤(q 0+q 2) at h₃
     change q 4+q 1≤(q 0+q 2) at h₄
     have h:=sharpCoverNumbers (q 0) (q 2) (q 1) (q 3) (q 4) (pos 1) (pos 3) (pos 4) (by linarith only[h₁]) (by linarith only[h₂]) (by linarith only[h₃]) (by linarith only[h₄])
     change 10*((q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 0+q 2))^2≤9*((0+(q 0*q 1+(0+(0+(q 0*q 4)))))+((q 1*q 0+(0+(q 1*q 2+(0+(0)))))+((0+(q 2*q 1+(0+(q 2*q 3+(0)))))+((0+(0+(q 3*q 2+(0+(q 3*q 4)))))+((q 4*q 0+(0+(0+(q 4*q 3+(0))))))))))
     nlinarith only[h]
   · have h₁:=maxi 3;have h₂:=maxi 4;have h₃:=maxi 2;have h₄:=maxi 0
     change q 3+q 0≤(q 1+q 3) at h₁
     change q 4+q 1≤(q 1+q 3) at h₂
     change q 2+q 4≤(q 1+q 3) at h₃
     change q 0+q 2≤(q 1+q 3) at h₄
     have h:=sharpCoverNumbers (q 1) (q 3) (q 2) (q 4) (q 0) (pos 2) (pos 4) (pos 0) (by linarith only[h₁]) (by linarith only[h₂]) (by linarith only[h₃]) (by linarith only[h₄])
     change 10*((q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 1+q 3))^2≤9*((0+(q 0*q 1+(0+(0+(q 0*q 4)))))+((q 1*q 0+(0+(q 1*q 2+(0+(0)))))+((0+(q 2*q 1+(0+(q 2*q 3+(0)))))+((0+(0+(q 3*q 2+(0+(q 3*q 4)))))+((q 4*q 0+(0+(0+(q 4*q 3+(0))))))))))
     nlinarith only[h]
   · have h₁:=maxi 4;have h₂:=maxi 0;have h₃:=maxi 3;have h₄:=maxi 1
     change q 4+q 1≤(q 2+q 4) at h₁
     change q 0+q 2≤(q 2+q 4) at h₂
     change q 3+q 0≤(q 2+q 4) at h₃
     change q 1+q 3≤(q 2+q 4) at h₄
     have h:=sharpCoverNumbers (q 2) (q 4) (q 3) (q 0) (q 1) (pos 3) (pos 0) (pos 1) (by linarith only[h₁]) (by linarith only[h₂]) (by linarith only[h₃]) (by linarith only[h₄])
     change 10*((q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 2+q 4))^2≤9*((0+(q 0*q 1+(0+(0+(q 0*q 4)))))+((q 1*q 0+(0+(q 1*q 2+(0+(0)))))+((0+(q 2*q 1+(0+(q 2*q 3+(0)))))+((0+(0+(q 3*q 2+(0+(q 3*q 4)))))+((q 4*q 0+(0+(0+(q 4*q 3+(0))))))))))
     nlinarith only[h]
   · have h₁:=maxi 0;have h₂:=maxi 1;have h₃:=maxi 4;have h₄:=maxi 2
     change q 0+q 2≤(q 3+q 0) at h₁
     change q 1+q 3≤(q 3+q 0) at h₂
     change q 4+q 1≤(q 3+q 0) at h₃
     change q 2+q 4≤(q 3+q 0) at h₄
     have h:=sharpCoverNumbers (q 3) (q 0) (q 4) (q 1) (q 2) (pos 4) (pos 1) (pos 2) (by linarith only[h₁]) (by linarith only[h₂]) (by linarith only[h₃]) (by linarith only[h₄])
     change 10*((q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 3+q 0))^2≤9*((0+(q 0*q 1+(0+(0+(q 0*q 4)))))+((q 1*q 0+(0+(q 1*q 2+(0+(0)))))+((0+(q 2*q 1+(0+(q 2*q 3+(0)))))+((0+(0+(q 3*q 2+(0+(q 3*q 4)))))+((q 4*q 0+(0+(0+(q 4*q 3+(0))))))))))
     nlinarith only[h]
   · have h₁:=maxi 1;have h₂:=maxi 2;have h₃:=maxi 0;have h₄:=maxi 3
     change q 1+q 3≤(q 4+q 1) at h₁
     change q 2+q 4≤(q 4+q 1) at h₂
     change q 0+q 2≤(q 4+q 1) at h₃
     change q 3+q 0≤(q 4+q 1) at h₄
     have h:=sharpCoverNumbers (q 4) (q 1) (q 0) (q 2) (q 3) (pos 0) (pos 2) (pos 3) (by linarith only[h₁]) (by linarith only[h₂]) (by linarith only[h₃]) (by linarith only[h₄])
     change 10*((q 0+(q 1+(q 2+(q 3+(q 4)))))-(q 4+q 1))^2≤9*((0+(q 0*q 1+(0+(0+(q 0*q 4)))))+((q 1*q 0+(0+(q 1*q 2+(0+(0)))))+((0+(q 2*q 1+(0+(q 2*q 3+(0)))))+((0+(0+(q 3*q 2+(0+(q 3*q 4)))))+((q 4*q 0+(0+(0+(q 4*q 3+(0))))))))))
     nlinarith only[h]
  exact @sharpFiveCover

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem nearRowSharp :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  let nMass {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u:V)(j:Fin 5):ℚ:=
   ((univ:Finset V).filter fun w=>G.Adj u w ∧ C w=j).card;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C') (u:V), 10*(∑v:V,defect G C u v)^2≤9*(∑v:V,∑w:V,missing G C v w) :=by
  intro pentCycle defect missing pm optDef nMass
  have betterRow : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (_optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C') (u:V) (j:Fin 5), (∑w:V,defect G C u w)≤∑w:V,if G.Adj u w ∧ pentCycle j (C w)=false then (1:ℚ) else 0 := @H11PentSourceJan2.betterRow
  have cyclicRowCost : ∀ (q:Fin 5→ℚ) (i:Fin 5), (∑j:Fin 5,q j*(if pentCycle (i+1) j=false then 1 else 0))=(∑j:Fin 5,q j)-pm q i := @H11PentSourceJan2.cyclicRowCost
  have nFub : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V) (f:Fin 5→ℚ), (∑w:V,if G.Adj u w then f (C w) else 0)=∑j:Fin 5,nMass G C u j*f j := @H11PentSourceJan2.nFub
  have nCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u:V), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then nMass G C u i*nMass G C u j else 0)≤∑v:V,∑w:V,missing G C v w := @H11PentSourceJan2.nCost
  have sharpFiveCover : ∀ (q:Fin 5→ℚ) (_pos:∀j,0≤ q j) (i:Fin 5) (_maxi:∀j,pm q j≤ pm q i), 10*((∑j:Fin 5,q j)-pm q i)^2≤9*(∑j:Fin 5,∑k:Fin 5,if pentCycle j k then q j*q k else 0) := @H11PentSourceJan2.sharpFiveCover
  have nearRowSharp {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C')(u:V):
   10*(∑v:V,defect G C u v)^2≤9*(∑v:V,∑w:V,missing G C v w):=by
   let q:Fin 5→ℚ:=nMass G C u
   obtain ⟨i,_,best⟩:=Finset.exists_max_image (univ:Finset (Fin 5)) (pm q) univ_nonempty
   have px(j:Fin 5):0≤ q j:=by dsimp only[q,nMass];positivity
   have h:=sharpFiveCover q px i (fun j=>best j (mem_univ _))
   have row:=betterRow G C optimal u (i+1)
   have ind(w:V):(if G.Adj u w ∧ pentCycle (i+1) (C w)=false then (1:ℚ) else 0)=
     if G.Adj u w then (if pentCycle (i+1) (C w)=false then (1:ℚ) else 0) else 0:=by by_cases e:G.Adj u w <;> simp[e]
   simp_rw[ind]at row
   rw[nFub G C u (fun j=>if pentCycle (i+1) j=false then (1:ℚ)else 0)]at row
   change _≤∑j:Fin 5,q j*(if pentCycle (i+1) j=false then 1 else 0)at row
   rw[cyclicRowCost]at row
   have r0:0≤∑v:V,defect G C u v:=sum_nonneg fun v _=>by dsimp[defect];split <;> norm_num
   have sq:=sq_le_sq' (by linarith only[r0,row]) row
   have pr:=nCost G tri C u
   change (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j else 0)≤_ at pr
   linarith only[sq,h,pr]
  exact @nearRowSharp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem hornNumbers(a b c d e:ℚ)(ha:0≤ a)(hb:a≤ b)(hc:a≤ c)(hd:a≤ d)(he:a≤ e):
 4*(a*b+b*c+c*d+d*e+e*a)≤(a+b+c+d+e)^2:=by
 nlinarith only[sq_nonneg ((b-a)+(d-a)-(c-a)-(e-a)),mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr he),
  sq_nonneg a,mul_nonneg ha (sub_nonneg.mpr hb),mul_nonneg ha (sub_nonneg.mpr hc),mul_nonneg ha (sub_nonneg.mpr hd),mul_nonneg ha (sub_nonneg.mpr he)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem fiveHorn(q:Fin 5→ℚ)(nn:∀i,0≤ q i):
 4*(∑i:Fin 5,q i*q (i+1))≤(∑i:Fin 5,q i)^2:=by
 obtain ⟨k,_,lo⟩:=Finset.exists_min_image (univ:Finset (Fin 5)) q univ_nonempty
 have h:=hornNumbers (q k) (q (k+1)) (q (k+2)) (q (k+3)) (q (k+4)) (nn _)
     (lo _ (mem_univ _)) (lo _ (mem_univ _)) (lo _ (mem_univ _)) (lo _ (mem_univ _))
 simp only[Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
 change 4*(q 0*q 1+(q 1*q 2+(q 2*q 3+(q 3*q 4+(q 4*q 0)))))≤(q 0+(q 1+(q 2+(q 3+(q 4)))))^2
 fin_cases k
 · change 4*(q 0*q 1+q 1*q 2+q 2*q 3+q 3*q 4+q 4*q 0)≤(q 0+q 1+q 2+q 3+q 4)^2 at h
   nlinarith only[h]
 · change 4*(q 1*q 2+q 2*q 3+q 3*q 4+q 4*q 0+q 0*q 1)≤(q 1+q 2+q 3+q 4+q 0)^2 at h
   nlinarith only[h]
 · change 4*(q 2*q 3+q 3*q 4+q 4*q 0+q 0*q 1+q 1*q 2)≤(q 2+q 3+q 4+q 0+q 1)^2 at h
   nlinarith only[h]
 · change 4*(q 3*q 4+q 4*q 0+q 0*q 1+q 1*q 2+q 2*q 3)≤(q 3+q 4+q 0+q 1+q 2)^2 at h
   nlinarith only[h]
 · change 4*(q 4*q 0+q 0*q 1+q 1*q 2+q 2*q 3+q 3*q 4)≤(q 4+q 0+q 1+q 2+q 3)^2 at h
   nlinarith only[h]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem siteWeightFub :
  let siteWeight {V:Type}[Fintype V](C:V→ Fin 5)(b:V→ℚ)(j:Fin 5):ℚ:=
   ∑u:V,if C u=j then b u else 0;
  ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (b:V→ℚ) (f:Fin 5→ℚ), (∑u:V,b u*f (C u))=∑j:Fin 5,siteWeight C b j*f j :=by
  intro siteWeight
  have siteWeightFub {V:Type}[Fintype V](C:V→ Fin 5)(b:V→ℚ)(f:Fin 5→ℚ):
   (∑u:V,b u*f (C u))=∑j:Fin 5,siteWeight C b j*f j:=by
    symm
    calc (∑j:Fin 5,siteWeight C b j*f j)=∑j:Fin 5,∑u:V,if C u=j then b u*f j else 0:=by
           simp only[siteWeight,sum_mul,ite_mul,zero_mul]
         _=∑u:V,b u*f (C u):=by rw[sum_comm];simp
  exact @siteWeightFub

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem missingMoment :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let siteWeight {V:Type}[Fintype V](C:V→ Fin 5)(b:V→ℚ)(j:Fin 5):ℚ:=
   ∑u:V,if C u=j then b u else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:V→ℚ) (_nn:∀u,0≤ b u), (∑u:V,∑v:V,missing G C u v*(b u*b v))≤(∑u:V,b u)^2/2 :=by
  intro pentCycle missing siteWeight
  have fiveHorn : ∀ (q:Fin 5→ℚ) (_nn:∀i,0≤ q i), 4*(∑i:Fin 5,q i*q (i+1))≤(∑i:Fin 5,q i)^2 := @H11PentSourceJan2.fiveHorn
  have siteWeightFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (b:V→ℚ) (f:Fin 5→ℚ), (∑u:V,b u*f (C u))=∑j:Fin 5,siteWeight C b j*f j := @H11PentSourceJan2.siteWeightFub
  have missingMoment {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(b:V→ℚ)(nn:∀u,0≤ b u):
   (∑u:V,∑v:V,missing G C u v*(b u*b v))≤(∑u:V,b u)^2/2:=by
   let q:Fin 5→ℚ:=siteWeight C b
   let w(i j:Fin 5):ℚ:=if pentCycle i j then 1 else 0
   have good(u v:V):missing G C u v*(b u*b v)≤ b u*(b v*w (C u) (C v)):=by
     dsimp[w,missing];by_cases cy:pentCycle (C u) (C v)=true <;> by_cases ed:G.Adj u v <;>
         simp[cy,ed,mul_nonneg (nn u) (nn v)]
   have Q(i:Fin 5):0≤ q i:=by
     change 0≤∑u:V,if C u=i then b u else 0
     apply sum_nonneg;intro u _
     split
     · exact nn _
     · exact le_rfl
   have ss:(∑i:Fin 5,q i)=(∑u:V,b u):=by simpa[q]using (siteWeightFub C b (fun _=>1)).symm
   have inc:(∑u:V,∑v:V,b u*(b v*w (C u) (C v)))=∑i:Fin 5,∑j:Fin 5,q i*(q j*w i j):=by
     simp_rw[←mul_sum]
     have inside(u:V):(∑v:V,b v*w (C u) (C v))=∑j:Fin 5,q j*w (C u) j:=siteWeightFub C b _
     simp_rw[inside];exact siteWeightFub C b (fun i=>∑j:Fin 5,q j*w i j)
   have dbl:(∑i:Fin 5,∑j:Fin 5,q i*(q j*w i j))=2*(∑i:Fin 5,q i*q (i+1)):=by
     simp only[Fin.sum_univ_succ,univ_unique,Fin.default_eq_zero,sum_singleton]
     change (q 0*(q 0*0)+(q 0*(q 1*1)+(q 0*(q 2*0)+(q 0*(q 3*0)+(q 0*(q 4*1))))))+((q 1*(q 0*1)+(q 1*(q 1*0)+(q 1*(q 2*1)+(q 1*(q 3*0)+(q 1*(q 4*0))))))+((q 2*(q 0*0)+(q 2*(q 1*1)+(q 2*(q 2*0)+(q 2*(q 3*1)+(q 2*(q 4*0))))))+((q 3*(q 0*0)+(q 3*(q 1*0)+(q 3*(q 2*1)+(q 3*(q 3*0)+(q 3*(q 4*1))))))+((q 4*(q 0*1)+(q 4*(q 1*0)+(q 4*(q 2*0)+(q 4*(q 3*1)+(q 4*(q 4*0))))))))))=2*(q 0*q 1+(q 1*q 2+(q 2*q 3+(q 3*q 4+(q 4*q 0)))))
     ring
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>good u v))
   rw[inc,dbl]at top;have h:=fiveHorn q Q;rw[ss]at h;linarith only[top,h]
  exact @missingMoment

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem productSplit(n D Z M d:ℚ)(nn:0< n)(dz:0≤ Z)(zd:Z≤ D)(dd:0≤ d)
 (row:10*d^2≤9*M)(small:1000*D≤ n^2)
 (charge:∀ R L:ℚ,0≤ R→0≤ L→ d*R≤ L→
    L*R*(1933*n/10000)*(D+Z)≤ L^2*M+R^2*D^2/2):
 77*(D+Z/2)≤23*M:=by
 let R:=D+Z/2;let S:=D+Z;let c:ℚ:=549/10000
 have cube:R^3≤ D*S^2:=by
   dsimp only[R,S]
   nlinarith only[mul_nonneg (sq_nonneg D) dz,mul_nonneg (sq_nonneg Z) (sub_nonneg.mpr zd),mul_nonneg (sq_nonneg Z) (dz.trans zd)]
 have sp:0≤ S:=by dsimp only[S];linarith only[dz,zd]
 have rp:0≤ R:=by dsimp only[R];linarith only[dz,zd]
 have splitR:R≤ S:=by dsimp only[R,S];linarith only[dz]
 by_contra! h
 change 23*M<77*R at h
 have dr:d*R≤ c*n*S:=by
   by_contra! h1
   have h2:0≤ c*n*S:=mul_nonneg (mul_nonneg (by dsimp[c];norm_num) nn.le) sp
   have g:=mul_pos (sub_pos.mpr h1) (show 0< d*R+c*n*S by linarith only[h1,h2])
   have k:230*d^2≤9*77*R:=by linarith only[row,h]
   have b1:=mul_le_mul_of_nonneg_right k (sq_nonneg R)
   have b2:=mul_le_mul_of_nonneg_right small (sq_nonneg S)
   dsimp only[c] at g
   nlinarith only[g,b1,cube,b2,mul_nonneg (sq_nonneg n) (sq_nonneg S)]
 have g:0< R:=by nlinarith only[h,row,sq_nonneg d]
 have gs:0< S:=lt_of_lt_of_le g splitR
 have cr:=charge R (c*n*S) rp (by dsimp[c];positivity) dr
 have mm:M≤(77/23)*R:=by linarith only[h]
 have b1:=mul_le_mul_of_nonneg_left mm (sq_nonneg (c*n*S))
 have ds:D≤ S:=by dsimp only[S];linarith only[dz]
 have ds2:R*D≤ S*S:=mul_le_mul splitR ds (dz.trans zd) sp
 have b2:=mul_le_mul_of_nonneg_right ds2 (mul_nonneg rp (dz.trans zd))
 have b3:=mul_le_mul_of_nonneg_right small (mul_nonneg rp (sq_nonneg S))
 dsimp only[c]at cr b1
 nlinarith only[cr,b1,b2,b3,mul_pos (mul_pos (sq_pos_of_pos nn) (sq_pos_of_pos gs)) g]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem productAccounts :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (s L m:ℚ) (_s0:0≤ s) (_l0:0≤ L) (_m0:0≤ m) (_each:∀j,m≤ wsum C j) (_deg:∀u:V,(∑v:V,defect G C u v)*s≤ L), L*s*m*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))≤
   L^2*(∑u:V,∑w:V,missing G C u w)+s^2*((∑u:V,∑v:V,defect G C u v)^2/2) :=by
  intro pentCycle defect diagonalDefect missing witness wsum
  have defectSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u := @H11PentSourceJan2.defectSym
  have witnessPoint : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u v w:V), witness G C u v w≤
     defect G C u v*(missing G C u w+missing G C v w) := @H11PentSourceJan2.witnessPoint
  have witnessLower : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:ℚ) (_nn:0≤ b) (_each:∀j,b≤ wsum C j) (u v:V), b*(defect G C u v+diagonalDefect G C u v)≤∑w:V,witness G C u v w := @H11PentSourceJan2.witnessLower
  have missingSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), missing G C u v=missing G C v u := @H11PentSourceJan2.missingSym
  have missingMoment : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:V→ℚ) (_nn:∀u,0≤ b u), (∑u:V,∑v:V,missing G C u v*(b u*b v))≤(∑u:V,b u)^2/2 := @H11PentSourceJan2.missingMoment
  have productAccounts {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(s L m:ℚ)(s0:0≤ s)(l0:0≤ L)(m0:0≤ m)(each:∀j,m≤ wsum C j)
   (deg:∀u:V,(∑v:V,defect G C u v)*s≤ L):
   L*s*m*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))≤
   L^2*(∑u:V,∑w:V,missing G C u w)+s^2*((∑u:V,∑v:V,defect G C u v)^2/2):=by
   let b(u:V):ℚ:=∑v:V,defect G C u v
   let row(u:V):ℚ:=∑w:V,missing G C u w
   have b0(u:V):0≤ b u:=sum_nonneg fun v _=>by dsimp[defect];split <;> norm_num
   have mi(u w:V):0≤ missing G C u w:=by dsimp[missing];split <;> norm_num
   have rows(u v:V):(∑w:V,defect G C u v*(missing G C u w+missing G C v w))=
        defect G C u v*row u+defect G C u v*row v:=by simp only[row,mul_add,sum_add_distrib,←mul_sum]
   have sym:(∑u:V,∑v:V,defect G C u v*row v)=∑u:V,∑v:V,defect G C u v*row u:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;rw[defectSym G C v u]
   have lhs(u v:V):m*(defect G C u v+diagonalDefect G C u v)≤
         defect G C u v*row u+defect G C u v*row v:=by
     rw[←rows];apply le_trans (witnessLower G C m m0 each u v);apply sum_le_sum;intro w _;exact witnessPoint G tri C u v w
   have tally:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>lhs u v))
   simp only[←mul_sum,sum_add_distrib]at tally;rw[sym]at tally
   let B:ℚ:=∑u:V,∑w:V,b u*missing G C u w
   have beq:(∑u:V,∑v:V,defect G C u v*row u)=B:=by
     apply sum_congr rfl;intro u _;rw[←sum_mul,←mul_sum]
   rw[beq]at tally
   have switch:(∑u:V,∑w:V,b w*missing G C u w)=B:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro w _;rw[missingSym G C w u]
   have endpoint(u w:V):(L*s)*(b u*missing G C u w)+(L*s)*(b w*missing G C u w)≤
       L^2*missing G C u w+s^2*(missing G C u w*(b u*b w)):=by
     have pos:=mul_nonneg (sub_nonneg.mpr (deg u)) (sub_nonneg.mpr (deg w))
     have scal:L*s*(b u+b w)≤ L^2+s^2*(b u*b w):=by
       change 0≤(L-b u*s)*(L-b w*s) at pos;nlinarith only[pos]
     have h:=mul_le_mul_of_nonneg_right scal (mi u w);linarith only[h]
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun w _=>endpoint u w))
   simp only[sum_add_distrib,←mul_sum]at top;rw[switch]at top
   have bnd:=missingMoment G C b b0
   have sc:=mul_le_mul_of_nonneg_left tally (mul_nonneg l0 s0)
   have group:(∑u:V,b u*(∑w:V,missing G C u w))=B:=by dsimp only[B];simp only[mul_sum]
   rw[group]at top
   change (L*s)*B+(L*s)*B≤_ at top
   change _≤(∑u:V,∑v:V,defect G C u v)^2/2 at bnd
   have q:=mul_le_mul_of_nonneg_left bnd (sq_nonneg s)
   linarith only[top,sc,q]
  exact @productAccounts

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem size2000 :
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4033*n) (j:Fin 5), 1934*n≤10000*q j ∧ 10000*q j≤2099*n :=by
  intro pm
  have pairGap : ∀ (q:Fin 5→ℚ) (j:Fin 5), (∑i:Fin 5,q i)-q j=pm q (j+1)+pm q (j+2) ∧
     (∑i:Fin 5,q i)+q j=pm q j+pm q (j+3)+pm q (j+4) := @H11PentSourceJan2.pairGap
  have size2000(q:Fin 5→ℚ)(n:ℚ)(total:∑i:Fin 5,q i=n)
   (maxPair:∀i:Fin 5,10000*pm q i≤4033*n)(j:Fin 5):
   1934*n≤10000*q j ∧ 10000*q j≤2099*n:=by
   have h:=pairGap q j;rw[total]at h
   constructor
   · linarith only[h.1,maxPair (j+1),maxPair (j+2)]
   · linarith only[h.2,maxPair j,maxPair (j+3),maxPair (j+4)]
  exact @size2000

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ratio2000 :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let opp(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+4 else t.1+1;
  let ratio(q:Fin 5→ℚ)(n:ℚ)(t:Fin 5×Bool):ℚ:=(n/2-pm q t.1)/q (ptr t);
  ∀ (q:Fin 5→ℚ) (n:ℚ) (_pos:0< n) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4033*n) (t:Fin 5×Bool), (23:ℚ)/50≤ ratio q n t ∧ ratio q n t≤(27:ℚ)/50 ∧
   ratio q n t*q (ptr t)=n/2-pm q t.1 :=by
  intro ptr pm opp ratio
  have partGap : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool), pm q t.1+q (ptr t)+pm q (opp t)=∑j:Fin 5,q j := @H11PentSourceJan2.partGap
  have size2000 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4033*n) (j:Fin 5), 1934*n≤10000*q j ∧ 10000*q j≤2099*n := @H11PentSourceJan2.size2000
  have ratio2000(q:Fin 5→ℚ)(n:ℚ)(pos:0< n)(total:∑i:Fin 5,q i=n)
   (maxPair:∀i:Fin 5,10000*pm q i≤4033*n)(t:Fin 5×Bool):
   (23:ℚ)/50≤ ratio q n t ∧ ratio q n t≤(27:ℚ)/50 ∧
   ratio q n t*q (ptr t)=n/2-pm q t.1:=by
   have both:=size2000 q n total maxPair (ptr t);have hq:0< q (ptr t):=by linarith only[both.1,pos]
   have gap:=partGap q t;rw[total]at gap
   dsimp only[ratio];constructor
   · apply (le_div_iff₀ hq).mpr;linarith only[both.2,maxPair t.1,pos]
   constructor
   · apply (div_le_iff₀ hq).mpr;linarith only[both.2,gap,maxPair (opp t),pos]
   exact div_mul_cancel₀ _ (ne_of_gt hq)
  exact @ratio2000

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem productHigh :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀i j:Fin 5,trialGram (fun _=>27/50) i j≤(231:ℚ)/50 ∧
   trialGram (fun _=>27/50) i j≤(if i=j then (231:ℚ)/50 else (77:ℚ)/25) :=by
  intro ptr pick aw trialGram
  have productHigh:∀i j:Fin 5,trialGram (fun _=>27/50) i j≤(231:ℚ)/50 ∧
   trialGram (fun _=>27/50) i j≤(if i=j then (231:ℚ)/50 else (77:ℚ)/25):=by decide +kernel
  exact @productHigh

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem productLow :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀i j:Fin 5,pentCycle i j=true → (23:ℚ)/25≤ trialGram (fun _=>23/50) i j :=by
  intro pentCycle ptr pick aw trialGram
  have productLow:∀i j:Fin 5,pentCycle i j=true → (23:ℚ)/25≤ trialGram (fun _=>23/50) i j:=by decide +kernel
  exact @productLow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem productPrices :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0< q j) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_fill:∀t,967*n/10000≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (23:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(231:ℚ)/50) ∧
   (pentCycle i j=true → (967*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
   (trialGram r i j≤ if i=j then (231:ℚ)/50 else (77:ℚ)/25) :=by
  intro pentCycle ptr pick aw trialGram
  have adaptMono : ∀ (t:Fin 5×Bool) (r s:ℚ) (_h:r≤ s) (j:Fin 5), aw t r j≤ aw t s j := @H11PentSourceJan2.adaptMono
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @H11PentSourceJan2.adaptNonneg
  have gram48 : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0< q j) (_lo:∀t,0≤ r t) (_hi:∀t,r t≤(23:ℚ)/31) (_fill:∀t,4*n/55≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (4*n/55)*(1/q i+1/q j)≤(∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)) ∧
     (∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)≤(if i=j then (216:ℚ)/31 else (108:ℚ)/31) := @H11PentSourceJan2.gram48
  have productHigh : ∀i j:Fin 5,trialGram (fun _=>27/50) i j≤(231:ℚ)/50 ∧
     trialGram (fun _=>27/50) i j≤(if i=j then (231:ℚ)/50 else (77:ℚ)/25) := @H11PentSourceJan2.productHigh
  have productLow : ∀i j:Fin 5,pentCycle i j=true → (23:ℚ)/25≤ trialGram (fun _=>23/50) i j := @H11PentSourceJan2.productLow
  have productPrices(q:Fin 5→ℚ)(n:ℚ)(r:(Fin 5×Bool)→ℚ)(pos:∀j,0< q j)
   (lo:∀t,(23:ℚ)/50≤ r t)(hi:∀t,r t≤(27:ℚ)/50)(fill:∀t,967*n/10000≤ r t*q (ptr t))(i j:Fin 5):
   (pentCycle i j=true → (23:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(231:ℚ)/50) ∧
   (pentCycle i j=true → (967*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
   (trialGram r i j≤ if i=j then (231:ℚ)/50 else (77:ℚ)/25):=by
   have rp(t:Fin 5×Bool):0≤ r t:=le_trans (by norm_num) (lo t)
   have low:trialGram (fun _=>23/50) i j≤ trialGram r i j:=by
     apply sum_le_sum;intro t _
     exact mul_le_mul (adaptMono t _ _ (lo t) i) (adaptMono t _ _ (lo t) j) (adaptNonneg t _ (by norm_num) j) (adaptNonneg t _ (rp t) i)
   have high:trialGram r i j≤ trialGram (fun _=>27/50) i j:=by
     apply sum_le_sum;intro t _
     exact mul_le_mul (adaptMono t _ _ (hi t) i) (adaptMono t _ _ (hi t) j) (adaptNonneg t _ (rp t) j) (adaptNonneg t _ (by norm_num) i)
   refine ⟨fun cy=>(productLow i j cy).trans low,high.trans (productHigh i j).1,?_,high.trans (productHigh i j).2⟩
   let N:ℚ:=(55/4)*(967*n/10000)
   have eq:4*N/55=967*n/10000:=by dsimp[N];ring
   have h:=gram48 q N r pos rp (fun t=>(hi t).trans (by norm_num)) (fun t=>by rw[eq];exact fill t) i j
   rw[eq]at h;exact h.1
  exact @productPrices

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem roundProductTrials :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ ℚ) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (credit fee:V→ V→ℚ) (_price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
       50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v) (_budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle ptr pick aw pm wsum trialGram
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @H11PentSourceJan2.classFub
  have totalWeights : ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V := @H11PentSourceJan2.totalWeights
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @H11PentSourceJan2.adaptNonneg
  have adaptCap : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:r≤1) (j:Fin 5), aw t r j≤1 := @H11PentSourceJan2.adaptCap
  have adaptMass : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,q i*aw t r i)=pm q t.1+r*q (ptr t) := @H11PentSourceJan2.adaptMass
  have tenCost : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (r:(Fin 5×Bool)→ℚ) (_reach:∀t,r t*q (ptr t)=n/2-pm q t.1), (∑t:Fin 5×Bool,∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t (r t) i*aw t (r t) j) else 0)
     ≤2*n^2/5 := @H11PentSourceJan2.tenCost
  have pairClassFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ Fin 5→ ℚ), (∑u:V,∑v:V,f (C u) (C v))=∑i:Fin 5,∑j:Fin 5,wsum C i*wsum C j*f i j := @H11PentSourceJan2.pairClassFub
  have tripleSwap : ∀ {T V:Type} [Fintype T] [Fintype V] (f:T→ V→ V→ ℚ), (∑t:T,∑u:V,∑v:V,f t u v)=∑u:V,∑v:V,∑t:T,f t u v := @H11PentSourceJan2.tripleSwap
  have roundProductTrials {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(r:(Fin 5×Bool)→ ℚ)(lo:∀t,(23:ℚ)/50≤ r t)(hi:∀t,r t≤(27:ℚ)/50)
   (reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1)
   (credit fee:V→ V→ℚ)
   (price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
       50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v)
   (budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let q:Fin 5→ℚ:=wsum C;let n:ℚ:=Fintype.card V
   let a(t:Fin 5×Bool)(i:Fin 5):ℚ:=aw t (r t) i
   let F(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,a t i*a t j
   let J (i j:Fin 5):ℚ:=if pentCycle i j then F i j else 0
   have pos(t:Fin 5×Bool):0≤ r t:=le_trans (by norm_num) (lo t)
   have W(t:Fin 5×Bool):(∑v:V,a t (C v))=n/2:=by
     rw[classFub C (a t)]
     change (∑j:Fin 5,q j*aw t (r t) j)=n/2
     rw[adaptMass,reach];ring
   have tc:=tenCost q n (totalWeights C) r reach
   have full:(∑u:V,∑v:V,J (C u) (C v))≤2*n^2/5:=by
     rw[pairClassFub C J]
     apply le_trans _ tc
     rw[tripleSwap]
     apply le_of_eq;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
     by_cases e:pentCycle i j=true
     · simp only[e,if_true,J,F,←mul_sum,a,q]
     · simp[e,J]
   have pt(u v:V):50*(if G.Adj u v then F (C u) (C v) else 0)+credit u v≤50*J (C u) (C v)+fee u v:=price u v
   let A(t:Fin 5×Bool):ℚ:=∑u:V,∑v:V,if G.Adj u v then a t (C u)*a t (C v) else 0
   have ec:(∑t:Fin 5×Bool,A t)=∑u:V,∑v:V,if G.Adj u v then F (C u) (C v) else 0:=by
     dsimp only[A];rw[tripleSwap]
     apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _
     by_cases ed:G.Adj u v <;> simp[F,ed]
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>pt u v))
   simp only[sum_add_distrib,←mul_sum]at top
   rw[←ec]at top
   have avg:(∑t:Fin 5×Bool,A t)≤2*n^2/5:=by linarith only[top,full,budget]
   have choice:∃t:Fin 5×Bool,A t≤ n^2/25:=by
     by_contra! h
     have b:=sum_lt_sum_of_nonempty (s:=(univ:Finset (Fin 5×Bool))) univ_nonempty (fun t _=>h t)
     simp only[sum_const,card_univ,nsmul_eq_mul]at b
     rw[show Fintype.card (Fin 5×Bool)=10 by decide]at b
     linarith only[avg,b]
   obtain ⟨t,ct⟩:=choice
   obtain ⟨T,sz,fee⟩:=round_to G
        (fun v=>a t (C v)) (n^2/50) (by positivity)
        (fun v=>⟨adaptNonneg t _ (pos t) _,adaptCap t _ (le_trans (hi t) (by norm_num)) _⟩)
        (le_of_eq (W t).symm) (by change A t≤2*(n^2/50);linarith only[ct])
   refine ⟨T,sz,?_⟩
   have num:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤ n^2:=by linarith only[fee]
   dsimp only[n]at num;exact_mod_cast num
  exact @roundProductTrials

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem heavierProductNumbers(n m e:ℚ)(nn:0≤ n)(fee:2000*e≤ n^2)(heavy:4033*n≤10000*m):
 e+m*(n/2-m)/2≤ n^2/50:=by
 have z1:0≤ m-4033*n/10000:=by linarith only[heavy]
 have z2:0≤ m+4033*n/10000-n/2:=by linarith only[heavy,nn]
 nlinarith only[fee,mul_nonneg z1 z2,sq_nonneg n]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem heavierProduct :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let pairSites {V:Type}[Fintype V](C:V→ Fin 5)(i:Fin 5):Finset V:=
   (univ.filter fun v=>C v=i)∪(univ.filter fun v=>C v=i+2);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_cap:1000*optDef G C≤(Fintype.card V:ℚ)^2) (i:Fin 5) (_heavy:4033*(Fintype.card V:ℚ)≤10000*pm (wsum C) i), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect pm wsum pairSites optDef
  have robustSparseSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_lo:2*Fintype.card V≤5*S.card) (_small:S.card≤ Fintype.card V/2) (_seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @H11PentSourceJan2.robustSparseSeed
  have pairSitesMass : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (i:Fin 5), ((pairSites C i).card:ℚ)=pm (wsum C) i := @H11PentSourceJan2.pairSitesMass
  have pairOptEdges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (i:Fin 5) (S:Finset V) (_sub:S⊆pairSites C i), 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ optDef G C := @H11PentSourceJan2.pairOptEdges
  have heavierProductNumbers : ∀ (n m e:ℚ) (_nn:0≤ n) (_fee:2000*e≤ n^2) (_heavy:4033*n≤10000*m), e+m*(n/2-m)/2≤ n^2/50 := @H11PentSourceJan2.heavierProductNumbers
  have heavierProduct {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(cap:1000*optDef G C≤(Fintype.card V:ℚ)^2)
   (i:Fin 5)(heavy:4033*(Fintype.card V:ℚ)≤10000*pm (wsum C) i):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   let S:=pairSites C i
   have h:4033*(Fintype.card V:ℚ)≤10000*S.card:=by rw[pairSitesMass];exact heavy
   by_cases big:Fintype.card V/2≤ S.card
   · obtain ⟨T,ts,sz⟩:=Finset.exists_subset_card_eq big
     have e:=pairOptEdges G C i T ts
     have rr:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2:=by linarith only[cap,e,sq_nonneg (Fintype.card V:ℚ)]
     exact ⟨T,sz,by exact_mod_cast rr⟩
   have light:=le_of_lt (lt_of_not_ge big)
   have h':2*(Fintype.card V:ℚ)≤5*S.card:=by linarith only[h,Nat.cast_nonneg (Fintype.card V) (α:=ℚ)]
   apply robustSparseSeed G tri S (by exact_mod_cast h') light
   apply heavierProductNumbers _ _ _ (by positivity) _ h
   linarith only[cap,pairOptEdges G C i S (Subset.rfl)]
  exact @heavierProduct

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem payProduct :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ℚ) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_each:∀j,0< wsum C j) (_fill:∀t,967*(Fintype.card V:ℚ)/10000≤ r t*wsum C (ptr t)) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (P:Fin 5→ Fin 5→ℚ) (_legal:∀i j,pentCycle i j=true → P i j≤50*trialGram r i j) (_budget:154*(∑u:V,∑v:V,defect G C u v)+77*(∑u:V,∑v:V,diagonalDefect G C u v)≤
      ∑u:V,∑v:V,P (C u) (C v)*missing G C u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect diagonalDefect missing ptr pick aw pm wsum trialGram
  have productPrices : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0< q j) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_fill:∀t,967*n/10000≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (23:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(231:ℚ)/50) ∧
     (pentCycle i j=true → (967*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
     (trialGram r i j≤ if i=j then (231:ℚ)/50 else (77:ℚ)/25) := @H11PentSourceJan2.productPrices
  have roundProductTrials : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ ℚ) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (credit fee:V→ V→ℚ) (_price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
         50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v) (_budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @H11PentSourceJan2.roundProductTrials
  have payProduct {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(r:(Fin 5×Bool)→ℚ)(lo:∀t,(23:ℚ)/50≤ r t)(hi:∀t,r t≤(27:ℚ)/50)
   (each:∀j,0< wsum C j)(fill:∀t,967*(Fintype.card V:ℚ)/10000≤ r t*wsum C (ptr t))
   (reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1)
   (P:Fin 5→ Fin 5→ℚ)(legal:∀i j,pentCycle i j=true → P i j≤50*trialGram r i j)
   (budget:154*(∑u:V,∑v:V,defect G C u v)+77*(∑u:V,∑v:V,diagonalDefect G C u v)≤
      ∑u:V,∑v:V,P (C u) (C v)*missing G C u v):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   apply roundProductTrials G C r lo hi reach (fun u v=>P (C u) (C v)*missing G C u v)
      (fun u v=>154*defect G C u v+77*diagonalDefect G C u v)
   · intro u v
     have gr:=productPrices (wsum C) (Fintype.card V) r each lo hi fill (C u) (C v)
     by_cases e:G.Adj u v
     · have mi:missing G C u v=0:=by simp[missing,e]
       rw[if_pos e,mi,mul_zero,add_zero]
       by_cases c:pentCycle (C u) (C v)=true
       · have d:defect G C u v=0:=by simp[defect,c]
         rw[d,if_pos c];have h:0≤ diagonalDefect G C u v:=by dsimp[diagonalDefect];split <;> norm_num
         linarith only[h]
       · have cc:pentCycle (C u) (C v)=false:=by simpa using c
         have d:defect G C u v=1:=if_pos ⟨e,cc⟩
         rw[d,if_neg c];have h:=gr.2.2.2
         by_cases sm:C u=C v
         · have di:diagonalDefect G C u v=1:=if_pos ⟨e,sm⟩;rw[di];rw[if_pos sm]at h;linarith only[h]
         · have di:diagonalDefect G C u v=0:=by simp[diagonalDefect,sm]
           rw[di];rw[if_neg sm]at h;linarith only[h]
     · by_cases c:pentCycle (C u) (C v)=true
       · simpa[e,c,missing,defect,diagonalDefect]using legal (C u) (C v) c
       · simp[e,c,missing,defect,diagonalDefect]
   · simpa only[sum_add_distrib,←mul_sum]using budget
  exact @payProduct

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem fullPentagon2000 :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let ratio(q:Fin 5→ℚ)(n:ℚ)(t:Fin 5×Bool):ℚ:=(n/2-pm q t.1)/q (ptr t);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (K:V→ Fin 5) (_edits:1000*(∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (K u) (K v)=false).card)≤(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect diagonalDefect missing ptr pick aw pm wsum ratio optDef trialGram
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @H11PentSourceJan2.independentFloor
  have cyclLoop : ∀i:Fin 5,pentCycle i i=false := @H11PentSourceJan2.cyclLoop
  have defectRow : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ) := @H11PentSourceJan2.defectRow
  have totalWeights : ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V := @H11PentSourceJan2.totalWeights
  have pickLabel : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5), ∃C':V→ Fin 5,optDef G C'≤ optDef G C ∧ ∀K:V→ Fin 5,optDef G C'≤ optDef G K := @H11PentSourceJan2.pickLabel
  have nearRowSharp : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C') (u:V), 10*(∑v:V,defect G C u v)^2≤9*(∑v:V,∑w:V,missing G C v w) := @H11PentSourceJan2.nearRowSharp
  have productSplit : ∀ (n D Z M d:ℚ) (_nn:0< n) (_dz:0≤ Z) (_zd:Z≤ D) (_dd:0≤ d) (_row:10*d^2≤9*M) (_small:1000*D≤ n^2) (_charge:∀ R L:ℚ,0≤ R→0≤ L→ d*R≤ L→
        L*R*(1933*n/10000)*(D+Z)≤ L^2*M+R^2*D^2/2), 77*(D+Z/2)≤23*M := @H11PentSourceJan2.productSplit
  have productAccounts : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (s L m:ℚ) (_s0:0≤ s) (_l0:0≤ L) (_m0:0≤ m) (_each:∀j,m≤ wsum C j) (_deg:∀u:V,(∑v:V,defect G C u v)*s≤ L), L*s*m*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))≤
     L^2*(∑u:V,∑w:V,missing G C u w)+s^2*((∑u:V,∑v:V,defect G C u v)^2/2) := @H11PentSourceJan2.productAccounts
  have size2000 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4033*n) (j:Fin 5), 1934*n≤10000*q j ∧ 10000*q j≤2099*n := @H11PentSourceJan2.size2000
  have ratio2000 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_pos:0< n) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4033*n) (t:Fin 5×Bool), (23:ℚ)/50≤ ratio q n t ∧ ratio q n t≤(27:ℚ)/50 ∧
     ratio q n t*q (ptr t)=n/2-pm q t.1 := @H11PentSourceJan2.ratio2000
  have productPrices : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0< q j) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_fill:∀t,967*n/10000≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (23:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(231:ℚ)/50) ∧
     (pentCycle i j=true → (967*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
     (trialGram r i j≤ if i=j then (231:ℚ)/50 else (77:ℚ)/25) := @H11PentSourceJan2.productPrices
  have heavierProduct : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_cap:1000*optDef G C≤(Fintype.card V:ℚ)^2) (i:Fin 5) (_heavy:4033*(Fintype.card V:ℚ)≤10000*pm (wsum C) i), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @H11PentSourceJan2.heavierProduct
  have payProduct : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ℚ) (_lo:∀t,(23:ℚ)/50≤ r t) (_hi:∀t,r t≤(27:ℚ)/50) (_each:∀j,0< wsum C j) (_fill:∀t,967*(Fintype.card V:ℚ)/10000≤ r t*wsum C (ptr t)) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (P:Fin 5→ Fin 5→ℚ) (_legal:∀i j,pentCycle i j=true → P i j≤50*trialGram r i j) (_budget:154*(∑u:V,∑v:V,defect G C u v)+77*(∑u:V,∑v:V,diagonalDefect G C u v)≤
        ∑u:V,∑v:V,P (C u) (C v)*missing G C u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @H11PentSourceJan2.payProduct
  have fullPentagon2000 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(K:V→ Fin 5)
   (edits:1000*(∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (K u) (K v)=false).card)≤(Fintype.card V)^2):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   by_cases zero:Fintype.card V=0
   · exact independentFloor G ∅ (by simp) (by simp[zero])
   let n:ℚ:=Fintype.card V
   have pos:0< n:=by dsimp only[n];exact_mod_cast Nat.pos_of_ne_zero zero
   have cap0:1000*optDef G K≤ n^2:=by dsimp only[optDef,n];simp_rw[defectRow];exact_mod_cast edits
   obtain ⟨C,c0,opt⟩:=pickLabel G K
   have cap:1000*optDef G C≤ n^2:=by linarith only[c0,cap0]
   let q:Fin 5→ℚ:=wsum C
   by_cases big:∃i:Fin 5,4033*n≤10000*pm q i
   · obtain ⟨i,h⟩:=big;exact heavierProduct G tri C cap i h
   have small(i:Fin 5):10000*pm q i≤4033*n:=le_of_lt (lt_of_not_ge (fun e=>big ⟨i,e⟩))
   have all:∑i:Fin 5,q i=n:=totalWeights C
   let r:=ratio q n
   have z:=ratio2000 q n pos all small
   have each(j:Fin 5):0< q j:=by linarith only[(size2000 q n all small j).1,pos]
   have fill(t:Fin 5×Bool):967*n/10000≤ r t*q (ptr t):=by dsimp only[r];rw[(z t).2.2];linarith only[small t.1]
   have prices:=productPrices q n r each (fun t=>(z t).1) (fun t=>(z t).2.1) fill
   let D:ℚ:=optDef G C
   let Z:ℚ:=∑u:V,∑v:V,diagonalDefect G C u v
   let M:ℚ:=∑u:V,∑v:V,missing G C u v
   let b(u:V):ℕ:=((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card
   have : Nonempty V:=Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero zero)
   obtain ⟨v,_,degree⟩:=Finset.exists_max_image (univ:Finset V) b univ_nonempty
   let d:=b v
   have hsq:=nearRowSharp G tri C opt v
   rw[defectRow]at hsq;change 10*(d:ℚ)^2≤9*M at hsq
   have z0:0≤ Z:=sum_nonneg fun u _=>sum_nonneg fun w _=>by dsimp[diagonalDefect];split <;> norm_num
   have zd:Z≤ D:=by
     apply sum_le_sum;intro u _;apply sum_le_sum;intro w _
     by_cases e:G.Adj u w
     · by_cases sm:C u=C w
       · have cc:pentCycle (C u) (C w)=false:=by rw[sm,cyclLoop]
         simp[diagonalDefect,defect,e,sm,cyclLoop]
       · simp[diagonalDefect,sm];dsimp[defect];split <;> norm_num
     · simp[diagonalDefect,defect,e]
   have kg(j:Fin 5):1933*n/10000≤ wsum C j:=by linarith only[(size2000 q n all small j).1,pos]
   have charge(R L:ℚ)(r0:0≤ R)(l0:0≤ L)(capr:(d:ℚ)*R≤ L):
         L*R*(1933*n/10000)*(D+Z)≤ L^2*M+R^2*D^2/2:=by
     have h:=productAccounts G tri C R L (1933*n/10000) r0 l0 (by positivity) kg
       (fun u=>by rw[defectRow];apply le_trans _ capr;apply mul_le_mul_of_nonneg_right _ r0;exact_mod_cast degree u (mem_univ _))
     change L*R*(1933*n/10000)*(D+Z)≤ L^2*M+R^2*(D^2/2) at h
     linarith only[h]
   have direct:=productSplit n D Z M d pos z0 zd (Nat.cast_nonneg _) hsq cap charge
   apply payProduct G C r (fun t=>(z t).1) (fun t=>(z t).2.1) each fill (fun t=>(z t).2.2) (fun _ _=>46)
   · intro i j c;linarith only[(prices i j).1 c]
   · simp only[←mul_sum];change 154*D+77*Z≤46*M;linarith only[direct]
  exact @fullPentagon2000

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem globalEditSet2000 :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (C:V→ Fin 5) (F:Finset (Sym2 V)) (_cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) (_small:2000*F.card≤(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle
  have countGlobalEdits : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (F:Finset (Sym2 V)) (_cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u), (∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card)≤2*F.card := @H11PentSourceJan2.countGlobalEdits
  have fullPentagon2000 : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (K:V→ Fin 5) (_edits:1000*(∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (K u) (K v)=false).card)≤(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @H11PentSourceJan2.fullPentagon2000
  have globalEditSet2000 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
   (C:V→ Fin 5)(F:Finset (Sym2 V))
   (cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u)
   (small:2000*F.card≤(Fintype.card V)^2):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   apply fullPentagon2000 G tri C
   have h:=countGlobalEdits G C F cover;omega
  exact @globalEditSet2000


end H11PentSourceJan2

/- Global one-sided pentagon stability is due to the authors of the merged OMA
pentagon-2000 reduction. This file only transports its inequality to the
arbitrary weighted eleven-site host and handles zero fibres by compactness. -/
namespace H11AwayJan2
open Finset H14Moment HostPhysical29 H11CoreJan2 H11ModelJan2 ErdosRealGraphTemplate29
private def cyc(a b:Fin 5):Bool:=(a.val+1)%5==b.val || (b.val+1)%5==a.val
private def incompatible(C:Site→ Fin 5)(i j:Site):Bool:= adj i j && !(cyc (C i) (C j))
private def dmat(C:Site→ Fin 5)(i j:Site):ℤ:=if incompatible C i j then 1 else 0
private def Away (w:H11CoreJan2.W):Prop:=∀C:Site→ Fin 5,(totalW w)^2<1000*qval (dmat C) w
theorem openAway : IsOpen {w:H11CoreJan2.W|Away w}:=by
 have e:{w:H11CoreJan2.W|Away w}=⋂C:Site→ Fin 5,{w:H11CoreJan2.W|(totalW w)^2<1000*qval (dmat C) w}:=by ext w;simp[Away]
 rw[e];apply isOpen_iInter_of_finite;intro C
 have t:Continuous (fun w:H11CoreJan2.W=>(totalW w)^2):=by unfold totalW;fun_prop
 have q:Continuous (fun w:H11CoreJan2.W=>1000*qval (dmat C) w):=by unfold qval;fun_prop
 exact isOpen_lt t q
lemma qwrong(C:Site→ Fin 5)(w:H11CoreJan2.W):qval (dmat C) w=∑i,∑j,if incompatible C i j then w i*w j else 0:=by
 unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;cases h:incompatible C i j <;> simp[dmat,h]
lemma awayPerm(p:Fin 4)(w:H11CoreJan2.W)(away:Away w):Away (fun i=>w (equiv p i)):=by
 intro C;rw[massEquiv]
 let K:Site→ Fin 5:=fun k=>C (equiv p k)
 have inv'(k:Site):equiv p (equiv p k)=k:=inv p k
 have dm(i j:Site):dmat K (equiv p i) (equiv p j)=dmat C i j:=by
  have b:incompatible K (equiv p i) (equiv p j)=incompatible C i j:=by
   unfold incompatible K;rw[inv',inv',show adj ((equiv p) i) ((equiv p) j)=adj i j from au p i j]
  exact congrArg (fun x:Bool=>if x=true then (1:ℤ) else 0) b
 have eq:qval (dmat K) w=qval (dmat C) (fun i=>w (equiv p i)):=by
  unfold qval
  conv_lhs=>rw[←Equiv.sum_comp (equiv p) (fun i=>∑j,(dmat K i j:ℝ)*w i*w j)]
  apply sum_congr rfl;intro i _
  rw[←Equiv.sum_comp (equiv p) (fun j=>(dmat K (equiv p i) j:ℝ)*w (equiv p i)*w j)]
  apply sum_congr rfl;intro j _;rw[dm]
 rw[←eq];exact away K
theorem finiteAway {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (c:V→ Site)(hm:∀u v,G.Adj u v → adj (c u) (c v)=true)(bad:¬goal G):Away (weights c):=by
 classical
 intro C;by_contra! h
 rw[qwrong]at h;unfold totalW at h; rw[weightsTotal]at h
 have F:=modelFubini (incompatible C) c (fun _=>1)
 simp only[←weightsEq,one_mul] at F
 rw[←F] at h
 let small(u:V):Finset V:=univ.filter fun v=>G.Adj u v ∧ cyc (C (c u)) (C (c v))=false
 have per(u:V):((small u).card:ℝ)≤∑v:V,if incompatible C (c u) (c v) then (1:ℝ) else 0:=by
  have e:((small u).card:ℝ)=∑v:V,if G.Adj u v ∧ cyc (C (c u)) (C (c v))=false then (1:ℝ) else 0:=by simp[small]
  rw[e];apply sum_le_sum;intro v _
  split_ifs with a b b
  · rfl
  · have z:=hm u v a.1;simp[incompatible,z,a.2]at b
  · norm_num
  · rfl
 have t:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>per u)
 have le:1000*(∑u:V,(small u).card)≤(Fintype.card V)^2:=by exact_mod_cast (show 1000*(∑u:V,((small u).card:ℝ))≤(Fintype.card V:ℝ)^2 from by linarith only[t,h])
 exact bad (H11PentSourceJan2.fullPentagon2000 G tri (fun v=>C (c v)) le)
end H11AwayJan2

namespace H11AwayJan2
open Finset SimpleGraph H14Moment ErdosPhysicalShrink25 H11CoreJan2 H11ModelJan2 ErdosRealGraphTemplate29
open scoped Classical
theorem allAway
 (atlas:∀w:W,Profile w → (∀i,0< w i) → Away w → Sol mat w) (w:W)(nn:∀i,0≤ w i)(aw:Away w):Sol mat w:=by
 apply HalfContinuityJan2.of_positive_open mat _ openAway _ w nn aw
 intro z zp za
 have ordered:∃p:Fin 4,z (equiv p 1)≤ z (equiv p 0) ∧ z (equiv p 3)≤ z (equiv p 2):=by
  rcases le_total (z 1) (z 0) with a|a <;> rcases le_total (z 3) (z 2) with b|b
  · exact ⟨0,a,b⟩
  · exact ⟨1,a,b⟩
  · exact ⟨2,a,b⟩
  · exact ⟨3,a,b⟩
 obtain ⟨p,h1,h2⟩:=ordered
 apply back p
 let u:W:=fun i=>z (equiv p i)
 have up(i:Site):0< u i:=zp _
 have tp:0< totalW u:=sum_pos (fun i _=>up i) univ_nonempty
 by_contra bad
 have cap(I:Finset Site)(ii:Indep I):5*(∑i∈I,u i)<2*totalW u:=by
  by_contra! oo;exact bad (big u (fun i=>(up i).le) tp I ii oo)
 exact bad (atlas u ⟨fun i=>(up i).le,tp,cap,h1,h2⟩ up (awayPerm p z za))
theorem graph
 (atlas:∀w:W,Profile w → (∀i,0< w i) → Away w → Sol mat w)
 {V:Type} [Fintype V] (G:SimpleGraph V)(tri:G.CliqueFree 3)(c:V→ Site)(hm:∀u v,G.Adj u v → adj (c u) (c v)=true):
 goal G:=by
 classical
 by_contra ng
 let w:=weights c
 have aw:Away w:=finiteAway G tri c hm ng
 obtain ⟨x,b,s,e⟩:=allAway atlas w (weightsNN c) aw
 rw[qeq]at e
 exact ng (realize G c adj hm x b s e)
end H11AwayJan2
open Finset SimpleGraph H14Moment ErdosPhysicalShrink25 H11CoreJan2 H11AwayJan2 H11PriceJan2
/- Two of the three exact price choices remain. Every polynomial trial in the
third branch is given a full positive-weight kernel certificate in this file. -/
private def region(p:Fin 11):Prop:=∀w:H11CoreJan2.W,Profile w → (∀i,0< w i) → Away w →
 ¬Sol mat w → PriceGood w ⟨680,7,p,true⟩ → False
/-- First contact price on the three-site reservoir. -/
def H1 : Prop := region 0
/-- Second contact price on the three-site reservoir. -/
def H2 : Prop := region 1
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R27_H1_R1_H2_R1.H1 :=by
 intro c0 c1 V inst G tri hmap
 obtain ⟨f,hom⟩:=hmap
 let c:V→ Site:=f
 have hm:∀u v,G.Adj u v → adj (c u) (c v)=true:=by
  intro u v e
  have hh:=hom u v e
  change ((#[1792,1216,1696,1360,680,340,554,278,169,85,15]:Array Nat).getD (f u).val 0).testBit (f v).val = true at hh
  simpa only [Array.getD_eq_getD_getElem?,c,adj] using hh
 have atlas:∀w:H11CoreJan2.W,Profile w → (∀i,0< w i) → Away w → Sol mat w:=by
  intro w pr wp aw;by_contra ng
  obtain ⟨p,hp,pg⟩:=branch w pr wp ng 680 7 [0,1,2] true (by decide +kernel)
    (by intro h;contradiction) (by intro h;contradiction)
  simp only[List.mem_cons,List.mem_nil_iff,or_false]at hp
  rcases hp with rfl|rfl|rfl
  · exact c0 w pr wp aw ng pg
  · exact c1 w pr wp aw ng pg
  · have pg':PathGood w [⟨680,7,2,true⟩]:=by
     intro d hd;rw[List.mem_singleton.mp hd];exact pg
    exact H11CompactJan2_B2.closed w pr wp ng pg'
      (by intro q h;contradiction) (by intro q h;contradiction)
 obtain ⟨T,sz,pay⟩:=H11AwayJan2.graph atlas G tri c hm
 exact ⟨(T:Set V),by rw[Set.ncard_coe_finset,sz];omega,pay⟩
end OMA.R_Erdos128_erdos_128_R27_H1_R1_H2_R1_H1_R1
